import json
import lzma
import sqlite3
import tempfile
import unittest
from contextlib import closing, redirect_stdout
from io import StringIO
from pathlib import Path
from unittest.mock import patch
from xml.etree import ElementTree

from werkzeug.datastructures import MultiDict

import catalogue
from catalogue.build import build
from catalogue.countries import IMO_CODES
from catalogue.editorial import apply_edits
from catalogue.formalizations import LEAN, load_proofs, solution_blocks
from catalogue.import_papers import import_papers
from catalogue.snapshot import SNAPSHOT, SNAPSHOT_VERSION, insert_problem, open_snapshot
from catalogue.query import parse, QueryError
from catalogue.search import Matcher, form_values, matching_ids, search


def post(number, text):
    return {
        "post_number": number, "text": text, "attachments": [],
        "author": {"id": 10, "name": "Example"},
        "date": {"formatted": "17.07.2019 15:03"},
    }


class WebTests(unittest.TestCase):
    def use_catalogue(self):
        # A fixture database is sufficient, even in a clean checkout.
        with patch.object(catalogue, "DEFAULT_DB", self.path):
            from main import app
        config = patch.dict(app.config, CATALOGUE_DATABASE=self.path, TESTING=True)
        config.start()
        self.addCleanup(config.stop)
        self.client = app.test_client()

    def search(self, **fields):
        with closing(catalogue.connect(self.path)) as db:
            return matching_ids(db, form_values(MultiDict(fields)))

    def typed(self, query, sort="relevance"):
        with closing(catalogue.connect(self.path)) as db:
            return search(db, Matcher(parse(query)), sort)


class CatalogueTests(WebTests):
    @classmethod
    def setUpClass(cls):
        # Build tiny, editable fixtures with the exact table definitions we ship.
        with tempfile.TemporaryDirectory() as temp, open_snapshot(SNAPSHOT, Path(temp) / "source") as db:
            if db.execute("SELECT 1 FROM sqlite_master WHERE name='posts_fts'").fetchone():
                raise AssertionError("The portable snapshot must leave the search index to the build")
            cls.schema = ";\n".join(row[0] for row in db.execute(
                "SELECT sql FROM sqlite_master WHERE sql IS NOT NULL ORDER BY rowid"
            ))

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.source = self.root / "archive.sqlite3.xz"
        self.edits = self.root / "editorial"
        self.edits.mkdir()
        self.path = self.root / "test.sqlite3"
        self.record = {
            "source": "IMO 2019 Problem 6", "tags": ["Geometry", "IMO"], "contains_all": True,
            "posts": [
                post(1, r"Triangle ABC has an incircle. $\frac{a_1}{y}$"),
                post(8, "Inversion. ABC bcd cde."),
                post(23, 'Use spiral similarity. "XYZ" Çember.'),
            ],
        }
        self.record["posts"][2]["attachments"] = [{"name": "figure.png", "url": "/example.png"}]
        self.records = {"p6": self.record, "extra": {
            "source": "Other", "tags": ["Algebra"], "contains_all": False,
            "posts": [post(1, "Other discussion of inversion")],
        }}
        self.report = self.refresh()
        self.use_catalogue()

    def refresh(self, extra_sql=""):
        with tempfile.TemporaryDirectory(dir=self.root) as temp:
            raw = Path(temp) / "source.sqlite3"
            with closing(sqlite3.connect(raw)) as db:
                db.executescript(self.schema + f""";
                    PRAGMA user_version={SNAPSHOT_VERSION};
                    INSERT INTO sections VALUES ('c14','country','International Contests'),
                        ('c3222','folder','IMO'), ('c3223','folder','IMO Shortlist');
                    INSERT INTO links VALUES ('c14',0,'c3222','IMO'), ('c14',1,'c3223','IMO Shortlist'),
                        ('c3222',0,'c912139','2019 IMO'), ('c3222',1,'c-missing','Unavailable contest'),
                        ('c3223',0,'c1308102','2019 IMO Shortlist');
                    INSERT INTO contests(id,title) VALUES ('c912139','2019 IMO'), ('c1308102','2019 IMO Shortlist');
                    INSERT INTO events VALUES ('c912139','IMO','International',2019,'2019 IMO'),
                        ('c1308102','IMO Shortlist','International',2019,'2019 IMO Shortlist');
                """)
                for key, label in [("c912139", "6"), ("c1308102", "G7")]:
                    db.executemany("""INSERT INTO contest_entries
                                      (contest_id,position,section,label,number,text,problem_id)
                                      VALUES (?,?,'Day 2 - July 17',?,?,?,?)""", [
                        (key, 0, "Day 2", None, "July 17", None),
                        (key, 1, label, label, "Contest wording", "p6"),
                        (key, 2, "7", "7", "Unarchived statement", "missing"),
                    ])
                authors = {}
                for key, record in self.records.items():
                    insert_problem(db, key, apply_edits(key, record, {}), authors)
                db.executescript(extra_sql)
                db.commit()
            self.source.write_bytes(lzma.compress(raw.read_bytes(), preset=0))
        return build(self.path, self.source, self.edits)

    def test_library_navigation_and_retired_pages(self):
        home = self.client.get("/").text
        self.assertIn('action="/search"', home)
        self.assertIn('name="q"', home)
        self.assertIn('id="contests"', home)
        self.assertIn("2 problems", home)
        self.assertIn('href="/c14"', home)
        self.assertNotIn('href="/c3222"', home)
        self.assertNotIn('href="/c3203"', home)
        for path in ["/", "/about", "/search", "/c14", "/c3222", "/c912139", "/p6"]:
            with self.subTest(path=path):
                response = self.client.get(path)
                self.assertEqual(response.status_code, 200)
                self.assertIn('href="/search"', response.text)
                self.assertNotIn('href="/imo', response.text)
                self.assertNotIn('egfd2asy', response.text)
        for path in ["/egfd2asy", "/imo", "/imo/", "/imo/years/2019/statistics", "/imo/static/style.css"]:
            with self.subTest(path=path):
                response = self.client.get(path)
                self.assertEqual(response.status_code, 404)
                self.assertIn('href="/#contests"', response.text)
        self.assertIn(self.client.post("/egfd2asy").status_code, (404, 405))
        contest = self.client.get("/c912139").text
        self.assertIn('href="/c14"', contest)
        self.assertIn('href="/c3222"', contest)
        self.assertIn('href="/p6"', contest)
        self.assertIn('href="/p6"', self.client.get("/search?q=contest:IMO").text)

    def test_international_directory_adapts_to_the_available_folders(self):
        page = self.client.get("/c14").text
        self.assertEqual(page.count('class="competition-group paper"'), 1)
        self.assertEqual(page.count('class="competition"'), 1)
        self.assertIn('href="/c3222"', page)
        self.assertIn('href="/c3223"', page)
        self.assertIn("1 competition</p>", self.client.get("/").text)

        # A standalone shortlist and a new series must both stay discoverable.
        self.refresh("""
            DELETE FROM links WHERE parent_id='c14' AND child_id='c3222';
            INSERT INTO sections VALUES ('c9000','folder','New series');
            INSERT INTO links VALUES ('c14',2,'c9000','New series');
        """)
        page = self.client.get("/c14").text
        self.assertNotIn('href="/c3222"', page)
        self.assertIn('href="/c3223"', page)
        self.assertIn('href="/c9000"', page)
        self.assertIn("New series", page)
        self.assertIn("2 competitions</p>", self.client.get("/").text)
        self.assertNotIn('class="competition-group paper"', self.client.get("/c3223").text)

    def test_country_map_counts_only_distinct_available_contests_and_problems(self):
        # Both series include p6. One also links to an absent paper and problem.
        self.refresh("""
            INSERT INTO sections VALUES ('c16','collection','National and Regional Contests'),
                ('c3203','country','Turkey Contests'), ('c3158','country','USA Contests'),
                ('c3397','folder','Series C');
            INSERT INTO links VALUES ('c16',0,'c3203','Turkey Contests'), ('c16',1,'c3158','USA Contests'),
                ('c3203',0,'c3222','Series A'), ('c3203',1,'c3223','Series B'),
                ('c3203',2,'c3397','Series C'), ('c3397',0,'c912139','Repeated paper');
        """)
        national = self.client.get("/c16").text
        self.assertLess(national.index('id="world-map"'), national.index('id="directory"'))
        self.assertIn('data-country="Turkey"', national)
        self.assertIn("2 contests · 1 problem", national)
        self.assertIn('href="/c3158"', national)
        self.assertIn('data-country="USA"', national)
        self.assertIn('data-contests="0"', national)
        self.assertIn('id="contests-only"', national)
        self.assertIn("IMO profile available", national)
        self.assertNotIn("0 contests · 0 problems", national)
        for path in ["/", "/c14", "/c3203", "/c3222"]:
            page = self.client.get(path).text
            self.assertNotIn("country-map.js", page)
            self.assertNotIn("world.svg", page)

    def test_default_editorial_directory_is_optional_and_auto_detected(self):
        self.edits.rmdir()
        with patch("catalogue.build.ROOT", self.root):
            self.assertEqual(build(self.path, self.source), self.report)
            self.assertFalse(self.edits.exists())
            self.edits.mkdir()
            (self.edits / "p6.toml").write_text('statement = "Revised wording"')
            self.assertEqual(build(self.path, self.source)["editorial"], 1)
            self.assertEqual(self.typed("revised wording"), ["p6"])

    def test_missing_explicit_editorial_directory_fails_before_replacing_database(self):
        previous = self.path.read_bytes()
        with self.assertRaisesRegex(FileNotFoundError, "Missing editorial directory"):
            build(self.path, self.source, editorial=self.root / "typo")
        self.assertEqual(self.path.read_bytes(), previous)

    def test_snapshot_build_without_json_keeps_edits_reversible(self):
        snapshot = self.source
        edit = self.edits / "p6.toml"
        edit.write_text('statement = "New wording"\n[[solutions]]\npost_number = 23\n')
        original = snapshot.read_bytes()
        (self.edits / "bariz-local.toml").write_text('source = "Bariz"\nstatement = "A local problem"\n')
        report = build(self.path, snapshot, self.edits)
        self.assertEqual(report["problems"], 3)
        self.assertEqual(report["editorial"], 2)
        self.assertEqual(self.search(), ["p6", "extra", "bariz-local"])
        self.assertEqual(self.typed("new wording"), ["p6"])
        self.assertEqual(self.typed("incircle"), [])
        self.assertIn("New wording", self.client.get("/c912139").text)
        page = self.client.get("/p6").text
        self.assertLess(page.index("Use spiral similarity"), page.index("Inversion."))
        self.assertIn("figure.png", page)
        self.assertIn('href="/p6#post-23"', self.client.get("/search?q=spiral+similarity").text)

        edit.unlink()
        (self.edits / "bariz-local.toml").unlink()
        self.assertEqual(build(self.path, snapshot, self.edits), self.report)
        self.assertEqual(self.typed("incircle"), ["p6"])
        self.assertEqual(self.typed("new wording"), [])
        self.assertEqual(snapshot.read_bytes(), original)

    def test_invalid_snapshot_or_edits_leave_previous_catalogue_intact(self):
        snapshot = self.source
        previous = self.path.read_bytes()
        original = snapshot.read_bytes()
        with self.assertRaises(ValueError):
            build(snapshot, snapshot, self.edits)
        (self.edits / "p6.toml").write_text('[[solutions]]\npost_number = 999\n')
        with self.assertRaisesRegex(ValueError, "p6"):
            build(self.path, snapshot, self.edits)
        self.assertEqual(snapshot.read_bytes(), original)
        damaged = self.root / "damaged.sqlite3.xz"
        damaged.write_bytes(original[:100])
        with self.assertRaises((EOFError, lzma.LZMAError)):
            build(self.path, damaged, self.edits)
        self.assertEqual(self.path.read_bytes(), previous)

    def test_obsolete_snapshot_cannot_replace_the_working_catalogue(self):
        previous = self.path.read_bytes()
        legacy = self.root / "legacy.sqlite3"
        with closing(sqlite3.connect(legacy)) as db:
            db.execute("PRAGMA user_version = 1")
        obsolete = self.root / "old.sqlite3.xz"
        obsolete.write_bytes(lzma.compress(legacy.read_bytes()))
        with self.assertRaisesRegex(ValueError, "Incompatible"):
            build(self.path, obsolete, self.edits)
        self.assertEqual(self.path.read_bytes(), previous)

    def test_discussion_and_diagram_markup(self):
        self.record["posts"][1]["text"] = (
            "Introduction\nHint[hide]Try inversion.[asy]draw(A--B);[/asy][/hide]\n"
            "More text <script>alert(1)</script>"
        )
        self.refresh()
        page = self.client.get("/p6").text
        self.assertIn('href="/c912139"', page)
        self.assertIn('href="/c1308102"', page)
        self.assertIn('href="/search?q=tag:Geometry"', page)
        self.assertNotIn('class="tags"', self.client.get("/p6?practice=1").text)
        discussion = page.index('<details class="discussion" id="discussion">')
        self.assertLess(page.index('id="post-1"'), discussion)
        self.assertLess(discussion, page.index('id="post-8"'))
        self.assertIn('<summary>Hint</summary>', page)
        self.assertIn('Try inversion.', page)
        self.assertIn('<pre>draw(A--B);</pre>', page)
        self.assertIn('src="https://latex.artofproblemsolving.com/', page)
        self.assertIn('More text &lt;script&gt;', page)
        self.assertNotIn('<script>alert', page)

    def test_directory_and_paper_can_share_an_archive_id(self):
        self.refresh("""
            INSERT INTO sections VALUES ('c912139','folder','Another folder');
            INSERT INTO links VALUES ('c912139',0,'c1308102','2019 IMO Shortlist');
        """)
        self.assertIn("Another folder", self.client.get("/c912139").text)
        paper = "/c912139?view=contest"
        self.assertIn(f'href="{paper}"', self.client.get("/c3222").text)
        self.assertIn(f'href="{paper}"', self.client.get("/p6").text)
        page = self.client.get(paper).text
        self.assertIn('href="/c3222"', page)
        self.assertIn("Contest wording", page)

    def test_query_language_round_trip_and_errors(self):
        for text in [
            '"spiral similarity" contest:IMO year:2010-2024',
            'tag:geometry (inversion OR homothety) -barycentric',
            'country:Turkey year:2015-2024 replies:>5',
            'in:replies match:post source:"IMO 2019" -source:USA -tag:"number theory"',
            '("a b" OR c OR "d e") AND "quoted ""name""" -"quoted exclusion"',
            r'"\frac{x}{a+b}" mode:normalized practice:on',
            r'regex:"\frac{\..+.}{[.xyz].}"',
        ]:
            with self.subTest(text=text):
                q = parse(text)
                self.assertEqual(parse(q.text()), q)
                sync = self.client.post("/search/parse", data={"q": text})
                self.assertEqual(sync.status_code, 200)
                self.assertEqual(sync.json["required"], q.required)
                self.assertEqual(sync.json["either"], q.either)
        for bad in ['"oops', "year:2024-2011", "contest:", "replies:abc", "in:unknown",
                    "(a OR )", "(a AND b)", "unknown:abc", "year:2022 year:2024"]:
            with self.subTest(bad=bad):
                with self.assertRaises(QueryError):
                    parse(bad)
                self.assertEqual(self.client.post("/search/parse", data={"q": bad}).status_code, 400)
                self.assertEqual(self.client.get("/search", query_string={"q": bad}).status_code, 400)

    def test_appearance_filters_are_joint_and_sources_are_independent(self):
        self.assertEqual(self.typed("contest:IMO year:2019 problem:P6"), ["p6"])
        self.assertEqual(self.typed('contest:"IMO Shortlist 2019" problem:G7'), ["p6"])
        self.assertEqual(self.typed("contest:IMO problem:G7"), [])
        self.assertEqual(self.typed("contest:IMO year:2020"), [])
        self.assertEqual(self.typed("country:International year:2010-2024 subject:geometry"), ["p6"])
        self.assertEqual(self.typed('source:"2019 IMO"'), [])
        self.assertEqual(self.typed('source:"IMO 2019" -source:USA'), ["p6"])
        self.assertEqual(self.typed("replies:>1"), ["p6"])
        self.assertEqual(self.typed("replies:2"), ["p6"])
        self.assertEqual(self.typed("replies:<=1"), ["extra"])
        self.assertEqual(self.typed("in:replies"), ["p6"])
        self.assertIn(["IMO", 1], self.client.get("/search/options").json["competition"])

    def test_scopes_and_ranking(self):
        self.assertEqual(self.typed("inversion"), ["extra", "p6"])
        self.assertEqual(self.typed("inversion", "replies"), ["p6", "extra"])
        self.assertEqual(self.typed("inversion in:replies"), ["p6"])
        self.assertEqual(self.typed("inversion in:statements"), ["extra"])
        self.assertEqual(self.typed("spiral similarity AND inversion"), ["p6"])
        self.assertEqual(self.typed("spiral similarity AND inversion match:post"), [])
        self.assertEqual(self.typed('("spiral similarity" OR xxyy) AND Çember match:post'), ["p6"])
        self.assertEqual(self.typed("tag:geometry (inversion OR homothety) -barycentric"), ["p6"])
        self.assertEqual(self.typed("tag:geometry -inversion"), [])
        self.assertEqual(self.typed('tag:geometry in:statements -inversion'), ["p6"])

    def test_formula_modes_and_regex(self):
        self.record["posts"][0]["text"] = r"Prove $\dfrac{ x }{y + z} + \frac{t}{u+t} = 1$."
        self.refresh()
        self.assertEqual(self.typed(r'"\frac{x}{y+z}"'), [])
        self.assertEqual(self.typed(r'"\frac{x}{y+z}" mode:normalized'), ["p6"])
        self.assertEqual(self.typed(r'"\frac{a}{b+c}" mode:structural'), ["p6"])
        self.assertEqual(self.typed(r'"\frac{a}{a+b}" mode:structural'), ["p6"])
        self.assertEqual(self.typed(r'"\frac{a}{a+a}" mode:structural'), [])
        self.assertEqual(self.typed(r'regex:"\frac{t}{u+t}"'), ["p6"])
        self.assertEqual(self.client.get("/search", query_string={"q": 'regex:"[."'}).status_code, 400)

    def test_evidence_anchors_practice_and_random(self):
        query = '"spiral similarity" contest:IMO year:2019'
        page = self.client.get("/search", query_string={"q": query}).text
        self.assertIn('href="/p6#post-23"', page)
        self.assertIn('<mark>spiral similarity</mark>', page)
        self.assertIn('id="post-23"', self.client.get("/p6").text)
        hidden = self.client.get("/search", query_string={"q": query + " practice:on"}).text
        self.assertNotIn('href="/p6#post-23"', hidden)
        self.assertNotIn('class="s-tags"', hidden)
        self.assertNotIn("Çember", hidden)
        self.assertIn('href="/p6?practice=1"', hidden)
        random = self.client.get("/search", query_string={"q": query + " practice:on", "random": 1})
        self.assertEqual(random.location, "/p6?practice=1")

    def test_full_pagination_and_random_pool(self):
        for i in range(44):
            self.records[f"example-{i:02}"] = {
                "source": "Exercises", "tags": [], "contains_all": True,
                "posts": [post(1, f"Example {i}")],
            }
        self.refresh()
        args = {"q": 'source:Exercises', "page": 2, "sort": "newest"}
        page = self.client.get("/search", query_string=args).text
        self.assertEqual(page.count('class="s-panel s-result"'), 20)
        self.assertIn('href="/example-20"', page)
        self.assertNotIn('href="/example-19"', page)
        self.assertIn('rel="next" href="/search?q=source:Exercises&amp;page=3&amp;sort=newest"', page)
        last = self.client.get("/search", query_string={**args, "page": 200}).text
        self.assertEqual(last.count('class="s-panel s-result"'), 4)
        with patch("main.choice", side_effect=lambda keys: keys[-1]) as pick:
            res = self.client.get("/search", query_string={**args, "random": "1"})
            self.assertEqual(len(pick.call_args.args[0]), 44)
            self.assertEqual(res.location, "/example-43")

    def test_hierarchy_order_appearances_and_dangling_links(self):
        self.assertEqual(self.report["missing"], ["missing"])
        self.assertEqual(self.report["missing_contests"], ["c-missing"])
        self.assertEqual(self.report["unlinked"], ["extra"])
        self.assertEqual(self.search(), ["p6", "extra"])
        with closing(catalogue.connect(self.path)) as db:
            results = catalogue.summaries(db, ["p6", "extra"])
            self.assertEqual([p["id"] for p in results], ["p6", "extra"])
            self.assertEqual(results[1]["tags"], ["Algebra"])
            self.assertEqual([s["label"] for s in results[0]["sources"]], ["6", "G7"])
            with self.assertRaises(sqlite3.OperationalError):
                db.execute("UPDATE problems SET source = ''")
        # The archive is not needed to serve any page.
        self.source.rename(self.root / "offline")
        for url, text in [
            ("/c14", "/c3222"), ("/c3222", "/c912139"), ("/c912139", "/p6"),
            ("/p6", "figure.png"), ("/p6", "17.07.2019"), ("/p6", "#23"),
        ]:
            self.assertIn(text, self.client.get(url).text)
        contest = self.client.get("/c912139").text
        self.assertIn("Unarchived statement", contest)
        self.assertNotIn('href="/missing"', contest)
        self.assertNotIn('href="/c-missing"', self.client.get("/c3222").text)

    def test_discussion_filters_and_form(self):
        query = {"post_text_include": " Spiral Similarity ", "source_include": "iMo 2019"}
        response = self.client.post("/search", data=query)
        self.assertIn('href="/p6"', response.text)
        self.assertNotIn('href="/p6"', self.client.post("/search", data={**query, "question": "on"}).text)
        self.assertEqual(self.client.post("/search", data={**query, "random": "on"}).location, "/p6")
        self.assertNotIn("results are found", self.client.post("/search", data={"button": "Clear"}).text)
        self.assertEqual(self.search(
            post_text_include=["incircle", "inversion"],
            post_text_or_left=["absent", "xyz"], post_text_or_right=["spiral"],
            tag_include=["IMO", "geometry"], tag_exclude="algebra", source_exclude="other",
        ), ["p6"])
        self.assertEqual(self.search(post_text_exclude="spiral"), ["extra"])
        self.assertEqual(self.search(tag_include="geom"), [])
        self.assertEqual(self.search(source_include="2019", source_exclude="IMO"), [])
        self.assertEqual(self.search(tag_exclude="geometry"), ["extra"])

    def test_search_literals_short_terms_unicode_and_regex(self):
        for term in [r"\frac{a_1}{y}", "AB", '"XYZ"', "ÇEMBER", "a_1"]:
            with self.subTest(term=term):
                self.assertEqual(self.search(post_text_include=term), ["p6"])
        # All the trigrams occur but the phrase does not.
        self.assertEqual(self.search(post_text_include="abcde"), [])
        self.assertEqual(self.search(post_text_include='ABC" OR "inversion'), [])
        self.assertEqual(self.search(post_text_7=r"\frac{\..+.}{[.xyz].}"), ["p6"])
        self.assertEqual(self.search(post_text_7="[."), [])

    def test_editorial_changes_survive_refresh_and_can_be_reverted(self):
        overlay = self.edits / "p6.toml"
        overlay.write_text("""
statement = "Corrected wording"
tags = ["Euclidean geometry"]
[[solutions]]
title = "Featured approach"
post_number = 23
[[solutions]]
title = "Another approach"
author = "Editor"
text = "A synthetic solution"
""", encoding="utf-8")
        self.refresh()
        self.record["source"] = "Updated source"
        self.record["posts"][0]["text"] = "Newest import"
        self.record["posts"].append(post(40, "New discussion reply"))
        self.refresh()
        self.assertEqual(self.search(post_text_include="new discussion", source_include="updated"), ["p6"])
        self.assertEqual(self.search(post_text_include="synthetic"), ["p6"])
        self.assertEqual(self.search(post_text_include="Newest import"), [])
        self.assertEqual(self.search(post_text_include="Corrected", tag_include="Euclidean geometry"), ["p6"])
        self.assertEqual(self.search(tag_include="geometry"), [])
        self.assertIn("Corrected wording", self.client.get("/c912139").text)
        page = self.client.get("/p6").text
        self.assertLess(page.index("Featured approach"), page.index("Another approach"))
        self.assertLess(page.index("Another approach"), page.index("Inversion."))
        self.assertEqual(page.count("Use spiral similarity"), 1)
        self.assertIn("figure.png", page)
        overlay.unlink()
        self.refresh()
        self.assertEqual(self.search(post_text_include="Newest import"), ["p6"])
        self.assertEqual(self.search(post_text_include="synthetic"), [])

    def test_original_problem_and_failed_refresh(self):
        (self.edits / "bariz-example.toml").write_text("""
source = "Bariz"
statement = "An original statement"
[[solutions]]
text = "Try induction"
""", encoding="utf-8")
        self.refresh()
        self.assertEqual(self.search(post_text_include="induction"), ["bariz-example"])
        self.assertEqual(self.search(post_text_include="induction", question="on"), [])
        page = self.client.get("/bariz-example").text
        self.assertIn("An original statement", page)
        self.assertNotIn("artofproblemsolving.com/community/", page)
        previous = self.path.read_bytes()
        for bad in ["[[solutions]]\npost_number = 999", "typo = 'abc'", "tags = 'abc'"]:
            (self.edits / "p6.toml").write_text(bad, encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "p6"):
                self.refresh()
            self.assertEqual(self.path.read_bytes(), previous)

    def export(self, *papers, filename="papers.json"):
        path = self.root / filename
        path.write_text(json.dumps({
            "format": "bariz-aops", "version": 1, "contests": papers, "folders": [],
        }), encoding="utf-8")
        return path

    def paper(self, key="c7001", title="2027 IMO"):
        return {
            "id": key, "kind": "contest", "title": title, "coverage": "rendered-rows",
            "capturedAt": "2027-07-15T12:00:00Z", "warnings": [],
            "problems": [
                {"role": "heading", "section": "Day 1", "id": None, "label": None, "text": "Day 1"},
                {"role": "question", "section": "Day 1", "id": "c6h805p1", "label": "1",
                 "text": "Contest wording"},
                {"role": "question", "section": "Day 1", "id": "c6h806p2", "label": "2",
                 "text": "Distinctive statement\n\n\n\nPart two."},
                {"role": "solution", "section": "Day 1", "id": "c6h806p3", "label": None,
                 "text": "Click for solution\n\nA solution excerpt"},
            ],
        }

    def test_import_preview_handles_overlapping_batches_without_writing(self):
        old = self.paper("c912139", "2019 IMO")
        captured = self.paper()
        batch = self.export(old, captured)
        another = self.export(captured, filename="second.json")
        original = self.source.read_bytes()
        with redirect_stdout(StringIO()) as listing:
            import_papers([batch, another], source=self.source)
        self.assertIn("c912139  archived", listing.getvalue())
        self.assertEqual(listing.getvalue().count("c7001  new"), 1)
        with redirect_stdout(StringIO()) as preview:
            import_papers([batch], [("c3222", "c7001")], source=self.source)
        self.assertIn("Preview only", preview.getvalue())
        self.assertEqual(self.source.read_bytes(), original)
        self.assertEqual(self.client.get("/c7001").status_code, 404)

    def test_import_reuses_threads_and_preserves_each_appearance(self):
        self.records["c6h805p1"] = self.record
        self.refresh()
        original = self.source.read_bytes()
        paper = self.paper()
        shortlist = self.paper("c7002", "2027 Shortlist")
        shortlist["problems"] = [dict(paper["problems"][2], label="A1", section="Algebra")]
        batch = self.export(paper, shortlist)
        output = self.root / "preview.sqlite3.xz"
        with redirect_stdout(StringIO()):
            import_papers([batch], [("c3222", "c7001"), ("c3223", "c7002")], source=self.source, output=output)
        self.assertEqual(self.source.read_bytes(), original)
        self.assertEqual(self.client.get("/c7001").status_code, 404)
        with open_snapshot(output, self.root / "unpacked") as db:
            self.assertFalse(db.execute("SELECT 1 FROM sqlite_master WHERE name='posts_fts'").fetchone())
            self.assertEqual(db.execute("SELECT body FROM posts WHERE problem_id='c6h806p2'").fetchone()[0],
                             "Distinctive statement\n\nPart two.")
            self.assertEqual(db.execute("SELECT captured_at FROM paper_captures WHERE contest_id='c7001'")
                             .fetchone()[0], paper["capturedAt"])
        report = build(self.path, output, self.edits)
        self.assertEqual(report["solutions"], 1)
        self.assertEqual(self.typed("contest:IMO year:2027"), ["c6h805p1", "c6h806p2"])
        self.assertEqual(self.typed('contest:"IMO Shortlist" year:2027 problem:A1'), ["c6h806p2"])
        self.assertEqual(self.typed('"Distinctive statement"'), ["c6h806p2"])
        self.assertFalse(self.typed('"A solution excerpt"'))
        self.assertIn("spiral similarity", self.client.get("/c6h805p1?paper=c7001").text)
        self.assertIn("2027 Shortlist · Algebra · A1", self.client.get("/c6h806p2?paper=c7002").text)
        page = self.client.get("/c7001").text
        self.assertIn("A solution excerpt", page)
        self.assertIn("community/c6h806p3", page)
        self.assertNotIn("Click for solution", page)
        folder = self.client.get("/c3222").text
        self.assertLess(folder.index("2027 IMO"), folder.index("2019 IMO"))

    def test_import_rejects_ambiguous_solutions_and_preserves_all_files(self):
        actual = self.path.read_bytes()
        original = self.source.read_bytes()
        output = self.root / "preview.sqlite3.xz"
        for wrong_topic in ["c6h999p3", "c6h806"]:
            paper = self.paper("c7002", "2027 Shortlist")
            paper["problems"][-1]["id"] = wrong_topic
            batch = self.export(self.paper(), paper)
            with self.assertRaises(ValueError):
                import_papers([batch], [("c3222", "c7001"), ("c3223", "c7002")],
                              source=self.source, output=output)
            self.assertFalse(output.exists())
        self.assertEqual(self.source.read_bytes(), original)
        self.assertEqual(self.path.read_bytes(), actual)

    def test_import_preserves_legacy_links_and_distinguishes_posts_in_one_thread(self):
        self.records["c6h805p5"] = self.record
        self.refresh("INSERT INTO aliases VALUES ('c6h805p1','c6h805p5',NULL);")
        paper = self.paper()
        paper["problems"].append({"role": "question", "section": "Day 1", "label": "3",
                                  "id": "c6h805p9", "text": "Different formulation"})
        output = self.root / "added.sqlite3.xz"
        with redirect_stdout(StringIO()):
            import_papers([self.export(paper)], [("c3222", "c7001")], source=self.source, output=output)
        build(self.path, output, self.edits)
        self.assertEqual(self.typed("contest:c7001 problem:1"), ["c6h805p5"])
        self.assertEqual(self.typed("contest:c7001 problem:3"), ["c6h805p9"])
        self.assertEqual(self.client.get("/c6h805p1").location, "/c6h805p5")

    def test_import_rejects_incomplete_papers_and_unknown_folders(self):
        paper = self.paper()
        for changed in [dict(paper, warnings=["Unresolved figure"]), dict(paper, problems=[]),
                        dict(paper, problems=paper["problems"] * 2), dict(paper, coverage="visible-links-only")]:
            with self.assertRaises(ValueError):
                import_papers([self.export(changed)], [("c3222", "c7001")], source=self.source)
        with self.assertRaisesRegex(ValueError, "folder"):
            import_papers([self.export(paper)], [("c16", "c7001")], source=self.source)

    def test_import_flags_posts_that_need_to_be_split(self):
        paper = self.paper()
        paper["problems"].append(dict(paper["problems"][1], label="3", text="Another question"))
        with self.assertRaisesRegex(ValueError, "Multiple statements"):
            import_papers([self.export(paper)], [("c3222", "c7001")], source=self.source)
        self.refresh("UPDATE contest_entries SET topic='c6h805p1' WHERE problem_id='p6';")
        with self.assertRaisesRegex(ValueError, "curated entry"):
            import_papers([self.export(self.paper())], [("c3222", "c7001")], source=self.source)

    def test_import_never_overwrites_a_paper_or_snapshot(self):
        paper = self.paper()
        batch = self.export(paper)
        with self.assertRaisesRegex(ValueError, "output"):
            import_papers([batch], [("c3222", "c7001")], source=self.source, output=self.source)
        for existing in [self.paper("c912139"), self.paper(title="2019 IMO")]:
            with self.assertRaisesRegex(ValueError, "already archived"):
                import_papers([self.export(existing)], [("c3222", existing["id"])], source=self.source)
        with self.assertRaisesRegex(ValueError, "Conflicting captures"):
            import_papers([self.export(paper, dict(paper, title="Different title"))], source=self.source)


class PublishedCatalogueTests(WebTests):
    """Check real papers and links after a clean offline build."""

    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.path = Path(temp.name) / "published.sqlite3"
        cls.report = build(cls.path, editorial=Path(temp.name))

    def setUp(self):
        self.use_catalogue()
        self.db = catalogue.connect(self.path)
        self.addCleanup(self.db.close)

    def test_snapshot_is_complete(self):
        for field in ("reference_only", "unlinked", "missing", "missing_contests"):
            self.assertEqual(self.report[field], [])
        for field, minimum in [("problems", 35204), ("posts", 188966), ("aliases", 542), ("solutions", 597)]:
            self.assertGreaterEqual(self.report[field], minimum)
        self.assertEqual(self.report["editorial"], 0)
        self.assertEqual(self.db.execute("PRAGMA user_version").fetchone()[0], catalogue.SCHEMA_VERSION)
        self.assertGreaterEqual(self.db.execute("SELECT count(*) FROM contests").fetchone()[0], 3653)
        self.assertGreaterEqual(self.db.execute(
            "SELECT count(*) FROM contest_entries WHERE problem_id IS NOT NULL"
        ).fetchone()[0], 38661)
        self.assertFalse(self.db.execute("""
            SELECT 1 FROM aliases a WHERE a.target NOT IN
            (SELECT id FROM problems UNION SELECT id FROM contests UNION SELECT id FROM sections)
        """).fetchone())

    def test_international_competitions_and_shortlists_keep_their_links(self):
        page = self.client.get("/c14").text
        folders = {r[0] for r in self.db.execute("SELECT child_id FROM links WHERE parent_id='c14'")}
        self.assertEqual(page.count('class="competition"'), len(folders) - 4)
        self.assertIn(f'<b>{len(folders) - 4}</b> competitions', page)
        self.assertIn(f'{len(folders) - 4} competitions</p>', self.client.get("/").text)
        for key in folders:
            self.assertEqual(page.count(f'href="/{key}"'), 1, key)
        rows = {row["short"]: row for row in catalogue.browse(self.db, "c14")[2]}
        for name, folder in [("IMO", "c3223"), ("BMO", "c915845"), ("JBMO", "c3240"), ("PAMO", "c870447")]:
            self.assertEqual(rows[name]["shortlist"], folder)
            self.assertIn(f'aria-label="{name} shortlist"', page)
        self.assertIn("International Mathematical Olympiad", page)
        self.assertIn("Caucasus Mathematical Olympiad", page)
        for key in ("c3238", "c3234"):
            target = f"/{key}?filter=Shortlist"
            self.assertIn(f'href="{target}"', page)
            self.assertIn('id="filter" value="Shortlist"', self.client.get(target).text)
            self.assertIn('id="filter" value=""', self.client.get(f"/{key}").text)

    def test_balkan_year_links_and_old_bookmarks(self):
        for year, number in [(1984, 4056), (2014, 4086)]:
            self.assertEqual(self.client.get(f"/{number}").location, f"/c{number}")
            self.assertIn(f'href="/c{number}"', self.client.get("/c3225").text)
            page = self.client.get(f"/c{number}").text
            self.assertIn(f"{year} Balkan MO", page)
            self.assertEqual(page.count('class="paper contest-problem"'), 4)
            self.assertNotIn("Middle School Math", page)
        self.assertEqual(self.typed('contest:"Balkan MO" year:1984 problem:3'), ["bariz-bmo-1984-3"])
        restored = self.client.get("/bariz-bmo-1984-3").text
        self.assertNotIn("community/bariz-", restored)
        self.assertIn("Restated by Bariz", restored)
        self.assertNotIn("View paper", restored)
        self.assertIn("community/c4056", self.client.get("/c4056").text)
        self.assertIn("community/c6h145340p822804", restored)
        self.assertEqual(self.client.get("/bariz-bmo-1987").location, "/c4059")
        self.assertEqual(self.client.get("/bariz-bmo-2005-2").location, "/c6h35935p224998?paper=c4077")
        self.assertIn("2005 Balkan MO · Problem 2",
                      self.client.get("/bariz-bmo-2005-2", follow_redirects=True).text)

    def test_romanian_grades_keep_the_correct_year_and_sources(self):
        romania = self.client.get("/c3365").text
        self.assertEqual(romania.count('href="/c4426"'), 1)
        self.assertIn('href="/c4425"', romania)
        self.assertIn("4425.pdf#page=2", self.client.get("/c4425").text)
        fourth = self.typed('contest:"2012 Romania National Olympiad" problem:4')
        self.assertEqual(len(fourth), 6)
        self.assertIn("bariz-romania-2012-g9-4", fourth)
        self.assertEqual(len(self.typed('contest:"2012 Romania National Olympiad"')), 24)
        key = "c6h1679350p10703027"
        self.assertIn(key, self.typed('"Determine the length of segment"'))
        captured = self.client.get("/" + key).text
        self.assertIn("Grade level 7 · Problem 1", captured)
        self.assertIn("AoPS contest paper", captured)
        self.assertIn("community/" + key, captured)
        self.assertNotIn("Solutions and discussion", captured)
        record = catalogue.problem(self.db, key)
        self.assertFalse(record["contains_all"])
        self.assertIsNone(record["posts"][0]["post_number"])
        self.assertIsNone(record["posts"][0]["author"]["name"])
        self.assertIn("4425.pdf#page=2", self.client.get("/bariz-romania-2012-g9-4").text)
        earlier = self.client.get("/c4424").text
        self.assertIn("printable_post_collections/4424#page=1", earlier)
        self.assertNotIn("ssmr.ro", earlier)
        paper = self.client.get("/c930777").text
        self.assertNotIn("View paper", paper)
        self.assertIn("community/c930777", paper)
        self.assertEqual(len(self.typed("contest:c930777")), 24)
        self.assertFalse(set(self.typed("contest:c930777")) & set(self.typed("contest:c4424")))
        for grade in (7, 8):
            for n in range(1, 5):
                key = f"bariz-romania-2015-g{grade}-{n}"
                self.assertIn(key, paper)
                problem = self.client.get("/" + key).text
                self.assertIn("Restated by Bariz", problem)
                self.assertNotIn("View on AoPS", problem)
                self.assertNotIn("View paper", problem)

    def test_solutions_are_paired_by_topic_and_excerpts_are_not_search_results(self):
        _, _, entries = catalogue.browse(self.db, "c4418")
        cards = {e["id"]: e for e in entries if e["id"]}
        self.assertIn("face of the cube", cards["c6h31917p198158"]["solutions"][0]["body"])
        self.assertFalse(cards["c6h31919p198161"]["solutions"])
        self.assertEqual(len(self.typed('contest:"2009 Romania National Olympiad"')), 15)
        self.assertNotIn("c6h1925568p13211872", self.client.get("/c4422").text)
        page = self.client.get("/c3954").text
        self.assertIn("Other archived solution", page)
        self.assertIn("community/c6h5676p18576", page)
        self.assertNotIn('href="/c6h5676p18576"', page)
        self.assertEqual(self.client.get("/c6h5676p18576").status_code, 404)
        self.assertEqual(self.client.get("/c6h72423p419718?practice=1").location,
                         "/c6h72423p419616?practice=1")

    def test_round_order_and_recent_captures(self):
        rows = self.db.execute("""SELECT section, label FROM contest_entries
                                  WHERE contest_id='c3960061' AND problem_id IS NOT NULL
                                  ORDER BY position""").fetchall()
        self.assertEqual([r["label"] for r in rows], list("12345678"))
        self.assertEqual([r["section"] for r in rows], ["Day 1"] * 4 + ["Day 2"] * 4)
        self.assertEqual(self.typed('contest:c3960061 problem:2'), ["c6h3489162p33857072"])
        bulgaria = self.typed("contest:c4343772")
        self.assertIn("c6h3476936p33681814", bulgaria)
        self.assertIn("c6h3476929p33681733", bulgaria)
        self.assertEqual(len(self.typed("contest:IMO year:2026")), 6)
        for paper in ("c5212982", "c5236437"):
            self.assertTrue(self.typed(f"contest:{paper} year:2027"))
        self.assertGreaterEqual(self.db.execute("SELECT count(*) FROM paper_captures").fetchone()[0], 288)
        self.assertEqual(self.db.execute(
            "SELECT source_title FROM paper_captures WHERE contest_id='c4326439'"
        ).fetchone()[0], "2025 Czech-Polish-Slovak Junior Match.")

    def test_omitted_editions_and_empty_slots_leave_numbering_intact(self):
        folder = self.client.get("/c434369").text
        for key in ("c434388", "c434387"):
            self.assertNotIn(key, folder)
            self.assertEqual(self.client.get("/" + key).status_code, 404)
            self.assertEqual(self.typed(f"contest:{key}"), [])
        page = self.client.get("/c3322093").text
        self.assertNotIn("The same as P1 from Day 9", page)
        self.assertNotIn('id="question-49"', page)
        self.assertIn('id="question-50"', page)
        self.assertIn('id="question-51"', page)
        self.assertFalse(self.db.execute("""
            SELECT 1 FROM contest_entries WHERE problem_id IS NULL AND lower(trim(text))
            IN ('missing', 'canceled', 'cancelled', 'unavailable', 'similar to 11.4', 'variation of 8.8')
        """).fetchone())

    def test_extra_part_stays_on_the_correct_paper_and_search_result(self):
        key = "c6h57604p354110"
        morocco, imo = f"/{key}?paper=c642440", f"/{key}?paper=c3827"
        self.assertIn(morocco, self.client.get("/c642440").text)
        self.assertIn("(ii) Prove", self.client.get(morocco).text)
        self.assertIn(imo, self.client.get("/c3827").text)
        self.assertNotIn("(ii) Prove", self.client.get(imo).text)
        for filters, url in [("contest:c642440 problem:4", morocco), ("contest:c3827 problem:1", imo)]:
            query = {"q": filters}
            result = self.client.get("/search", query_string=query).text
            self.assertIn(url, result)
            self.assertEqual("(ii) Prove" in result, url == morocco)
            random = self.client.get("/search", query_string={**query, "random": 1})
            self.assertEqual(random.location, url)
        self.assertNotIn("(ii) Prove", catalogue.problem(self.db, key)["posts"][0]["text"])

    def test_russian_lists_preserve_the_original_post_and_byline(self):
        key = "c6h1876760p12752814"
        question = self.client.get(f"/{key}?paper=c3315879").text
        for page in (self.client.get("/c3315879").text, question, self.client.get("/search?q=contest:c3315879").text):
            self.assertIn("1. each triangle from", page)
            self.assertIn("2. no two triangles", page)
        self.assertLess(question.index('id="post-1"'), question.index('id="discussion"'))
        self.assertNotIn("1. each triangle", self.client.get(f"/{key}?paper=c915701").text)
        self.assertNotIn("1. each triangle", catalogue.problem(self.db, key)["posts"][0]["text"])

    def test_ukraine_board_is_visible_without_expanding_the_reply(self):
        key = "c6h2556200p21876250"
        url = "https://cdn.artofproblemsolving.com/attachments/f/f/f81f94c03a20ba171a8d979a6844025c4af0d9.png"
        asset = "/static/figures/ukraine-1999-grade-8-p6.png"
        page = self.client.get("/" + key).text
        for html in (page, self.client.get("/c2000828").text, self.client.get("/search?q=contest:c2000828").text):
            self.assertEqual(html.count(f'src="{asset}"'), 1)
            self.assertIn("Nineteen hexagonal cells", html)
        self.assertLess(page.index(asset), page.index('id="discussion"'))
        self.assertIn(f'href="{url}"', page.split('id="post-2"')[1])
        self.assertNotIn(f'src="{url}"', page)
        with self.client.get(asset) as image:
            self.assertEqual(image.mimetype, "image/png")
            self.assertTrue(image.data.startswith(b"\x89PNG"))

    def test_shared_kyiv_questions_retain_grade_specific_wording_and_anchors(self):
        key = "c6h3483661p33771983"
        page = self.client.get("/c4179035").text
        self.assertNotIn("Same as 7.4", page)
        self.assertIn(f"/{key}?paper=c4179035&amp;position=9", page)
        question = self.client.get(f"/{key}?paper=c4179035&position=9").text
        self.assertIn("Grade 8 · Problem 4", question)
        self.assertIn("Grade 7 · Problem 4", question)
        self.assertIn('href="/c4179035#question-4"', question)
        question = self.client.get("/c6h588844p3486278?paper=c691333&position=7").text
        self.assertIn("Grade level 9 · Problem 1", question)
        self.assertIn("2 white and 2 black cats", question)
        self.assertIn("Solutions and discussion", question)

    def test_turkish_solutions_are_linked_to_individual_problems(self):
        proofs = load_proofs()
        self.assertEqual(len(proofs), len(list((LEAN / "Bariz/Turkey").glob("*/P*.lean"))))
        for key, proof in proofs.items():
            with self.subTest(source=proof.filename):
                page = self.client.get("/" + key)
                self.assertEqual(page.status_code, 200)
                self.assertEqual(page.text.count('id="bariz-solution"'), 1)
                self.assertIn("Verified in Lean", page.text)
                self.assertNotIn("## Formalization", page.text)
                self.assertNotIn("public theorem solution", page.text)
                if proof.author_url:
                    self.assertIn(proof.author_url, page.text)
                for kind, value in solution_blocks(proof.solution):
                    if kind == "figure":
                        self.assertIn("/static/figures/" + value[1], page.text)
                        self.assertTrue((LEAN.parent / "static/figures" / value[1]).is_file())
        for key in ("c3203", "c4778451", "c6h3598617p35193254"):
            page = self.client.get("/" + key)
            self.assertEqual(page.status_code, 200)
            self.assertNotIn("bariz-solution", page.text)
            self.assertNotIn("solution.js", page.text)
            self.assertEqual(self.client.get(f"/{key}/proof.lean").status_code, 404)

    def test_solution_is_closed_before_discussion_and_has_a_separate_download(self):
        key = "c6h3496650p33954202"
        page = self.client.get("/" + key).text
        self.assertIn('<details id="bariz-solution" class="discussion bariz-solution">', page)
        self.assertLess(page.index('id="bariz-solution"'), page.index('id="discussion"'))
        self.assertIn('id="lean-tab"', page)
        self.assertIn('id="written-proof"', page)
        source = self.client.get(f"/{key}/proof.lean")
        self.assertIn("GTST2025-P5.lean", source.headers["Content-Disposition"])
        self.assertEqual(source.data, (LEAN / "Bariz/Turkey/GTST2025/P5.lean").read_bytes())
        highlighted = self.client.get(f"/{key}/proof.lean?view=highlight")
        tree = ElementTree.fromstring("<code>" + highlighted.text + "</code>")
        self.assertTrue(tree.findall("span"))
        self.assertEqual("".join(tree.itertext()), source.text)

    def test_turkey_homepage_link_uses_the_existing_national_directory(self):
        home = self.client.get("/").text
        self.assertIn('href="/c16"', home)
        self.assertEqual(home.count('href="/c3203"'), 1)
        self.assertIn("Turkey Problems", home)
        self.assertIn(f"{len(IMO_CODES)} countries and regions", home)
        self.assertNotIn('href="/c3158"', home)
        national = self.client.get("/c16").text
        self.assertIn('href="/c3203"', national)
        self.assertIn('href="/c3158"', national)
        self.assertIn("countries/USA/", self.client.get("/c3158").text)
        turkey = self.client.get("/c3203").text
        self.assertIn("https://www.imo-official.org/countries/TUR/", turkey)
        self.assertIn("https://artofproblemsolving.com/community/c3203", turkey)
        self.assertIn('href="/c16"', turkey)
        self.assertIn('href="/c3397"', turkey)
        self.assertIn('href="/c3398"', turkey)

    def test_imo_profiles_have_map_targets_and_work_without_an_archive_page(self):
        svg = ElementTree.parse(catalogue.ROOT / "static/world.svg")
        shapes = {node.get("data-name") for node in svg.findall(".//{*}path[@data-name]")}
        self.assertFalse(IMO_CODES.keys() - shapes)
        self.assertEqual(len(IMO_CODES), len(set(IMO_CODES.values())))
        national = self.client.get("/c16").text
        self.assertEqual(national.count('data-country="'), len(IMO_CODES))
        for code in ("JPN", "NCY", "MAC", "UNK"):
            self.assertIn(f'href="/{code}"', national)
            page = self.client.get("/" + code).text
            self.assertIn('href="/c16"', page)
            self.assertIn(f'https://www.imo-official.org/countries/{code}/', page)
            self.assertIn("No contests archived yet.", page)
            self.assertNotIn("View on AoPS", page)
            self.assertNotIn('id="directory"', page)
        self.assertEqual(self.client.get("/ZZZ").status_code, 404)

    def test_korea_split_preserves_paper_links_and_separates_search_results(self):
        south = self.client.get("/c3198").text
        north = self.client.get("/PRK").text
        self.assertIn("South Korea", south)
        self.assertIn("countries/KOR/", south)
        self.assertNotIn('href="/c3386"', south)
        self.assertIn("countries/PRK/", north)
        self.assertIn("North Korea Contests", north)
        self.assertIn('href="/c3386"', north)
        self.assertIn('href="/PRK"', self.client.get("/c217256").text)
        north_papers = self.typed('country:"North Korea"')
        south_papers = self.typed('country:"South Korea"')
        self.assertIn("c6h589885p3493162", north_papers)
        self.assertIn("c6h1065492p4627520", south_papers)
        self.assertEqual(self.typed("country:Korea"), south_papers)
        self.assertFalse(set(north_papers) & set(south_papers))


if __name__ == "__main__":
    unittest.main()
