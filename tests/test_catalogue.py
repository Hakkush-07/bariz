import json
import lzma
import sqlite3
import tempfile
import unittest
from contextlib import closing, redirect_stdout
from io import StringIO
from pathlib import Path
from unittest.mock import patch
from urllib.robotparser import RobotFileParser
from xml.etree import ElementTree

from markupsafe import escape
from werkzeug.datastructures import MultiDict

import catalogue
from catalogue.build import build
from catalogue.countries import IMO_CODES
from catalogue.editorial import apply_edits
from catalogue.formalizations import LEAN, load_proofs, solution_blocks
from catalogue.import_papers import import_papers
from catalogue.snapshot import SNAPSHOT, SNAPSHOT_VERSION, insert_problem, open_snapshot
from catalogue.names import SECTIONS, PAPERS
from catalogue.paths import resolve
from catalogue.query import parse, QueryError
from catalogue.search import Matcher, form_values, matching_ids, search
from catalogue.web import PAGE_SIZE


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
        self.assertIn('href="/international"', home)
        self.assertNotIn('href="/imo"', home)
        self.assertNotIn('href="/turkey"', home)
        for path in ["/", "/about", "/search", "/international", "/imo", "/imo/2019", "/imo/2019/p6"]:
            with self.subTest(path=path):
                response = self.client.get(path)
                self.assertEqual(response.status_code, 200)
                self.assertIn('href="/search"', response.text)
                self.assertNotIn('href="/imo/years/', response.text)
                self.assertNotIn('egfd2asy', response.text)
        for path in ["/egfd2asy", "/imo/years/2019/statistics", "/imo/static/style.css"]:
            with self.subTest(path=path):
                response = self.client.get(path)
                self.assertEqual(response.status_code, 404)
                self.assertIn('href="/#contests"', response.text)
        self.assertIn(self.client.post("/egfd2asy").status_code, (404, 405))
        contest = self.client.get("/imo/2019").text
        self.assertIn('href="/international"', contest)
        self.assertIn('href="/imo"', contest)
        self.assertIn('href="/imo/2019/p6"', contest)
        self.assertIn('href="/imo/2019/p6"', self.client.get("/search?q=contest:IMO").text)

    def test_international_directory_adapts_to_the_available_folders(self):
        page = self.client.get("/international").text
        self.assertEqual(page.count('class="competition-group paper"'), 1)
        self.assertEqual(page.count('class="competition"'), 1)
        self.assertIn('href="/imo"', page)
        self.assertIn('href="/imo-shortlist"', page)
        self.assertIn("1 competition</p>", self.client.get("/").text)

        # A standalone shortlist and a new series must both stay discoverable.
        self.refresh("""
            DELETE FROM links WHERE parent_id='c14' AND child_id='c3222';
            INSERT INTO sections VALUES ('c9000','folder','New series');
            INSERT INTO links VALUES ('c14',2,'c9000','New series');
        """)
        page = self.client.get("/international").text
        self.assertNotIn('href="/imo"', page)
        self.assertIn('href="/imo-shortlist"', page)
        self.assertIn('href="/c9000"', page)
        self.assertIn("New series", page)
        self.assertIn("2 competitions</p>", self.client.get("/").text)
        self.assertNotIn('class="competition-group paper"', self.client.get("/imo-shortlist").text)

    @patch.dict(PAPERS, {"c912139": "imo/2019"})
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
        national = self.client.get("/national").text
        self.assertLess(national.index('id="world-map"'), national.index('id="directory"'))
        self.assertIn('data-country="Turkey"', national)
        self.assertIn("2 contests · 1 problem", national)
        self.assertIn('href="/usa"', national)
        self.assertIn('data-country="USA"', national)
        self.assertIn('data-contests="0"', national)
        self.assertIn('id="contests-only"', national)
        self.assertIn("IMO profile available", national)
        self.assertNotIn("0 contests · 0 problems", national)
        for path in ["/", "/international", "/turkey", "/imo"]:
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
        self.assertIn("New wording", self.client.get("/imo/2019").text)
        page = self.client.get("/imo/2019/p6").text
        self.assertIn("New wording", page)
        self.assertNotIn("Use spiral similarity", page)
        self.assertNotIn("figure.png", page)
        self.assertEqual(self.typed("spiral similarity in:replies"), ["p6"])
        with closing(catalogue.connect(self.path)) as db:
            row = db.execute("""SELECT p.post_number, a.name FROM posts p JOIN attachments a ON p.id=a.post_id
                                WHERE p.problem_id='p6' AND p.position=1""").fetchone()
            self.assertEqual(tuple(row), (23, "figure.png"))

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

    def test_statement_diagrams_and_credits_without_forum_metadata(self):
        self.record["source"] = "Archive label, proposed by SourceOnly"
        self.record["posts"][0]["text"] = (
            "Introduction\nHint[hide]Try inversion.[asy]draw(A--B);[/asy][/hide]\n"
            "More text <script>alert(1)</script>\nProposed by A. Mathematician"
        )
        self.record["posts"][0]["attachments"] = [{"name": "board.png", "url": "/board.png"}]
        self.refresh()
        page = self.client.get("/imo/2019/p6").text
        self.assertIn('href="/imo/2019"', page)
        self.assertIn('href="/imo-shortlist/2019"', page)
        self.assertNotIn('class="tags"', page)
        self.assertNotIn('/search?', page)
        self.assertNotIn("SourceOnly", page)
        self.assertNotIn("source-line", page)
        self.assertEqual(page, self.client.get("/imo/2019/p6?practice=1").text)
        self.assertEqual(self.typed("tag:Geometry source:SourceOnly"), ["p6"])
        self.assertIn("Proposed by A. Mathematician", page)
        self.assertIn('src="/board.png"', page)
        for private in ('id="discussion"', 'id="post-', "community/user/", "Example", "17.07.2019",
                        "Use spiral similarity", "Çember", "figure.png", "2 replies", "byline"):
            self.assertNotIn(private, page)
        self.assertIn('<summary>Hint</summary>', page)
        self.assertIn('Try inversion.', page)
        self.assertIn('<pre>draw(A--B);</pre>', page)
        self.assertIn('src="https://latex.artofproblemsolving.com/', page)
        self.assertIn('More text &lt;script&gt;', page)
        self.assertNotIn('<script>alert', page)

    def test_problem_title_distinguishes_restarted_numbering(self):
        self.refresh("""
            INSERT INTO contest_entries(contest_id,position,section,label,number,text,problem_id)
            VALUES ('c912139',3,'Day 3 - $\\quad$\nTime: 4 hours','6','6','Another question','extra');
        """)
        self.assertIn("2019 IMO · Day 2 - July 17 · Problem 6", self.client.get("/p6").text)
        self.assertIn("2019 IMO · Day 3 · Problem 6", self.client.get("/extra").text)

    def test_crawlers_can_browse_the_library_without_following_search_filters(self):
        rules = RobotFileParser()
        with self.client.get("/robots.txt") as response:
            self.assertEqual(response.mimetype, "text/plain")
            rules.parse(response.text.splitlines())
        for path in ["/", "/about", "/international", "/imo/2019", "/imo/2019/p6", "/p6?paper=c912139"]:
            self.assertTrue(rules.can_fetch("Googlebot", path))
        for path in ["/search?q=tag:Geometry", "/search?random=1", "/search/options", "/search/parse"]:
            self.assertFalse(rules.can_fetch("Googlebot", path))
        for bot in ["GPTBot", "ClaudeBot", "CCBot", "AhrefsBot", "SemrushBot"]:
            self.assertFalse(rules.can_fetch(bot, "/imo/2019/p6"))

    def test_generated_search_links_normalize_tags_and_preserve_the_typed_query(self):
        target = "/search?q=tag:geometry+tag:imo"
        for text in ["tag:IMO", "tag:Geometry", "tag:IMO tag:geometry tag:imo"]:
            page = self.client.get("/search", query_string={"q": text}).text
            self.assertIn(f'value="{text}"', page)
            self.assertIn(f'rel="nofollow" href="{target}"', page)
            self.assertNotIn('tag:imo+tag:geometry', page)
            self.assertIn('class="s-title" href="/imo/2019/p6"', page)
        self.assertIn(f'data-url="{target}"', page)

    def test_shared_assets_and_filter_options_are_cacheable_and_revalidate(self):
        page = self.client.get("/search").text
        self.assertRegex(page, r'/static/search\.js\?v=[0-9a-f]+')
        for url in ["/static/main.css", "/static/search.js", "/static/world.svg", "/search/options"]:
            with self.subTest(url=url), self.client.get(url) as response:
                self.assertTrue(response.cache_control.public)
                self.assertGreater(response.cache_control.max_age, 0)
                headers = {"If-None-Match": response.headers["ETag"]}
                with self.client.get(url, headers=headers) as cached:
                    self.assertEqual(cached.status_code, 304)
                    self.assertEqual(cached.data, b"")
        self.assertIsNone(self.client.get("/search?q=triangle").cache_control.max_age)

    def test_directory_and_paper_can_share_an_archive_id(self):
        self.refresh("""
            INSERT INTO sections VALUES ('c912139','folder','Another folder');
            INSERT INTO links VALUES ('c912139',0,'c1308102','2019 IMO Shortlist');
        """)
        self.assertIn("Another folder", self.client.get("/c912139").text)
        paper = "/imo/2019"
        self.assertEqual(self.client.get("/c912139?view=contest").location, paper)
        self.assertIn(f'href="{paper}"', self.client.get("/imo").text)
        self.assertIn(f'href="{paper}"', self.client.get("/imo/2019/p6").text)
        page = self.client.get(paper).text
        self.assertIn('href="/imo"', page)
        self.assertIn("Contest wording", page)

    def test_conflicting_public_paths_do_not_replace_the_catalogue(self):
        previous = self.path.read_bytes()
        with self.assertRaisesRegex(ValueError, "Conflicting catalogue path /imo/2019"):
            self.refresh("""
                INSERT INTO contests(id,title) VALUES ('c8001','2019 IMO extra round');
                INSERT INTO links VALUES ('c3222',2,'c8001','2019 IMO extra round');
                INSERT INTO events VALUES ('c8001','IMO','International',2019,'2019 IMO extra round');
            """)
        self.assertEqual(self.path.read_bytes(), previous)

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

    def test_discussion_matches_practice_and_random(self):
        query = '"spiral similarity" contest:IMO year:2019'
        page = self.client.get("/search", query_string={"q": query}).text
        self.assertIn('href="/imo/2019/p6"', page)
        self.assertIn("Matched in discussion", page)
        self.assertIn("Triangle ABC", page)
        for snippet in ("#post-", "s-preview", "Çember", "Example", "2 replies", "<mark>", "Statement match"):
            self.assertNotIn(snippet, page)
        hidden = self.client.get("/search", query_string={"q": query + " practice:on"}).text
        self.assertNotIn("Matched in discussion", hidden)
        self.assertNotIn('class="s-tags"', hidden)
        self.assertNotIn("Çember", hidden)
        self.assertIn('href="/imo/2019/p6?practice=1"', hidden)
        random = self.client.get("/search", query_string={"q": query + " practice:on", "random": 1})
        self.assertEqual(random.location, "/imo/2019/p6?practice=1")

    def test_statement_and_reply_match_indicators_respect_scope(self):
        self.record["posts"][1]["text"] = "Inversion and incircle. Unpublished reply."
        self.record["posts"][1]["author"]["name"] = "ForumHandle"
        self.records["c6h123p456"] = self.records.pop("p6")
        self.refresh("UPDATE contest_entries SET problem_id='c6h123p456' WHERE problem_id='p6';")
        for query, marked, linked, complete in [
            ("incircle", True, True, True),
            ("incircle in:statements", True, False, True),
            ("incircle in:replies", False, True, False),
            ("incircle AND inversion", True, True, False),
            ("incircle AND inversion match:post", False, True, False),
            ("incircle practice:on", False, False, False),
            ("replies:>1", False, False, False),
        ]:
            with self.subTest(query=query):
                page = self.client.get("/search", query_string={"q": query}).text
                suffix = "?practice=1" if "practice:on" in query else ""
                self.assertIn(f'href="/imo/2019/p6{suffix}"', page)
                self.assertEqual("<mark>incircle</mark>" in page, marked)
                self.assertEqual("Statement match" in page, complete)
                self.assertEqual("Matched in discussion" in page, linked)
                self.assertEqual('href="https://artofproblemsolving.com/community/c6h123p456"' in page, linked)
                self.assertNotIn("Unpublished reply", page)
                self.assertNotIn("ForumHandle", page)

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
        self.assertIn('rel="next nofollow" href="/search?q=source:Exercises&amp;page=3&amp;sort=newest"', page)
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
            ("/international", "/imo"), ("/imo", "/imo/2019"), ("/imo/2019", "/imo/2019/p6"),
            ("/imo/2019/p6", "Triangle ABC"), ("/imo/2019/p6", "2019 IMO · Problem 6"),
        ]:
            self.assertIn(text, self.client.get(url).text)
        contest = self.client.get("/imo/2019").text
        self.assertIn("Unarchived statement", contest)
        self.assertNotIn('href="/missing"', contest)
        self.assertNotIn('href="/c-missing"', self.client.get("/imo").text)

    def test_discussion_filters_and_form(self):
        query = {"post_text_include": " Spiral Similarity ", "source_include": "iMo 2019"}
        response = self.client.post("/search", data=query)
        self.assertIn('href="/imo/2019/p6"', response.text)
        self.assertNotIn('href="/imo/2019/p6"', self.client.post("/search", data={**query, "question": "on"}).text)
        self.assertEqual(self.client.post("/search", data={**query, "random": "on"}).location, "/imo/2019/p6")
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
        self.assertIn("Corrected wording", self.client.get("/imo/2019").text)
        page = self.client.get("/imo/2019/p6").text
        self.assertIn("Statement edited by Bariz", page)
        for snippet in ("Featured approach", "Another approach", "Inversion.", "Use spiral similarity",
                        "A synthetic solution", "figure.png"):
            self.assertNotIn(snippet, page)
        with closing(catalogue.connect(self.path)) as db:
            headings = db.execute("SELECT heading FROM posts WHERE problem_id='p6' ORDER BY position")
            self.assertEqual([r[0] for r in headings], [None, "Featured approach", "Another approach", None, None])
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
        self.assertNotIn("Try induction", page)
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
        question = self.client.get("/imo/2027/p1").text
        self.assertIn("Contest wording", question)
        self.assertNotIn("spiral similarity", question)
        self.assertIn("community/c6h805p1", question)
        self.assertIn("c6h805p1", self.typed("spiral similarity in:replies"))
        self.assertIn("2027 Shortlist · Algebra · A1", self.client.get("/imo-shortlist/2027/a1").text)
        page = self.client.get("/imo/2027").text
        self.assertNotIn("A solution excerpt", page)
        self.assertNotIn("community/c6h806p3", page)
        self.assertNotIn("Click for solution", page)
        folder = self.client.get("/imo").text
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
        self.assertEqual(self.client.get("/c6h805p1").location, "/imo/2027/p1")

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
        for field, minimum in [("problems", 35455), ("posts", 189217), ("aliases", 542), ("solutions", 598)]:
            self.assertGreaterEqual(self.report[field], minimum)
        self.assertEqual(self.report["editorial"], 0)
        self.assertEqual(self.db.execute("PRAGMA user_version").fetchone()[0], catalogue.SCHEMA_VERSION)
        self.assertGreaterEqual(self.db.execute("SELECT count(*) FROM contests").fetchone()[0], 3685)
        self.assertGreaterEqual(self.db.execute(
            "SELECT count(*) FROM contest_entries WHERE problem_id IS NOT NULL"
        ).fetchone()[0], 38918)
        self.assertFalse(self.db.execute("""
            SELECT 1 FROM aliases a WHERE a.target NOT IN
            (SELECT id FROM problems UNION SELECT id FROM contests UNION SELECT id FROM sections)
        """).fetchone())

    def test_public_addresses_round_trip_per_appearance(self):
        papers = dict(self.db.execute("SELECT id, path FROM contests"))
        self.assertNotIn(None, papers.values())
        self.assertEqual(len(set(papers.values())), len(papers))
        for key, path in papers.items():
            page = resolve(self.db, path)
            self.assertEqual((page.kind, page.key), ("contest", key), path)
            parent = resolve(self.db, path.rpartition("/")[0])
            self.assertEqual(parent.kind, "directory", path)

        rows = self.db.execute("""
            SELECT contest_id, position, problem_id, slug FROM contest_entries WHERE problem_id IS NOT NULL
        """)
        for paper, position, problem, slug in rows:
            if slug:
                path = f"{papers[paper]}/{slug}"
                page = resolve(self.db, path)
                self.assertEqual((page.key, page.paper, page.position), (problem, paper, position), path)
            else:
                page = resolve(self.db, problem, paper=paper, position=position)
                self.assertEqual((page.path, page.paper, page.position), (problem, paper, position))
        for row in self.db.execute("SELECT id, target FROM aliases"):
            page = resolve(self.db, row["id"])
            self.assertEqual(page.key, row["target"], row["id"])

    def test_bookmark_redirects_and_directory_paths(self):
        for old, new in [
            ("/c6h3610486p35341177", "/imo/2025/p5"),
            ("/c6h3733856p36709957?practice=1", "/turkey/mo/2025/p5?practice=1"),
            ("/iran/mo-r2/2026/", "/iran/mo-r2/2026"),
            ("/c1199460", "/ukraine/geometry"),
            ("/c1199460?view=contest", "/ukraine/geometry-collection/olympiad"),
            ("/ISL", "/iceland"), ("/isl/2025/a1", "/imo-shortlist/2025/a1"),
            ("/usamo/2025/p5", "/usa/mo/2025/p5"),
        ]:
            with self.subTest(old=old):
                page = self.client.get(old, follow_redirects=True)
                self.assertEqual(page.status_code, 200)
                self.assertEqual([(r.status_code, r.location) for r in page.history], [(301, new)])
        for url in ["/imo/2025/p99", "/imo/2025/p5/proof.lean", "/search/unknown",
                    "/imo/2025/day2/p5", "/ukraine/kyiv-r2/2025/p8.30", "/moldova/jbmo-tst/2009/p1",
                    "/c6h3483661p33771983?paper=c4179035&position=3",
                    "/c6h3483661p33771983?paper=c4179035&position=unavailable",
                    "/c6h3483661p33771983?position=9999999999999999999999"]:
            self.assertEqual(self.client.get(url).status_code, 404, url)

    def test_graded_contests_days_shortlists_and_other_collections(self):
        cases = {
            "imo/2025/p5": "c6h3610486p35341177",
            "turkey/mo/2013/p5": "c6h564744p3301778",
            "ukraine/mo/2026/p8.5": "c6h3801192p37581370",
            "ukraine/kyiv-r2/2025/p8.3": "c6h3488984p33854262",
            "ukraine/kyiv-r1/2025/p7.4": "c6h3483661p33771983",
            "ukraine/kyiv-r1/2025/p8.4": "c6h3483661p33771983",
            "igmo-shortlist/geometry/2020.g1": "c6h2455253p20443454",
            "igmo-shortlist/2020/g1": "c6h2455253p20443454",
        }
        for path, key in cases.items():
            self.assertEqual(resolve(self.db, path).key, key)
        for path in [*cases, "turkey/jbmo-tst/2026/p8", "turkey/egmo-tst/2026/p6", "turkey/akdeniz/2011/p2-3.1",
                     "imo-shortlist/2011/g2", "rmm-shortlist/2019/g4.2", "pen/a/p1", "mathlinks/7/p3.2",
                     "taiwan/tst-r1/2026/q1.a", "taiwan/national/2006/extra.1", "bulgaria/regional-subjects/2025/g1"]:
            parent = "/" + path.rpartition("/")[0]
            self.assertIn(f'href="/{path}"', self.client.get(parent).text)
            self.assertIn(f'href="{parent}"', self.client.get("/" + path).text)
        kyiv = self.client.get("/ukraine/kyiv-r2").text
        self.assertIn('href="/ukraine/kyiv-r2/2025"', kyiv)
        self.assertNotIn('href="/ukraine/kyiv-r1/2025"', kyiv)

    def test_unresolved_entries_stay_on_the_original_post_and_paper(self):
        for path in ("ireland/mo/2020", "mathlinks/2020", "pamo-shortlist/2017"):
            paper = self.client.get("/" + path).text
            rows = self.db.execute("""
                SELECT e.problem_id, c.id, e.position FROM contest_entries e
                JOIN contests c ON c.id=e.contest_id
                WHERE c.path=? AND e.problem_id IS NOT NULL AND e.slug IS NULL
            """, (path,)).fetchall()
            self.assertTrue(rows)
            for key, contest, position in rows:
                self.assertIn(f'href="/{key}', paper)
                response = self.client.get(f"/{key}?paper={contest}&position={position}")
                self.assertEqual(response.status_code, 200)
                self.assertIn(f'href="/{path}"', response.text)

    def test_international_competitions_and_shortlists_keep_their_links(self):
        page = self.client.get("/international").text
        folders = {r[0] for r in self.db.execute("SELECT child_id FROM links WHERE parent_id='c14'")}
        self.assertEqual(page.count('class="competition"'), len(folders) - 4)
        self.assertIn(f'<b>{len(folders) - 4}</b> competitions', page)
        self.assertIn(f'{len(folders) - 4} competitions</p>', self.client.get("/").text)
        for key in folders:
            self.assertEqual(page.count(f'href="/{SECTIONS[key]}"'), 1, key)
        rows = {row["short"]: row for row in catalogue.browse(self.db, "c14")[2]}
        for name, folder in [("IMO", "c3223"), ("BMO", "c915845"), ("JBMO", "c3240"), ("PAMO", "c870447")]:
            self.assertEqual(rows[name]["shortlist"], folder)
            self.assertIn(f'aria-label="{name} shortlist"', page)
        self.assertIn("International Mathematical Olympiad", page)
        self.assertIn("Caucasus Mathematical Olympiad", page)
        for key, path, count in [("c3238", "rmm", 7), ("c3234", "cono-sur", 1)]:
            target = f"/{path}-shortlist"
            self.assertIn(f'href="{target}"', page)
            self.assertEqual(self.client.get(f"/{key}?filter=Shortlist").location, target)
            self.assertEqual(self.client.get(target).text.count('href="' + target + '/'), count)
            self.assertNotIn('href="' + target + '/', self.client.get("/" + path).text)

    def test_balkan_year_links_and_old_bookmarks(self):
        for year, number in [(1984, 4056), (2014, 4086)]:
            self.assertEqual(self.client.get(f"/{number}").location, f"/bmo/{year}")
            self.assertIn(f'href="/bmo/{year}"', self.client.get("/bmo").text)
            page = self.client.get(f"/bmo/{year}").text
            self.assertIn(f"{year} Balkan MO", page)
            self.assertEqual(page.count('class="paper contest-problem"'), 4)
            self.assertNotIn("Middle School Math", page)
        self.assertEqual(self.typed('contest:"Balkan MO" year:1984 problem:3'), ["bariz-bmo-1984-3"])
        restored = self.client.get("/bmo/1984/p3").text
        self.assertNotIn("community/bariz-", restored)
        self.assertIn("Restated by Bariz", restored)
        self.assertNotIn("View paper", restored)
        self.assertIn("community/c4056", self.client.get("/bmo/1984").text)
        self.assertIn("community/c6h145340p822804", restored)
        self.assertEqual(self.client.get("/bariz-bmo-1987").location, "/bmo/1987")
        self.assertEqual(self.client.get("/bariz-bmo-2005-2").location, "/bmo/2005/p2")
        self.assertIn("2005 Balkan MO · Problem 2",
                      self.client.get("/bariz-bmo-2005-2", follow_redirects=True).text)

    def test_romanian_grades_keep_the_correct_year_and_sources(self):
        romania = self.client.get("/romania/mo").text
        self.assertEqual(romania.count('href="/romania/mo/2013"'), 1)
        self.assertIn('href="/romania/mo/2012"', romania)
        self.assertIn("4425.pdf#page=2", self.client.get("/romania/mo/2012").text)
        fourth = self.typed('contest:"2012 Romania National Olympiad" problem:4')
        self.assertEqual(len(fourth), 6)
        self.assertIn("bariz-romania-2012-g9-4", fourth)
        self.assertEqual(len(self.typed('contest:"2012 Romania National Olympiad"')), 24)
        key = "c6h1679350p10703027"
        self.assertIn(key, self.typed('"Determine the length of segment"'))
        captured = self.client.get("/" + key, follow_redirects=True).text
        self.assertIn("Grade level 7 · Problem 1", captured)
        self.assertIn("Discussion on AoPS", captured)
        self.assertIn("community/" + key, captured)
        self.assertNotIn("Solutions and discussion", captured)
        record = catalogue.problem(self.db, key)
        self.assertFalse(record["contains_all"])
        self.assertIsNone(record["posts"][0]["post_number"])
        self.assertIsNone(record["posts"][0]["author"]["name"])
        self.assertIn("4425.pdf#page=2", self.client.get("/romania/mo/2012/p9.4").text)
        earlier = self.client.get("/romania/mo/2011").text
        self.assertIn("printable_post_collections/4424#page=1", earlier)
        self.assertNotIn("ssmr.ro", earlier)
        paper = self.client.get("/romania/mo/2015").text
        self.assertNotIn("View paper", paper)
        self.assertIn("community/c930777", paper)
        self.assertEqual(len(self.typed("contest:c930777")), 24)
        self.assertFalse(set(self.typed("contest:c930777")) & set(self.typed("contest:c4424")))
        for grade in (7, 8):
            for n in range(1, 5):
                key = f"bariz-romania-2015-g{grade}-{n}"
                self.assertIn(f"/romania/mo/2015/p{grade}.{n}", paper)
                problem = self.client.get("/" + key, follow_redirects=True).text
                self.assertIn("Restated by Bariz", problem)
                self.assertNotIn("Discussion on AoPS", problem)
                self.assertNotIn("View paper", problem)

    def test_paper_solutions_stay_paired_in_the_archive_and_off_the_site(self):
        rows = self.db.execute("""SELECT e.problem_id, s.body FROM paper_solutions s
            JOIN contest_entries e ON e.contest_id=s.contest_id AND e.position=s.question_position
            WHERE s.contest_id='c4418'""")
        solutions = dict(rows)
        self.assertIn("face of the cube", solutions["c6h31917p198158"])
        self.assertNotIn("c6h31919p198161", solutions)
        paper = self.client.get("/romania/mo/2005").text
        self.assertNotIn("Show solution", paper)
        self.assertNotIn(solutions["c6h31917p198158"], paper)
        self.assertEqual(len(self.typed('contest:"2009 Romania National Olympiad"')), 15)
        self.assertNotIn("c6h1925568p13211872", self.client.get("/romania/mo/2009").text)
        page = self.client.get("/imo-shortlist/2003").text
        self.assertNotIn("Other archived solution", page)
        self.assertNotIn("community/c6h5676p18576", page)
        self.assertNotIn('href="/c6h5676p18576"', page)
        self.assertEqual(self.client.get("/c6h5676p18576").status_code, 404)
        self.assertEqual(self.client.get("/c6h72423p419718?practice=1").location,
                         "/china/mo/2006/p6?practice=1")

    def test_reply_match_links_to_the_indexed_thread_and_paper_to_its_own_topic(self):
        key = "c6h1099997p4950833"
        paper = self.client.get("/bmo/2014/p3").text
        self.assertIn('href="https://artofproblemsolving.com/community/c6h588118p3481500"', paper)
        self.assertNotIn("Another more ugly solution", paper)
        query = 'contest:c4086 "Another more ugly solution" in:replies'
        results = self.client.get("/search", query_string={"q": query}).text.split('id="search-results"')[1]
        self.assertIn(f'href="https://artofproblemsolving.com/community/{key}"', results)
        self.assertIn("Matched in discussion", results)
        self.assertNotIn("Another more ugly solution", results)
        self.assertNotIn("community/user/", results)

    def test_statement_cleanup_preserves_proposer_credits_math_and_the_original_archive(self):
        for key, paper, term, keep in [
            ("c6h2950144p26414209", "c3192612", "@scnwust", False),
            ("c4h2713903p23596638", "c2589905", "p @ q", True),
            ("c6h2499537p21087914", "c3685417", "by @pepemaths", True),
            ("c6h149523p14739353", "c1118889", "Solution[hide]", False),
            ("c272h303054p1640043", "c2487544", "email address", False),
        ]:
            with self.subTest(key=key):
                self.assertIn(term, catalogue.problem(self.db, key)["posts"][0]["text"])
                filters = f"contest:{paper}"
                query = {"q": filters, "page": 1 + self.typed(filters).index(key) // PAGE_SIZE}
                problem = self.client.get(f"/{key}?paper={paper}", follow_redirects=True)
                contest = self.client.get("/" + paper, follow_redirects=True)
                results = self.client.get("/search", query_string=query)
                self.assertIn(problem.request.path, contest.text)
                self.assertIn(key, results.text)
                for page in (problem, contest, results):
                    self.assertEqual(page.status_code, 200)
                    self.assertEqual(term in page.text, keep)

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
        self.assertGreaterEqual(self.db.execute("SELECT count(*) FROM paper_captures").fetchone()[0], 320)
        self.assertEqual(self.db.execute(
            "SELECT source_title FROM paper_captures WHERE contest_id='c4326439'"
        ).fetchone()[0], "2025 Czech-Polish-Slovak Junior Match.")

    def test_moldova_and_chile_selection_tests(self):
        self.assertIn('/chile/tst/2025"', self.client.get("/chile/tst").text)
        self.assertEqual(len(self.typed('country:Chile contest:"Chile TST IMO" year:2025')), 5)
        self.assertIn('/moldova/jbmo-tst/2009"', self.client.get("/moldova/jbmo-tst").text)
        moldova = 'country:Moldova contest:"JBMO TST - Moldova" year:2009'
        self.assertEqual(self.typed(moldova + " problem:1"), [])
        self.assertEqual(self.typed(moldova + " problem:2"), ["c1068820h3069513p27703886"])
        self.assertEqual(len(self.typed(moldova)), 7)

    def test_omitted_editions_and_empty_slots_leave_numbering_intact(self):
        folder = self.client.get("/poland/jmo").text
        for key in ("c434388", "c434387"):
            self.assertNotIn(key, folder)
            self.assertEqual(self.client.get("/" + key, follow_redirects=True).status_code, 404)
            self.assertEqual(self.typed(f"contest:{key}"), [])
        page = self.client.get("/russia/tst/2017").text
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
        morocco, imo = "/morocco/tst/2017/p4", "/imo/2000/p1"
        self.assertEqual(self.client.get(f"/{key}?paper=c642440").location, morocco)
        self.assertEqual(self.client.get(f"/{key}?paper=c3827").location, imo)
        self.assertIn(morocco, self.client.get("/morocco/tst/2017").text)
        self.assertIn("(ii) Prove", self.client.get(morocco).text)
        self.assertIn(imo, self.client.get("/imo/2000").text)
        self.assertNotIn("(ii) Prove", self.client.get(imo).text)
        for filters, url in [("contest:c642440 problem:4", morocco), ("contest:c3827 problem:1", imo)]:
            query = {"q": filters}
            result = self.client.get("/search", query_string=query).text
            self.assertIn(url, result)
            self.assertEqual("(ii) Prove" in result, url == morocco)
            random = self.client.get("/search", query_string={**query, "random": 1})
            self.assertEqual(random.location, url)
        self.assertNotIn("(ii) Prove", catalogue.problem(self.db, key)["posts"][0]["text"])

    def test_russian_lists_preserve_the_original_statement_without_a_byline(self):
        key = "c6h1876760p12752814"
        question = self.client.get(f"/{key}?paper=c3315879", follow_redirects=True).text
        for page in (self.client.get("/russia/tst/2019").text, question, self.client.get("/search?q=contest:c3315879").text):
            self.assertIn("1. each triangle from", page)
            self.assertIn("2. no two triangles", page)
        self.assertNotIn("community/user/", question)
        self.assertNotIn('id="discussion"', question)
        self.assertIn("Discussion on AoPS", question)
        self.assertNotIn("1. each triangle", self.client.get(f"/{key}?paper=c915701", follow_redirects=True).text)
        self.assertNotIn("1. each triangle", catalogue.problem(self.db, key)["posts"][0]["text"])

    def test_ukraine_board_is_visible_without_the_reply(self):
        key = "c6h2556200p21876250"
        url = "https://cdn.artofproblemsolving.com/attachments/f/f/f81f94c03a20ba171a8d979a6844025c4af0d9.png"
        asset = "/static/figures/ukraine-1999-grade-8-p6.png"
        page = self.client.get("/" + key, follow_redirects=True).text
        for html in (page, self.client.get("/ukraine/mo/1999").text, self.client.get("/search?q=contest:c2000828").text):
            self.assertEqual(html.count(f'src="{asset}"'), 1)
            self.assertIn("Nineteen hexagonal cells", html)
        self.assertNotIn('id="discussion"', page)
        self.assertEqual(page.count(f'href="{url}"'), 1)
        self.assertNotIn(f'src="{url}"', page)
        with self.client.get(asset) as image:
            self.assertEqual(image.mimetype, "image/png")
            self.assertTrue(image.data.startswith(b"\x89PNG"))

    def test_shared_kyiv_questions_retain_grade_specific_wording_and_anchors(self):
        key = "c6h3483661p33771983"
        page = self.client.get("/ukraine/kyiv-r1/2025").text
        self.assertNotIn("Same as 7.4", page)
        self.assertIn("/ukraine/kyiv-r1/2025/p8.4", page)
        self.assertEqual(self.client.get(f"/{key}?paper=c4179035&position=9").location,
                         "/ukraine/kyiv-r1/2025/p8.4")
        question = self.client.get("/ukraine/kyiv-r1/2025/p8.4").text
        self.assertIn("Grade 8 · Problem 4", question)
        self.assertIn("Grade 7 · Problem 4", question)
        self.assertIn('href="/ukraine/kyiv-r1/2025#question-4"', question)
        question = self.client.get("/c6h588844p3486278?paper=c691333&position=7", follow_redirects=True).text
        self.assertIn("Grade level 9 · Problem 1", question)
        self.assertIn("2 white and 2 black cats", question)
        self.assertNotIn("Solutions and discussion", question)
        self.assertIn("Discussion on AoPS", question)

    def test_about_reports_published_proofs_and_season_range(self):
        proofs = load_proofs()
        page = " ".join(self.client.get("/about").text.split())
        self.assertIn(f"All {len(proofs)} problems from", page)
        self.assertIn("available on Bariz have been formalized in Lean 4.", page)
        self.assertIn(
            "Each problem comes with a reviewed English statement, a written solution "
            "and a complete, machine-checked proof.",
            page,
        )
        self.assertNotIn("Restated by Bariz", page)
        self.assertNotIn("github.com", page)
        self.assertIn(
            "from the 1988–1989 season through 2025–2026. We also cover "
            "Turkey Olympic Revenge and Akdeniz University MO.",
            page,
        )
        self.assertNotIn("2014–2015", page)
        self.assertNotIn('href="/turkey/revenge"', page)
        self.assertNotIn('href="/turkey/akdeniz"', page)

        # Standalone editions do not affect the season range.
        partial = proofs.copy()
        del partial[resolve(self.db, "turkey/revenge/2024/p1").key]
        del partial[resolve(self.db, "turkey/akdeniz/1998/p3.1").key]
        with patch("main.proofs", partial):
            page = self.client.get("/about").text
        self.assertIn("We also cover Turkey Olympic Revenge and Akdeniz University MO.", page)
        self.assertIn("from the 1988–1989 season through 2025–2026", page)

        # A changed proof at either end moves the range until it is verified again.
        for paper in ("tst/1989", "mo/2025", "jmo/2025",
                      "tst/2026", "jbmo-tst/2026", "egmo-tst/2026"):
            with self.subTest(paper=paper):
                partial = proofs.copy()
                del partial[resolve(self.db, f"turkey/{paper}/p1").key]
                with patch("main.proofs", partial):
                    page = self.client.get("/about").text
                self.assertIn(f"{len(partial)} problems", page)
                if paper == "tst/1989":
                    self.assertIn("from the 1989–1990 season through 2025–2026", page)
                else:
                    self.assertIn("from the 1988–1989 season through 2024–2025", page)

    def test_verified_proofs_for_turkish_papers(self):
        proofs = load_proofs()
        for paper, count in (
            ("tst/1989", 6), ("tst/1990", 6), ("tst/1991", 6),
            ("tst/1992", 6), ("tst/1993", 6),
            ("mo/1993", 6), ("tst/1994", 6),
            ("mo/1994", 6), ("tst/1995", 6),
            ("mo/1995", 6), ("tst/1996", 6),
            ("jmo/1996", 3), ("mo/1996", 6), ("tst/1997", 6),
            ("jmo/1997", 3), ("mo/1997", 6), ("tst/1998", 6),
            ("jmo/1998", 3), ("mo/1998", 6), ("tst/1999", 6),
            ("jmo/1999", 3), ("mo/1999", 6), ("tst/2000", 6),
            ("jmo/2000", 3), ("mo/2000", 6), ("tst/2001", 6),
            ("jmo/2001", 3), ("mo/2001", 6), ("tst/2002", 6),
            ("jmo/2002", 3), ("mo/2002", 6), ("tst/2003", 6),
            ("jmo/2003", 3), ("mo/2003", 6), ("tst/2004", 6),
            ("jmo/2004", 3), ("mo/2004", 6), ("tst/2005", 6),
            ("jmo/2005", 3), ("mo/2005", 6), ("tst/2006", 6),
            ("jmo/2006", 3), ("mo/2006", 6), ("tst/2007", 6),
            ("jmo/2007", 3), ("mo/2007", 6), ("tst/2008", 6),
            ("jmo/2008", 3), ("mo/2008", 6), ("tst/2009", 6),
            ("jmo/2009", 3), ("mo/2009", 6), ("tst/2010", 6),
            ("jmo/2010", 4), ("mo/2010", 6), ("tst/2011", 9),
            ("jmo/2011", 4), ("mo/2011", 6), ("jbmo-tst/2012", 8), ("tst/2012", 9),
            ("jmo/2012", 4), ("mo/2012", 6), ("jbmo-tst/2013", 8), ("tst/2013", 9),
            ("jmo/2013", 4), ("mo/2013", 6), ("jbmo-tst/2014", 8),
            ("egmo-tst/2014", 6), ("tst/2014", 9),
            ("jmo/2014", 4), ("mo/2014", 6), ("jbmo-tst/2015", 8),
            ("egmo-tst/2015", 6), ("tst/2015", 9),
            ("jmo/2015", 4), ("mo/2015", 6), ("jbmo-tst/2016", 8),
            ("egmo-tst/2016", 6), ("tst/2016", 9),
            ("egmo-tst/2017", 6), ("tst/2017", 9),
            ("jmo/2017", 4), ("mo/2017", 6), ("jbmo-tst/2018", 8),
            ("egmo-tst/2018", 6), ("tst/2018", 9),
            ("jmo/2018", 4), ("mo/2018", 6), ("egmo-tst/2019", 6), ("tst/2019", 9),
            ("jmo/2019", 4), ("mo/2019", 6), ("egmo-tst/2020", 6), ("tst/2020", 9),
            ("jmo/2020", 4), ("mo/2020", 6), ("jbmo-tst/2021", 8), ("tst/2021", 9),
        ):
            for number in range(1, count + 1):
                path = f"turkey/{paper}/p{number}"
                self.assertIn(resolve(self.db, path).key, proofs, path)

    def test_restatements_match_the_verified_proof_without_rewriting_aops(self):
        proofs = load_proofs()
        for paper, number, original, correction in (
            ("tst/1989", 3, "If chord", r"$P_i\ne A_i$"),
            ("tst/1989", 6, "tangent $AB$", "externally tangent"),
            ("tst/1990", 1, "is parallel to $d$", "same side of a line"),
            ("tst/1991", 4, "is jumping to the previous", "independently of its earlier jumps"),
            ("tst/1991", 5, "get on a train", "independently chooses"),
            ("tst/1992", 5, "randomly put into", "different final distributions"),
            ("tst/1993", 3, r"b_n \geq 0", "b_1>0"),
            ("mo/1993", 6, "X^{a-1}", r"n_i\nmid a-1"),
            ("mo/1994", 3, "a purple point", "away from the blue points"),
            ("mo/1995", 1, r"2m_{1}\leq", r"m_{i+1}\ge2m_i"),
            ("mo/1995", 2, "$AK,CK,BK$", "$AK,BK,CK$"),
            ("mo/1995", 3, "surjective function $f", "unbounded above"),
            ("tst/1996", 1, "a_{1}, a_{1}", "all $a_i$ are nonzero"),
            ("tst/1997", 6, "positive real numbers", r"Let $n\ge2$"),
            ("mo/1997", 3, "is maximum among", "strictly more than each other candidate"),
            ("tst/1998", 5, "point on the ray", "beyond $B$ on the ray"),
            ("jmo/1999", 2, "[asy]", "Join corresponding vertices"),
            ("mo/1999", 4, r"for all $n\ge 1$", r"for $1\le i<2000$"),
            ("mo/1999", 6, "$40$ processors", "eight processors"),
            ("tst/2000", 5, "intersect each other", "have a common point"),
            ("mo/2000", 1, "in this circle", r"$A\ne O$ is fixed inside"),
            ("mo/2000", 4, "integer coefficients", r"coefficients in $\{0,1,\ldots,p-1\}$"),
            ("tst/2001", 2, "touches to diameter", "tangent to line $AB$"),
            ("tst/2001", 3, "there exists integers", r"for every $n\ge n_0$"),
            ("tst/2002", 1, "$ab(a+b)$ divides", "$a^2+ab+b^2$ divides $ab(a+b)$"),
            ("jmo/2002", 2, "[asy]", "an extra column of two squares"),
            ("mo/2002", 6, "n.$ Prove that", r"1\le i<n"),
            ("tst/2003", 3, "Is there an arithmetic sequence", "strictly increasing arithmetic progression"),
            ("mo/2003", 3, r"a_k \geq", r"a_k\le"),
            ("mo/2003", 6, "not less than", "either at least $a$ or at most $100-a$"),
            ("tst/2004", 3, "a_mb_m^r=0", r"then $r\mid\sum_{i=1}^m a_i b_i^r$."),
            ("tst/2004", 6, "friend swith", "a third who is friends with exactly one"),
            ("mo/2004", 3, "if exist an integer", "For each $k=1,2,3$"),
            ("mo/2005", 3, "one-way or two-way", "a return flight on the same day"),
            ("tst/2006", 1, "on a circle", "a unit circle"),
            ("tst/2006", 6, "2006 students", r"$2\,006\,000$ students"),
            ("mo/2006", 2, "for each pair of a student", "there must be a student and a teacher"),
            ("tst/2007", 2, "is the bisector", "the ray opposite to the internal bisector"),
            ("tst/2007", 4, "points respectively on", "Extend $CB$ beyond $B$ to $A_1$"),
            ("tst/2007", 5, "there are some odd integers", "the squares of $n$ odd integers"),
            ("tst/2008", 6, "Prove that $ k$ is monotone", "Determine all $k$"),
            ("jmo/2009", 2, "and to the squares having", "or has exactly one neighbour"),
            ("mo/2009", 2, "are concurrent.", "are concurrent or all parallel"),
            ("mo/2010", 1, "will be deleted", "one can remove $k$ roads"),
            ("mo/2010", 4, "on the different sides", "points on a circle with diameter $CD$"),
            ("mo/2010", 5, "if for all integers n", "for every integer $x$"),
            ("tst/2011", 4, "{FI_1}^2", "FI_2^2"),
            ("jmo/2011", 4, "No same pair", "No two students choose the same pair"),
            ("mo/2011", 2, "different than $A$ and $B$", "an interior point of side $BC$"),
            ("mo/2011", 6, "with same airline", "using only that airline"),
            ("jbmo-tst/2012", 8, "When we add an edge", "has two nonadjacent vertices"),
            ("tst/2012", 6, "if all pieces are placed", "Alice chooses an unused piece"),
            ("jmo/2012", 2, "points $B, R, Q$ are concurrent", "$B,R,Q$ are collinear"),
            ("jmo/2012", 4, "For any box, all pockets", "each box satisfying at least one"),
            ("mo/2012", 2, "not belongs to", "on ray $AP$ beyond $P$"),
            ("jbmo-tst/2013", 3, "moves the ball to an adjacent box", "She may also leave it"),
            ("jbmo-tst/2013", 8, "we can reach $k$ vertices", "can be reached from every city"),
            ("jmo/2013", 4, "none of two are consecutive", "no two adjacent in the original circle"),
            ("jbmo-tst/2014", 5, "(2x+a)(x+a+1)", "(2x+a+1)(x+a)"),
            ("egmo-tst/2014", 1, "if $A,C,D,Q$ are concyclic", "the four distinct points"),
            ("egmo-tst/2014", 3, "$P(n)>1$", "$|P(n)|>1$"),
            ("tst/2014", 3, r"$E \in (BD)$", "open segment"),
            ("tst/2014", 5, "concur.", "are concurrent or all parallel"),
            ("jmo/2014", 4, "lie on segment", "distinct points $D,E$"),
            ("mo/2014", 1, "if we want to", "remove one black ball and one white ball"),
            ("mo/2014", 4, "non-parallel chords", "Assuming the ratios are defined"),
            ("mo/2014", 6, "properly-connected", "a route and its reverse only once"),
            ("egmo-tst/2015", 3, "two indices", "two distinct positions"),
            ("tst/2015", 8, "a second time at $F_2$", "counting a tangency twice"),
            ("mo/2015", 4, "Fake Artist", "comparisons give a chain"),
            ("jbmo-tst/2016", 5, "$KL$ intersects $ED$", "meet at a unique point $M$"),
            ("tst/2016", 1, "on the $A$-altitude", r"$AB\ne AC$"),
            ("tst/2016", 2, "have watched a movie together", "each pair meets exactly once"),
            ("tst/2016", 5, r"\mathbb{N} \to \mathbb{N}", "for all positive integers"),
            ("tst/2016", 6, "intersects $AB$ at $K$", "meets rays $AB$ and $AC$"),
            ("tst/2016", 7, "forms an arithmetic sequence", "including the empty set"),
            ("egmo-tst/2017", 2, "one for each", "at most one marble per move"),
            ("tst/2017", 2, "from each city", "including each special city"),
            ("tst/2017", 3, "is tangent to incircle", "other than $BC$"),
            ("tst/2017", 4, "younger than the other", "nobody younger than $A$"),
            ("mo/2017", 2, "XA.XB+r_2^2=XC.XD+r_1^2", r"XA\cdot XB+r_1^2=XC\cdot XD+r_2^2"),
            ("egmo-tst/2018", 1, "at $F$ inside", "at $F$ between $D$ and $E$"),
            ("jbmo-tst/2018", 4, "we choose some boxes", "possibly empty"),
            ("jmo/2018", 2, "Every two rooks will threaten", "two rooks that do not attack each other"),
            ("mo/2018", 3, r"a_{\lfloor \frac{n}{i}\rfloor }", "$a_0=0$"),
            ("tst/2019", 3, "parallel to $DM$", "at a unique point $T$"),
            ("tst/2019", 9, r"$y\geq 2z \geq 4x$", "$y>2z>4x$"),
            ("jmo/2019", 3, "If $AI$ intersects", r"$AB\ne AC$"),
            ("jmo/2019", 4, "of moves required.", "every box contains two balls of the same colour"),
            ("tst/2020", 6, "and tangent to $BC$.", "If $AP=BC$, prove that these tangents are parallel."),
            ("mo/2020", 1, "there exist $x, y$", "two distinct elements $x,y$"),
            ("mo/2020", 6, "there exist an arc", "an arc containing $P$"),
            ("jbmo-tst/2021", 7, "$a_1x^2+b_1x+c=0$", "$a_1x^2+b_1x+c_1=0$"),
            ("tst/2021", 7, "intersection of exterior angle bisector", "repeated intersection"),
            ("jmo/2021", 2, "at most one square", "at most one other chosen square"),
            ("jmo/2021", 4, "tangent to the incenter", "tangent to the incircle"),
            ("mo/2021", 1, "performing moves in order", "alternately from $A$ and $B$"),
            ("mo/2021", 4, "on $[BC]$ and $[AC]$", "meet $AC,AB$ at $D,E$"),
            ("jbmo-tst/2022", 7, "excenter with respect to $A$", "excenter opposite $B$"),
            ("egmo-tst/2022", 2, "minimum value of $n$", r"Let $n\ge29$"),
            ("tst/2022", 4, "are concyclic.", "are concyclic or collinear."),
            ("tst/2022", 8, "to $H_BH_B$", "perpendicular to $H_BH_C$"),
            ("jmo/2022", 4, "on the $[AC$", "on the ray $AC$ beyond $C$"),
            ("mo/2022", 1, "midpoint of side", r"assuming $K\ne M$"),
            ("mo/2022", 6, "trip is organized every day", "one nonempty trip"),
            ("egmo-tst/2023", 3, r"-\frac{4}{yz}", r"-\frac{4}{xy}"),
            ("jbmo-tst/2024", 7, "circumscribed quadrilateral", "cyclic quadrilateral"),
            ("egmo-tst/2024", 1, "are concurrent.", r"parallel if $\angle A=60^\circ$"),
            ("tst/2024", 8, "$n>1$", r"$n\ge 1$"),
            ("revenge/2023", 2, "are collinear if and only if", r"Assuming $G\ne H$"),
            ("revenge/2023", 6, "on line $BC$", "on segment $BC$"),
            ("revenge/2025", 1, "$B'C'$ is tangent", "lie on a common tangent"),
            ("akdeniz/1997", "1.4", "Prove that all number are equal", "bounded below"),
            ("akdeniz/1997", "2.1", "has any solutions", "has no solutions"),
            ("akdeniz/1998", "1-2.2", "this point's distance", "sum of distances"),
            ("akdeniz/1999", "3.1", "prove that", "Find all integers"),
        ):
            with self.subTest(paper=paper, number=number):
                path = f"turkey/{paper}"
                url = f"{path}/p{number}"
                entry = resolve(self.db, url)
                key = entry.key
                self.assertIn(original, catalogue.statement(self.db, key)["text"])
                corrected = proofs[key].restatement
                self.assertIn(correction, corrected)
                rendered = escape(corrected)
                page = self.client.get("/" + url).text
                self.assertIn(rendered, page.split('id="bariz-solution"')[0])
                self.assertIn(rendered, self.client.get("/" + path).text)
                # The printed problem number can restart each day or grade.
                printed = self.db.execute(
                    "SELECT number FROM contest_entries WHERE contest_id=? AND position=?",
                    (entry.paper, entry.position),
                ).fetchone()[0]
                query = f"contest:{entry.paper} problem:{printed}"
                self.assertIn(rendered, self.client.get("/search", query_string={"q": query}).text)

    def test_akdeniz_proofs_follow_the_grade_and_problem_numbers(self):
        proofs = load_proofs()
        for year, count in [(1996, 5), (1997, 10), (1998, 10), (1999, 10), (2011, 10)]:
            path = f"turkey/akdeniz/{year}"
            rows = self.db.execute("""
                SELECT slug, problem_id FROM contest_entries
                WHERE contest_id = ? AND problem_id IS NOT NULL
            """, (resolve(self.db, path).key,)).fetchall()
            self.assertEqual(len(rows), count)
            for slug, key in rows:
                with self.subTest(year=year, slug=slug):
                    module = slug.upper().replace("-", "_").replace(".", "_")
                    self.assertEqual(proofs[key].filename, f"Akdeniz{year}-{module}.lean")
                    self.assertTrue(proofs[key].restatement)
                    self.assertEqual(resolve(self.db, f"{path}/{slug}").key, key)

    def test_turkish_solutions_are_linked_to_individual_problems(self):
        proofs = load_proofs()
        self.assertEqual(len(proofs), len(list((LEAN / "Bariz/Turkey").glob("*/P*.lean"))))
        for key, proof in proofs.items():
            with self.subTest(source=proof.filename):
                page = self.client.get("/" + key, follow_redirects=True)
                self.assertEqual(page.status_code, 200)
                self.assertNotIn("Restated by Bariz", page.text)
                self.assertNotIn("Statement edited by Bariz", page.text)
                self.assertIn(escape(proof.restatement), page.text.split('id="bariz-solution"')[0])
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
            page = self.client.get("/" + key, follow_redirects=True)
            self.assertEqual(page.status_code, 200)
            self.assertNotIn("bariz-solution", page.text)
            self.assertNotIn("solution.js", page.text)
            self.assertEqual(self.client.get(f"/{key}/proof.lean").status_code, 404)

    def test_solution_is_closed_before_aops_link_and_has_a_separate_download(self):
        key = "c6h3496650p33954202"
        page = self.client.get("/" + key, follow_redirects=True).text
        self.assertIn('<details id="bariz-solution" class="bariz-solution">', page)
        self.assertLess(page.index('id="bariz-solution"'), page.index('Discussion on AoPS'))
        self.assertNotIn('id="discussion"', page)
        self.assertIn('id="lean-tab"', page)
        self.assertIn('id="written-proof"', page)
        url = "/turkey/egmo-tst/2025/p5/proof.lean"
        self.assertIn(f'href="{url}"', page)
        self.assertEqual(self.client.get(f"/{key}/proof.lean").location, url)
        source = self.client.get(url)
        self.assertIn("GTST2025-P5.lean", source.headers["Content-Disposition"])
        self.assertEqual(source.data, (LEAN / "Bariz/Turkey/GTST2025/P5.lean").read_bytes())
        self.assertEqual(self.client.get(f"/{key}/proof.lean?view=highlight").location, url + "?view=highlight")
        highlighted = self.client.get(url + "?view=highlight")
        tree = ElementTree.fromstring("<code>" + highlighted.text + "</code>")
        self.assertTrue(tree.findall("span"))
        self.assertEqual("".join(tree.itertext()), source.text)

    def test_turkey_homepage_link_uses_the_existing_national_directory(self):
        home = self.client.get("/").text
        self.assertIn('href="/national"', home)
        self.assertEqual(home.count('href="/turkey"'), 1)
        self.assertIn("Turkey Problems", home)
        self.assertIn(f"{len(IMO_CODES)} countries and regions", home)
        self.assertNotIn('href="/usa"', home)
        national = self.client.get("/national").text
        self.assertIn('href="/turkey"', national)
        self.assertIn('href="/usa"', national)
        self.assertIn("countries/USA/", self.client.get("/usa").text)
        turkey = self.client.get("/turkey").text
        self.assertIn("https://www.imo-official.org/countries/TUR/", turkey)
        self.assertIn("https://artofproblemsolving.com/community/c3203", turkey)
        self.assertIn('href="/national"', turkey)
        self.assertIn('href="/turkey/mo"', turkey)
        self.assertIn('href="/turkey/tst"', turkey)

    def test_imo_profiles_have_map_targets_and_work_without_an_archive_page(self):
        svg = ElementTree.parse(catalogue.ROOT / "static/world.svg")
        shapes = {node.get("data-name") for node in svg.findall(".//{*}path[@data-name]")}
        self.assertFalse(IMO_CODES.keys() - shapes)
        self.assertEqual(len(IMO_CODES), len(set(IMO_CODES.values())))
        national = self.client.get("/national").text
        self.assertEqual(national.count('data-country="'), len(IMO_CODES))
        for code in ("JPN", "NCY", "MAC", "UNK"):
            self.assertIn(f'href="/{SECTIONS[code]}"', national)
            page = self.client.get("/" + SECTIONS[code]).text
            self.assertIn('href="/national"', page)
            self.assertIn(f'https://www.imo-official.org/countries/{code}/', page)
            self.assertIn("No contests archived yet.", page)
            self.assertNotIn("View on AoPS", page)
            self.assertNotIn('id="directory"', page)
        self.assertEqual(self.client.get("/ZZZ").status_code, 404)

    def test_korea_split_preserves_paper_links_and_separates_search_results(self):
        south = self.client.get("/south-korea").text
        north = self.client.get("/north-korea").text
        self.assertIn("South Korea", south)
        self.assertIn("countries/KOR/", south)
        self.assertNotIn('href="/north-korea/tst"', south)
        self.assertIn("countries/PRK/", north)
        self.assertIn("North Korea Contests", north)
        self.assertIn('href="/north-korea/tst"', north)
        self.assertIn('href="/north-korea"', self.client.get("/north-korea/tst/2013").text)
        north_papers = self.typed('country:"North Korea"')
        south_papers = self.typed('country:"South Korea"')
        self.assertIn("c6h589885p3493162", north_papers)
        self.assertIn("c6h1065492p4627520", south_papers)
        self.assertEqual(self.typed("country:Korea"), south_papers)
        self.assertFalse(set(north_papers) & set(south_papers))


if __name__ == "__main__":
    unittest.main()
