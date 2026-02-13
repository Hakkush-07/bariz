from flask import Flask, render_template, redirect, url_for, request
from markupsafe import escape
from os.path import isfile
from json import load
from requests import get
from hashlib import sha1
import re
from random import choice
import importlib.util
from pathlib import Path
from itertools import zip_longest
from egfd import egfd_to_asy

app = Flask(__name__)

IMO_APP_PATH = Path(__file__).resolve().parent / "imo" / "app.py"
spec = importlib.util.spec_from_file_location("imo_app", IMO_APP_PATH)
if spec is None or spec.loader is None:
    raise RuntimeError(f"Unable to load IMO app module from {IMO_APP_PATH}")
imo_module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(imo_module)
app.register_blueprint(imo_module.imo_bp, url_prefix="/imo")

@app.route("/")
def home():
    return render_template("index.html")

@app.route("/about")
def about():
    return render_template("about.html")

@app.route("/egfd2asy", methods=["GET", "POST"])
def egfd2asy():
    if request.method == "GET":
        with open("egfd/example.egfd", "r+") as file:
            example_egfd = file.read()
        return render_template("egfd2asy.html", title="EGFD to ASY", egfd_code=example_egfd)
    elif request.method == "POST":
        egfd_code = request.form["egfd_code"]
        try:
            asy_code = egfd_to_asy(egfd_code)
            return render_template("egfd2asy.html", title="EGFD to ASY", egfd_code=egfd_code, asy_code=asy_code)
        except Exception as e:
            return render_template("egfd2asy.html", title="EGFD to ASY", egfd_code=egfd_code, error=e)

@app.route("/search", methods=["GET", "POST"])
def search():
    if request.method == "GET":
        return render_template("search.html", show=False, empty=True)
    elif request.method == "POST":
        if request.form["button"] == "Clear":
            return render_template("search.html", show=False, empty=True)
        post_text_include_values = request.form.getlist("post_text_include")
        post_text_or_left_values = request.form.getlist("post_text_or_left")
        post_text_or_right_values = request.form.getlist("post_text_or_right")
        post_text_exclude_values = request.form.getlist("post_text_exclude")
        post_text_7 = request.form["post_text_7"]
        tag_include_values = request.form.getlist("tag_include")
        tag_exclude_values = request.form.getlist("tag_exclude")
        source_include_values = request.form.getlist("source_include")
        source_exclude_values = request.form.getlist("source_exclude")
        random_problem = "random" in request.form.keys()
        problem_statement = "question" in request.form.keys()

        post_text_or_groups = [
            {"left": left, "right": right}
            for left, right in zip_longest(post_text_or_left_values, post_text_or_right_values, fillvalue="")
        ]
        values = {
            "post_text_include": post_text_include_values if post_text_include_values else [""],
            "post_text_or_groups": post_text_or_groups if post_text_or_groups else [{"left": "", "right": ""}],
            "post_text_exclude": post_text_exclude_values if post_text_exclude_values else [""],
            "post_text_7": post_text_7,
            "tag_include": tag_include_values if tag_include_values else [""],
            "tag_exclude": tag_exclude_values if tag_exclude_values else [""],
            "source_include": source_include_values if source_include_values else [""],
            "source_exclude": source_exclude_values if source_exclude_values else [""],
            "question": problem_statement,
            "random": random_problem,
        }
        text_keywords = [a.strip().lower() for a in post_text_include_values if a.strip()]
        text_exclude_keywords = [a.strip().lower() for a in post_text_exclude_values if a.strip()]
        include_or_groups = []
        for group in post_text_or_groups:
            left_keyword = group["left"].strip().lower()
            right_keyword = group["right"].strip().lower()
            if left_keyword or right_keyword:
                include_or_groups.append((left_keyword, right_keyword))
        tag_include_keywords = [a.strip().lower() for a in tag_include_values if a.strip()]
        tag_exclude_keywords = [a.strip().lower() for a in tag_exclude_values if a.strip()]
        source_include_keywords = [a.strip().lower() for a in source_include_values if a.strip()]
        source_exclude_keywords = [a.strip().lower() for a in source_exclude_values if a.strip()]
        results = []
        with open("json/all_problems_national_a.json", "r+") as file:
            json_national_a = load(file)
        with open("json/all_problems_national_b.json", "r+") as file:
            json_national_b = load(file)
        with open("json/all_problems_national_c.json", "r+") as file:
            json_national_c = load(file)
        with open("json/all_problems_international_and_other_a.json", "r+") as file:
            json_international_and_other_a = load(file)
        with open("json/all_problems_international_and_other_b.json", "r+") as file:
            json_international_and_other_b = load(file)
        json = json_national_a | json_national_b | json_national_c | json_international_and_other_a | json_international_and_other_b
        for aops_id, problem in json.items():
            lowered_tags = list(map(lambda s: s.lower(), problem["tags"]))
            if not all([tag in lowered_tags for tag in tag_include_keywords]):
                continue
            if any([tag in lowered_tags for tag in tag_exclude_keywords]):
                continue
            source_text = problem["source"].lower()
            if not all([source in source_text for source in source_include_keywords]):
                continue
            if any([source in source_text for source in source_exclude_keywords]):
                continue
            contains_text_keywords = True
            search_in = [problem["posts"][0].lower()] if problem_statement else list(map(lambda s: s.lower(), problem["posts"]))
            for text in text_keywords:
                if not any([text in post for post in search_in]):
                    contains_text_keywords = False
                    break
            for left_keyword, right_keyword in include_or_groups:
                if left_keyword and right_keyword:
                    matched_or_group = any([(left_keyword in post) or (right_keyword in post) for post in search_in])
                elif left_keyword:
                    matched_or_group = any([left_keyword in post for post in search_in])
                else:
                    matched_or_group = any([right_keyword in post for post in search_in])
                if not matched_or_group:
                    contains_text_keywords = False
                    break
            if not contains_text_keywords:
                continue
            if any([any([exclude_keyword in post for post in search_in]) for exclude_keyword in text_exclude_keywords]):
                continue
            if post_text_7:
                q = post_text_7
                special_characters = ["\\", "{", "}", "(", ")", "[", "]", ".", "^", "+", "$", "*", "?", "|"]
                regex_specifier = "."
                for special in special_characters:
                    if special == regex_specifier:
                        continue
                    q = q.replace(special, f"\\{special}")
                for special in special_characters:
                    if special == regex_specifier:
                        continue
                    q = q.replace(f"\\{special}{regex_specifier}", f"{special}")
                q = q.replace(f"\\{regex_specifier}", f"{regex_specifier}")
                matched = False
                for post in search_in:
                    try:
                        if re.search(q, post) is not None:
                            matched = True
                            break
                    except:
                        break
                if not matched:
                    continue
            if contains_text_keywords:
                px = {
                    "id": aops_id,
                    "source": problem["source"],
                    "sources": problem["sources"],
                    "tags": problem["tags"],
                    "text": problem["posts"][0]
                }
                results.append(px)
        if random_problem and results:
            aops_id = choice(results)["id"]
            return redirect(url_for("aops_page", aops_id=aops_id))
        return render_template("search.html", show=True, results=results[:100], count=len(results), empty=False, values=values)

@app.route("/<aops_id>")
def aops_page(aops_id):
    if isfile(f"json/collections/{aops_id}.json"):
        with open(f"json/collections/{aops_id}.json", "r+") as file:
            collection = load(file)["countries"]
        return render_template("collection.html", aops_id="c16", title="National Contests", countries=sorted(collection, key=lambda x: x["title"]))
    elif isfile(f"json/countrys/{aops_id}.json"):
        with open(f"json/countrys/{aops_id}.json", "r+") as file:
            country = load(file)
        return render_template("country.html", aops_id=escape(aops_id), title=country["title"], folders=country["folders"])
    elif isfile(f"json/folders/{aops_id}.json"):
        with open(f"json/folders/{aops_id}.json", "r+") as file:
            folder = load(file)
        return render_template("folder.html", aops_id=escape(aops_id), title=folder["title"], contests=folder["contests"])
    elif isfile(f"json/contests/{aops_id}.json"):
        with open(f"json/contests/{aops_id}.json", "r+") as file:
            contest = load(file)
        return render_template("contest.html", aops_id=escape(aops_id), title=contest["title"], problems=contest["problems"])
    elif isfile(f"json/problems/{aops_id}.json"):
        with open(f"json/problems/{aops_id}.json", "r+") as file:
            problem = load(file)
        for post in problem["posts"]:
            post_content = []
            text = post["text"]

            for hide in re.findall(r"(.*)\[hide\]([\S\s]*?)\[/hide\]", post["text"]):
                a, text = text.split(f"{hide[0]}[hide]{hide[1]}[/hide]", 1)
                for asy in re.findall(r"\[asy\]([\S\s]+)\[/asy\]", a):
                    preimage = asy.encode("utf-8")
                    hsh = sha1(preimage).hexdigest()
                    image_url = f"https://latex.artofproblemsolving.com/{hsh[0]}/{hsh[1]}/{hsh[2]}/{hsh}.png"
                    r = get(image_url)
                    if r.status_code != 200:
                        preimage = "\n".join(map(lambda s: s.strip(), asy.split("\n"))).replace("\t", "").replace("        ", "").replace("    ", "").replace("  ", " ").encode("utf-8")
                    hsh = sha1(preimage).hexdigest()
                    image_url = f"https://latex.artofproblemsolving.com/{hsh[0]}/{hsh[1]}/{hsh[2]}/{hsh}.png"
                    b, a = a.split(f"[asy]{asy}[/asy]", 1)
                    post_content.append(("text", b))
                    post_content.append(("asy", image_url))
                post_content.append(("text", a))
                post_content.append(("hide", hide))
            post_content.append(("text", text))
            post["content"] = post_content
        return render_template("problem.html", aops_id=escape(aops_id), title="Problem", problem=problem)
    return render_template("error.html", error_message="This page does not exist, you can request it from the request page")
