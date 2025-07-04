from json import dump, load
import pickle

def analysis():
    # dct_national = {}
    # dct_inter_other = {}

    def f(countries_list):
        dct = {}
        for country in countries_list:
            # print(country)
            with open(f"json/countrys/{country['id']}.json", "r+") as file:
                country_json = load(file)
            for folder in country_json["folders"]:
                # print(folder)
                with open(f"json/folders/{folder['id']}.json", "r+") as file:
                    folder_json = load(file)
                for contest in folder_json["contests"]:
                    try:
                        contest_year = int(contest["title"][:4])
                    except:
                        try:
                            contest_year = int(contest["title"][-4:])
                        except:
                            try:
                                contest_year = int(contest["title"].split()[-2])
                            except:
                                contest_year = 0
                    assert 1900 < contest_year <= 2025 or contest_year == 0
                    contest_name = contest["title"]
                    # print(contest_name)
                    # print(contest_year)
                    with open(f"json/contests/{contest['id']}.json", "r+") as file:
                        contest_json = load(file)
                    # print(contest_json)
                    current_section = None
                    for problem in contest_json["problems"]:
                        # print(problem)
                        if problem["id"] is None:
                            label = problem["label"]
                            text = problem["text"]
                            t = f"{label} - {text}" if ((label is not None) and (label != "None")) and ((text is not None) and (text != "None")) else label if (text is None) or (text == "None") else text
                            assert t is not None
                            assert not t.startswith("None")
                            assert not t.endswith("None")
                            current_section = t
                        else:
                            problem_label = problem["label"]
                            problem_id = problem["id"]
                            if problem_id in dct.keys():
                                problem_entry = dct[problem_id]
                                if contest_name in [source["contest"] for source in problem_entry["sources"]]:
                                    continue
                                lbl = f"{current_section} - {problem_label}" if problem_label is not None and problem_label != "None" else current_section
                                problem_entry["sources"].append({
                                    "year": contest_year,
                                    "contest": contest_name,
                                    "label": lbl
                                })
                                dct[problem_id] = problem_entry
                            else:
                                with open(f"json/problems/{problem['id']}.json", "r+") as file:
                                    problem_json = load(file)
                                # print(problem_json)
                                problem_tags = problem_json["tags"]
                                problem_source = problem_json["source"]
                                problem_posts = []
                                for post in problem_json["posts"]:
                                    # print(post["text"])
                                    problem_posts.append(post["text"])
                                lbl = f"{current_section} - {problem_label}" if problem_label is not None and problem_label != "None" else current_section
                                problem_entry = {
                                    "tags": problem_tags,
                                    "source": problem_source,
                                    "sources": [
                                        {
                                            "year": contest_year,
                                            "contest": contest_name,
                                            "label": lbl
                                        }
                                    ],
                                    "posts": problem_posts
                                }
                                dct[problem_id] = problem_entry
        return dct

    with open("json/collections/c16.json", "r+") as file:
        countries = load(file)["countries"]
        countries_a = countries[:27]
        countries_b = countries[27:45]
        countries_c = countries[45:]

    dct_national_a = f(countries_a)
    dct_national_b = f(countries_b)
    dct_national_c = f(countries_c)

    with open("json/countrys/c14.json", "r+") as file:
        international = [{
            "id": "c14",
            "folders": load(file)["folders"]
        }]

    with open("json/countrys/c100.json", "r+") as file:
        other = [{
            "id": "c100",
            "folders": load(file)["folders"]
        }]
    
    dct_international_and_other = f(international + other)
    m = len(dct_international_and_other.keys())
    dct_international_and_other_a = {k:dct_international_and_other[k] for k in list(dct_international_and_other.keys())[:(m//3)]}
    dct_international_and_other_b = {k:dct_international_and_other[k] for k in list(dct_international_and_other.keys())[(m//3):]}

    with open("json/all_problems_national_a.json", "w+") as file:
        dump(dct_national_a, file, indent=4)
    
    with open("json/all_problems_national_b.json", "w+") as file:
        dump(dct_national_b, file, indent=4)

    with open("json/all_problems_national_c.json", "w+") as file:
        dump(dct_national_c, file, indent=4)

    with open("json/all_problems_international_and_other_a.json", "w+") as file:
        dump(dct_international_and_other_a, file, indent=4)
    
    with open("json/all_problems_international_and_other_b.json", "w+") as file:
        dump(dct_international_and_other_b, file, indent=4)

    # with open(f"pickle/all_problems_national_a.pck", "wb+") as file:
    #     pickle.dump(dct_national_a, file)

    # with open(f"pickle/all_problems_national_b.pck", "wb+") as file:
    #     pickle.dump(dct_national_b, file)

    # with open(f"pickle/all_problems_international_and_other.pck", "wb+") as file:
    #     pickle.dump(dct_international_and_other, file)

analysis()


# import json
# import pickle

# name = "c3h505411p2839177"

# with open(f"json/problems/{name}.json", "r+") as file:
#     problem = json.load(file)

# with open(f"{name}.pck", "wb+") as file:
#     pickle.dump(problem, file)

