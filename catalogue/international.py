"""Display names and grouping for the International Contests directory."""

# IDs keep the existing folder URLs and search labels independent of this layout.
GROUPS = {
    "World & continental olympiads": [
        ("c3222", "IMO", "International Mathematical Olympiad"),
        ("c3226", "APMO", "Asian Pacific Mathematics Olympiad"),
        ("c3246", "EGMO", "European Girls’ Mathematical Olympiad"),
        ("c3228", "PAMO", "Pan-African Mathematics Olympiad"),
        ("c2500342", "PAGMO", "Pan-American Girls’ Mathematical Olympiad"),
    ],
    "Europe": [
        ("c3225", "BMO", "Balkan Mathematical Olympiad"),
        ("c3227", "JBMO", "Junior Balkan Mathematical Olympiad"),
        ("c3237", "MEMO", "Middle European Mathematical Olympiad"),
        ("c3242", "BxMO", "Benelux Mathematical Olympiad"),
        ("c3247", "NMC", "Nordic Mathematical Contest"),
        ("c3231", "Baltic Way", "Baltic Way Mathematical Team Contest"),
        ("c551206", "Danube", "Danube Competition in Mathematics"),
    ],
    "Asia & the Mediterranean": [
        ("c629086", "CMO", "Caucasus Mathematical Olympiad"),
        ("c525584", "GMO", "Gulf Mathematical Olympiad"),
        ("c804124", "SRMC", "Silk Road Mathematics Contest"),
        ("c3232", "MMC", "Mediterranean Mathematics Olympiad"),
    ],
    "Americas": [
        ("c3230", "OMCC", "Central American and Caribbean Mathematical Olympiad"),
        ("c3234", "Cono Sur", "Southern Cone Mathematical Olympiad"),
        ("c3243", "OMR", "Rioplatense Mathematical Olympiad"),
    ],
    "Invitationals & cups": [
        ("c3238", "RMM", "Romanian Master of Mathematics"),
        ("c3241", "IZhO", "International Zhautykov Olympiad"),
        ("c3834812", "TasIMO", "Tashkent International Mathematics Olympiad"),
        ("c3235", "Tuymaada", "Tuymaada International Olympiad"),
        ("c3248", "EMC", "European Mathematical Cup"),
        ("c1332826", "FMC", "Final Mathematical Cup"),
        ("c534644", "IMEO", "International Mathematical Excellence Olympiad"),
    ],
    "Language communities": [
        ("c1252449", "OFM", "Francophone Mathematical Olympiad"),
        ("c3229", "OIM", "Ibero-American Mathematical Olympiad"),
        ("c3245", "OMCPLP", "Lusophone Mathematical Olympiad"),
    ],
    "Matches & friendlies": [
        ("c3244", "CAPS", "Czech–Austrian–Polish–Slovak Match"),
        ("c1094147", "CPSJ", "Czech–Polish–Slovak Junior Match"),
        ("c3236", "Hungary–Israel", "Binational Mathematics Competition"),
        ("c3941418", "India–Iran", "Friendly Mathematics Competition"),
        ("c3395801", "Iran–Singapore–Taiwan", "Friendly Mathematics Competition"),
    ],
    "Other competitions": [
        ("c3239", "ToT", "Tournament of Towns"),
        ("c422512", "IOM", "International Olympiad of Metropolises"),
        ("c3509698", "IMSC", "International Mathematics Summer Camp"),
        ("c483662", "IMOR", "International Mathematical Olympic Revenge"),
        ("c986159", "SMMC", "Simon Marais Mathematics Competition"),
    ],
}

SHORTLISTS = {"c3222": "c3223", "c3225": "c915845", "c3227": "c3240", "c3228": "c870447"}
ALIASES = {
    "c3222": "ISL",
    "c3226": "Asian Pacific Mathematical Olympiad",
    "c3244": "CPS",
    "c3245": "OML",
    "c3234": "Cone Sul",
    "c3232": "Mediterranean Mathematics Competition",
}


def competitions(db):
    """Keep each available folder reachable, including additions to future snapshots."""
    folders = dict(db.execute("SELECT child_id, title FROM links WHERE parent_id='c14' ORDER BY position"))
    # Some series (e.g. RMM) file their shortlists alongside their regular papers.
    mixed = {row[0] for row in db.execute("""
        SELECT DISTINCT parent_id FROM links WHERE title LIKE '%shortlist%'
        AND parent_id IN (SELECT child_id FROM links WHERE parent_id='c14')
    """)}
    rows = []
    for group, series in GROUPS.items():
        for key, short, name in series:
            if key not in folders:
                continue
            title = folders.pop(key)
            shortlist = SHORTLISTS.get(key)
            aliases = [title, ALIASES.get(key, "")]
            if shortlist in folders:
                aliases.append(folders.pop(shortlist))
            else:
                shortlist = key if key in mixed else None
            rows.append({
                "id": key, "title": title, "group": group, "short": short, "name": name,
                "shortlist": shortlist, "aliases": " ".join(aliases).strip(),
            })
    for key, title in folders.items():
        rows.append({"id": key, "title": title, "short": title, "group": "Other competitions"})
    return rows
