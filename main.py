from flask import Flask, render_template, redirect, url_for, request

class Camp:
    count = 0
    dct = {}
    def __init__(self, name, dates=None, id=None, lectures=None):
        self.id = id if id else "camp" + str(Camp.count)
        Camp.dct[self.id] = self
        Camp.count += 1
        self.name = name
        self.dates = dates if dates else "Unknown"
        self.lectures = lectures if lectures else []

    @staticmethod
    def find_by_id(id):
        return Camp.dct[id]
    
    def add_lectures(self, *lectures):
        self.lectures.extend(lectures)

class Lecture:
    count = 0
    dct = {}
    def __init__(self, name, lecturer=None, date=None, id=None, materials=None):
        self.id = id if id else "lecture" + str(Lecture.count)
        Lecture.dct[self.id] = self
        Lecture.count += 1
        self.name = name
        self.lecturer = lecturer if lecturer else "Unknown"
        self.date = date if date else "Unknown"
        self.materials = materials if materials else []

    @staticmethod
    def find_by_id(id):
        return Lecture.dct[id]
    
    def add_materials(self, *materials):
        self.materials.extend(materials)
    
class Material:
    count = 0
    dct = {}
    def __init__(self, name, type_and_filename, id=None):
        self.id = id if id else "material" + str(Material.count)
        Material.dct[self.id] = self
        Material.count += 1
        self.name = name
        self.type, self.filename = type_and_filename
    
    @staticmethod
    def find_by_id(id):
        return Material.dct[id]

camps = [
    Camp("2025 Balkan Takım Kampı", id="2025-balkan-takim-kampi", dates="20-24 Nisan 2025", lectures=[
        Lecture("Geometri Lemmaları", lecturer="Hakan Karakuş", date="24 Nisan 2025", materials=[
            Material("Ders", type_and_filename=("pdf", "2025-balkan-takim-kampi.pdf")),
            Material("Tex", type_and_filename=("tex", "2025-balkan-takim-kampi.tex")),
            Material("Sorular", type_and_filename=("pdf", "2025-balkan-takim-kampi-sorular.pdf")),
        ])
    ]),
    Camp("2025 EGMO Takım Kampı", id="2025-egmo-takim-kampi", dates="5-10 Nisan", lectures=[
        Lecture("Geometri Lemmalar", lecturer="Hakan Karakuş", date="6 Nisan 2025", materials=[
            Material("Ders", type_and_filename=("pdf", "2025-egmo-takim-kampi.pdf")),
            Material("Tex", type_and_filename=("tex", "2025-egmo-takim-kampi.tex")),
        ])
    ]),
    Camp("2025 EGMO Takım Kampı Online", id="2025-egmo-takim-kampi-online", dates="20-28 Mart 2025", lectures=[
        Lecture("Geometri Lemmalar", lecturer="Hakan Karakuş", date="22 Mart 2025", materials=[
            Material("Ders", type_and_filename=("pdf", "2025-egmo-takim-kampi-online.pdf")),
            Material("Sorular", type_and_filename=("pdf", "2025-egmo-takim-kampi-online-sorular.pdf")),
            Material("Sorular Tex", type_and_filename=("tex", "2025-egmo-takim-kampi-online-sorular.tex")),
        ])
    ]),
    Camp("2025 Kış Kampı", id="2025-kis-kampi", dates="26 Ocak - 7 Şubat 2025", lectures=[
        Lecture("Geometri Büyük", lecturer="Hakan Karakuş", date="30-31 Ocak 2025", materials=[
            Material("Ders", type_and_filename=("pdf", "2025-kis-kampi-buyuk.pdf")),
            Material("Tex", type_and_filename=("tex", "2025-kis-kampi-buyuk.tex")),
        ]),
        Lecture("Geometri Küçük - Çemberde Açı ve Kuvvet", lecturer="Hakan Karakuş", date="29-30 Ocak 2025", materials=[
            Material("Ders", type_and_filename=("pdf", "2025-kis-kampi-kucuk.pdf")),
            Material("Tex", type_and_filename=("tex", "2025-kis-kampi-kucuk.tex")),
        ]),
        Lecture("Geometri Küçük - Degenerate", lecturer="Hakan Karakuş", date="2 Şubat 2025", materials=[
            Material("Ders", type_and_filename=("pdf", "2025-kis-kampi-kucuk-degenerate.pdf")),
            Material("Tex", type_and_filename=("tex", "2025-kis-kampi-kucuk-degenerate.tex")),
        ]),
        Lecture("Ders Programı", materials=[
            Material("Lise", type_and_filename=("pdf", "2025-kis-kampi-program-lise.pdf")),
            Material("Ortaokul", type_and_filename=("pdf", "2025-kis-kampi-program-ortaokul.pdf")),
        ])
    ]),
]

other = [
    Material("hakan.sty", type_and_filename=("tex", "hakan.sty")),
    Material("olympiad.asy", type_and_filename=("tex", "olympiad.asy")),
    Material("cse5.asy", type_and_filename=("tex", "cse5.asy")),
    Material("latexmkrc LaTeX Make Run Config File", type_and_filename=("tex", "latexmkrc")),
]

app = Flask(__name__)

@app.route("/")
def home():
    return render_template("index.html")

@app.route("/about")
def about():
    return render_template("about.html", title="Hakkında")

@app.route("/news")
def news():
    return render_template("news.html", title="Haberler")

@app.route("/other")
def other_page():
    return render_template("other.html", title="Diğer", others=other)

@app.route("/camps")
def camps_page():
    return render_template("camps.html", title="Kamplar", camps=camps)

@app.route("/camp/<camp_id>")
def camp_page(camp_id: str):
    return render_template("camp.html", title="Kamp", camp=Camp.find_by_id(camp_id))

@app.route("/lecture/<lecture_id>")
def lecture_page(lecture_id: str):
    return render_template("lecture.html", title="Ders", lecture=Lecture.find_by_id(lecture_id))

@app.route("/material/<material_id>")
def material_page(material_id: str):
    return render_template("material.html", title="Materyal", material=Material.find_by_id(material_id))

@app.route("/upload", methods=["GET", "POST"])
def upload():
    if request.method == "GET":
        return render_template("error.html", error_message="This page does not exist")
    elif request.method == "POST":
        return render_template("error.html", error_message="This page does not exist")
