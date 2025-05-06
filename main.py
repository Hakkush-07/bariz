from flask import Flask, make_response, render_template, redirect, url_for, request, send_file
from os import listdir, getenv
import boto3
from botocore.client import Config
from dotenv import load_dotenv

load_dotenv(".env")

s3 = boto3.client(
    "s3",
    aws_access_key_id=getenv("AWS_ACCESS_KEY"),
    aws_secret_access_key=getenv("AWS_SECRET_ACCESS_KEY")
)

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
    def __init__(self, name, lecturer=None, date=None, id=None, pdfs=None, source=None):
        self.id = id if id else "lecture" + str(Lecture.count)
        Lecture.dct[self.id] = self
        Lecture.count += 1
        self.name = name
        self.lecturer = lecturer if lecturer else "Unknown"
        self.date = date if date else "Unknown"
        self.pdfs = pdfs if pdfs else []
        self.source = source

    @staticmethod
    def find_by_id(id):
        return Lecture.dct[id]

camps = [
    Camp("2025 Balkan Takım Kampı", id="2025-balkan-takim-kampi", dates="20-24 Nisan 2025", lectures=[
        Lecture("Geometri Lemmaları", lecturer="Hakan Karakuş", date="24 Nisan 2025", pdfs=[
            "2025-balkan-takim-kampi.pdf",
            "2025-balkan-takim-kampi-sorular.pdf",
        ], source="2025-balkan-takim-kampi.tex")
    ]),
    Camp("2025 EGMO Takım Kampı", id="2025-egmo-takim-kampi", dates="5-10 Nisan", lectures=[
        Lecture("Geometri Lemmalar", lecturer="Hakan Karakuş", date="6 Nisan 2025", pdfs=[
            "2025-egmo-takim-kampi.pdf",
        ], source="2025-egmo-takim-kampi.tex")
    ]),
    Camp("2025 EGMO Takım Kampı Online", id="2025-egmo-takim-kampi-online", dates="20-28 Mart 2025", lectures=[
        Lecture("Geometri Lemmalar", lecturer="Hakan Karakuş", date="22 Mart 2025", pdfs=[
            "2025-egmo-takim-kampi-online.pdf",
            "2025-egmo-takim-kampi-online-sorular.pdf",
        ], source="2025-egmo-takim-kampi-online-sorular.tex")
    ]),
    Camp("2025 Kış Kampı", id="2025-kis-kampi", dates="26 Ocak - 7 Şubat 2025", lectures=[
        Lecture("Geometri Büyük", lecturer="Hakan Karakuş", date="30-31 Ocak 2025", pdfs=[
            "2025-kis-kampi-buyuk.pdf",
        ], source="2025-kis-kampi-buyuk.tex"),
        Lecture("Geometri Küçük - Çemberde Açı ve Kuvvet", lecturer="Hakan Karakuş", date="29-30 Ocak 2025", pdfs=[
            "2025-kis-kampi-kucuk.pdf"
        ], source="2025-kis-kampi-kucuk.tex"),
        Lecture("Geometri Küçük - Degenerate", lecturer="Hakan Karakuş", date="2 Şubat 2025", pdfs=[
            "2025-kis-kampi-kucuk-degenerate.pdf",
        ], source="2025-kis-kampi-kucuk-degenerate.tex"),
        Lecture("Ders Programı", pdfs=[
            "2025-kis-kampi-program-lise.pdf",
            "2025-kis-kampi-program-ortaokul.pdf",
        ])
    ]),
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
    return render_template("other.html", title="Diğer", others=[])

@app.route("/camps")
def camps_page():
    return render_template("camps.html", title="Kamplar", camps=camps)

@app.route("/camp/<camp_id>")
def camp_page(camp_id: str):
    return render_template("camp.html", title="Kamp", camp=Camp.find_by_id(camp_id))

@app.route("/lecture/<lecture_id>")
def lecture_page(lecture_id: str):
    return render_template("lecture.html", title="Ders", lecture=Lecture.find_by_id(lecture_id))

@app.route("/pdf/<pdf_name>")
def pdf_page(pdf_name: str):
    # if pdf_name in listdir("static/files") and pdf_name.endswith(".pdf"):
    #     return send_file(f"static/files/{pdf_name}", download_name=f"{pdf_name}.pdf")
    # return render_template("error.html", error_message="This file does not exist")
    try:
        pdf = s3.get_object(Bucket=getenv("AWS_BUCKET_NAME"), Key=pdf_name)
        response = make_response(pdf["Body"].read())
        response.headers["Content-Type"] = "application/pdf"
        return response
    except:
        return render_template("error.html", error_message="This file does not exist")

@app.route("/source/<source_name>")
def source_page(source_name: str):
    try:
        source = s3.get_object(Bucket=getenv("AWS_BUCKET_NAME"), Key=source_name)
        return send_file(source, download_name=source_name)
    except:
        return render_template("error.html", error_message="This file does not exist")

@app.route("/upload", methods=["GET", "POST"])
def upload():
    if request.method == "GET":
        return render_template("upload.html", title="Yükle")
    elif request.method == "POST":
        file = request.files["file"]
        s3.upload_fileobj(file, getenv("AWS_BUCKET_NAME"), file.filename)
        return redirect("/")
        # return render_template("error.html", error_message=f"{file.filename}")
