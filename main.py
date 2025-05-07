from flask import Flask, make_response, render_template, redirect, url_for, request, send_file, flash
from flask_login import UserMixin, LoginManager, login_user, logout_user, current_user, login_required
from os import listdir, getenv
import boto3
from botocore.client import Config
from dotenv import load_dotenv
from hashlib import sha256

load_dotenv(".env")

s3 = boto3.client(
    "s3",
    aws_access_key_id=getenv("AWS_ACCESS_KEY"),
    aws_secret_access_key=getenv("AWS_SECRET_ACCESS_KEY")
)

app = Flask(__name__)
app.secret_key = "kjhsdjsdfhjsvdhjf"
login_manager = LoginManager(app)
login_manager.login_view = "login"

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

class User(UserMixin):
    def __init__(self, username):
        self.username = username
        self.id = username
    
    def exists_and_check_password(self, password):
        try:
            user = s3.get_object(Bucket=getenv("AWS_BUCKET_NAME"), Key=f"users/{self.username}.txt")
            if str(user["Body"].read().decode("utf-8")).splitlines()[0] == sha256(password.encode('utf-8')).hexdigest():
                return True
            return False
        except:
            return False

@login_manager.user_loader
def load_user(username):
    return User(username)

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

@app.route("/")
def home():
    return render_template("index.html")

@app.route("/login", methods=["GET", "POST"])
def login():
    if current_user.is_authenticated:
        return redirect(url_for("home"))
    if request.method == "GET":
        return render_template("login.html", title="Giriş Yap")
    elif request.method == "POST":
        username = request.form["username"]
        password = request.form["password"]
        user = User(username)
        if user.exists_and_check_password(password):
            flash(f"Hoşgeldin, {username}")
            login_user(user)
            return redirect(url_for("home"))
        flash("Hata")
        return render_template("login.html", title="Giriş Yap")

@app.route("/logout")
def logout():
    logout_user()
    return redirect(url_for("home"))

@app.route("/profile")
@login_required
def profile():
    return render_template("profile.html", title="Profil")

@app.route("/about")
def about():
    return render_template("about.html", title="Hakkında")

@app.route("/news")
def news():
    return render_template("news.html", title="Haberler")

@app.route("/other")
@login_required
def other_page():
    return render_template("other.html", title="Diğer", others=[])

@app.route("/camps")
@login_required
def camps_page():
    return render_template("camps.html", title="Kamplar", camps=camps)

@app.route("/camp/<camp_id>")
@login_required
def camp_page(camp_id: str):
    return render_template("camp.html", title="Kamp", camp=Camp.find_by_id(camp_id))

@app.route("/lecture/<lecture_id>")
@login_required
def lecture_page(lecture_id: str):
    return render_template("lecture.html", title="Ders", lecture=Lecture.find_by_id(lecture_id))

@app.route("/pdf/<pdf_name>")
@login_required
def pdf_page(pdf_name: str):
    try:
        pdf = s3.get_object(Bucket=getenv("AWS_BUCKET_NAME"), Key=pdf_name)
        response = make_response(pdf["Body"].read())
        response.headers["Content-Type"] = "application/pdf"
        return response
    except:
        return render_template("error.html", error_message="This file does not exist")

@app.route("/source/<source_name>")
@login_required
def source_page(source_name: str):
    try:
        source = s3.get_object(Bucket=getenv("AWS_BUCKET_NAME"), Key=source_name)
        return send_file(source, download_name=source_name)
    except:
        return render_template("error.html", error_message="This file does not exist")

@app.route("/upload", methods=["GET", "POST"])
@login_required
def upload():
    if request.method == "GET":
        return render_template("upload.html", title="Yükle")
    elif request.method == "POST":
        file = request.files["file"]
        s3.upload_fileobj(file, getenv("AWS_BUCKET_NAME"), file.filename)
        return redirect(url_for("home"))

@app.route("/imo")
def imo():
    # öğrenci ve ülke karşılaştırma
    return render_template("imo.html", title="IMO")
