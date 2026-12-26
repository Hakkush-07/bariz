# Bariz

A searchable archive of math olympiad problems, contest papers, and discussions.

## Run locally

Requires Python 3.11+ and SQLite with FTS5 trigram support.

```sh
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
python -m flask --app main run
```

Open [Bariz](http://127.0.0.1:5000/). The catalogue builds automatically on first launch.

## Development

- Rebuild the catalogue with `python -m catalogue.build`.
- Run tests with `python -m unittest discover -s tests`.
