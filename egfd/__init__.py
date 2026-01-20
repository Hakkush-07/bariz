from egfd.main import Figure

def egfd_to_asy(egfd_code):
    figure = Figure()
    figure.interpret_content(egfd_code)
    return figure.asy()
