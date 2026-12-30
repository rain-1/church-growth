"""Build the four vector illustrations. Uses ReportLab and its bundled fonts."""
from pathlib import Path
import reportlab
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

for face, font in [("V", "Vera"), ("B", "VeraBd")]:
    pdfmetrics.registerFont(TTFont(face, str(Path(reportlab.__file__).parent / "fonts" / (font + ".ttf"))))

INK, TEAL, RED = "#142D3B", "#006864", "#9E3D22"
GREY, FADE, MINT, SAND, WHITE = "#465D6B", "#D7E1E3", "#DDF0EC", "#F8E8DF", "#FFFFFF"
W = 452


def start(name, height):
    global c
    path = Path(__file__).parent / (name + ".pdf")
    c = Canvas(str(path), pagesize=(W, height), invariant=1, initialFontName="V")
    c.setTitle(name)
    c.setAuthor("Church Growth project")


def label(x, y, s, color=INK, size=9, face="V", middle=True):
    c.setFont(face, size)
    c.setFillColor(HexColor(color))
    (c.drawCentredString if middle else c.drawString)(x, y, s)


def block(x, y, w, h, color):
    c.setFillColor(HexColor(color))
    c.roundRect(x, y, w, h, 2, fill=1, stroke=0)


def line(x, y, xx, yy, color=GREY, thick=.8):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(thick)
    c.line(x, y, xx, yy)


def arrow(x, y, xx, color=GREY):
    line(x, y, xx, y, color)
    line(xx-3.5, y+2.25, xx, y, color)
    line(xx-3.5, y-2.25, xx, y, color)


def tree():
    start("fold", 128)
    for j in range(3):
        w = W / (2**j)
        for i in range(2**j):
            x = (i+.5)*w
            for sign in (-1, 1):
                line(x, 109-j*31, x+sign*w/4, 90-j*31,
                     TEAL if sign == -1 else RED)
    for j in range(4):
        w = W / (2**j)
        for i in range(2**j):
            x, y = (i+.5)*w, 115-31*j
            if j == 0:
                label(x, y-2, "root x", INK, 10, "B")
            else:
                block(x-18, y-7, 36, 16, MINT if i%2 == 0 else SAND)
                label(x, y-2.2, format(i, f"0{j}b"), TEAL if i%2 == 0 else RED, 9.5, "B")
            if j == 3:
                label(x, 1.8, f"leaf {i}", GREY, 8)
    label(3, 108, "0   Apply S and K", TEAL, 9, "B", False)
    label(329, 108, "1   Store under H", RED, 9, "B", False)
    c.save()


def select():
    start("selector", 106)
    label(2, 95, "After expanding the depth-nine tree", GREY, 9, "B", False)
    cells = [(41, "C9", INK, WHITE), (34, "K", TEAL, WHITE), (44, "H(Z)", TEAL, WHITE),
             (92, "leaves 2 to 10", FADE, GREY), (51, "leaf 11", FADE, GREY),
             (55, "leaf 12", RED, WHITE), (111, "leaves 13 to 511", SAND, RED)]
    x = 0
    for w, text, col, fg in cells:
        block(x, 63, w, 23, col)
        label(x+w/2, 71, text, fg, 8.3, "B" if fg == WHITE else "V")
        x += w+4
    line(34, 57, 34, 52)
    line(34, 52, 273, 52)
    line(273, 52, 273, 57)
    label(154, 39, "K discards nine leaves. H(Z) skips one more.", GREY, 9)
    line(309.5, 59, 309.5, 33, RED)
    line(309.5, 33, 155, 33, RED)
    line(155, 33, 155, 26, RED)
    label(1, 10, "Remaining application", INK, 9, "B", False)
    block(127, 2, 56, 23, RED)
    label(155, 10, "leaf 12", WHITE, 8.5, "B")
    block(187, 2, 29, 23, SAND)
    label(201.5, 10, "Z", RED, 9, "B")
    block(220, 2, 111, 23, SAND)
    label(275.5, 10, "leaves 13 to 511", RED, 8.3)
    label(392, 10, "500 arguments", RED, 9, "B")
    c.save()


def packet():
    start("packet", 120)
    items = [(43, "AAA", "apply", INK), (91, "a", "run T", TEAL),
             (105, "Q(a)", "data for a", RED), (105, "Q(b)", "data for b", RED),
             (92, "b", "return P", TEAL)]
    x = 0
    for width, name, job, col in items:
        block(x, 91, width, 24, col)
        label(x+width/2, 99, name, WHITE, 10.5, "B")
        label(x+width/2, 77, job, col, 9)
        x += width+4
    line(195, 72, 195, 64, RED)
    line(195, 64, 304, 64, RED)
    line(304, 64, 304, 72, RED)
    line(249.5, 64, 249.5, 56, RED)
    block(113, 32, 273, 24, SAND)
    label(249.5, 40, "Replay the five fields as binary digits", RED, 9.5, "B")
    line(249.5, 32, 249.5, 25, RED)
    block(113, 1, 273, 24, MINT)
    label(249.5, 9, "Calculate how many arguments to discard", TEAL, 9.5, "B")
    line(405, 72, 405, 13, TEAL)
    arrow(405, 13, 427, TEAL)
    label(439, 9, "P", TEAL, 11, "B")
    c.save()


def interval():
    start("interval", 78)
    label(74, 66, "Last block of k digits", INK, 9.5, "B")
    label(302, 66, "First block of k + 1 digits", TEAL, 9.5, "B")
    block(0, 27, 147, 23, GREY)
    block(151, 27, 301, 23, MINT)
    label(72, 35, "Current prefix", WHITE, 9)
    label(301, 35, "One complete block for the target", TEAL, 9, "B")
    line(149, 18, 149, 57, INK, .65)
    line(43, 26, 43, 16, RED, 1.25)
    line(43, 16, 149, 16, RED, 1.25)
    arrow(149, 16, 451, RED)
    label(43, 3, "N", RED, 9, "B")
    label(301, 3, "The new block is at most twice as wide.", RED, 9)
    c.save()


if __name__ == "__main__":
    tree()
    select()
    packet()
    interval()
