"""Build the four vector illustrations. Uses ReportLab and its bundled fonts."""
from pathlib import Path
import reportlab
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

for face, font in [("V", "Vera"), ("B", "VeraBd")]:
    pdfmetrics.registerFont(TTFont(face, str(Path(reportlab.__file__).parent / "fonts" / (font + ".ttf"))))

INK, TEAL, RED = "#182C43", "#135799", "#9E3D22"
GREY, FADE, MINT, SAND, WHITE = "#465D6B", "#D7E1E3", "#DDEBF9", "#F8E8DF", "#FFFFFF"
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



def cell(x, y, tag, color, w=34):
    block(x-w/2, y-10, w, 20, color)
    label(x, y-3.1, tag, WHITE if color in (INK, TEAL, RED) else INK, 9.4, "B")


def move():
    start("move", 132)
    for y, desc in ((95, "Before"), (36, "After")):
        label(0, y-3.5, desc, GREY, 10, "B", False)
        line(79, y, 234 if y == 95 else 339, y, INK, 1)
        line(79, y, 109, y+23, TEAL, 1)
        for k, s in enumerate("YBA"):
            cell(79+52*k, y, s, TEAL if k == 0 else INK)
        cell(109, y+23, "W", MINT, 26)
    cell(235, 95, "i + 1", RED, 40)
    label(278, 92, "Active leaf", RED, 9.3, "B", False)
    line(339, 36, 369, 59, TEAL, 1)
    cell(369, 59, "W", MINT, 26)
    for x in (235, 287):
        cell(x, 36, "i", RED)
    cell(339, 36, "Y", TEAL)
    label(256, 8, "Two lower links", RED, 9, "B")
    label(385, 8, "Residual copy", TEAL, 9, "B")
    label(386, 56, "Waiting work", TEAL, 8.6, "V", False)
    c.save()


def field():
    start("field", 86)
    for j in range(4):
        x = 33+129*j
        cell(x, 53, ("0", "2", "1", "0")[j], TEAL if j in (0, 3) else INK)
        if j != 3:
            arrow(x+18, 53, x+110, GREY)
            label(x+64, 65, ("lose 1", "lose 1", "lose 4")[j], RED, 9.6, "B")
        label(x, 29, ("Parent", "Child", "Grandchild", "Third level")[j], GREY, 9.4)
    label(226, 4, "After three edges every coordinate returns to its slot, six units lower.", TEAL, 9.3, "B")
    c.save()


def calls():
    start("calls", 104)
    for left, span, name, sub, shade in [(0, 93, "First call", "Reach at least 245", INK),
        (97, 254, "239 more calls", "At least 239 iterations of row 15 from 239", TEAL),
        (355, 97, "Last call", "Strict increase", RED)]:
        block(left, 43, span, 27, shade)
        label(left+span/2, 53, name, WHITE, 10.1, "B")
        label(left+span/2, 25, sub, GREY, 8.7)
    line(1, 76, 1, 81)
    line(1, 81, 451, 81)
    line(451, 81, 451, 76)
    label(226, 92, "241 calls at level 15", INK, 10, "B")
    label(226, 3, "The level-16 request starts at 4.", TEAL, 9.5, "B")
    c.save()


def stairs():
    start("stairs", 110)
    line(9, 60, 441, 60, INK)
    for i, t in enumerate([1]+[1]*5+[2]*5+[3]*10):
        x = 12+i*21.35
        line(x, 60, x, 34, GREY)
        cell(x, 60, str(t), INK if i == 0 else TEAL if i < 16 else RED, 18)
        c.setFillColor(FADE)
        c.circle(x, 34, 3.2, fill=1, stroke=0)
    for a,b,tag,color in ((1,15,"Outer principal",TEAL),(16,20,"Terminal",RED)):
        x, xx = 5+a*21.35, 18+b*21.35
        line(x, 77, x, 84, color)
        line(x, 84, xx, 84, color)
        line(xx, 84, xx, 77, color)
        label((x+xx)/2, 93, tag, color, 9.6, "B")
    label(0, 8, "List root", INK, 9, "B", False)
    label(225.5, 6, "Last 2 anchors the copy", RED, 9, "B")
    line(225.5, 19, 225.5, 49, RED, 1.1)
    label(385, 8, "One spare per node", GREY, 8.7)
    c.save()


if __name__ == "__main__":
    move()
    field()
    calls()
    stairs()
