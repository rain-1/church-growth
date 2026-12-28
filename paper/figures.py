"""Rebuild the three vector figures with ReportLab. No external fonts or data."""
from pathlib import Path
from reportlab import __file__ as reportlab_path
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

FONTS = Path(reportlab_path).parent / "fonts"
for face in ("Vera", "VeraBd"):
    pdfmetrics.registerFont(TTFont(face, str(FONTS / (face + ".ttf"))))

HERE = Path(__file__).parent / "figures"
HERE.mkdir(parents=True, exist_ok=True)
W = 452
ink, soft, teal, warm = "#112E3C", "#445D67", "#006864", "#9E4223"
pale, sand, faint, white = "#E1F2EF", "#FAECE4", "#D1DFE3", "#FFFFFF"


def canvas(name, ht):
    global c
    c = Canvas(str(HERE / (name + ".pdf")), pagesize=(W, ht),
               pageCompression=1, invariant=True, initialFontName='Vera')
    c.setTitle(name)
    c.setCreator("Church Growth")
    c.setLineCap(1)


def text(x, y, s, sz=9, col=soft, bold=False, align="center"):
    c.setFont("VeraBd" if bold else "Vera", sz * 0.94)
    c.setFillColor(HexColor(col))
    {"center": c.drawCentredString, "left": c.drawString, "right": c.drawRightString}[align](x, y, s)


def line(x, y, a, b, color=soft, width=1, dash=False):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(width)
    c.setDash([2, 2] if dash else [])
    c.line(x, y, a, b)
    c.setDash([])


def node(x, y, t, mode=0):
    col, fill = [(ink, white), (teal, pale), (warm, sand), (soft, white)][mode]
    c.setLineWidth(1)
    c.setStrokeColor(HexColor(col))
    c.setFillColor(HexColor(fill))
    c.setDash([2, 2] if mode == 3 else [])
    c.circle(x, y, 9.2, fill=1)
    c.setDash([])
    text(x, y - 3.2, str(t), 9, col, True)


def arrow(x, y, d):
    line(x, y, x + d, y, ink)
    for dy in (-3, 3):
        line(x + d, y, x + d - 4.2, y + dy, ink)


def path(xs, y, labels, modes):
    for x, a in zip(xs, xs[1:]):
        line(x, y, a, y)
    for x, label, mode in zip(xs, labels, modes):
        node(x, y, label, mode)


def expansion():
    canvas("expansion", 116)
    text(70, 103, "BEFORE", 8.5, ink, True)
    text(313, 103, "AFTER ONE POSITIVE STEP", 8.5, ink, True)
    for x in (19, 201, 410):
        line(x, 58, x + 20, 84, teal)
        node(x + 20, 84, 0, 1)
    path([19, 54, 89, 124], 58, [0, 0, 0, 4], [1, 0, 0, 2])
    arrow(147, 58, 30)
    path([201, 236, 271, 306, 341, 376, 410], 58, [0, 0, 0, 3, 3, 3, 0],
         [1, 0, 0, 2, 2, 2, 1])
    for x in (19, 54, 89, 124, 201, 236, 271, 410):
        line(x, 45, x, 38, faint)
    text(19, 27, "Y", 9, teal, True)
    text(54, 27, "B")
    text(89, 27, "A")
    text(124, 27, "head", 9, warm)
    for x, t in zip((201, 236, 271), ("Y", "B", "A")):
        text(x, 27, t, 9, teal if x == 201 else soft, x == 201)
    line(306, 39, 376, 39, warm)
    text(339, 26, "three new links", 8.6, warm)
    text(413, 27, "copy of Y", 8.6, teal, True)
    text(2, 5, "Root at left. The active path runs to the right. A waiting child is drawn above its parent.", 9, soft, False, "left")
    c.save()


def ladder():
    canvas("ladder", 103)
    text(0, 91, "71 PATH POSITIONS", 8.5, ink, True, "left")
    text(W, 91, "68 used, 3 discarded", 9, soft, False, "right")
    for j in range(71):
        color = ink if not j else teal if j <= 60 else warm if j <= 65 else soft if j <= 67 else faint
        c.setFillColor(HexColor(color))
        c.rect(1 + j*6.35, 57, 4.85, 15, fill=1, stroke=0)
    for j in range(13):
        text(21.9 + 31.75*j, 76, str(min(j+1, 12)), 8, teal if j < 12 else warm, True)
    line(8, 52, 380.5, 52, teal)
    text(194, 40, "D0   /   12 runs of five", 9, teal, True)
    line(388, 52, 412, 52, warm)
    text(399, 40, "D11", 9, warm, True)
    line(3, 52, 3, 20, ink)
    line(3, 20, 12, 20, ink)
    text(16, 17, "List root", 9, ink, True, "left")
    line(421, 52, 421, 20, soft)
    line(421, 20, 413, 20, soft)
    text(409, 17, "Two end positions for restoring spares", 9, soft, False, "right")
    c.save()


def spacers():
    canvas("spacers", 146)
    text(0, 134, "LOGICAL", 8.3, ink, True, "left")
    text(0, 53, "PHYSICAL", 8.3, ink, True, "left")
    path([87, 130, 173], 113, [0, 1, 2], [0, 1, 2])
    arrow(200, 113, 26)
    path([255, 298, 341, 384], 113, [0, 1, 1, 0], [0, 1, 1, 0])
    text(130, 92, "anchor", 9, teal)
    text(341, 92, "new block", 9, teal)
    line(0, 80, 450, 80, faint, .7)
    for x in (87, 255, 341):
        line(x, 34, x + 18, 60, soft, 1, True)
        node(x + 18, 60, "W", 3)
    path([87, 130, 173], 34, [0, 3, 2], [1, 0, 2])
    arrow(200, 34, 26)
    path([255, 298, 341, 384, 427], 34, [0, 3, 1, 3, 0], [1, 0, 1, 0, 0])
    text(87, 10, "anchor", 9, teal)
    line(341, 20, 384, 20, teal)
    text(362.5, 6, "represents one node", 9, teal)
    c.save()


if __name__ == "__main__":
    expansion()
    ladder()
    spacers()
