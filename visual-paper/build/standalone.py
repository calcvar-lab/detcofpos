#!/usr/bin/env python3
"""Write ../index.html: index.src.html with its styles, fonts, scripts, data and images inlined.
Run after build.py. A single file is needed: on macOS, Firefox may be refused the files
next to the page when it has no access to the Documents folder."""
import base64, os, re
S = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
rd = lambda p: open(os.path.join(S, p), encoding="utf-8").read()
def uri(p, mime):
    return "data:%s;base64,%s" % (mime, base64.b64encode(open(os.path.join(S, p), "rb").read()).decode())
def css(m):
    p = m.group(1)
    s = rd(p)
    s = re.sub(r",\s*url\([^)]*\.(?:woff|ttf)[\"']?\)\s*format\([^)]*\)", "", s)
    def f(u):
        q = u.group(1)
        return u.group(0) if q.startswith(("data:", "#")) else "url(%s)" % uri(
            os.path.normpath(os.path.join(os.path.dirname(p), q)), "font/woff2")
    return "<style>" + re.sub(r"url\([\"']?([^)\"']+)[\"']?\)", f, s) + "</style>"
def js(m):
    s = rd(m.group(1))
    s = re.sub(r"figures/[A-Za-z0-9-]+\.png", lambda q: uri(q.group(0), "image/png"), s) if m.group(1) == "data.js" else s
    return "<script>" + s.replace("</script", "<\\/script") + "</script>"
h = rd("build/index.src.html")
h = re.sub(r'<link rel="stylesheet" href="([^"]+)">', css, h)
h = re.sub(r'<script src="([^"]+)"></script>', js, h)
open(os.path.join(S, "index.html"), "w", encoding="utf-8").write(h)
print("index.html", len(h) // 1024, "KiB")
