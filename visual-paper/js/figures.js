/* Visual Paper — the interactive figures of the article.
   Each figure is a block of the text (placed by build/build.py, FIGURES), drawn in SVG with no
   library. The figures illustrate the text; they are not part of the article. */
(function () {
  "use strict";
  var VP = window.VP, P = VP.P, esc = VP.esc;
  var NS = "http://www.w3.org/2000/svg";
  function refText(key, word) {
    var n = (P.labels || {})[key];
    n = n === undefined ? "?" : String(n).replace(/[{}$]/g, "");
    return word ? word + " " + n : n;
  }

  /* ---------- SVG helpers ---------- */
  function el(name, attrs, parent) {
    var e = document.createElementNS(NS, name);
    for (var k in attrs) e.setAttribute(k, attrs[k]);
    if (parent) parent.appendChild(e);
    return e;
  }
  function clear(svg) { while (svg.firstChild) svg.removeChild(svg.firstChild); }
  function defs(svg) {
    var d = el("defs", {}, svg);
    [["arrow", "var(--fg)"], ["arrowAcc", "var(--accent)"], ["arrowOk", "var(--ok)"], ["arrowMuted", "var(--muted)"]].forEach(function (a) {
      var m = el("marker", { id: a[0] + svg.id, viewBox: "0 0 10 10", refX: 9, refY: 5, markerWidth: 7, markerHeight: 7, orient: "auto-start-reverse" }, d);
      el("path", { d: "M0,0 L10,5 L0,10 z", style: "fill:" + a[1] }, m);
    });
  }
  function arrow(svg, x1, y1, x2, y2, kind, width) {
    return el("line", { x1: x1, y1: y1, x2: x2, y2: y2, style: "stroke:" + ({ arrowAcc: "var(--accent)", arrowOk: "var(--ok)", arrowMuted: "var(--muted)" }[kind] || "var(--fg)") + ";stroke-width:" + (width || 1.6),
      "marker-end": "url(#" + (kind || "arrow") + svg.id + ")" }, svg);
  }
  function text(svg, x, y, s, extra) {
    var t = el("text", Object.assign({ x: x, y: y }, extra || {}), svg);
    t.textContent = s;
    return t;
  }

  function line(P) { return P.map(function (p) { return p[0].toFixed(1) + "," + p[1].toFixed(1); }).join(" "); }
  var val = function (id) { return parseFloat(document.getElementById(id).value); };

  function dot(svg, x, y, col, r) { return el("circle", { cx: x, cy: y, r: r || 4, style: "fill:" + (col || "var(--fg)") }, svg); }
  var ACC = "fill:none;stroke:var(--accent);stroke-width:2";

  /* ---------- the range of exponents ---------- */
  function figRegime() {
    var svg = document.getElementById("fig-regime"), ex = val("re-s"), q = val("re-q"), i;
    clear(svg); defs(svg);
    var x0 = 50, y0 = 300, W = 440, H = 270, X = function (s) { return x0 + W * (s - 2) / 28; }, Y = function (s) { return y0 - H * s / 20; };
    var pts = [];
    var old = [], qq, pp;
    for (i = 0; i <= 400; i++) {
      qq = 20 - (20 - 15 / 14) * i / 400; pp = 2 * qq / (qq - 1); if (pp <= 30 + 1e-9) pts.push([X(pp), Y(qq)]);
      qq = 20 - (20 - 20 / 9) * i / 400; pp = 3 * qq / (qq - 2); if (pp <= 30 + 1e-9) old.push([X(pp), Y(qq)]);
    }
    el("polygon", { points: line(pts.concat([[X(30), Y(20)]])), class: "bandfill", style: "stroke:none" }, svg);
    el("polyline", { points: line(pts), style: ACC }, svg);
    el("polyline", { points: line(old), style: ACC + ";stroke-width:1.2;stroke-dasharray:5 4" }, svg);
    el("path", { d: "M" + x0 + "," + (y0 - H - 8) + " V" + y0 + " H" + (x0 + W + 8), class: "muted-ink" }, svg);
    [2, 6, 12, 18, 24, 30].forEach(function (t) { text(svg, X(t), y0 + 18, String(t), { "text-anchor": "middle", style: "font-size:12px" }); });
    [1, 5, 10, 15, 20].forEach(function (t) { text(svg, x0 - 8, Y(t) + 4, String(t), { "text-anchor": "end", style: "font-size:12px" }); });
    text(svg, x0 + W + 14, y0 + 5, "s", { style: "font-style:italic" }); text(svg, x0 - 4, y0 - H - 14, "q", { style: "font-style:italic" });
    var s = 2 / ex + 1 / q, ok = s < 1, sg = ex * (q + 1) / (ex + q);
    dot(svg, X(ex), Y(q), ok ? "var(--ok)" : "var(--bad)", 6);
    document.getElementById("re-readout").textContent = "2/s + 1/q = " + s.toFixed(3) + (ok ? " < 1" : " ≥ 1") + "\nσ = " + sg.toFixed(3) + (ok ? (sg > 3 ? "\nthe inverse is continuous" : "\nthe inverse is continuous on almost every sphere") : "\noutside the range of the theorem");
  }

  /* ---------- the contraction of the shell ---------- */
  function figContract() {
    var svg = document.getElementById("fig-contract"), k = Math.round(val("co-k")), b = val("co-b"), i;
    clear(svg); defs(svg);
    var c = Math.log(2) / (b - 1), r = function (i) { return 0.8 + 3 / (40 * (i + 1)); }, R = function (i) { return 0.5 * Math.exp(-c * (Math.pow(b, i) - 1)); };
    var c1 = 165, c2 = 505, cy = 165, m = function (s) { return 60 + (s - 0.8) / 0.075 * 85; }, M = function (s) { return 290 * s; };
    function ring(x, a, d) { el("path", { d: "M" + (x + d) + "," + cy + " A" + d + "," + d + " 0 1 0 " + (x - d) + "," + cy + " A" + d + "," + d + " 0 1 0 " + (x + d) + "," + cy + " M" + (x + a) + "," + cy + " A" + a + "," + a + " 0 1 1 " + (x - a) + "," + cy + " A" + a + "," + a + " 0 1 1 " + (x + a) + "," + cy, class: "bandfill", "fill-rule": "evenodd" }, svg); }
    ring(c1, m(r(k + 1)), m(r(k))); ring(c2, M(R(k + 1)), M(R(k)));
    for (i = 0; i < 12; i++) {
      el("circle", { cx: c1, cy: cy, r: m(r(i)), class: "muted-ink" }, svg);
      if (M(R(i)) > 0.5) el("circle", { cx: c2, cy: cy, r: M(R(i)), class: "muted-ink" }, svg);
    }
    el("circle", { cx: c1, cy: cy, r: m(0.8), class: "ink", "stroke-dasharray": "5 4" }, svg);
    dot(svg, c2, cy, "var(--fg)", 2);
    text(svg, c1, cy + 5, "|y| ≤ 4/5", { "text-anchor": "middle" });
    arrow(svg, 322, cy, 350, cy, "arrow", 1.5); text(svg, 336, cy - 10, "A", { "text-anchor": "middle", style: "font-style:italic" });
    document.getElementById("co-readout").textContent = "r_k = " + r(k).toFixed(4) + ", r_{k+1} = " + r(k + 1).toFixed(4) + "\nR_k = " + R(k).toPrecision(3) + ", R_{k+1} = " + R(k + 1).toPrecision(3) + "\n2R_k / t_k = " + (2 * R(k) / (r(k) - r(k + 1))).toPrecision(3);
  }

  /* ---------- proof map ---------- */
  var NODES = [
    { id: "GAM", x: 110, y: 40, ref: "lem:gam", word: "Lemma", label: "immersion with holes", info: "An immersion of a solid torus without a countable family of small balls. It is the identity far from the boundary. Its construction, in Section 10, uses the h-principle.", lean: ["DetCofPos.exists_gam"] },
    { id: "DATA", x: 310, y: 40, ref: "prop:data", word: "Proposition", label: "a map near the identity", info: "A map with almost minimal energy, uniformly close to the identity, whose energy is controlled on all small cubes.", lean: ["DetCofPos.exists_udata"] },
    { id: "INV", x: 510, y: 40, ref: "lem:shellinverse", word: "Lemma", label: "the inverse map", info: "The maps of the class have an inverse almost everywhere on an interior shell. The gradient of the inverse is in L^σ with σ > 2.", lean: ["DetCofPos.ReverseFilling.weakInverse"] },
    { id: "NET", x: 690, y: 40, ref: "prop:chart", word: "Proposition", label: "polyhedral sphere", info: "A topological sphere which meets the edges of a grid in few points is replaced by a polyhedral sphere, with a chart of its bounded side. The Lean proof uses another surface.", lean: ["DetCofPos.exists_grid_chart"] },
    { id: "ALEX", x: 870, y: 40, ref: "lem:alex", word: "Lemma", label: "regions made of cubes", info: "The region bounded by a sphere made of faces of cubes has a bi-Lipschitz chart. Its constant is bounded by the exponential of a power of the size of the region. This lemma is used only in the written proof." },
    { id: "SEL", x: 510, y: 150, ref: "lem:select", word: "Lemma", label: "choice of the spheres", info: "A topological sphere in the source, image of a Euclidean sphere under the inverse, which meets the edges of the grid in few points.", lean: ["DetCofPos.Paper.exists_source_select"] },
    { id: "RING", x: 870, y: 150, ref: "lem:ring", word: "Lemma", label: "charts of the annuli", info: "The region between two nested balls with charts has a chart onto a round annulus.", lean: ["DetCofPos.exists_annulusChart"] },
    { id: "SYS", x: 690, y: 150, ref: "prop:system", word: "Proposition", label: "nested spheres", info: "Nested polyhedral spheres in the source, with compatible charts of the regions between them. The logarithms of the constants grow slowly.", lean: ["DetCofPos.Paper.exists_source_system"] },
    { id: "RT", x: 210, y: 150, ref: "th:rt", word: "Theorem", main: true, label: "reduction", info: "If the extension value is bounded, the quasiconvexity at F gives the equality of W(F) and of the free cell value. The holes are filled by the extensions.", lean: ["DetCofPos.rtFilling"] },
    { id: "FILL", x: 600, y: 270, ref: "th:fill", word: "Theorem", main: true, label: "extension estimate", info: "Every map of the class extends to the ball with a uniform bound on the energy. The proof contracts the nested spheres in the source and a sphere in the target.", lean: ["DetCofPos.corollary_iSup"] },
    { id: "LSC", x: 110, y: 270, ref: "th:lsc", word: "Proposition", main: true, label: "from the cell value to lsc", info: "If W is equal to the free cell value, the energy is sequentially weakly lower semicontinuous. The proof is a blow-up argument.", lean: ["DetCofPos.lsc_of_relB_eq"] },
    { id: "MAIN", x: 310, y: 390, ref: "th:mainBall", word: "Theorem", main: true, label: "lower semicontinuity", info: "Quasiconvexity with test maps in W₀^{1,p} gives sequential weak lower semicontinuity, for p > 3 and 2/s + 1/q < 1. This quasiconvexity is also necessary.", lean: ["DetCofPos.corollary_relB", "DetCofPos.corollary_lsc", "DetCofPos.Paper.lsc_iff"] },
    { id: "EXIST", x: 310, y: 500, ref: "co:existence", word: "Corollary", label: "existence of minimizers", info: "The energy, with a force, has a minimizer for boundary data of finite energy. Every minimizer has a positive determinant almost everywhere.", lean: ["DetCofPos.Paper.exists_minimizer", "DetCofPos.Paper.det_pos_of_minimizer"] },
    { id: "REC", x: 780, y: 390, ref: "prop:recovery", word: "Proposition", label: "approximation in energy", info: "A map is replaced on small cubes by maps with almost minimal energy. The gluing uses the immersion near the boundary of the torus." },
    { id: "RELAX", x: 550, y: 500, ref: "th:relax", word: "Theorem", label: "relaxation", info: "The density of the relaxation is the Dirichlet cell value of W." }
  ];
  var EDGES = [["GAM", "RT"], ["DATA", "RT"], ["INV", "SEL"], ["INV", "FILL"], ["NET", "SYS"], ["ALEX", "NET"], ["RING", "SYS"], ["SEL", "SYS"], ["SYS", "FILL"], ["RT", "MAIN"], ["FILL", "MAIN"], ["LSC", "MAIN"], ["FILL", "REC"], ["MAIN", "EXIST"], ["MAIN", "RELAX"], ["REC", "RELAX"]];
  function figDag() {
    var svg = document.getElementById("fig-dag");
    clear(svg); defs(svg);
    var byId = {};
    NODES.forEach(function (n) { byId[n.id] = n; });
    var W = 172, Hh = 44;
    var edgeEls = [];
    EDGES.forEach(function (e) {
      var a = byId[e[0]], b = byId[e[1]];
      var x1 = a.x, y1 = a.y + Hh / 2, x2 = b.x, y2 = b.y - Hh / 2;
      if (b.y <= a.y) { y1 = a.y; y2 = b.y; x1 = a.x + (b.x > a.x ? W / 2 : -W / 2); x2 = b.x + (b.x > a.x ? -W / 2 : W / 2); }
      var my = (y1 + y2) / 2;
      var p = el("path", { d: "M" + x1 + "," + y1 + " C" + x1 + "," + my + " " + x2 + "," + my + " " + x2 + "," + y2, class: "edge", "marker-end": "url(#arrowMuted" + svg.id + ")" }, svg);
      p.dataset.from = e[0]; p.dataset.to = e[1];
      edgeEls.push(p);
    });
    NODES.forEach(function (n) {
      var g = el("g", { class: "node" + (n.cited ? " cited" : "") + (n.main ? " main" : ""), tabindex: 0, role: "button" }, svg);
      el("rect", { x: n.x - W / 2, y: n.y - Hh / 2, width: W, height: Hh }, g);
      var title = n.ref ? refText(n.ref, n.word) : n.word;
      var t1 = el("text", { x: n.x, y: n.y - 8, style: "font-weight:600" }, g); t1.textContent = title;
      var t2 = el("text", { x: n.x, y: n.y + 10, style: "font-size:10.5px" }, g); t2.textContent = n.label;
      function select() {
        var all = svg.querySelectorAll(".node"); for (var i = 0; i < all.length; i++) all[i].classList.remove("sel");
        g.classList.add("sel");
        edgeEls.forEach(function (p) { p.classList.toggle("hl", p.dataset.from === n.id || p.dataset.to === n.id); });
        var box = document.getElementById("dag-info");
        var html = "<h3>" + (n.ref ? refText(n.ref, n.word) : n.word) + ". " + n.label + "</h3><p>" + n.info + "</p>";
        if (n.ref) html += '<p class="small">' + VP.refLink(n.ref, esc(refText(n.ref, n.word))) + ' in the text.</p>';
        if (n.lean) html += '<p class="small">Lean:</p><p class="lean">' + n.lean.map(function (d) { return "<code>" + esc(d) + "</code>"; }).join("<br>") + "</p>";
if (n.cited) html += '<p class="small">Not formalized in Lean. Proved in the article.</p>';
        box.innerHTML = html;
      }
      g.addEventListener("click", select);
      g.addEventListener("keydown", function (ev) { if (ev.key === "Enter" || ev.key === " ") { ev.preventDefault(); select(); } });
    });
  }

  /* ---------- blocks of the text ---------- */
  function range(id, lab, a, b, st, v) { return '<label>' + lab + '<input type="range" id="' + id + '" min="' + a + '" max="' + b + '" step="' + st + '" value="' + v + '"></label>'; }
  function ctl(h, out) { return '<div class="ifig-ctl">' + h + '</div>' + (out ? '<p class="ifig-out" id="' + out + '"></p>' : ""); }
  var CONTROLS = {
    regime: ctl(range("re-s", "exponent s", 2.1, 30, 0.1, 3) + range("re-q", "exponent q", 0.5, 20, 0.1, 4), "re-readout"),
    contract: ctl(range("co-k", "index k", 0, 8, 1, 1) + range("co-b", "parameter b", 1.05, 1.6, 0.01, 1.2), "co-readout"),
    dag: ''
  };
  var SVG = {
    regime: '<svg id="fig-regime" viewBox="0 0 540 330" role="img" aria-label="The set of admissible exponents in the plane (s, q), for p > 3"></svg>',
    contract: '<svg id="fig-contract" viewBox="0 0 680 330" role="img" aria-label="Nested spheres in the source and their images"></svg>',
    dag: '<svg id="fig-dag" viewBox="0 0 980 540" role="img" aria-label="Dependency graph of the proofs"></svg>'
  };
  function block(id) {
    var f = P.figures[id];
    if (!f || !SVG[id]) return "";
    var wide = id === "dag";
    var fig = '<figure class="ifig" id="ifig-' + id + '"><p class="ifig-k sc">Interactive figure</p>' +
      '<p class="ifig-t">' + f.title + '</p>' + SVG[id] +
      (wide ? '<div class="ifig-info" id="dag-info" aria-live="polite"><p class="small">Select a result.</p></div>' : "") +
      '<figcaption>' + f.caption + '</figcaption></figure>' + (f.note ? '<div class="ifig-note">' + f.note + '</div>' : "");
    return '<div class="blk ifig-blk' + (wide ? " wide" : "") + '" id="fig-' + id + '-blk" data-fig="' + id + '">' +
      '<div class="tx">' + fig + '</div><aside class="mg">' + CONTROLS[id] + '</aside></div>';
  }
  function on(id, f) { var e = document.getElementById(id); if (e) e.addEventListener("input", f); }
  function mount() {
    var draw = { regime: figRegime, contract: figContract, dag: figDag };
    Object.keys(draw).forEach(function (k) { if (document.getElementById("fig-" + k)) draw[k](); });
    ["re-s", "re-q"].forEach(function (i) { on(i, figRegime); });
    ["co-k", "co-b"].forEach(function (i) { on(i, figContract); });
  }
  VP.figures = { block: block, mount: mount };
})();
