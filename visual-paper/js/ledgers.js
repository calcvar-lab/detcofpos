/* Visual Paper — the ledger of the Lean status. */
(function () {
  "use strict";
  const { N, esc, KIND, isRemark, isHyp, abbr, sections, secById, hyps, hypRefs, status, STATUS,
    STATUS_TEXT, mark, fileHref, mdCode, refLink, store } = window.VP;
  const $ = (s, r) => (r || document).querySelector(s);
  const one = (n) => KIND[n.kind].one + " " + n.num;

  /* results of each section, in the order of the text */
  function bySection(filter) {
    const out = [];
    sections.forEach((s) => {
      const ids = s.pieces.filter((p) => p.t === "stmt" && filter(N[p.id])).map((p) => p.id);
      if (ids.length) out.push({ s, ids });
    });
    return out;
  }
  const secHead = (s, span) => `<tr class="grp"><th colspan="${span}" scope="colgroup"><a href="#/s/${encodeURIComponent(s.id)}"><span class="hn">${esc(s.num)}</span>${window.VP.text.unlink(s.title)}</a></th></tr>`;

  /* ------------------------------------------------------------ Lean */
  function buildLean() {
    const v = $("#v-lean");
    /* a statement belongs to the appendices if the number of its section begins with a letter */
    const inAppendix = (n) => /^[A-Z]/.test(secById[n.section].num);
    const summary = (list) => {
      const counts = {};
      list.forEach((n) => { counts[status(n)] = (counts[status(n)] || 0) + 1; });
      return `<ul class="ln-sum">${STATUS.filter((s) => counts[s]).map((s) => `<li>${mark(s)}<span class="ln-n">${counts[s]}</span> ${esc(STATUS_TEXT[s].replace(/^Proved in Lean/, "proved").replace(/^Not formalized/, "not formalized"))}</li>`).join("")}</ul>`;
    };
    const untracked = Object.values(N).filter((n) => !status(n) && !isRemark(n) && !isHyp(n));
    const table = (id, title, intro, filter) => {
      const keep = (n) => !!status(n) && filter(n);
      let rows = "";
      bySection(keep).forEach(({ s, ids }) => {
      rows += secHead(s, 3);
      ids.forEach((id) => {
        const n = N[id], L = n.lean, st = status(n);
        const decls = (L.decls || []).filter((d, i, a) => a.indexOf(d) === i);
        rows += `<tr id="lean-${esc(id)}"><th scope="row">${refLink(id, esc(one(n)))}<span class="hl-nick">${esc(n.nick || "")}</span>${n.external ? '<span class="ext-tag">other paper</span>' : ""}</th>` +
          `<td class="ln-st">${mark(st)} ${esc(STATUS_TEXT[st])}</td>` +
          `<td><details><summary>${decls.length ? "" : "Note"}${decls.slice(0, 2).map((d) => `<code>${esc(d)}</code>`).join(" ")}${decls.length > 2 ? ` <span class="more">and ${decls.length - 2} more</span>` : ""}</summary>` +
          (L.note ? `<p>${mdCode(L.note)}</p>` : "") +
          (decls.length > 2 ? `<p class="decls">${decls.map((d) => `<code>${esc(d)}</code>`).join(" ")}</p>` : "") +
          ((L.files || []).length ? `<p class="files">${L.files.map((f) => `<a href="${fileHref(f)}">${esc(f)}</a>`).join(", ")}</p>` : "") +
          `</details></td></tr>`;
      });
      });
      return `<section class="ln-part" aria-labelledby="${id}"><h2 id="${id}">${title}</h2>${intro}${summary(Object.values(N).filter(keep))}
      <div class="tscroll"><table class="ln" aria-labelledby="${id}"><thead><tr><th scope="col">Result</th><th scope="col">Status</th><th scope="col">Declarations, note and files</th></tr></thead><tbody>${rows}</tbody></table></div></section>`;
    };
    v.innerHTML = `<div class="ledger">
      <header class="lg-h"><p class="sc lg-k">Ledger</p><h1>The Lean 4 formalization</h1>
      <h2 id="ln-scope">What is verified in Lean, and what is not</h2>
      <p>All the theorems of the article are proved in Lean, without admitted statements: the characterization of weak lower semicontinuity (${refLink("th:mainBall", "Theorem 1")}), the relaxation theorem (${refLink("th:relax", "Theorem 2")}), the reduction to an extension estimate (${refLink("th:rt", "Theorem 3")}) and the extension theorem (${refLink("th:fill", "Theorem 4")}). The existence of minimizers (${refLink("co:existence", "Corollary 1")}), the description of the cell value (${refLink("co:envelope", "Corollary 2")}), the relaxation for the strong convergence and with forces (${refLink("co:strong", "Corollary 3")}), the density which is not polyconvex (${refLink("ex:nonpoly", "Example 2")}) and the frame-indifferent density (${refLink("ex:objective", "Example 3")}) are also proved in Lean. The proofs use only the three standard axioms of Lean, <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>. The other numbered statements of Sections 1 to 15 are also proved in Lean, except the remarks.</p>
      <p><strong>Two proofs of ${refLink("prop:chart", "Proposition 6")}.</strong> Under its hypotheses, this proposition gives a polyhedral sphere close to a given topological sphere, and a chart of the region that it bounds, with constant exp(<i>C M<sup>e</sup></i>). The integer <i>M</i> is explicit, and <i>C</i> and <i>e</i> are absolute constants. The proposition has two proofs.</p>
      <table class="two"><thead><tr><td></td><th scope="col">Surface</th><th scope="col">Main steps</th></tr></thead><tbody><tr><th scope="row">Lean</th><td>subdivided Kuhn triangulation</td><td>shear with integral coefficients, removal of cones, cuts by discs</td></tr><tr><th scope="row">Article</th><td>faces of cubes</td><td>approximation theorem of Bing, cuts by discs, then balls glued along a tree</td></tr></tbody></table>
      <p>The proof in the article was chosen because it is easier to read. It does not use the formalization.</p>
      <p><strong>The statements of the appendices are not formalized.</strong> They are used only in the written proof of ${refLink("prop:chart", "Proposition 6")}. An error in one of them could affect this written proof, but none of the theorems verified in Lean.</p>
      <p>${refLink("rem:general", "Remark 3")}, on the equivalence without growth or coercivity, is proved in Lean. ${refLink("rem:approx", "Remark 1")}, on the approximation by diffeomorphisms, ${refLink("rem:partial", "Remark 2")}, on boundary values prescribed on a part of the boundary, ${refLink("rem:loclip", "Remark 4")}, on the local Lipschitz continuity of the cell value without the condition 2/<i>s</i> + 1/<i>q</i> &lt; 1, and ${refLink("rem:sharp", "Remark 5")}, on a map of the class which is constant on a segment, are not formalized.</p>
      <p>The theorems concern densities with the two-sided growth of the article, for 2/<i>s</i> + 1/<i>q</i> &lt; 1. Parts (i) and (ii) of ${refLink("th:mainBall", "Theorem 1")} and ${refLink("co:existence", "Corollary 1")} assume 𝒵<sub><i>p</i></sub><i>W</i> = <i>W</i>. They are a partial answer to Ball's question, and do not answer it in general.</p>
      <p>In the tables below, the note of each row gives the conventions and the main steps. The status comes from <code>lean/REGISTRY.md</code>, and the axioms are checked by <code>lean/scripts/CheckAxioms.lean</code>.</p></header>
      ${table("ln-results", "Results of the article", "", (n) => !inAppendix(n))}
      ${table("ln-aux", "Auxiliary statements of the appendices", `<p class="ln-intro">These statements are used in the written proof of ${refLink("prop:chart", "Proposition 6")}. This proposition is itself proved in Lean by another method.</p>`, inAppendix)}
      ${untracked.length ? `<p class="ln-un">Not in the registry: ${untracked.map((n) => refLink(n.id, esc(one(n)))).join(", ")}.</p>` : ""}</div>`;
  }

  window.VP.ledgers = { buildLean };
})();
