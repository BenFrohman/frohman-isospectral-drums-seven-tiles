# frohman-isospectral-drums-seven-tiles

Non-Convexity of Seven-Tile Cut-and-Paste Isospectral Domains. Author: Benjamin Stanley Frohman (ORCID: 0009-0006-7068-3718)

## Paper vs Lean status

`Frohman.lean` formalises the geometric half of the paper (planar domains as subsets of `ℂ`).

| Paper item | Lean | Status |
|---|---|---|
| Lemma 1 (corner lemma) | `Frohman.corner_lemma` | proved; needs the explicit hypothesis that the vertex is a boundary vertex (the component is a path) |
| Corollary 1 (both halves) | `Frohman.corollary_sum` | proved, same hypothesis |
| Section 4 table arithmetic | `Frohman.certified_corner_bound` | proved |
| Geometric step of Theorem 1 | `Frohman.corner_ge_of_certified_fans` | proved, conditional on the fan data |
| Theorem 1 | not stated | **blocked**: needs the enumeration of the seven pairs, a tile-gluing model, and an intent decision on trivial pairs |

No `sorry`, `admit`, `native_decide` or custom axioms. Build: `lake exe cache get && lake build`.
