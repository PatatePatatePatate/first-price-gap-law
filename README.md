# Revenue loss in first-price auctions with unequal values

How much revenue can a first-price auction lose against the second-highest value when the bidders play an
ε-approximate correlated equilibrium? For two bidders with values v₁ ≥ v₂ and bid grid 1/k, the worst loss is

∫₀^{v₂} min(1, ε(v₁+v₂) / ((v₁−b)(v₂−b))) db, up to an error between −3/k and 2/k.

For fixed v₁ > v₂ this integral is of order ε log(1/ε). The question comes from
[Agrawal](https://arxiv.org/abs/2612.32572).

- [`paper/first-price.pdf`](paper/first-price.pdf): the paper (4 pages)
- [`lean/`](lean): Theorems 1 to 3 and the formulas for the integral, proved in Lean 4 with Mathlib. Theorem 4 is not formalized.
  Check with `lake exe cache get && lake build`.

I used Claude (Anthropic) extensively for the proofs, the programs and the writing.

Gueorgui Maissouradze, December 2026
