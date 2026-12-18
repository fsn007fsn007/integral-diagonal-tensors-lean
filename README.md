# Lean formalization: a sharp local–global principle for integral diagonal tensors

Lean 4 formalization accompanying the paper

> F. Alasmari, *Arithmetic Tensor Geometry: A Sharp Local–Global Principle for Integral
> Restrictions of Diagonal Tensors*, version 2 of doi:10.5281/zenodo.24992334, December 2026,
> doi:[10.5281/zenodo.25393045](https://doi.org/10.5281/zenodo.25393045).

Toolchain: Lean `v4.38.0-rc1`, Mathlib `v4.38.0-rc1` (pinned in `lake-manifest.json`).

## Main results

For integer weights `a : Fin m → ℤ`, `b : Fin r → ℤ`, `Restricts R d m r a b` says that the
order-`d` diagonal tensor `D(a)` restricts to `D(b)` over the commutative ring `R`
(`IDT/Basic.lean`). `ValCond a b` is the valuation matching condition: for every prime `p`
there is an injection `f : Fin r ↪ Fin m` with `p^k ∣ a (f i) → p^k ∣ b i` for all `i, k`.
`ZLoc p` is the localization of `ℤ` at the prime ideal `(p)`.

| Lean name | Statement | Paper |
|---|---|---|
| `IDT.main` | `d ≥ 3`, `r ≥ 2`, `m ≥ (d-1)(r-1)+1`, all `a j`, `b i` nonzero: `Restricts ℤ ↔ ValCond` | Thm 1.1 |
| `IDT.main_general` | same with any `r` and arbitrary integer `b` (zeros allowed), `a` nonzero | Thm 1.1 |
| `IDT.main_general_local` | additionally `Restricts ℤ ↔ ∀ p prime, Restricts (ZLoc p)` | Thm 1.1 (i)⇔(ii)⇔(iii) |
| `IDT.restricts_zloc_iff_general` | `d ≥ 2`, `r ≤ m`: `Restricts (ZLoc p) ↔ LocalMatch p` | Lemma 2.3 |
| `IDT.main_sharp` | `d ≥ 3`, `r ≥ 2`: nonzero weights with `ValCond` but no restriction at `m = (d-1)(r-1)` | Thm 1.2 |
| `IDT.m0_isLeast` | `(d-1)(r-1)+1` is the least admissible `m₀` | Cor 1.3 |
| `IDT.problem82` | `D(30,154,273,715)` restricts to `U₂` in order 4 over `ℤ` | Ex 1.5 |
| `IDT.sharp_3_2` | `d = 3`, `a = (2,3)`, `b = (1,6)` | Thm 1.2 |
| `IDT.Witness.witness` | explicit restriction, `d = 3`, `r = 4`, `m = 7`, checked by `decide` | Ex 3.8 |

Exact signatures: `THEOREMS.md`. Every theorem above depends only on the axioms
`propext`, `Classical.choice`, `Quot.sound`. The sources contain no `sorry`, `admit`,
`native_decide` or `axiom` declarations.

## Files

| File | Content |
|---|---|
| `IDT/Basic.lean` | definitions, `Restricts.map`, the `d = 3` sharpness example |
| `IDT/Necessity.lean` | necessity of the valuation condition (Lemma 2.3, necessity half) |
| `IDT/Lift.lean` | integral lift via Lagrange gates (Prop 3.3) |
| `IDT/Templates.lean` | local templates (Prop 3.4) |
| `IDT/Glue.lean` | gluing by prime factorization and the CRT, existence form (Prop 3.6) |
| `IDT/Sharp.lean` | sharpness (Thm 1.2) |
| `IDT/Witness.lean` | explicit witness (Ex 3.8) |
| `IDT/Main.lean` | `main`, `main_sharp` |
| `IDT/Local.lean` | restriction over `ℤ_(p)` (Lemma 2.3) |
| `IDT/Extend.lean` | zero target weights, `main_general_local`, `m0_isLeast`, `problem82` |
| `IDT/Check.lean`, `IDT/CheckFinal.lean` | print signatures and axioms |

## Reproducing

See `REPRODUCE.md`. Short version:

```
lake exe cache get
lake build
lake env lean IDT/CheckFinal.lean
```

## Scope

The formalization concerns existence of restrictions only. It makes no claim about
algorithms, running time, the size of the integers produced, or further properties of the
constructed matrices. The informal proofs in the paper have not been independently refereed.

## Use of AI tools

The research was carried out in conversation with OpenAI GPT-6.2 (chat mode). This Lean
formalization and the manuscript were produced with Claude Code (Anthropic). The author
directed the work and takes full responsibility for the content.

## License

Apache License 2.0 (see `LICENSE`), the same license as Mathlib.
Copyright 2026 Fahad Alasmari.
