import IDT.Basic
import IDT.Necessity
import IDT.Lift
import IDT.Templates
import IDT.Glue
import IDT.Sharp
import IDT.Witness

/-!
# Main theorem

Arithmetic Tensor Geometry: A Sharp Local–Global Principle for Integral Restrictions of
Diagonal Tensors.

For `d ≥ 3`, `r ≥ 2`, `m ≥ (d-1)(r-1)+1` and nonzero integer weights, `D_d(a)` restricts to
`D_d(b)` over `ℤ` iff for every prime `p` there is an injection `f` with
`v_p(a (f i)) ≤ v_p(b i)`. The bound on `m` is sharp (`sharp_general`).
-/

namespace IDT

/-- Prop. 3.4 discharges the template hypothesis of the gluing step. -/
theorem templateSpec_holds {d m r : ℕ} (hd : 3 ≤ d) (hr : 1 ≤ r)
    (hm : (d - 1) * (r - 1) + 1 ≤ m) : TemplateSpec d m r := by
  intro p _ α β f hf B
  exact local_template hd hr hm p α β f hf B

/-- **Main theorem** (local–global principle). -/
theorem main {d m r : ℕ} (hd : 3 ≤ d) (hr : 2 ≤ r) (hm : (d - 1) * (r - 1) + 1 ≤ m)
    (a : Fin m → ℤ) (b : Fin r → ℤ) (ha : ∀ j, a j ≠ 0) (hb : ∀ i, b i ≠ 0) :
    Restricts ℤ d m r a b ↔ ValCond a b :=
  ⟨necessity (by omega) a b hb, fun hv =>
    sufficiency_of_template hd (by omega) hm (templateSpec_holds hd (by omega) hm) a b ha hb hv⟩

/-- **Sharpness**: at `m = (d-1)(r-1)` the principle fails. -/
theorem main_sharp {d r : ℕ} (hd : 3 ≤ d) (hr : 2 ≤ r) :
    ∃ (a : Fin ((d - 1) * (r - 1)) → ℤ) (b : Fin r → ℤ), (∀ j, a j ≠ 0) ∧ (∀ i, b i ≠ 0) ∧
      ValCond a b ∧ ¬ Restricts ℤ d ((d - 1) * (r - 1)) r a b :=
  sharp_general hd hr

end IDT
