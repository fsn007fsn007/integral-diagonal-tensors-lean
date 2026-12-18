# Theorem statements and axioms

Verbatim output of `lake env lean IDT/CheckFinal.lean` (Lean 4.38.0-rc1, Mathlib v4.38.0-rc1), recorded in `evidence/checkfinal.log`.

```
@IDT.main : ∀ {d m r : ℕ},
  3 ≤ d →
    2 ≤ r →
      (d - 1) * (r - 1) + 1 ≤ m →
        ∀ (a : Fin m → ℤ) (b : Fin r → ℤ),
          (∀ (j : Fin m), a j ≠ 0) → (∀ (i : Fin r), b i ≠ 0) → (IDT.Restricts ℤ d m r a b ↔ IDT.ValCond a b)
@IDT.main_sharp : ∀ {d r : ℕ},
  3 ≤ d →
    2 ≤ r →
      ∃ a b,
        (∀ (j : Fin ((d - 1) * (r - 1))), a j ≠ 0) ∧
          (∀ (i : Fin r), b i ≠ 0) ∧ IDT.ValCond a b ∧ ¬IDT.Restricts ℤ d ((d - 1) * (r - 1)) r a b
@IDT.main_general : ∀ {d m r : ℕ},
  3 ≤ d →
    (d - 1) * (r - 1) + 1 ≤ m →
      ∀ (a : Fin m → ℤ) (b : Fin r → ℤ), (∀ (j : Fin m), a j ≠ 0) → (IDT.Restricts ℤ d m r a b ↔ IDT.ValCond a b)
@IDT.main_general_local : ∀ {d m r : ℕ},
  3 ≤ d →
    (d - 1) * (r - 1) + 1 ≤ m →
      ∀ (a : Fin m → ℤ) (b : Fin r → ℤ),
        (∀ (j : Fin m), a j ≠ 0) →
          (IDT.Restricts ℤ d m r a b ↔
              ∀ (p : ℕ) (hp : Nat.Prime p),
                have this := ⋯;
                IDT.Restricts (IDT.ZLoc p) d m r a b) ∧
            (IDT.Restricts ℤ d m r a b ↔ IDT.ValCond a b)
@IDT.m0_eq : ∀ {d r : ℕ},
  3 ≤ d →
    2 ≤ r →
      (∀ (m : ℕ),
          (d - 1) * (r - 1) + 1 ≤ m →
            ∀ (a : Fin m → ℤ) (b : Fin r → ℤ),
              (∀ (j : Fin m), a j ≠ 0) → (IDT.Restricts ℤ d m r a b ↔ IDT.ValCond a b)) ∧
        ∃ a b,
          (∀ (j : Fin ((d - 1) * (r - 1))), a j ≠ 0) ∧
            (∀ (i : Fin r), b i ≠ 0) ∧ IDT.ValCond a b ∧ ¬IDT.Restricts ℤ d ((d - 1) * (r - 1)) r a b
@IDT.m0_isLeast : ∀ {d r : ℕ}, 3 ≤ d → 2 ≤ r → IsLeast {m₀ | IDT.GoodFrom d r m₀} ((d - 1) * (r - 1) + 1)
IDT.problem82 : IDT.Restricts ℤ 4 4 2 ![30, 154, 273, 715] ![1, 1]
@IDT.restricts_zloc_iff : ∀ {d m r : ℕ} (p : ℕ) [inst : Fact (Nat.Prime p)],
  2 ≤ d →
    ∀ (a : Fin m → ℤ) (b : Fin r → ℤ),
      (∀ (i : Fin r), b i ≠ 0) → (IDT.Restricts (IDT.ZLoc p) d m r a b ↔ IDT.LocalMatch p a b)
@IDT.restricts_zloc_iff_general : ∀ {d m r : ℕ} (p : ℕ) [inst : Fact (Nat.Prime p)],
  2 ≤ d → ∀ (a : Fin m → ℤ) (b : Fin r → ℤ), r ≤ m → (IDT.Restricts (IDT.ZLoc p) d m r a b ↔ IDT.LocalMatch p a b)
@IDT.valCond_iff_forall_zloc : ∀ {d m r : ℕ},
  2 ≤ d →
    ∀ (a : Fin m → ℤ) (b : Fin r → ℤ),
      (∀ (i : Fin r), b i ≠ 0) →
        (IDT.ValCond a b ↔
          ∀ (p : ℕ) (hp : Nat.Prime p),
            have this := ⋯;
            IDT.Restricts (IDT.ZLoc p) d m r a b)
'IDT.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'IDT.main_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'IDT.main_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'IDT.main_general_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'IDT.m0_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IDT.m0_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound]
'IDT.problem82' depends on axioms: [propext, Classical.choice, Quot.sound]
'IDT.restricts_zloc_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IDT.restricts_zloc_iff_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'IDT.valCond_iff_forall_zloc' depends on axioms: [propext, Classical.choice, Quot.sound]
'IDT.restricts_zloc_of_localMatch' depends on axioms: [propext, Classical.choice, Quot.sound]
'IDT.localMatch_of_restricts_zloc' depends on axioms: [propext, Classical.choice, Quot.sound]
'IDT.sharp_3_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'IDT.Witness.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```
