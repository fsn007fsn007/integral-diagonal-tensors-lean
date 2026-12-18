import Mathlib

/-!
# Integral restrictions of diagonal tensors

Definitions and statements for
"Arithmetic Tensor Geometry: A Sharp Local–Global Principle for Integral
Restrictions of Diagonal Tensors".
-/

open Finset

namespace IDT

/-- The order-`d` diagonal tensor with weights `b`, as a function of a multi-index. -/
def diagT {r : ℕ} (d : ℕ) (b : Fin r → ℤ) (i : Fin d → Fin r) : ℤ :=
  ∑ k, if i = (fun _ => k) then b k else 0

/-- `D_d(a) → D_d(b)` over the commutative ring `R`: there are matrices
`A l : Fin r → Fin m → R`, one per leg, with
`∑ j, a j * ∏ l, A l (i l) j = D_d(b)[i]` for every multi-index `i`. -/
def Restricts (R : Type*) [CommRing R] (d m r : ℕ) (a : Fin m → ℤ) (b : Fin r → ℤ) : Prop :=
  ∃ A : Fin d → Fin r → Fin m → R, ∀ i : Fin d → Fin r,
    ∑ j, (a j : R) * ∏ l, A l (i l) j = (diagT d b i : R)

/-- The valuation matching condition at a prime `p`: an injection `f` with
`v_p(a (f i)) ≤ v_p(b i)`, phrased with divisibility so that it also covers zero. -/
def LocalMatch (p : ℕ) {m r : ℕ} (a : Fin m → ℤ) (b : Fin r → ℤ) : Prop :=
  ∃ f : Fin r ↪ Fin m, ∀ i k, (p : ℤ) ^ k ∣ a (f i) → (p : ℤ) ^ k ∣ b i

/-- The matching condition at every prime. -/
def ValCond {m r : ℕ} (a : Fin m → ℤ) (b : Fin r → ℤ) : Prop :=
  ∀ p, p.Prime → LocalMatch p a b

/-- An integral restriction gives a restriction over every commutative ring. -/
theorem Restricts.map {d m r : ℕ} {a : Fin m → ℤ} {b : Fin r → ℤ}
    (h : Restricts ℤ d m r a b) (R : Type*) [CommRing R] : Restricts R d m r a b := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun l i j => (A l i j : R), fun i => ?_⟩
  have := congrArg (Int.cast : ℤ → R) (hA i)
  push_cast at this
  exact this

/-- The Lagrange gate `Q_ij = P_j(T_i) * L_i(S_j)^e` (Section 3.1 of the paper), for source nodes `S`
and target nodes `T`: `P_j` is the Lagrange basis on `S`, `L_i` the one on `T`. -/
def gate {m r : ℕ} (S : Fin m → ℚ) (T : Fin r → ℚ) (e : ℕ) (i : Fin r) (j : Fin m) : ℚ :=
  (∏ u ∈ Finset.univ.erase j, (T i - S u) / (S j - S u)) *
    (∏ k ∈ Finset.univ.erase i, (S j - T k) / (T i - T k)) ^ e

/-- In order 3 the diagonal tensor is `b u` at `(u,u,u)` and `0` elsewhere. -/
theorem diagT_three {r : ℕ} (b : Fin r → ℤ) (i : Fin 3 → Fin r) :
    diagT 3 b i = if i 0 = i 1 ∧ i 1 = i 2 then b (i 0) else 0 := by
  unfold diagT
  split_ifs with h
  · rw [Finset.sum_eq_single (i 0)]
    · have : i = fun _ => i 0 := by funext l; fin_cases l <;> simp [h.1, h.2]
      simp [← this]
    · intro k _ hk
      have : i ≠ fun _ => k := by intro he; exact hk (by rw [he])
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro k _
    have : i ≠ fun _ => k := by intro he; apply h; simp [he]
    simp [this]

/-- Coordinate form of an order-3 integral restriction. -/
theorem restricts_three {m r : ℕ} (a : Fin m → ℤ) (b : Fin r → ℤ)
    (A : Fin 3 → Fin r → Fin m → ℤ)
    (h : ∀ u v w : Fin r, ∑ j, a j * (A 0 u j * A 1 v j * A 2 w j) =
      if u = v ∧ v = w then b u else 0) : Restricts ℤ 3 m r a b := by
  refine ⟨A, fun i => ?_⟩
  have := h (i 0) (i 1) (i 2)
  simp only [Int.cast_id, Fin.prod_univ_three, diagT_three]
  exact this

/-! ## Sharpness: the exceptional case `d = 3`, `r = 2`, `m = 2` -/

/-- `a = (2,3)`, `b = (1,6)` satisfy the matching condition at every prime. -/
theorem valCond_23_16 : ValCond ![(2 : ℤ), 3] ![(1 : ℤ), 6] := by
  intro p hp
  -- a nonzero power of `p` does not divide a unit-at-`p` integer
  have key : ∀ (n : ℤ), ¬ (p : ℤ) ∣ n → ∀ k, (p : ℤ) ^ k ∣ n → k = 0 := by
    intro n hn k hk
    by_contra h0
    exact hn (dvd_trans (dvd_pow_self _ h0) hk)
  by_cases h2 : p = 2
  · subst h2
    refine ⟨⟨![1, 0], by decide⟩, ?_⟩
    intro i k hk
    fin_cases i
    · have := key 3 (by decide) k hk; subst this; simp
    · simp at hk ⊢
      exact dvd_trans hk (by decide)
  · by_cases h3 : p = 3
    · subst h3
      refine ⟨⟨![0, 1], by decide⟩, ?_⟩
      intro i k hk
      fin_cases i
      · have := key 2 (by decide) k hk; subst this; simp
      · simp at hk ⊢
        exact dvd_trans hk (by decide)
    · refine ⟨⟨![0, 1], by decide⟩, ?_⟩
      have n2 : ¬ (p : ℤ) ∣ 2 := by
        intro h
        have : p ∣ 2 := by exact_mod_cast h
        exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
      have n3 : ¬ (p : ℤ) ∣ 3 := by
        intro h
        have : p ∣ 3 := by exact_mod_cast h
        exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 this)
      intro i k hk
      fin_cases i
      · have := key 2 n2 k hk; subst this; simp
      · have := key 3 n3 k hk; subst this; simp

/-- ... but `D_3(2,3)` does not restrict to `D_3(1,6)` over `ℤ`. -/
theorem not_restricts_23_16 : ¬ Restricts ℤ 3 2 2 ![2, 3] ![1, 6] := by
  rintro ⟨A, hA⟩
  have e : ∀ u v w : Fin 2, _ := fun u v w => hA ![u, v, w]
  have e000 := e 0 0 0; have e011 := e 0 1 1; have e001 := e 0 0 1
  have e100 := e 1 0 0; have e111 := e 1 1 1; have e101 := e 1 0 1
  simp [diagT, Fin.sum_univ_two, Fin.prod_univ_three, funext_iff, Fin.forall_fin_succ]
    at e000 e011 e001 e100 e111 e101
  -- notation: rows of the first leg are (a,b) and (c,dd); P = a*dd - b*c
  set a := A 0 0 0; set b := A 0 0 1; set c := A 0 1 0; set dd := A 0 1 1
  set P := a * dd - b * c with hPdef
  have h1 : 6 * P * (A 1 0 0 * A 2 0 0) = 3 * dd := by linear_combination 3*dd*e000 - 3*b*e100
  have h2 : 6 * P * (A 1 1 0 * A 2 1 0) = -18 * b := by linear_combination 3*dd*e011 - 3*b*e111
  have h3 : 6 * P * (A 1 0 0 * A 2 1 0) = 0 := by linear_combination 3*dd*e001 - 3*b*e101
  have g1 : 6 * P * (A 1 0 1 * A 2 0 1) = -2 * c := by linear_combination 2*a*e100 - 2*c*e000
  have g2 : 6 * P * (A 1 1 1 * A 2 1 1) = 12 * a := by linear_combination 2*a*e111 - 2*c*e011
  have g3 : 6 * P * (A 1 0 1 * A 2 1 1) = 0 := by linear_combination 2*a*e101 - 2*c*e001
  -- each source contributes a rank-one slice, which forces b*dd = 0 and a*c = 0
  have hbd : 54 * (b * dd) = 0 := by
    linear_combination (6 * P * (A 1 1 0 * A 2 1 0)) * h1 + 3 * dd * h2
      - (6 * P * (A 1 1 0 * A 2 0 0)) * h3
  have hac : 24 * (a * c) = 0 := by
    linear_combination (6 * P * (A 1 1 1 * A 2 1 1)) * g1 - 2 * c * g2
      - (6 * P * (A 1 1 1 * A 2 0 1)) * g3
  have hbd' : b * dd = 0 := by linarith
  have hac' : a * c = 0 := by linarith
  by_cases hP : P = 0
  · rw [hP] at h1 h2 g1 g2
    have hb0 : b = 0 := by linarith
    have ha0 : a = 0 := by linarith
    rw [ha0, hb0] at e000
    simp at e000
  · -- the pure coefficient 1 would be a multiple of 2 or of 3
    rcases mul_eq_zero.1 hbd' with hb0 | hd0
    · rw [hb0] at e000
      generalize a * A 1 0 0 * A 2 0 0 = z at e000
      omega
    · have hc : c ≠ 0 := by
        intro hc; apply hP; rw [hPdef, hc, hd0]; ring
      have ha0 : a = 0 := (mul_eq_zero.1 hac').resolve_right hc
      rw [ha0] at e000
      generalize b * A 1 0 1 * A 2 0 1 = z at e000
      omega

/-- The size condition `m ≥ (d-1)(r-1)+1` cannot be lowered at `d = 3`, `r = 2`:
local matching holds at every prime, but there is no integral restriction. -/
theorem sharp_3_2 :
    ValCond ![(2 : ℤ), 3] ![(1 : ℤ), 6] ∧ ¬ Restricts ℤ 3 2 2 ![2, 3] ![1, 6] :=
  ⟨valCond_23_16, not_restricts_23_16⟩

end IDT
