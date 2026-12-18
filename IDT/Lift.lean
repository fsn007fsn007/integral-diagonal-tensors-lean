import IDT.Basic

/-!
# Prop. 3.3: the integral tensor lift

If every weighted Lagrange gate `R_ij = (b_i / a_j) * Q_ij` is an integer and
`d (r - 1) ≤ m + r - 2`, then `D_d(a)` restricts to `D_d(b)` over `ℤ`.

Structure (following Section 3.1 of the paper):
1. `moment`: `∑_{z ∈ S ∪ T} τ(z) F(z) = 0` for `deg F ≤ m + r - 2`, from
   `Lagrange.coeff_eq_sum`. Here `1/τ` is `tS` on sources and `tT` on targets.
2. `contraction`: any rational leg factorization `u, v` with `∏_l u_li = -b_i tT_i` and
   `∏_l v_lj = 1/(tS_j a_j)` gives `∑_j a_j ∏_l u_{l,i_l} v_lj L_{i_l}(S_j) = D_d(b)[i]`.
3. `gate_identity`: `U_i V_j L_i(S_j)^d = (b_i/a_j) Q_ij`.
4. `int_split`: floor splitting of `p`-adic valuations (Hermite identity), so that every
   entry `u_li v_lj L_i(S_j)` is an integer.
5. `lift`: assembly.
-/

open Finset Polynomial

namespace IDT

/-! ## 1. The moment identity -/

lemma prod_erase_ite {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M] (x : ι)
    (g : ι → M) : ∏ w ∈ univ.erase x, g w = ∏ w, (if w = x then 1 else g w) := by
  rw [← Finset.prod_erase (f := fun w => if w = x then 1 else g w) univ (a := x) (by simp)]
  refine Finset.prod_congr rfl fun w hw => ?_
  simp [Finset.ne_of_mem_erase hw]

/-- `1 / τ(S_j) = ∏_{w ∈ S ∪ T, w ≠ S_j} (S_j - w)`. -/
def tS {m r : ℕ} (S : Fin m → ℚ) (T : Fin r → ℚ) (j : Fin m) : ℚ :=
  (∏ u ∈ univ.erase j, (S j - S u)) * ∏ k, (S j - T k)

/-- `1 / τ(T_i) = ∏_{w ∈ S ∪ T, w ≠ T_i} (T_i - w)`. -/
def tT {m r : ℕ} (S : Fin m → ℚ) (T : Fin r → ℚ) (i : Fin r) : ℚ :=
  (∏ k ∈ univ.erase i, (T i - T k)) * ∏ u, (T i - S u)

/-- **Moment identity.** On the `m + r` distinct nodes `S ∪ T`,
`∑_z F(z) / ∏_{w ≠ z} (z - w) = 0` whenever `deg F ≤ m + r - 2`. -/
lemma moment {m r : ℕ} (S : Fin m → ℚ) (T : Fin r → ℚ) (hS : Function.Injective S)
    (hT : Function.Injective T) (hST : ∀ i j, T i ≠ S j) (F : ℚ[X])
    (hF : F.natDegree + 2 ≤ m + r) :
    ∑ j, F.eval (S j) / tS S T j + ∑ k, F.eval (T k) / tT S T k = 0 := by
  classical
  set v : Fin m ⊕ Fin r → ℚ := Sum.elim S T with hv
  have hinj : Set.InjOn v ↑(univ : Finset (Fin m ⊕ Fin r)) := by
    intro x _ y _ hxy
    rcases x with x | x <;> rcases y with y | y <;> simp [v] at hxy
    · rw [hS hxy]
    · exact absurd hxy.symm (hST _ _)
    · exact absurd hxy (hST _ _)
    · rw [hT hxy]
  have hcard : (univ : Finset (Fin m ⊕ Fin r)).card = m + r := by simp
  have hdeg : F.degree < ↑(univ : Finset (Fin m ⊕ Fin r)).card := by
    rw [hcard]
    refine lt_of_le_of_lt degree_le_natDegree ?_
    exact_mod_cast (by omega : F.natDegree < m + r)
  have h := Lagrange.coeff_eq_sum hinj hdeg
  rw [hcard, coeff_eq_zero_of_natDegree_lt (by omega)] at h
  rw [Fintype.sum_sum_type] at h
  convert h.symm using 3
  · rename_i j
    rw [prod_erase_ite, Fintype.prod_sum_type, tS, prod_erase_ite]
    simp [v]
  · rename_i k
    rw [prod_erase_ite, Fintype.prod_sum_type, tT, prod_erase_ite]
    simp [v, mul_comm]

lemma tT_ne_zero {m r : ℕ} (S : Fin m → ℚ) (T : Fin r → ℚ)
    (hT : Function.Injective T) (hST : ∀ i j, T i ≠ S j) (i : Fin r) : tT S T i ≠ 0 := by
  unfold tT
  refine mul_ne_zero (prod_ne_zero_iff.2 fun k hk => sub_ne_zero.2 fun h => ?_)
    (prod_ne_zero_iff.2 fun u _ => sub_ne_zero.2 (hST i u))
  exact (Finset.ne_of_mem_erase hk) (hT h).symm

lemma tS_ne_zero {m r : ℕ} (S : Fin m → ℚ) (T : Fin r → ℚ)
    (hS : Function.Injective S) (hST : ∀ i j, T i ≠ S j) (j : Fin m) : tS S T j ≠ 0 := by
  unfold tS
  refine mul_ne_zero (prod_ne_zero_iff.2 fun k hk => sub_ne_zero.2 fun h => ?_)
    (prod_ne_zero_iff.2 fun u _ => sub_ne_zero.2 fun h => hST u j h.symm)
  exact (Finset.ne_of_mem_erase hk) (hS h).symm

/-! ## 2. Contraction -/

lemma eval_basis_T {r : ℕ} (T : Fin r → ℚ) (hT : Function.Injective T) (i k : Fin r) :
    (Lagrange.basis univ T i).eval (T k) = if i = k then 1 else 0 := by
  classical
  split_ifs with h
  · subst h; exact Lagrange.eval_basis_self hT.injOn (mem_univ _)
  · exact Lagrange.eval_basis_of_ne h (mem_univ _)

lemma eval_basis_S {m r : ℕ} (S : Fin m → ℚ) (T : Fin r → ℚ) (i : Fin r) (j : Fin m) :
    (Lagrange.basis univ T i).eval (S j) = ∏ k ∈ univ.erase i, (S j - T k) / (T i - T k) := by
  classical
  rw [Lagrange.basis, eval_prod]
  refine prod_congr rfl fun k _ => ?_
  simp [Lagrange.basisDivisor, div_eq_inv_mul]

/-- **Contraction.** Any rational leg factorization whose row products are
`U_i = -b_i / τ(T_i)` and whose column products are `V_j = τ(S_j) / a_j` restricts
`D_d(a)` to `D_d(b)` over `ℚ`, with legs `A_l[i,j] = u_li v_lj L_i(S_j)`. -/
lemma contraction {d m r : ℕ} (hm : d * (r - 1) + 2 ≤ m + r)
    (S : Fin m → ℚ) (T : Fin r → ℚ) (hS : Function.Injective S) (hT : Function.Injective T)
    (hST : ∀ i j, T i ≠ S j) (a : Fin m → ℤ) (b : Fin r → ℤ) (ha : ∀ j, a j ≠ 0)
    (u : Fin d → Fin r → ℚ) (v : Fin d → Fin m → ℚ)
    (hu : ∀ i, ∏ l, u l i = -(b i : ℚ) * tT S T i)
    (hv : ∀ j, ∏ l, v l j = 1 / (tS S T j * a j)) (i : Fin d → Fin r) :
    ∑ j, (a j : ℚ) * ∏ l, (u l (i l) * v l j * (Lagrange.basis univ T (i l)).eval (S j)) =
      (diagT d b i : ℚ) := by
  classical
  have hTinj : Set.InjOn T ↑(univ : Finset (Fin r)) := hT.injOn
  set F : ℚ[X] := ∏ l, Lagrange.basis univ T (i l) with hFdef
  have hFdeg : F.natDegree + 2 ≤ m + r := by
    refine le_trans (Nat.add_le_add_right (natDegree_prod_le _ _) 2) ?_
    simp only [Lagrange.natDegree_basis hTinj (mem_univ _), card_univ, Fintype.card_fin,
      sum_const, smul_eq_mul]
    simpa using hm
  have hmom := moment S T hS hT hST F hFdeg
  have hL : ∑ j, (a j : ℚ) * ∏ l, (u l (i l) * v l j * (Lagrange.basis univ T (i l)).eval (S j))
      = (∏ l, u l (i l)) * ∑ j, F.eval (S j) / tS S T j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [prod_mul_distrib, prod_mul_distrib, hv, hFdef, eval_prod]
    have := ha j
    field_simp
  rw [hL, eq_neg_of_add_eq_zero_left hmom, diagT]
  push_cast
  rw [mul_neg, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [hFdef, eval_prod]
  simp only [eval_basis_T T hT]
  split_ifs with h
  · subst h
    rw [hu k]
    simp only [↓reduceIte, prod_const_one]
    have := tT_ne_zero S T hT hST k
    field_simp
  · obtain ⟨l, hl⟩ : ∃ l, i l ≠ k := by
      by_contra hc; exact h (funext fun l => not_not.1 fun hl => hc ⟨l, hl⟩)
    have h0 : ∏ l, (if i l = k then (1:ℚ) else 0) = 0 := prod_eq_zero (mem_univ l) (by simp [hl])
    simp [h0]

/-! ## 3. The gate identity -/

/-- `U_i V_j L_i(S_j)^d = (b_i / a_j) Q_ij` with `U_i = -b_i tT_i`, `V_j = 1/(tS_j a_j)`. -/
lemma gate_identity {d m r : ℕ} (hd : 1 ≤ d) (S : Fin m → ℚ) (T : Fin r → ℚ)
    (hS : Function.Injective S) (hT : Function.Injective T) (hST : ∀ i j, T i ≠ S j)
    (a : Fin m → ℤ) (b : Fin r → ℤ) (i : Fin r) (j : Fin m) :
    (-(b i : ℚ) * tT S T i) * (1 / (tS S T j * a j)) *
      ((Lagrange.basis univ T i).eval (S j)) ^ d = ((b i : ℚ) / a j) * gate S T (d - 1) i j := by
  classical
  rw [eval_basis_S, gate]
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  rw [tT, tS, prod_div_distrib, prod_div_distrib,
    ← mul_prod_erase univ (fun u => T i - S u) (mem_univ j),
    ← mul_prod_erase univ (fun k => S j - T k) (mem_univ i)]
  have hA : ∏ k ∈ univ.erase i, (T i - T k) ≠ 0 :=
    prod_ne_zero_iff.2 fun k hk => sub_ne_zero.2 fun h => (ne_of_mem_erase hk) (hT h).symm
  have hD : ∏ u ∈ univ.erase j, (S j - S u) ≠ 0 :=
    prod_ne_zero_iff.2 fun k hk => sub_ne_zero.2 fun h => (ne_of_mem_erase hk) (hS h).symm
  have hC : ∏ k ∈ univ.erase i, (S j - T k) ≠ 0 :=
    prod_ne_zero_iff.2 fun k _ => sub_ne_zero.2 fun h => hST k j h.symm
  have h1 : T i - S j ≠ 0 := sub_ne_zero.2 (hST i j)
  have h2 : S j - T i ≠ 0 := sub_ne_zero.2 (hST i j).symm
  by_cases ha : (a j : ℚ) = 0
  · simp [ha]
  field_simp
  ring

/-! ## 4. Integrality by floor splitting of valuations -/

/-- Hermite's identity for integer floor division: `∑_{l<d} ⌊(X+l)/d⌋ = X`. -/
lemma hermite_range {d : ℕ} (hd : 0 < d) (X : ℤ) :
    ∑ l ∈ range d, (X + l) / (d : ℤ) = X := by
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have step : ∀ Y : ℤ, ∑ l ∈ range d, (Y + 1 + l) / (d : ℤ) =
      ∑ l ∈ range d, (Y + l) / (d : ℤ) + 1 := by
    intro Y
    have h1 := sum_range_succ' (fun l : ℕ => (Y + l) / (d : ℤ)) d
    have h2 := sum_range_succ (fun l : ℕ => (Y + l) / (d : ℤ)) d
    have h3 : (Y + (d : ℤ)) / d = Y / d + 1 := by
      have := Int.add_mul_ediv_right Y 1 hd'; simpa using this
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at h1 h2
    have h4 : ∑ l ∈ range d, (Y + 1 + l) / (d : ℤ) = ∑ l ∈ range d, (Y + (l + 1)) / (d : ℤ) :=
      sum_congr rfl fun l _ => by ring_nf
    rw [h4]; linarith
  induction X using Int.induction_on with
  | zero =>
    simp only [zero_add]
    refine sum_eq_zero fun l hl => Int.ediv_eq_zero_of_lt (by positivity) ?_
    exact_mod_cast mem_range.1 hl
  | succ n ih => rw [step, ih]
  | pred n ih =>
    have := step (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -n by ring, ih] at this
    linarith

lemma hermite {d : ℕ} (hd : 0 < d) (X : ℤ) :
    ∑ l : Fin d, (X + ((l : ℕ) : ℤ)) / (d : ℤ) = X := by
  rw [Fin.sum_univ_eq_sum_range (fun l => (X + l) / (d : ℤ)) d]
  exact hermite_range hd X

lemma floor_small {d : ℕ} (l : Fin d) : ((l : ℕ) : ℤ) / (d : ℤ) = 0 :=
  Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast l.isLt)

lemma padicValRat_num_den (p : ℕ) [Fact p.Prime] (q : ℚ) (hq : q ≠ 0) :
    padicValRat p q = (padicValInt p q.num : ℤ) - padicValInt p (q.den : ℤ) := by
  conv_lhs => rw [← Rat.num_div_den q, show (q.den : ℚ) = ((q.den : ℤ) : ℚ) by simp]
  rw [padicValRat.div (by simpa using hq) (by simp), padicValRat.of_int, padicValRat.of_int]

/-- A rational number with nonnegative valuation at every prime is an integer. -/
lemma rat_int_of_padicValRat_nonneg (q : ℚ)
    (h : ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p q) : ∃ z : ℤ, q = z := by
  refine ⟨q.num, ?_⟩
  by_contra hne
  have hq0 : q ≠ 0 := by rintro rfl; exact hne (by simp)
  have hden : q.den ≠ 1 := fun h1 => hne ((Rat.den_eq_one_iff q).1 h1).symm
  set p := q.den.minFac
  have hp : p.Prime := Nat.minFac_prime hden
  have hpd : p ∣ q.den := Nat.minFac_dvd _
  have hpn : ¬ (p : ℤ) ∣ q.num := by
    intro hdvd
    have : p ∣ q.num.natAbs := Int.natCast_dvd.1 hdvd
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes q.reduced this hpd)
  have hv := h p hp
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat_num_den p q hq0, padicValInt.eq_zero_of_not_dvd hpn] at hv
  have h1 : 1 ≤ padicValInt p (q.den : ℤ) := by
    have := (padicValInt_dvd_iff 1 (q.den : ℤ)).1 (by simpa using Int.natCast_dvd_natCast.2 hpd)
    simpa [q.den_ne_zero] using this
  omega

lemma padicValRat_eq_zero_of_not_mem (q : ℚ) (p : ℕ) (hp : p.Prime)
    (hpq : p ∉ (q.num.natAbs * q.den).primeFactors) : padicValRat p q = 0 := by
  by_cases hq0 : q = 0
  · simp [hq0]
  have : Fact p.Prime := ⟨hp⟩
  have hn : q.num.natAbs ≠ 0 := by simpa using hq0
  rw [Nat.mem_primeFactors] at hpq
  simp only [hp, true_and, ne_eq, mul_eq_zero, hn, q.den_ne_zero, or_self,
    not_false_eq_true, and_true] at hpq
  have h1 : ¬ (p : ℤ) ∣ q.num := fun h => hpq (dvd_mul_of_dvd_left (Int.natCast_dvd.1 h) _)
  have h2 : ¬ (p : ℤ) ∣ (q.den : ℤ) :=
    fun h => hpq (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.1 h) _)
  rw [padicValRat_num_den p q hq0, padicValInt.eq_zero_of_not_dvd h1,
    padicValInt.eq_zero_of_not_dvd h2]
  simp

lemma padicValRat_prod_pow (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (e : ℕ → ℤ)
    (q : ℕ) (hq : q.Prime) :
    (∏ p ∈ P, ((p : ℚ) ^ e p)) ≠ 0 ∧
    padicValRat q (∏ p ∈ P, ((p : ℚ) ^ e p)) = if q ∈ P then e q else 0 := by
  have : Fact q.Prime := ⟨hq⟩
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    have hpa : a.Prime := hP a (mem_insert_self a s)
    obtain ⟨ih1, ih2⟩ := ih hs
    have hne : ((a : ℚ) ^ e a) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hpa.ne_zero)
    rw [prod_insert ha]
    refine ⟨mul_ne_zero hne ih1, ?_⟩
    rw [padicValRat.mul hne ih1, ih2, padicValRat.zpow]
    by_cases hqa : q = a
    · subst hqa
      simp [ha, padicValRat.self hq.one_lt]
    · have : padicValRat q (a : ℚ) = 0 := by
        rw [show (a : ℚ) = ((a : ℤ) : ℚ) by simp, padicValRat.of_int,
          padicValInt.eq_zero_of_not_dvd]
        · simp
        · rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hq hpa]; exact hqa
      have hqa' : q ∈ insert a s ↔ q ∈ s := by simp [hqa]
      simp [hqa', this]

lemma padicValRat_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, f i ≠ 0)
    (p : ℕ) [Fact p.Prime] : padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha,
      padicValRat.mul (hf a (mem_insert_self a s))
        (prod_ne_zero_iff.2 fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

/-- Realize prescribed valuation vectors `e l` (summing to those of `U`) by rational
factors whose product is exactly `U` (the sign goes to the factor `l = 0`). -/
lemma exists_split {d : ℕ} (hd : 0 < d) (U : ℚ) (hU : U ≠ 0) (e : Fin d → ℕ → ℤ)
    (hsum : ∀ p, p.Prime → ∑ l, e l p = padicValRat p U)
    (hsupp : ∀ l p, p.Prime → padicValRat p U = 0 → e l p = 0) :
    ∃ u : Fin d → ℚ, (∀ l, u l ≠ 0) ∧ ∏ l, u l = U ∧
      ∀ l p, p.Prime → padicValRat p (u l) = e l p := by
  classical
  set P := (U.num.natAbs * U.den).primeFactors
  have hP : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  set w : Fin d → ℚ := fun l => ∏ p ∈ P, ((p : ℚ) ^ e l p)
  have hw0 : ∀ l, w l ≠ 0 := fun l => (padicValRat_prod_pow P hP (e l) 2 Nat.prime_two).1
  have hwv : ∀ l p, p.Prime → padicValRat p (w l) = e l p := by
    intro l p hp
    rw [(padicValRat_prod_pow P hP (e l) p hp).2]
    split_ifs with h
    · rfl
    · exact (hsupp l p hp (padicValRat_eq_zero_of_not_mem U p hp h)).symm
  set l0 : Fin d := ⟨0, hd⟩
  have hE : ∏ l ∈ univ.erase l0, w l ≠ 0 := prod_ne_zero_iff.2 fun l _ => hw0 l
  refine ⟨fun l => if l = l0 then U / ∏ l' ∈ univ.erase l0, w l' else w l, ?_, ?_, ?_⟩
  · intro l
    dsimp only
    split_ifs
    · exact div_ne_zero hU hE
    · exact hw0 l
  · rw [← mul_prod_erase univ _ (mem_univ l0)]
    have hc : ∀ l ∈ univ.erase l0,
        (if l = l0 then U / ∏ l' ∈ univ.erase l0, w l' else w l) = w l := fun l hl => by
      simp [ne_of_mem_erase hl]
    rw [prod_congr rfl hc]
    simp only [↓reduceIte]
    exact div_mul_cancel₀ U hE
  · intro l p hp
    have : Fact p.Prime := ⟨hp⟩
    dsimp only
    split_ifs with h
    · subst h
      rw [padicValRat.div hU hE, padicValRat_finset_prod _ _ (fun l _ => hw0 l),
        ← hsum p hp, ← add_sum_erase univ _ (mem_univ l0)]
      rw [sum_congr rfl fun l _ => hwv l p hp]
      ring
    · exact hwv l p hp

/-- **Integral splitting.** If `U_i V_j L_ij^d` are integers (all factors nonzero), the
`U_i`, `V_j` split into `d` rational factors each so that every `u_li v_lj L_ij` is an
integer. -/
lemma int_split {d m r : ℕ} (hd : 0 < d) (U : Fin r → ℚ) (V : Fin m → ℚ)
    (L : Fin r → Fin m → ℚ) (hU : ∀ i, U i ≠ 0) (hV : ∀ j, V j ≠ 0) (hL : ∀ i j, L i j ≠ 0)
    (hR : ∀ i j, ∃ z : ℤ, U i * V j * L i j ^ d = z) :
    ∃ u : Fin d → Fin r → ℚ, ∃ v : Fin d → Fin m → ℚ, (∀ i, ∏ l, u l i = U i) ∧
      (∀ j, ∏ l, v l j = V j) ∧ ∀ l i j, ∃ z : ℤ, u l i * v l j * L i j = z := by
  have hu : ∀ i, ∃ w : Fin d → ℚ, (∀ l, w l ≠ 0) ∧ ∏ l, w l = U i ∧ ∀ l p, p.Prime →
      padicValRat p (w l) = (padicValRat p (U i) + ((l : ℕ) : ℤ)) / (d : ℤ) := fun i =>
    exists_split hd (U i) (hU i) _ (fun p _ => hermite hd _)
      (fun l p _ h0 => by rw [h0, zero_add]; exact floor_small l)
  have hv : ∀ j, ∃ w : Fin d → ℚ, (∀ l, w l ≠ 0) ∧ ∏ l, w l = V j ∧ ∀ l p, p.Prime →
      padicValRat p (w l) = -((-padicValRat p (V j) + ((l : ℕ) : ℤ)) / (d : ℤ)) := fun j =>
    exists_split hd (V j) (hV j) _
      (fun p _ => by rw [sum_neg_distrib, hermite hd, neg_neg])
      (fun l p _ h0 => by rw [h0, neg_zero, zero_add, floor_small l, neg_zero])
  choose u hu0 huprod huval using hu
  choose v hv0 hvprod hvval using hv
  refine ⟨fun l i => u i l, fun l j => v j l, huprod, hvprod, fun l i j => ?_⟩
  apply rat_int_of_padicValRat_nonneg
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz⟩ := hR i j
  have hzv : padicValRat p (U i) + padicValRat p (V j) + d * padicValRat p (L i j) ≥ 0 := by
    have h1 : padicValRat p (U i * V j * L i j ^ d) = padicValInt p z := by
      rw [hz, padicValRat.of_int]
    rw [padicValRat.mul (mul_ne_zero (hU i) (hV j)) (pow_ne_zero _ (hL i j)),
      padicValRat.mul (hU i) (hV j), padicValRat.pow] at h1
    rw [h1]; positivity
  rw [padicValRat.mul (mul_ne_zero (hu0 i l) (hv0 j l)) (hL i j),
    padicValRat.mul (hu0 i l) (hv0 j l), huval i l p hp, hvval j l p hp]
  set X := padicValRat p (U i)
  set Y := padicValRat p (V j)
  set Z := padicValRat p (L i j)
  have hdpos : (0 : ℤ) < d := by exact_mod_cast hd
  have hmono : (-Y + ((l : ℕ) : ℤ) + (-Z) * d) / (d : ℤ) ≤ (X + ((l : ℕ) : ℤ)) / (d : ℤ) :=
    Int.ediv_le_ediv hdpos (by linarith)
  rw [Int.add_mul_ediv_right _ _ hdpos.ne'] at hmono
  linarith

/-! ## 5. Assembly -/

/-- **Prop. 3.3 (integral lift).** If `d (r-1) ≤ m + r - 2` (encoded without truncated
subtraction as `d (r-1) + 2 ≤ m + r`) and every weighted gate `(b_i/a_j) Q_ij` is an
integer, then `D_d(a)` restricts to `D_d(b)` over `ℤ`. -/
theorem lift {d m r : ℕ} (hd : 2 ≤ d) (hm : d * (r - 1) + 2 ≤ m + r)
    (S : Fin m → ℚ) (T : Fin r → ℚ) (hS : Function.Injective S) (hT : Function.Injective T)
    (hST : ∀ i j, T i ≠ S j) (a : Fin m → ℤ) (b : Fin r → ℤ) (ha : ∀ j, a j ≠ 0)
    (hb : ∀ i, b i ≠ 0)
    (hR : ∀ i j, ∃ z : ℤ, ((b i : ℚ) / a j) * gate S T (d - 1) i j = z) :
    Restricts ℤ d m r a b := by
  classical
  set U : Fin r → ℚ := fun i => -(b i : ℚ) * tT S T i
  set V : Fin m → ℚ := fun j => 1 / (tS S T j * a j)
  set L : Fin r → Fin m → ℚ := fun i j => (Lagrange.basis univ T i).eval (S j)
  have hU : ∀ i, U i ≠ 0 := fun i =>
    mul_ne_zero (neg_ne_zero.2 (by exact_mod_cast hb i)) (tT_ne_zero S T hT hST i)
  have hV : ∀ j, V j ≠ 0 := fun j =>
    one_div_ne_zero (mul_ne_zero (tS_ne_zero S T hS hST j) (by exact_mod_cast ha j))
  have hL : ∀ i j, L i j ≠ 0 := by
    intro i j
    simp only [L, eval_basis_S]
    refine prod_ne_zero_iff.2 fun k hk => div_ne_zero (sub_ne_zero.2 fun h => hST k j h.symm)
      (sub_ne_zero.2 fun h => (ne_of_mem_erase hk) (hT h).symm)
  have hR' : ∀ i j, ∃ z : ℤ, U i * V j * L i j ^ d = z := by
    intro i j
    obtain ⟨z, hz⟩ := hR i j
    exact ⟨z, by rw [← hz]; exact gate_identity (by omega) S T hS hT hST a b i j⟩
  obtain ⟨u, v, hu, hv, hint⟩ := int_split (by omega) U V L hU hV hL hR'
  choose A hA using hint
  refine ⟨A, fun i => Int.cast_injective (α := ℚ) ?_⟩
  push_cast
  simp only [← hA]
  exact contraction hm S T hS hT hST a b ha u v hu hv i

end IDT
