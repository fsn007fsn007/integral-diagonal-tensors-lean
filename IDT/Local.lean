import IDT.Basic
import IDT.Necessity

/-!
# Restrictions over the local ring `ℤ_(p)` (Lemma 2.3, `lem:local`)

`D_d(a) → D_d(b)` over `ℤ_(p)` iff the valuation matching condition holds at `p`.
-/

open Finset

namespace IDT

instance zloc_isPrime (p : ℕ) [hp : Fact p.Prime] : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).2
    (Nat.prime_iff_prime_int.1 hp.out)

/-- The localization `ℤ_(p)` of `ℤ` at the prime ideal `(p)`. -/
abbrev ZLoc (p : ℕ) [Fact p.Prime] : Type := Localization.AtPrime (Ideal.span {(p : ℤ)})

theorem zloc_mem_primeCompl_iff (p : ℕ) [Fact p.Prime] (s : ℤ) :
    s ∈ (Ideal.span {(p : ℤ)}).primeCompl ↔ ¬ (p : ℤ) ∣ s := by
  show s ∉ Ideal.span {(p : ℤ)} ↔ _
  rw [Ideal.mem_span_singleton]

theorem zloc_algebraMap (p : ℕ) [Fact p.Prime] (x : ℤ) :
    algebraMap ℤ (ZLoc p) x = (x : ZLoc p) := by
  simp

/-- An integer divisible by every power of `p` is zero. -/
theorem eq_zero_of_forall_pow_dvd (p : ℕ) (hp : p.Prime) (y : ℤ)
    (h : ∀ k, (p : ℤ) ^ k ∣ y) : y = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h y.natAbs)
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.lt_pow_self hp.one_lt

/-- If `v_p(x) ≤ v_p(y)` (divisibility form), then `y / x ∈ ℤ_(p)`. -/
theorem zloc_exists_quot (p : ℕ) [hp : Fact p.Prime] (x y : ℤ)
    (h : ∀ k, (p : ℤ) ^ k ∣ x → (p : ℤ) ^ k ∣ y) : ∃ c : ZLoc p, (x : ZLoc p) * c = y := by
  by_cases hx : x = 0
  · have hy : y = 0 := eq_zero_of_forall_pow_dvd p hp.out y fun k => h k (by simp [hx])
    exact ⟨0, by simp [hy]⟩
  obtain ⟨u, hu⟩ := padicValInt_dvd (p := p) x
  have hup : ¬ (p : ℤ) ∣ u := by
    intro hpu
    have : (p : ℤ) ^ (padicValInt p x + 1) ∣ x := by
      rw [pow_succ]; exact (mul_dvd_mul_left _ hpu).trans (dvd_of_eq hu.symm)
    rcases (padicValInt_dvd_iff (padicValInt p x + 1) x).1 this with h0 | h0
    · exact hx h0
    · omega
  obtain ⟨w, hw⟩ := h _ (padicValInt_dvd (p := p) x)
  have hu' : u ∈ (Ideal.span {(p : ℤ)}).primeCompl := (zloc_mem_primeCompl_iff p u).2 hup
  refine ⟨IsLocalization.mk' (ZLoc p) w ⟨u, hu'⟩, ?_⟩
  have hs := IsLocalization.mk'_spec (ZLoc p) w ⟨u, hu'⟩
  simp only [zloc_algebraMap] at hs
  rw [hu, hw]
  push_cast
  rw [← hs]
  ring

/-- **Lemma 2.3, sufficiency.** Coordinate selection along a valuation-monotone injection. -/
theorem restricts_zloc_of_localMatch {d m r : ℕ} (p : ℕ) [Fact p.Prime] (hd : 1 ≤ d)
    (a : Fin m → ℤ) (b : Fin r → ℤ) (h : LocalMatch p a b) : Restricts (ZLoc p) d m r a b := by
  obtain ⟨f, hf⟩ := h
  choose c hc using fun i => zloc_exists_quot p (a (f i)) (b i) (hf i)
  set l0 : Fin d := ⟨0, by omega⟩
  refine ⟨fun l i j => if j = f i then (if l = l0 then c i else 1) else 0, fun i => ?_⟩
  -- pointwise identity in the source index `j`
  have hpt : ∀ j, (a j : ZLoc p) * ∏ l, (if j = f (i l) then (if l = l0 then c (i l) else 1)
      else 0) = ∑ k, if i = (fun _ => k) ∧ j = f k then (b k : ZLoc p) else 0 := by
    intro j
    by_cases hk : ∃ k, i = (fun _ => k) ∧ j = f k
    · obtain ⟨k, rfl, rfl⟩ := hk
      rw [Finset.sum_eq_single k]
      · simp only [and_self, ↓reduceIte]
        rw [Finset.prod_eq_single l0]
        · simp [hc k]
        · intro l _ hl; simp [hl]
        · simp
      · intro k' _ hk'
        have : (fun _ : Fin d => k) ≠ fun _ => k' := by
          intro he; exact hk' (congrFun he l0).symm
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · have : ∃ l, j ≠ f (i l) := by
          rw [← not_forall]; intro hall
          apply hk
          refine ⟨i l0, funext fun l => ?_, hall l0⟩
          exact f.injective ((hall l).symm.trans (hall l0))
        obtain ⟨l, hl⟩ := this
        rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl]), mul_zero]
      · intro k _
        rw [ite_eq_right_iff]
        intro hk'; exact absurd ⟨k, hk'⟩ hk
  simp only [hpt]
  rw [Finset.sum_comm]
  unfold diagT
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  by_cases hik : i = fun _ => k
  · simp [hik]
  · simp [hik]

theorem diagT_smul {d r : ℕ} (s : ℤ) (b : Fin r → ℤ) (i : Fin d → Fin r) :
    diagT d (fun u => s * b u) i = s * diagT d b i := by
  unfold diagT
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

/-- Clearing denominators: a restriction over `ℤ_(p)` gives an integral restriction to
`D_d(s^d b)` for some `s` prime to `p`. -/
theorem exists_integral_of_restricts_zloc {d m r : ℕ} (p : ℕ) [Fact p.Prime]
    (a : Fin m → ℤ) (b : Fin r → ℤ) (h : Restricts (ZLoc p) d m r a b) :
    ∃ s : ℤ, ¬ (p : ℤ) ∣ s ∧ Restricts ℤ d m r a (fun u => s ^ d * b u) := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples (Ideal.span {(p : ℤ)}).primeCompl
    (S := ZLoc p) (Finset.univ : Finset (Fin d × Fin r × Fin m)) (fun t => A t.1 t.2.1 t.2.2)
  have hs' : ∀ l i j, ∃ z : ℤ, (z : ZLoc p) = (s : ℤ) * A l i j := by
    intro l i j
    obtain ⟨z, hz⟩ := hs (l, i, j) (Finset.mem_univ _)
    exact ⟨z, by rw [← zloc_algebraMap, hz, Algebra.smul_def, zloc_algebraMap]⟩
  choose B hB using hs'
  refine ⟨s, (zloc_mem_primeCompl_iff p s).1 s.2, B, fun i => ?_⟩
  have hinj : Function.Injective (Int.cast : ℤ → ZLoc p) := by
    have := IsLocalization.injective (ZLoc p)
      (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {(p : ℤ)}))
    intro x y hxy
    apply this
    simpa [zloc_algebraMap] using hxy
  apply hinj
  simp only [Int.cast_id, diagT_smul]
  push_cast
  simp only [hB]
  rw [← hA i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- **Lemma 2.3, necessity.** -/
theorem localMatch_of_restricts_zloc {d m r : ℕ} (p : ℕ) [hp : Fact p.Prime] (hd : 2 ≤ d)
    (a : Fin m → ℤ) (b : Fin r → ℤ) (hb : ∀ i, b i ≠ 0)
    (h : Restricts (ZLoc p) d m r a b) : LocalMatch p a b := by
  obtain ⟨s, hsp, hZ⟩ := exists_integral_of_restricts_zloc p a b h
  have hs0 : s ≠ 0 := by rintro rfl; exact hsp (dvd_zero _)
  have hb' : ∀ i, s ^ d * b i ≠ 0 := fun i => mul_ne_zero (pow_ne_zero _ hs0) (hb i)
  obtain ⟨f, hf⟩ := necessity hd a _ hb' hZ p hp.out
  refine ⟨f, fun i k hk => ?_⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) (s ^ d) :=
    (((Nat.prime_iff_prime_int.1 hp.out).coprime_iff_not_dvd).2 hsp).pow
  exact hcop.dvd_of_dvd_mul_left (hf i k hk)

/-- **Lemma 2.3.** For `d ≥ 2` and nonzero target weights, `D_d(a) → D_d(b)` over `ℤ_(p)`
iff the valuation matching condition holds at `p`. -/
theorem restricts_zloc_iff {d m r : ℕ} (p : ℕ) [Fact p.Prime] (hd : 2 ≤ d)
    (a : Fin m → ℤ) (b : Fin r → ℤ) (hb : ∀ i, b i ≠ 0) :
    Restricts (ZLoc p) d m r a b ↔ LocalMatch p a b :=
  ⟨localMatch_of_restricts_zloc p hd a b hb, restricts_zloc_of_localMatch p (by omega) a b⟩

/-- The valuation condition is equivalent to restriction over every `ℤ_(p)`. -/
theorem valCond_iff_forall_zloc {d m r : ℕ} (hd : 2 ≤ d) (a : Fin m → ℤ) (b : Fin r → ℤ)
    (hb : ∀ i, b i ≠ 0) :
    ValCond a b ↔ ∀ p (hp : p.Prime), have := Fact.mk hp; Restricts (ZLoc p) d m r a b := by
  constructor
  · intro h p hp
    have := Fact.mk hp
    exact restricts_zloc_of_localMatch p (by omega) a b (h p hp)
  · intro h p hp
    have := Fact.mk hp
    exact localMatch_of_restricts_zloc p hd a b hb (h p hp)

end IDT
