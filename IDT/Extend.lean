import IDT.Main
import IDT.Local

/-!
# Extensions of the main theorem

* `main_general`: the local–global principle for arbitrary integer targets `b` (zeros allowed)
  and any number `r` of targets (including `r = 0, 1`), with nonzero sources `a`.
* `problem82`: `D_4(30,154,273,715)` restricts to `D_4(1,1)` over `ℤ`.
* `m0_eq`, `m0_isLeast`: the threshold `(d-1)(r-1)+1` is exactly the least one.
* `restricts_zloc_iff_general`, `main_general_local`: the `ℤ_(p)` form with arbitrary targets.
-/

open Finset

namespace IDT

/-! ## Diagonal tensors and embeddings of the target index set -/

/-- For `d ≥ 1`, `D_d(b)[i]` is `b (i 0)` when `i` is constant and `0` otherwise. -/
theorem diagT_eq_ite {d r : ℕ} (hd : 0 < d) (b : Fin r → ℤ) (i : Fin d → Fin r) :
    diagT d b i = if i = (fun _ => i ⟨0, hd⟩) then b (i ⟨0, hd⟩) else 0 := by
  unfold diagT
  split_ifs with h
  · rw [Finset.sum_eq_single (i ⟨0, hd⟩)]
    · simp [← h]
    · intro k _ hk
      have : i ≠ fun _ => k := by
        intro he; apply hk; rw [he]
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro k _
    have : i ≠ fun _ => k := by
      intro he; apply h; rw [he]
    simp [this]

/-- `D_d(b)` evaluated along an injective relabelling of the targets. -/
theorem diagT_comp_emb {d r r' : ℕ} (hd : 0 < d) (b : Fin r → ℤ) (e : Fin r' ↪ Fin r)
    (i : Fin d → Fin r') : diagT d b (fun l => e (i l)) = diagT d (fun k => b (e k)) i := by
  rw [diagT_eq_ite hd, diagT_eq_ite hd]
  have : ((fun l => e (i l)) = fun _ => e (i ⟨0, hd⟩)) ↔ i = fun _ => i ⟨0, hd⟩ := by
    constructor
    · intro h; funext l; exact e.injective (congrFun h l)
    · intro h; funext l; rw [congrFun h l]
  simp only [this]

/-- Selecting targets: a restriction to `D_d(b)` over any commutative ring `R` gives one to
`D_d(b ∘ e)`. -/
theorem Restricts.comp_emb {R : Type*} [CommRing R] {d m r r' : ℕ} (hd : 0 < d)
    {a : Fin m → ℤ} {b : Fin r → ℤ} (e : Fin r' ↪ Fin r) (h : Restricts R d m r a b) :
    Restricts R d m r' a (fun k => b (e k)) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun l k j => A l (e k) j, fun i => ?_⟩
  have := hA (fun l => e (i l))
  rw [diagT_comp_emb hd b e i] at this
  exact this

/-- Adding zero targets: if every target outside the range of `e` is `0`, a restriction to
`D_d(b ∘ e)` over any commutative ring `R` gives one to `D_d(b)` (zero rows). -/
theorem Restricts.of_comp_emb {R : Type*} [CommRing R] {d m r r' : ℕ} (hd : 0 < d)
    {a : Fin m → ℤ} {b : Fin r → ℤ} (e : Fin r' ↪ Fin r) (hz : ∀ i, i ∉ Set.range e → b i = 0)
    (h : Restricts R d m r' a (fun k => b (e k))) : Restricts R d m r a b := by
  classical
  obtain ⟨A, hA⟩ := h
  refine ⟨fun l i j => if hi : i ∈ Set.range e then A l (Classical.choose hi) j else 0,
    fun i => ?_⟩
  by_cases hall : ∀ l, i l ∈ Set.range e
  · set i' : Fin d → Fin r' := fun l => Classical.choose (hall l) with hi'
    have hii : (fun l => e (i' l)) = i := by
      funext l; exact Classical.choose_spec (hall l)
    have := hA i'
    rw [← diagT_comp_emb hd b e i', hii] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply Finset.prod_congr rfl
    intro l _
    simp only [hall l, dite_true]
    rfl
  · obtain ⟨l0, hl0⟩ := not_forall.1 hall
    have hL : ∑ j, (a j : R) * ∏ l, (if hi : i l ∈ Set.range e then
        A l (Classical.choose hi) j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [Finset.prod_eq_zero (Finset.mem_univ l0) (by simp only [hl0, dite_false]), mul_zero]
    rw [hL, diagT_eq_ite hd]
    split_ifs with hc
    · have : i ⟨0, hd⟩ = i l0 := by rw [hc]
      rw [this, hz _ hl0, Int.cast_zero]
    · rw [Int.cast_zero]

/-! ## Extending injections -/

/-- An injection `Fin r' ↪ Fin m` extends along `e : Fin r' ↪ Fin r` when `r ≤ m`. -/
theorem exists_emb_extend {r r' m : ℕ} (e : Fin r' ↪ Fin r) (f' : Fin r' ↪ Fin m)
    (hrm : r ≤ m) : ∃ f : Fin r ↪ Fin m, ∀ k, f (e k) = f' k := by
  classical
  have hcard : Fintype.card (↥(Set.range e)ᶜ) ≤ Fintype.card (↥(Set.range f')ᶜ) := by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, Set.card_range_of_injective e.injective,
      Set.card_range_of_injective f'.injective]
    simp only [Fintype.card_fin]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  let φ : Set.range e ↪ Set.range f' :=
    ((Equiv.ofInjective e e.injective).symm.trans (Equiv.ofInjective f' f'.injective)).toEmbedding
  let f : Fin r ↪ Fin m :=
    ((Equiv.Set.sumCompl (Set.range e)).symm.toEmbedding.trans (φ.sumMap g)).trans
      (Equiv.Set.sumCompl (Set.range f')).toEmbedding
  refine ⟨f, fun k => ?_⟩
  have hk : e k ∈ Set.range e := ⟨k, rfl⟩
  have : (Equiv.ofInjective e e.injective).symm ⟨e k, hk⟩ = k := by
    apply (Equiv.ofInjective e e.injective).injective
    simp only [Equiv.apply_symm_apply]
    rfl
  simp only [f, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Equiv.Set.sumCompl_symm_apply_of_mem hk]
  change ((Equiv.ofInjective f' f'.injective ((Equiv.ofInjective e e.injective).symm ⟨e k, hk⟩)
    : Fin m)) = f' k
  rw [this]
  rfl

/-! ## Arbitrary targets -/

/-- The nonzero targets of `b`. -/
def nzSet {r : ℕ} (b : Fin r → ℤ) : Finset (Fin r) := univ.filter fun i => b i ≠ 0

/-- The increasing enumeration of the nonzero targets. -/
def nzEmb {r : ℕ} (b : Fin r → ℤ) : Fin (nzSet b).card ↪ Fin r :=
  ((nzSet b).orderEmbOfFin rfl).toEmbedding

theorem nzEmb_ne {r : ℕ} (b : Fin r → ℤ) (k : Fin (nzSet b).card) : b (nzEmb b k) ≠ 0 :=
  (Finset.mem_filter.1 ((nzSet b).orderEmbOfFin_mem rfl k)).2

theorem eq_zero_of_not_mem_range_nzEmb {r : ℕ} (b : Fin r → ℤ) (i : Fin r)
    (hi : i ∉ Set.range (nzEmb b)) : b i = 0 := by
  by_contra h
  apply hi
  have hmem : i ∈ (nzSet b : Set (Fin r)) := by simp [nzSet, h]
  rw [← Finset.range_orderEmbOfFin (nzSet b) rfl] at hmem
  obtain ⟨k, hk⟩ := hmem
  exact ⟨k, hk⟩

/-- Local matching for `b` gives local matching for its nonzero part. -/
theorem LocalMatch.nzPart {p m r : ℕ} {a : Fin m → ℤ} {b : Fin r → ℤ} (h : LocalMatch p a b) :
    LocalMatch p a (fun k => b (nzEmb b k)) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨(nzEmb b).trans f, fun k n hn => hf (nzEmb b k) n hn⟩

/-- Local matching for the nonzero part of `b` gives local matching for `b` when `r ≤ m`
(zero targets are matched to unused sources; `p ^ k ∣ 0` always holds). -/
theorem LocalMatch.of_nzPart {p m r : ℕ} {a : Fin m → ℤ} {b : Fin r → ℤ} (hrm : r ≤ m)
    (h : LocalMatch p a (fun k => b (nzEmb b k))) : LocalMatch p a b := by
  obtain ⟨f', hf'⟩ := h
  obtain ⟨f, hf⟩ := exists_emb_extend (nzEmb b) f' hrm
  refine ⟨f, fun i k hk => ?_⟩
  by_cases hi : i ∈ Set.range (nzEmb b)
  · obtain ⟨k', rfl⟩ := hi
    rw [hf] at hk
    exact hf' k' k hk
  · rw [eq_zero_of_not_mem_range_nzEmb b i hi]
    exact dvd_zero _

/-- For `d ≥ 3` the size bound `m ≥ (d-1)(r-1)+1` forces `r ≤ m`. -/
theorem le_of_size {d m r : ℕ} (hd : 3 ≤ d) (hm : (d - 1) * (r - 1) + 1 ≤ m) : r ≤ m := by
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · omega
  · have : 2 * (r - 1) ≤ (d - 1) * (r - 1) := Nat.mul_le_mul_right _ (by omega)
    omega

/-- **Main theorem, general targets.** For `d ≥ 3`, `m ≥ (d-1)(r-1)+1` (any `r`, truncated
subtraction) and nonzero source weights, `D_d(a)` restricts to `D_d(b)` over `ℤ` iff the
valuation matching condition holds; the target weights `b` are arbitrary integers. -/
theorem main_general {d m r : ℕ} (hd : 3 ≤ d) (hm : (d - 1) * (r - 1) + 1 ≤ m)
    (a : Fin m → ℤ) (b : Fin r → ℤ) (ha : ∀ j, a j ≠ 0) :
    Restricts ℤ d m r a b ↔ ValCond a b := by
  have hd0 : 0 < d := by omega
  have hr'r : (nzSet b).card ≤ r := by
    have := Finset.card_le_univ (nzSet b); simpa using this
  have hrm : r ≤ m := le_of_size hd hm
  constructor
  · intro h p hp
    exact LocalMatch.of_nzPart hrm
      (necessity (by omega) a _ (nzEmb_ne b) (Restricts.comp_emb hd0 (nzEmb b) h) p hp)
  · intro hv
    apply Restricts.of_comp_emb hd0 (nzEmb b) (eq_zero_of_not_mem_range_nzEmb b)
    rcases Nat.eq_zero_or_pos (nzSet b).card with h0 | hpos
    · exact ⟨fun _ _ _ => 0, fun i => absurd (i ⟨0, hd0⟩).2 (by omega)⟩
    · have hm' : (d - 1) * ((nzSet b).card - 1) + 1 ≤ m := by
        have : (d - 1) * ((nzSet b).card - 1) ≤ (d - 1) * (r - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      exact sufficiency_of_template hd hpos hm' (templateSpec_holds hd hpos hm') a _ ha
        (nzEmb_ne b) (fun p hp => (hv p hp).nzPart)

/-! ## The local ring `ℤ_(p)` with arbitrary targets -/

/-- Lemma 2.3 over `ℤ_(p)` without the nonzero-target hypothesis (needs `r ≤ m`; without it
the statement fails, e.g. for `b = 0` and `r > m`). -/
theorem restricts_zloc_iff_general {d m r : ℕ} (p : ℕ) [Fact p.Prime] (hd : 2 ≤ d)
    (a : Fin m → ℤ) (b : Fin r → ℤ) (hrm : r ≤ m) :
    Restricts (ZLoc p) d m r a b ↔ LocalMatch p a b :=
  ⟨fun h => LocalMatch.of_nzPart hrm ((restricts_zloc_iff p hd a _ (nzEmb_ne b)).1
      (Restricts.comp_emb (by omega) (nzEmb b) h)),
    restricts_zloc_of_localMatch p (by omega) a b⟩

/-- **Local–global principle, packaged** (`d ≥ 3`, `m ≥ (d-1)(r-1)+1`, nonzero sources,
arbitrary integer targets): restriction over `ℤ` ⟺ restriction over every `ℤ_(p)` ⟺ the
valuation matching condition. -/
theorem main_general_local {d m r : ℕ} (hd : 3 ≤ d) (hm : (d - 1) * (r - 1) + 1 ≤ m)
    (a : Fin m → ℤ) (b : Fin r → ℤ) (ha : ∀ j, a j ≠ 0) :
    (Restricts ℤ d m r a b ↔
      ∀ p (hp : p.Prime), have := Fact.mk hp; Restricts (ZLoc p) d m r a b) ∧
    (Restricts ℤ d m r a b ↔ ValCond a b) := by
  refine ⟨⟨fun h p hp => ?_, fun H => (main_general hd hm a b ha).2 fun p hp => ?_⟩,
    main_general hd hm a b ha⟩
  · have := Fact.mk hp
    exact h.map (ZLoc p)
  · have := Fact.mk hp
    exact (restricts_zloc_iff_general p (by omega) a b (le_of_size hd hm)).1 (H p hp)

/-! ## Problem 8.2 -/

/-- Two distinct sources prime to `p` give local matching to the target `(1,1)`. -/
theorem localMatch_one_one {m : ℕ} (a : Fin m → ℤ) (p : ℕ) (i j : Fin m) (hij : i ≠ j)
    (hi : ¬ (p : ℤ) ∣ a i) (hj : ¬ (p : ℤ) ∣ a j) : LocalMatch p a ![1, 1] := by
  have key : ∀ n : ℤ, ¬ (p : ℤ) ∣ n → ∀ k, (p : ℤ) ^ k ∣ n → (p : ℤ) ^ k ∣ 1 := by
    intro n hn k hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp
    · exact absurd (dvd_trans (dvd_pow_self _ (by omega)) hk) hn
  refine ⟨⟨![i, j], fun x y hxy => ?_⟩, fun t k hk => ?_⟩
  · fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  · fin_cases t
    · exact key _ hi k hk
    · exact key _ hj k hk

/-- **Problem 8.2.** `D_4(30, 154, 273, 715)` restricts to `D_4(1, 1)` over `ℤ`. -/
theorem problem82 : Restricts ℤ 4 4 2 ![30, 154, 273, 715] ![1, 1] := by
  refine (main (by norm_num) (le_refl 2) (by norm_num) _ _ ?_ ?_).2 ?_
  · intro j; fin_cases j <;> decide
  · intro i; fin_cases i <;> decide
  intro p hp
  have np : ∀ q : ℕ, q.Prime → q ≠ p → ¬ (p : ℤ) ∣ (q : ℤ) := by
    intro q hq hne h
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).1 (by exact_mod_cast h)).symm
  by_cases h2 : p = 2
  · subst h2; exact localMatch_one_one _ _ 2 3 (by decide) (by decide) (by decide)
  by_cases h3 : p = 3
  · subst h3; exact localMatch_one_one _ _ 1 3 (by decide) (by decide) (by decide)
  by_cases h5 : p = 5
  · subst h5; exact localMatch_one_one _ _ 1 2 (by decide) (by decide) (by decide)
  by_cases h7 : p = 7
  · subst h7; exact localMatch_one_one _ _ 0 3 (by decide) (by decide) (by decide)
  by_cases h11 : p = 11
  · subst h11; exact localMatch_one_one _ _ 0 2 (by decide) (by decide) (by decide)
  by_cases h13 : p = 13
  · subst h13; exact localMatch_one_one _ _ 0 1 (by decide) (by decide) (by decide)
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have n2 := np 2 Nat.prime_two (Ne.symm h2)
  have n3 := np 3 Nat.prime_three (Ne.symm h3)
  have n5 := np 5 Nat.prime_five (Ne.symm h5)
  have n7 := np 7 (by norm_num) (Ne.symm h7)
  have n11 := np 11 (by norm_num) (Ne.symm h11)
  push_cast at n2 n3 n5 n7 n11
  refine localMatch_one_one _ _ 0 1 (by decide) ?_ ?_
  · show ¬ (p : ℤ) ∣ 2 * 3 * 5
    intro h
    rcases hpz.dvd_or_dvd h with h | h
    · rcases hpz.dvd_or_dvd h with h | h
      · exact n2 h
      · exact n3 h
    · exact n5 h
  · show ¬ (p : ℤ) ∣ 2 * 7 * 11
    intro h
    rcases hpz.dvd_or_dvd h with h | h
    · rcases hpz.dvd_or_dvd h with h | h
      · exact n2 h
      · exact n7 h
    · exact n11 h

/-! ## The threshold `m₀ = (d-1)(r-1)+1` is exact -/

/-- **Exact threshold.** For `d ≥ 3`, `r ≥ 2`: the principle holds (arbitrary integer targets,
nonzero sources) for every `m ≥ (d-1)(r-1)+1`, and it fails at `m = (d-1)(r-1)` for some
nonzero `a`, `b`. -/
theorem m0_eq {d r : ℕ} (hd : 3 ≤ d) (hr : 2 ≤ r) :
    (∀ m, (d - 1) * (r - 1) + 1 ≤ m → ∀ (a : Fin m → ℤ) (b : Fin r → ℤ), (∀ j, a j ≠ 0) →
      (Restricts ℤ d m r a b ↔ ValCond a b)) ∧
    (∃ (a : Fin ((d - 1) * (r - 1)) → ℤ) (b : Fin r → ℤ), (∀ j, a j ≠ 0) ∧ (∀ i, b i ≠ 0) ∧
      ValCond a b ∧ ¬ Restricts ℤ d ((d - 1) * (r - 1)) r a b) :=
  ⟨fun _ hm a b ha => main_general hd hm a b ha, main_sharp hd hr⟩

/-- `m₀` is a size from which on the local–global principle holds, for all nonzero sources
and arbitrary integer targets. -/
def GoodFrom (d r m₀ : ℕ) : Prop :=
  ∀ m, m₀ ≤ m → ∀ (a : Fin m → ℤ) (b : Fin r → ℤ), (∀ j, a j ≠ 0) →
    (Restricts ℤ d m r a b ↔ ValCond a b)

/-- **Exact threshold, `IsLeast` form.** `(d-1)(r-1)+1` is the least `m₀` such that the
principle holds for every `m ≥ m₀`. -/
theorem m0_isLeast {d r : ℕ} (hd : 3 ≤ d) (hr : 2 ≤ r) :
    IsLeast {m₀ | GoodFrom d r m₀} ((d - 1) * (r - 1) + 1) := by
  refine ⟨(m0_eq hd hr).1, fun m₀ hgood => ?_⟩
  by_contra hlt
  obtain ⟨a, b, ha, -, hv, hnot⟩ := (m0_eq hd hr).2
  exact hnot ((hgood _ (by omega) a b ha).2 hv)

end IDT
