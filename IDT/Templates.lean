import IDT.Basic

/-! # Prop. 3.4 local templates (cycle surgery and balanced satellites) -/

namespace IDT

variable {p : ℕ} [hp : Fact p.Prime]

lemma pv_add_of_dvd (a b : ℤ) (k : ℕ) (ha : a ≠ 0) (hlt : padicValInt p a < k)
    (hb : (p : ℤ) ^ k ∣ b) : padicValInt p (a + b) = padicValInt p a := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have hvb : k ≤ padicValInt p b := ((padicValInt_dvd_iff k b).1 hb).resolve_left hb0
  have hab : a + b ≠ 0 := by
    intro h
    have : b = -a := by linarith
    rw [this, show padicValInt p (-a) = padicValInt p a by simp [padicValInt]] at hvb
    omega
  have := padicValRat.add_eq_of_lt (p := p) (q := (a : ℚ)) (r := (b : ℚ))
    (by exact_mod_cast hab) (by exact_mod_cast ha) (by exact_mod_cast hb0)
    (by rw [padicValRat.of_int, padicValRat.of_int]; exact_mod_cast (by omega : padicValInt p a < padicValInt p b))
  rw [← Int.cast_add, padicValRat.of_int, padicValRat.of_int] at this
  exact_mod_cast this

lemma pv_lt_of_abs_lt (n : ℤ) (L : ℕ) (hn : n ≠ 0) (h : |n| < (p : ℤ) ^ L) :
    padicValInt p n < L := by
  have hd : (p : ℤ) ^ padicValInt p n ∣ n := padicValInt_dvd n
  have h1 : (p : ℤ) ^ padicValInt p n ≤ |n| := Int.le_of_dvd (abs_pos.2 hn) ((dvd_abs _ _).2 hd)
  have h2 : (p : ℤ) ^ padicValInt p n < (p : ℤ) ^ L := lt_of_le_of_lt h1 h
  have hp1 : 1 < (p : ℤ) := by exact_mod_cast hp.out.one_lt
  exact (pow_lt_pow_iff_right₀ hp1).1 h2

lemma pv_mul_pow (k : ℕ) (n : ℤ) (hn : n ≠ 0) :
    padicValInt p ((p : ℤ) ^ k * n) = k + padicValInt p n := by
  rw [padicValInt.mul (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)) hn]
  simp [padicValInt]

lemma add_ne_zero_of_dvd (a b : ℤ) (k : ℕ) (ha : a ≠ 0) (hlt : padicValInt p a < k)
    (hb : (p : ℤ) ^ k ∣ b) : a + b ≠ 0 := by
  intro h
  have : a = -b := by linarith
  have h2 : (p : ℤ) ^ k ∣ a := by rw [this]; exact (dvd_neg).2 hb
  have := ((padicValInt_dvd_iff k a).1 h2).resolve_left ha
  omega

/-- difference of two naturals below `p ^ L`, nonzero, has valuation `< L`. -/
lemma pv_natsub_lt (a b L : ℕ) (hab : a ≠ b) (ha : a < p ^ L) (hb : b < p ^ L) :
    padicValInt p ((a : ℤ) - b) < L := by
  apply pv_lt_of_abs_lt _ _ (by omega)
  have e : ((p ^ L : ℕ) : ℤ) = (p : ℤ) ^ L := by push_cast; rfl
  rw [← e, abs_sub_lt_iff]; constructor <;> omega

/-- A layout point: `g + p^K (x + p^J λ)`. -/
def pt (p K J : ℕ) (c : ℕ × ℕ × ℕ) : ℤ := (c.1 : ℤ) + (p : ℤ) ^ K * ((c.2.1 : ℤ) + (p : ℤ) ^ J * c.2.2)

/-- tier of a pair of layout points. -/
def tier (K J : ℕ) (c c' : ℕ × ℕ × ℕ) : ℤ :=
  (if c.1 = c'.1 then (K : ℤ) else 0) + (if c.1 = c'.1 ∧ c.2.1 = c'.2.1 then (J : ℤ) else 0)

lemma pt_sub_ne (K J L : ℕ) (hJ : L ≤ J) (hK : L ≤ K) (c c' : ℕ × ℕ × ℕ) (hc : c ≠ c')
    (h1 : c.1 < p ^ L) (h2 : c.2.1 < p ^ L) (h3 : c.2.2 < p ^ L)
    (h1' : c'.1 < p ^ L) (h2' : c'.2.1 < p ^ L) (h3' : c'.2.2 < p ^ L) :
    pt p K J c - pt p K J c' ≠ 0 ∧
    padicValInt p (pt p K J c - pt p K J c') =
      if c.1 = c'.1 then
        (if c.2.1 = c'.2.1 then K + J + padicValInt p ((c.2.2 : ℤ) - c'.2.2)
          else K + padicValInt p ((c.2.1 : ℤ) - c'.2.1))
      else padicValInt p ((c.1 : ℤ) - c'.1) := by
  obtain ⟨g, x, l⟩ := c
  obtain ⟨g', x', l'⟩ := c'
  simp only at *
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have e : pt p K J (g, x, l) - pt p K J (g', x', l') =
      ((g : ℤ) - g') + (p : ℤ) ^ K * (((x : ℤ) - x') + (p : ℤ) ^ J * ((l : ℤ) - l')) := by
    simp only [pt]; ring
  rw [e]
  by_cases hg : g = g'
  · subst hg
    simp only [sub_self, zero_add, ite_true]
    by_cases hx : x = x'
    · subst hx
      have hl : l ≠ l' := by intro h; exact hc (by rw [h])
      have hl0 : (l : ℤ) - l' ≠ 0 := by omega
      simp only [sub_self, zero_add, ite_true]
      refine ⟨mul_ne_zero (pow_ne_zero _ hp0) (mul_ne_zero (pow_ne_zero _ hp0) hl0), ?_⟩
      rw [pv_mul_pow _ _ (mul_ne_zero (pow_ne_zero _ hp0) hl0), pv_mul_pow _ _ hl0]; ring
    · have hx0 : (x : ℤ) - x' ≠ 0 := by omega
      have hv := pv_natsub_lt (p := p) x x' L hx h2 h2'
      have hin : padicValInt p (((x : ℤ) - x') + (p : ℤ) ^ J * ((l : ℤ) - l')) =
          padicValInt p ((x : ℤ) - x') :=
        pv_add_of_dvd _ _ J hx0 (by omega) (dvd_mul_right _ _)
      have hne : ((x : ℤ) - x') + (p : ℤ) ^ J * ((l : ℤ) - l') ≠ 0 :=
        add_ne_zero_of_dvd _ _ J hx0 (by omega) (dvd_mul_right _ _)
      simp only [hx, ite_false]
      refine ⟨mul_ne_zero (pow_ne_zero _ hp0) hne, ?_⟩
      rw [pv_mul_pow _ _ hne, hin]
  · have hg0 : (g : ℤ) - g' ≠ 0 := by omega
    have hv := pv_natsub_lt (p := p) g g' L hg h1 h1'
    have hin := pv_add_of_dvd (p := p) ((g : ℤ) - g')
      ((p : ℤ) ^ K * (((x : ℤ) - x') + (p : ℤ) ^ J * ((l : ℤ) - l'))) K hg0 (by omega)
      (dvd_mul_right _ _)
    have hne : ((g : ℤ) - g') + (p : ℤ) ^ K * (((x : ℤ) - x') + (p : ℤ) ^ J * ((l : ℤ) - l')) ≠ 0 :=
      add_ne_zero_of_dvd _ _ K hg0 (by omega) (dvd_mul_right _ _)
    simp only [hg, ite_false]
    exact ⟨hne, hin⟩

lemma pt_sub_tier (K J L : ℕ) (hJ : L ≤ J) (hK : L ≤ K) (c c' : ℕ × ℕ × ℕ) (hc : c ≠ c')
    (h1 : c.1 < p ^ L) (h2 : c.2.1 < p ^ L) (h3 : c.2.2 < p ^ L)
    (h1' : c'.1 < p ^ L) (h2' : c'.2.1 < p ^ L) (h3' : c'.2.2 < p ^ L) :
    tier K J c c' ≤ padicValInt p (pt p K J c - pt p K J c') ∧
    (padicValInt p (pt p K J c - pt p K J c') : ℤ) < tier K J c c' + L := by
  obtain ⟨_, hv⟩ := pt_sub_ne (p := p) K J L hJ hK c c' hc h1 h2 h3 h1' h2' h3'
  rw [hv]
  unfold tier
  by_cases hg : c.1 = c'.1
  · by_cases hx : c.2.1 = c'.2.1
    · have hl : c.2.2 ≠ c'.2.2 := by
        intro h; apply hc; ext <;> assumption
      have := pv_natsub_lt (p := p) _ _ L hl h3 h3'
      simp only [hg, hx, ite_true, and_self]; push_cast; omega
    · have := pv_natsub_lt (p := p) _ _ L hx h2 h2'
      simp only [hg, hx, ite_true, ite_false, and_false]; push_cast; omega
  · have := pv_natsub_lt (p := p) _ _ L hg h1 h1'
    simp only [hg, ite_false, false_and]; push_cast; omega

/-! ## Gate valuations as sums of difference valuations -/

lemma pvr_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ a ∈ s, f a ≠ 0) :
    padicValRat p (∏ a ∈ s, f a) = ∑ a ∈ s, padicValRat p (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValRat.mul (h a (by simp)) (Finset.prod_ne_zero_iff.2 fun b hb => h b (by simp [hb])),
      ih fun b hb => h b (by simp [hb])]

/-- Valuation of a nonzero gate as a sum over its difference factors. -/
lemma pv_gate {m r : ℕ} (S : Fin m → ℚ) (T : Fin r → ℚ) (e : ℕ) (he : e ≠ 0) (i : Fin r) (j : Fin m)
    (hS : Function.Injective S) (hT : Function.Injective T) (hQ : gate S T e i j ≠ 0) :
    padicValRat p (gate S T e i j) =
      ∑ u ∈ Finset.univ.erase j, (padicValRat p (T i - S u) - padicValRat p (S j - S u)) +
      e * ∑ k ∈ Finset.univ.erase i, (padicValRat p (S j - T k) - padicValRat p (T i - T k)) := by
  unfold gate at *
  have h1 := left_ne_zero_of_mul hQ
  have h2 : (∏ k ∈ Finset.univ.erase i, (S j - T k) / (T i - T k)) ≠ 0 := by
    intro h; apply hQ; rw [h, zero_pow he, mul_zero]
  rw [padicValRat.mul h1 (pow_ne_zero _ h2), padicValRat.pow, pvr_prod _ _ (Finset.prod_ne_zero_iff.1 h1),
    pvr_prod _ _ (Finset.prod_ne_zero_iff.1 h2)]
  congr 1
  · apply Finset.sum_congr rfl; intro u hu
    have hd : S j - S u ≠ 0 := sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hu) (hS h).symm
    have hn : T i - S u ≠ 0 := by
      intro h0; have := Finset.prod_ne_zero_iff.1 h1 u hu; rw [h0, zero_div] at this; exact this rfl
    rw [padicValRat.div hn hd]
  · congr 1; apply Finset.sum_congr rfl; intro k hk
    have hd : T i - T k ≠ 0 := sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hk) (hT h).symm
    have hn : S j - T k ≠ 0 := by
      intro h0; have := Finset.prod_ne_zero_iff.1 h2 k hk; rw [h0, zero_div] at this; exact this rfl
    rw [padicValRat.div hn hd]

/-- Nonzero gate: all numerator differences are nonzero. -/
lemma gate_ne_zero_num {m r : ℕ} (S : Fin m → ℚ) (T : Fin r → ℚ) (e : ℕ) (he : e ≠ 0) (i : Fin r) (j : Fin m)
    (hQ : gate S T e i j ≠ 0) :
    (∀ u, u ≠ j → T i - S u ≠ 0) ∧ (∀ k, k ≠ i → S j - T k ≠ 0) := by
  unfold gate at hQ
  constructor
  · intro u hu h0; apply hQ
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hu, Finset.mem_univ u⟩) (by rw [h0, zero_div]), zero_mul]
  · intro k hk h0; apply hQ
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) (by rw [h0, zero_div]),
      zero_pow he, mul_zero]

/-- At a coincidence `T i = S j` the gate is `1`. -/
lemma gate_coincide_self {m r : ℕ} (S : Fin m → ℚ) (T : Fin r → ℚ) (e : ℕ) (i : Fin r) (j : Fin m)
    (hS : Function.Injective S) (hT : Function.Injective T) (h : T i = S j) :
    gate S T e i j = 1 := by
  unfold gate
  rw [Finset.prod_eq_one, Finset.prod_eq_one, one_pow, one_mul]
  · intro k hk
    rw [← h]; exact div_self (sub_ne_zero.2 fun h' => (Finset.ne_of_mem_erase hk) (hT h').symm)
  · intro u hu
    rw [h]; exact div_self (sub_ne_zero.2 fun h' => (Finset.ne_of_mem_erase hu) (hS h').symm)

/-- At a coincidence `T i = S j`, the rest of row `i` vanishes. -/
lemma gate_coincide_other {m r : ℕ} (S : Fin m → ℚ) (T : Fin r → ℚ) (e : ℕ) (i : Fin r) (j j' : Fin m)
    (h : T i = S j) (hj : j' ≠ j) : gate S T e i j' = 0 := by
  unfold gate
  rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ j⟩) (by rw [h, sub_self, zero_div]),
    zero_mul]

/-! ## Abstract layouts

A source `u` gets coordinates `c u = (group, anchor position, satellite index)`, and is placed
at `pt (c u) = group + p^K (position + p^J index)`. Target `i` is placed at the image of its
base source `B i` shifted by `t = p^K`, i.e. at coordinates `(group (B i), position (B i) + 1, 0)`.
-/

/-- Closing condition of row `i` of a layout (the cut edge of a cycle): `f i` is the head of the
group of `B i`, every source in this group lies at a position `≤` that of `B i`, and each
anchor position `1 ≤ a ≤ pos (B i)` carries exactly `e` sources per target. -/
def Closing {m r : ℕ} (e : ℕ) (B f : Fin r ↪ Fin m) (c : Fin m → ℕ × ℕ × ℕ) (i : Fin r) : Prop :=
  c (f i) = ((c (B i)).1, 0, 0) ∧ (∀ u, (c u).1 = (c (B i)).1 → (c u).2.1 ≤ (c (B i)).2.1) ∧
    ∀ a, 1 ≤ a → a ≤ (c (B i)).2.1 →
      (Finset.univ.filter fun u => (c u).1 = (c (B i)).1 ∧ (c u).2.1 = a).card =
        e * (Finset.univ.filter fun k => (c (B k)).1 = (c (B i)).1 ∧ (c (B k)).2.1 + 1 = a).card

/-- Abstract layout of the sources for the edges `B i → f i`. Each row is either cardinal
(the target coincides with the source `f i`) or closing. -/
structure Layout {m r : ℕ} (e : ℕ) (B f : Fin r ↪ Fin m) where
  c : Fin m → ℕ × ℕ × ℕ
  inj : Function.Injective c
  lB : ∀ i, (c (B i)).2.2 = 0
  lt_e : ∀ u, (c u).2.2 < e
  l0 : ∀ u, (c u).2.1 = 0 → (c u).2.2 = 0
  pred : ∀ u, 1 ≤ (c u).2.1 → ∃ k, (c (B k)).1 = (c u).1 ∧ (c (B k)).2.1 + 1 = (c u).2.1
  row : ∀ i, c (f i) = ((c (B i)).1, (c (B i)).2.1 + 1, 0) ∨ Closing e B f c i

namespace Layout

variable {m r e : ℕ} {B f : Fin r ↪ Fin m} (Y : Layout e B f)

lemma fiber_zero_le (X : ℕ) :
    ((Finset.univ.filter fun u => (Y.c u).1 = X).filter fun u => (Y.c u).2.1 = 0).card ≤ 1 := by
  apply Finset.card_le_one.2
  intro u hu v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  apply Y.inj
  have h1 := Y.l0 u hu.2; have h2 := Y.l0 v hv.2
  ext <;> simp_all

lemma fiber_succ_le (X a : ℕ) :
    ((Finset.univ.filter fun u => (Y.c u).1 = X).filter fun u => (Y.c u).2.1 = a + 1).card ≤
      e * ((Finset.univ.filter fun k => (Y.c (B k)).1 = X).filter fun k => (Y.c (B k)).2.1 = a).card := by
  set F := ((Finset.univ.filter fun u => (Y.c u).1 = X).filter fun u => (Y.c u).2.1 = a + 1)
  rcases Finset.eq_empty_or_nonempty F with h | ⟨u, hu⟩
  · rw [h]; simp
  have hF : F.card ≤ e := by
    have := Finset.card_le_card_of_injOn (s := F) (fun u => (Y.c u).2.2) (t := Finset.range e)
      (fun u _ => by simpa using Y.lt_e u) (by
        intro u hu v hv huv
        simp only [F, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hu hv
        apply Y.inj
        ext <;> simp_all)
    simpa using this
  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  obtain ⟨k, hk1, hk2⟩ := Y.pred u (by omega)
  have : 1 ≤ ((Finset.univ.filter fun k => (Y.c (B k)).1 = X).filter fun k => (Y.c (B k)).2.1 = a).card :=
    Finset.card_pos.2 ⟨k, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
  nlinarith

/-- Every group `X` has `s_X ≤ e t_X + 1` (deficit `δ_X ≤ 1`). -/
lemma card_group_le (X : ℕ) :
    (Finset.univ.filter fun u => (Y.c u).1 = X).card ≤
      e * (Finset.univ.filter fun k => (Y.c (B k)).1 = X).card + 1 := by
  set R := Finset.univ.sup (fun u => (Y.c u).2.1) + 1
  have hR : ∀ u, (Y.c u).2.1 < R := fun u =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun u => (Y.c u).2.1) (Finset.mem_univ u))
  rw [Finset.card_eq_sum_card_fiberwise (f := fun u => (Y.c u).2.1) (t := Finset.range (R + 1))
    (fun u _ => by simp only [Finset.coe_range, Set.mem_Iio]; have := hR u; omega),
    Finset.sum_range_succ',
    Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun k => (Y.c (B k)).1 = X)
      (f := fun k => (Y.c (B k)).2.1) (t := Finset.range R)
      (fun k _ => by simp only [Finset.coe_range, Set.mem_Iio]; exact hR _),
    Finset.mul_sum]
  have h0 := Y.fiber_zero_le X
  have := Finset.sum_le_sum (s := Finset.range R) fun a _ => Y.fiber_succ_le X a
  omega

lemma closing_x_pos {i : Fin r} (hi : Closing e B f Y.c i) (u : Fin m)
    (hu : (Y.c u).1 = (Y.c (B i)).1) (hne : u ≠ f i) : 1 ≤ (Y.c u).2.1 := by
  by_contra h
  have h0 : (Y.c u).2.1 = 0 := by omega
  apply hne; apply Y.inj
  rw [hi.1]; have := Y.l0 u h0
  ext <;> simp_all

lemma closing_target_lt {i : Fin r} (hi : Closing e B f Y.c i) (k : Fin r)
    (hk : (Y.c (B k)).1 = (Y.c (B i)).1) (hne : k ≠ i) : (Y.c (B k)).2.1 < (Y.c (B i)).2.1 := by
  have h1 := hi.2.1 (B k) hk
  rcases lt_or_eq_of_le h1 with h | h
  · exact h
  exfalso; apply hne; apply B.injective; apply Y.inj
  have := Y.lB k; have := Y.lB i
  ext <;> simp_all

/-- A cycle group `C` has `s_C + e ≥ e t_C + 1` (deficit `δ_C ≤ 1 - e`). -/
lemma card_group_closing {i : Fin r} (hi : Closing e B f Y.c i) :
    e * (Finset.univ.filter fun k => (Y.c (B k)).1 = (Y.c (B i)).1).card + 1 ≤
      (Finset.univ.filter fun u => (Y.c u).1 = (Y.c (B i)).1).card + e := by
  set C := (Y.c (B i)).1
  set k0 := (Y.c (B i)).2.1
  rw [Finset.card_eq_sum_card_fiberwise (f := fun u => (Y.c u).2.1) (t := Finset.range (k0 + 1))
    (fun u hu => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simp only [Finset.coe_range, Set.mem_Iio]; have := hi.2.1 u hu; omega),
    Finset.sum_range_succ',
    Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun k => (Y.c (B k)).1 = C)
      (f := fun k => (Y.c (B k)).2.1) (t := Finset.range (k0 + 1))
      (fun k hk => by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
        simp only [Finset.coe_range, Set.mem_Iio]; have := hi.2.1 (B k) hk; omega),
    Finset.sum_range_succ, mul_add, Finset.mul_sum]
  have hbal : ∀ a ∈ Finset.range k0,
      ((Finset.univ.filter fun u => (Y.c u).1 = C).filter fun u => (Y.c u).2.1 = a + 1).card =
        e * ((Finset.univ.filter fun k => (Y.c (B k)).1 = C).filter fun k => (Y.c (B k)).2.1 = a).card := by
    intro a ha
    have := hi.2.2 (a + 1) (by omega) (by simp at ha; omega)
    simp only [Finset.filter_filter]
    exact this
  rw [Finset.sum_congr rfl hbal]
  have h0 : 1 ≤ ((Finset.univ.filter fun u => (Y.c u).1 = C).filter fun u => (Y.c u).2.1 = 0).card :=
    Finset.card_pos.2 ⟨f i, by simp [hi.1, C]⟩
  have hlast : ((Finset.univ.filter fun k => (Y.c (B k)).1 = C).filter fun k => (Y.c (B k)).2.1 = k0).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    by_contra hab
    rcases eq_or_ne a i with rfl | hai
    · have := Y.closing_target_lt hi b hb.1 (Ne.symm hab); omega
    · have := Y.closing_target_lt hi a ha.1 hai; omega
  nlinarith


/-- Target coordinates: one step after the base source. -/
def tau (i : Fin r) : ℕ × ℕ × ℕ := ((Y.c (B i)).1, (Y.c (B i)).2.1 + 1, 0)

lemma tau_inj : Function.Injective Y.tau := by
  intro i k h
  simp only [tau, Prod.mk.injEq] at h
  apply B.injective; apply Y.inj
  have := Y.lB i; have := Y.lB k
  ext <;> simp_all

/-- valuation of the difference of two layout points -/
noncomputable def V (p K J : ℕ) (a b : ℕ × ℕ × ℕ) : ℤ := padicValInt p (pt p K J a - pt p K J b)

/-- coordinates below `p ^ L` -/
def Bd (p L : ℕ) (a : ℕ × ℕ × ℕ) : Prop := a.1 < p ^ L ∧ a.2.1 < p ^ L ∧ a.2.2 < p ^ L

lemma sum_fiber {α : Type*} (s : Finset α) (φ : α → ℕ) (t : Finset ℕ) (h : ∀ x ∈ s, φ x ∈ t)
    (F : ℕ → ℤ) :
    ∑ x ∈ s, F (φ x) = ∑ a ∈ t, ((s.filter fun x => φ x = a).card : ℤ) * F a := by
  rw [← Finset.sum_fiberwise_of_maps_to h]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const,
    nsmul_eq_mul]

section head
variable {K J L : ℕ} (hJ : L ≤ J) (hK : L ≤ K) (hbc : ∀ u, Bd p L (Y.c u)) (hbt : ∀ k, Bd p L (Y.tau k))
include hJ hK hbc hbt

/-- The head cell of a closing row has valuation exactly `0`. -/
lemma head_sum {i : Fin r} (hi : Closing e B f Y.c i) :
    ∑ u ∈ Finset.univ.erase (f i), (V p K J (Y.tau i) (Y.c u) - V p K J (Y.c (f i)) (Y.c u)) +
      (e : ℤ) * ∑ k ∈ Finset.univ.erase i, (V p K J (Y.c (f i)) (Y.tau k) - V p K J (Y.tau i) (Y.tau k))
      = 0 := by
  set C := (Y.c (B i)).1 with hC
  set k0 := (Y.c (B i)).2.1 with hk0
  let F : ℕ → ℤ := fun a =>
    (padicValInt p (((k0 + 1 : ℕ) : ℤ) - (a : ℤ)) : ℤ) - padicValInt p (((0 : ℕ) : ℤ) - (a : ℤ))
  have hfi : Y.c (f i) = (C, 0, 0) := hi.1
  have hti : Y.tau i = (C, k0 + 1, 0) := rfl
  -- source terms
  have hsrc : ∀ u ∈ Finset.univ.erase (f i),
      V p K J (Y.tau i) (Y.c u) - V p K J (Y.c (f i)) (Y.c u) =
        if (Y.c u).1 = C then F (Y.c u).2.1 else 0 := by
    intro u hu
    have hu' : u ≠ f i := Finset.ne_of_mem_erase hu
    have hxle := hi.2.1 u
    have hx1 := fun hg => Y.closing_x_pos hi u hg hu'
    have n2 : Y.c (f i) ≠ Y.c u := fun h => hu' (Y.inj h).symm
    have hb := hbc u; have hbi := hbt i; have hbf := hbc (f i)
    rw [hti] at hbi ⊢; rw [hfi] at hbf n2 ⊢
    rcases hcu : Y.c u with ⟨gu, xu, lu⟩
    rw [hcu] at hb n2 hxle hx1
    obtain ⟨b1, b2, b3⟩ := hb; obtain ⟨c1, c2, c3⟩ := hbi; obtain ⟨d1, d2, d3⟩ := hbf
    dsimp only at hxle hx1 b1 b2 b3 c1 c2 c3 d1 d2 d3 ⊢
    have n1 : ((C, k0 + 1, 0) : ℕ × ℕ × ℕ) ≠ (gu, xu, lu) := by
      intro h; simp only [Prod.mk.injEq] at h; have := hxle h.1.symm; omega
    rw [V, V, (pt_sub_ne (p := p) K J L hJ hK _ _ n1 c1 c2 c3 b1 b2 b3).2,
      (pt_sub_ne (p := p) K J L hJ hK _ _ n2 d1 d2 d3 b1 b2 b3).2]
    dsimp only
    by_cases hg : gu = C
    · subst hg
      have := hx1 rfl; have := hxle rfl
      split_ifs <;> first | contradiction | omega | (simp only [F]; push_cast; ring)
    · split_ifs <;> first | contradiction | omega | (simp only [F]; push_cast; ring) | simp_all
  -- target terms
  have htgt : ∀ k ∈ Finset.univ.erase i,
      V p K J (Y.c (f i)) (Y.tau k) - V p K J (Y.tau i) (Y.tau k) =
        -(if (Y.c (B k)).1 = C then F ((Y.c (B k)).2.1 + 1) else 0) := by
    intro k hk
    have hk' : k ≠ i := Finset.ne_of_mem_erase hk
    have hlt := fun hg => Y.closing_target_lt hi k hg hk'
    have n2 : Y.tau i ≠ Y.tau k := fun h => hk' (Y.tau_inj h).symm
    have hb := hbt k; have hbi := hbt i; have hbf := hbc (f i)
    have htk : Y.tau k = ((Y.c (B k)).1, (Y.c (B k)).2.1 + 1, 0) := rfl
    rw [hti] at hbi n2 ⊢; rw [hfi] at hbf ⊢; rw [htk] at hb n2 ⊢
    rcases hck : Y.c (B k) with ⟨gk, xk, lk⟩
    rw [hck] at hb n2 hlt
    obtain ⟨b1, b2, b3⟩ := hb; obtain ⟨c1, c2, c3⟩ := hbi; obtain ⟨d1, d2, d3⟩ := hbf
    dsimp only at hlt b1 b2 b3 c1 c2 c3 d1 d2 d3 ⊢
    have n1 : ((C, 0, 0) : ℕ × ℕ × ℕ) ≠ (gk, xk + 1, 0) := by
      intro h; simp only [Prod.mk.injEq] at h; omega
    rw [V, V, (pt_sub_ne (p := p) K J L hJ hK _ _ n1 d1 d2 d3 b1 b2 b3).2,
      (pt_sub_ne (p := p) K J L hJ hK _ _ n2 c1 c2 c3 b1 b2 b3).2]
    dsimp only
    by_cases hg : gk = C
    · subst hg
      have := hlt rfl
      split_ifs <;> first | contradiction | omega | (simp only [F]; push_cast; ring)
    · split_ifs <;> first | contradiction | omega | (simp only [F]; push_cast; ring) | simp_all
  rw [Finset.sum_congr rfl hsrc, Finset.sum_congr rfl htgt, Finset.sum_neg_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter]
  rw [sum_fiber _ (fun u => (Y.c u).2.1) (Finset.Icc 1 k0) (fun u hu => by
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hu
      have := Y.closing_x_pos hi u hu.2 hu.1
      have := hi.2.1 u hu.2
      simp only [Finset.mem_Icc]; omega) F]
  rw [sum_fiber _ (fun k => (Y.c (B k)).2.1 + 1) (Finset.Icc 1 k0) (fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hk
      have := Y.closing_target_lt hi k hk.2 hk.1
      simp only [Finset.mem_Icc]; omega) F]
  have hcount : ∀ a ∈ Finset.Icc 1 k0,
      ((((Finset.univ.erase (f i)).filter fun u => (Y.c u).1 = C).filter
          fun u => (Y.c u).2.1 = a).card : ℤ) * F a =
        (e : ℤ) * (((((Finset.univ.erase i).filter fun k => (Y.c (B k)).1 = C).filter
          fun k => (Y.c (B k)).2.1 + 1 = a).card : ℤ) * F a) := by
    intro a ha
    simp only [Finset.mem_Icc] at ha
    have hbal := hi.2.2 a ha.1 ha.2
    have h1 : (((Finset.univ.erase (f i)).filter fun u => (Y.c u).1 = C).filter
          fun u => (Y.c u).2.1 = a) = Finset.univ.filter fun u => (Y.c u).1 = C ∧ (Y.c u).2.1 = a := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun h => ?_, h1⟩, h2⟩
        rw [h, hfi] at h2; simp at h2; omega
    have h2 : (((Finset.univ.erase i).filter fun k => (Y.c (B k)).1 = C).filter
          fun k => (Y.c (B k)).2.1 + 1 = a) =
          Finset.univ.filter fun k => (Y.c (B k)).1 = C ∧ (Y.c (B k)).2.1 + 1 = a := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun h => ?_, h1⟩, h2⟩
        rw [h] at h2; omega
    rw [h1, h2, hbal]; push_cast; ring
  rw [Finset.sum_congr rfl hcount, ← Finset.mul_sum]; ring

end head

lemma Bd_tau {L : ℕ} (hbc : ∀ u, Bd p L (Y.c u)) (hL : ∀ u, (Y.c u).2.1 + 1 < p ^ L) (k : Fin r) :
    Bd p L (Y.tau k) :=
  ⟨(hbc (B k)).1, hL (B k), lt_of_le_of_lt (Nat.zero_le _) (hbc (B k)).1⟩

section bounds
variable {K J L : ℕ} (hJ : L ≤ J) (hK : L ≤ K) (hbc : ∀ u, Bd p L (Y.c u)) (hbt : ∀ k, Bd p L (Y.tau k))
include hJ hK

lemma V_tier {a b : ℕ × ℕ × ℕ} (hab : a ≠ b) (ha : Bd p L a) (hb : Bd p L b) :
    tier K J a b ≤ V p K J a b ∧ V p K J a b < tier K J a b + L :=
  pt_sub_tier (p := p) K J L hJ hK a b hab ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2

include hbc hbt

/-- A satellite or anchor cell in the group of a closing row: valuation `≥ J - (m + e r) L`. -/
lemma same_sum {i : Fin r} (hi : Closing e B f Y.c i) (j : Fin m) (hj : j ≠ f i)
    (hg : (Y.c j).1 = (Y.c (B i)).1) (hnz : ∀ k, k ≠ i → Y.c j ≠ Y.tau k) :
    (J : ℤ) - (m + e * r) * L ≤
    ∑ u ∈ Finset.univ.erase j, (V p K J (Y.tau i) (Y.c u) - V p K J (Y.c j) (Y.c u)) +
      (e : ℤ) * ∑ k ∈ Finset.univ.erase i, (V p K J (Y.c j) (Y.tau k) - V p K J (Y.tau i) (Y.tau k)) := by
  have ha1 : 1 ≤ (Y.c j).2.1 := Y.closing_x_pos hi j hg hj
  have ha2 : (Y.c j).2.1 ≤ (Y.c (B i)).2.1 := hi.2.1 j hg
  have hsrc : ∀ u ∈ Finset.univ.erase j,
      -((J : ℤ) * (if (Y.c u).1 = (Y.c (B i)).1 ∧ (Y.c u).2.1 = (Y.c j).2.1 then 1 else 0)) - L ≤
        V p K J (Y.tau i) (Y.c u) - V p K J (Y.c j) (Y.c u) := by
    intro u hu
    have hu' : u ≠ j := Finset.ne_of_mem_erase hu
    have hxle := hi.2.1 u
    have n1 : Y.tau i ≠ Y.c u := by
      intro h; have h1 : (Y.c u).1 = (Y.c (B i)).1 := by rw [← h]; rfl
      have h2 : (Y.c u).2.1 = (Y.c (B i)).2.1 + 1 := by rw [← h]; rfl
      have := hxle h1; omega
    have n2 : Y.c j ≠ Y.c u := fun h => hu' (Y.inj h).symm
    have h1 := (V_tier hJ hK n1 (hbt i) (hbc u)).1
    have h2 := (V_tier hJ hK n2 (hbc j) (hbc u)).2
    simp only [tier, tau] at h1 h2 ⊢
    by_cases hgu : (Y.c u).1 = (Y.c (B i)).1
    · have := hxle hgu
      split_ifs at h1 h2 ⊢ <;> omega
    · split_ifs at h1 h2 ⊢ <;> omega
  have htgt : ∀ k ∈ Finset.univ.erase i,
      (J : ℤ) * (if (Y.c (B k)).1 = (Y.c (B i)).1 ∧ (Y.c (B k)).2.1 + 1 = (Y.c j).2.1 then 1 else 0) - L ≤
        V p K J (Y.c j) (Y.tau k) - V p K J (Y.tau i) (Y.tau k) := by
    intro k hk
    have hk' : k ≠ i := Finset.ne_of_mem_erase hk
    have hlt := fun h => Y.closing_target_lt hi k h hk'
    have n2 : Y.tau i ≠ Y.tau k := fun h => hk' (Y.tau_inj h).symm
    have h1 := (V_tier hJ hK (hnz k hk') (hbc j) (hbt k)).1
    have h2 := (V_tier hJ hK n2 (hbt i) (hbt k)).2
    simp only [tier, tau] at h1 h2 ⊢
    by_cases hgk : (Y.c (B k)).1 = (Y.c (B i)).1
    · have := hlt hgk
      split_ifs at h1 h2 ⊢ <;> omega
    · split_ifs at h1 h2 ⊢ <;> omega
  have S1 := Finset.sum_le_sum hsrc
  have S2 := Finset.sum_le_sum htgt
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, smul_eq_mul] at S1 S2
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [nsmul_eq_mul] at S1 S2
  have c1 : ((Finset.univ.erase j).filter fun u =>
      (Y.c u).1 = (Y.c (B i)).1 ∧ (Y.c u).2.1 = (Y.c j).2.1).card + 1 =
      (Finset.univ.filter fun u => (Y.c u).1 = (Y.c (B i)).1 ∧ (Y.c u).2.1 = (Y.c j).2.1).card := by
    rw [Finset.filter_erase, Finset.card_erase_of_mem (by simp [hg])]
    have : 0 < (Finset.univ.filter fun u =>
        (Y.c u).1 = (Y.c (B i)).1 ∧ (Y.c u).2.1 = (Y.c j).2.1).card :=
      Finset.card_pos.2 ⟨j, by simp [hg]⟩
    omega
  have c2 : ((Finset.univ.erase i).filter fun k =>
      (Y.c (B k)).1 = (Y.c (B i)).1 ∧ (Y.c (B k)).2.1 + 1 = (Y.c j).2.1) =
      (Finset.univ.filter fun k => (Y.c (B k)).1 = (Y.c (B i)).1 ∧ (Y.c (B k)).2.1 + 1 = (Y.c j).2.1) := by
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]; intro _; omega
  have hbal := hi.2.2 (Y.c j).2.1 ha1 ha2
  rw [c2] at S2
  have hkey : (e : ℤ) * ((J : ℤ) * ((Finset.univ.filter fun k =>
      (Y.c (B k)).1 = (Y.c (B i)).1 ∧ (Y.c (B k)).2.1 + 1 = (Y.c j).2.1).card : ℤ)) =
      J * (((Finset.univ.erase j).filter fun u =>
      (Y.c u).1 = (Y.c (B i)).1 ∧ (Y.c u).2.1 = (Y.c j).2.1).card : ℤ) + J := by
    have : (((Finset.univ.erase j).filter fun u =>
      (Y.c u).1 = (Y.c (B i)).1 ∧ (Y.c u).2.1 = (Y.c j).2.1).card : ℤ) + 1 =
        e * ((Finset.univ.filter fun k =>
          (Y.c (B k)).1 = (Y.c (B i)).1 ∧ (Y.c (B k)).2.1 + 1 = (Y.c j).2.1).card : ℤ) := by
      exact_mod_cast c1.trans hbal
    linear_combination (J : ℤ) * this.symm
  have cj : ((Finset.univ.erase j).card : ℤ) ≤ m := by
    have : (Finset.univ.erase j).card ≤ m := by simp
    exact_mod_cast this
  have ci : ((Finset.univ.erase i).card : ℤ) ≤ r := by
    have : (Finset.univ.erase i).card ≤ r := by simp
    exact_mod_cast this
  have hL0 : (0 : ℤ) ≤ L := by positivity
  have he0 : (0 : ℤ) ≤ e := by positivity
  have S2e := mul_le_mul_of_nonneg_left S2 he0
  nlinarith [mul_le_mul_of_nonneg_right cj hL0, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ci hL0) he0]

/-- A cell in a different group than the closing row: valuation `≥ K - (m + e r)(J + L)`. -/
lemma cross_sum {i : Fin r} (hi : Closing e B f Y.c i) (j : Fin m)
    (hg : (Y.c j).1 ≠ (Y.c (B i)).1) (hnz : ∀ k, k ≠ i → Y.c j ≠ Y.tau k) :
    (K : ℤ) - (m + e * r) * (J + L) ≤
    ∑ u ∈ Finset.univ.erase j, (V p K J (Y.tau i) (Y.c u) - V p K J (Y.c j) (Y.c u)) +
      (e : ℤ) * ∑ k ∈ Finset.univ.erase i, (V p K J (Y.c j) (Y.tau k) - V p K J (Y.tau i) (Y.tau k)) := by
  have hsrc : ∀ u ∈ Finset.univ.erase j,
      (K : ℤ) * (if (Y.c u).1 = (Y.c (B i)).1 then 1 else 0) -
        K * (if (Y.c u).1 = (Y.c j).1 then 1 else 0) - (J + L) ≤
        V p K J (Y.tau i) (Y.c u) - V p K J (Y.c j) (Y.c u) := by
    intro u hu
    have hu' : u ≠ j := Finset.ne_of_mem_erase hu
    have hxle := hi.2.1 u
    have n1 : Y.tau i ≠ Y.c u := by
      intro h; have h1 : (Y.c u).1 = (Y.c (B i)).1 := by rw [← h]; rfl
      have h2 : (Y.c u).2.1 = (Y.c (B i)).2.1 + 1 := by rw [← h]; rfl
      have := hxle h1; omega
    have n2 : Y.c j ≠ Y.c u := fun h => hu' (Y.inj h).symm
    have h1 := (V_tier hJ hK n1 (hbt i) (hbc u)).1
    have h2 := (V_tier hJ hK n2 (hbc j) (hbc u)).2
    simp only [tier, tau] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> omega
  have htgt : ∀ k ∈ Finset.univ.erase i,
      (K : ℤ) * (if (Y.c (B k)).1 = (Y.c j).1 then 1 else 0) -
        K * (if (Y.c (B k)).1 = (Y.c (B i)).1 then 1 else 0) - (J + L) ≤
        V p K J (Y.c j) (Y.tau k) - V p K J (Y.tau i) (Y.tau k) := by
    intro k hk
    have hk' : k ≠ i := Finset.ne_of_mem_erase hk
    have n2 : Y.tau i ≠ Y.tau k := fun h => hk' (Y.tau_inj h).symm
    have h1 := (V_tier hJ hK (hnz k hk') (hbc j) (hbt k)).1
    have h2 := (V_tier hJ hK n2 (hbt i) (hbt k)).2
    simp only [tier, tau] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> omega
  have S1 := Finset.sum_le_sum hsrc
  have S2 := Finset.sum_le_sum htgt
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, nsmul_eq_mul] at S1 S2
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  -- counting
  have hC := Y.card_group_closing hi
  have hD := Y.card_group_le (Y.c j).1
  have c1 : ((Finset.univ.erase j).filter fun u => (Y.c u).1 = (Y.c (B i)).1) =
      Finset.univ.filter fun u => (Y.c u).1 = (Y.c (B i)).1 := by
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hg
  have c2 : ((Finset.univ.erase j).filter fun u => (Y.c u).1 = (Y.c j).1).card + 1 =
      (Finset.univ.filter fun u => (Y.c u).1 = (Y.c j).1).card := by
    rw [Finset.filter_erase, Finset.card_erase_of_mem (by simp)]
    have : 0 < (Finset.univ.filter fun u => (Y.c u).1 = (Y.c j).1).card :=
      Finset.card_pos.2 ⟨j, by simp⟩
    omega
  have c3 : ((Finset.univ.erase i).filter fun k => (Y.c (B k)).1 = (Y.c j).1) =
      Finset.univ.filter fun k => (Y.c (B k)).1 = (Y.c j).1 := by
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h => hg h.symm
  have c4 : ((Finset.univ.erase i).filter fun k => (Y.c (B k)).1 = (Y.c (B i)).1).card + 1 =
      (Finset.univ.filter fun k => (Y.c (B k)).1 = (Y.c (B i)).1).card := by
    rw [Finset.filter_erase, Finset.card_erase_of_mem (by simp)]
    have : 0 < (Finset.univ.filter fun k => (Y.c (B k)).1 = (Y.c (B i)).1).card :=
      Finset.card_pos.2 ⟨i, by simp⟩
    omega
  rw [c1] at S1; rw [c3] at S2
  set sC := (Finset.univ.filter fun u => (Y.c u).1 = (Y.c (B i)).1).card
  set sD := (Finset.univ.filter fun u => (Y.c u).1 = (Y.c j).1).card
  set tC := (Finset.univ.filter fun k => (Y.c (B k)).1 = (Y.c (B i)).1).card
  set tD := (Finset.univ.filter fun k => (Y.c (B k)).1 = (Y.c j).1).card
  set sD' := ((Finset.univ.erase j).filter fun u => (Y.c u).1 = (Y.c j).1).card
  set tC' := ((Finset.univ.erase i).filter fun k => (Y.c (B k)).1 = (Y.c (B i)).1).card
  have key : (1 : ℤ) ≤ (sC : ℤ) - sD' + e * ((tD : ℤ) - tC') := by
    have hC' : (e : ℤ) * tC + 1 ≤ sC + e := by exact_mod_cast hC
    have hD' : (sD : ℤ) ≤ e * tD + 1 := by exact_mod_cast hD
    have c2' : (sD' : ℤ) + 1 = sD := by exact_mod_cast c2
    have c4' : (tC' : ℤ) + 1 = tC := by exact_mod_cast c4
    nlinarith
  have cj : ((Finset.univ.erase j).card : ℤ) ≤ m := by
    have : (Finset.univ.erase j).card ≤ m := by simp
    exact_mod_cast this
  have ci : ((Finset.univ.erase i).card : ℤ) ≤ r := by
    have : (Finset.univ.erase i).card ≤ r := by simp
    exact_mod_cast this
  have hJL : (0 : ℤ) ≤ J + L := by positivity
  have he0 : (0 : ℤ) ≤ e := by positivity
  have hK0 : (0 : ℤ) ≤ K := by positivity
  have S2e := mul_le_mul_of_nonneg_left S2 he0
  have kk := mul_le_mul_of_nonneg_left key hK0
  nlinarith [mul_le_mul_of_nonneg_right cj hJL, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ci hJL) he0]

end bounds


omit hp in
lemma pvr_sub_pt (K J : ℕ) (a b : ℕ × ℕ × ℕ) :
    padicValRat p ((pt p K J a : ℚ) - pt p K J b) = V p K J a b := by
  rw [← Int.cast_sub, padicValRat.of_int]; rfl

omit hp in
lemma pt_tau (K J : ℕ) (i : Fin r) : pt p K J (Y.tau i) = pt p K J (Y.c (B i)) + (p : ℤ) ^ K := by
  have h := Y.lB i
  simp only [pt, tau, h]; push_cast; ring

/-- **Abstract template theorem.** A layout yields an integral template: sources
`S u = pt (c u)`, shift `t = p ^ K`, targets `S (B i) + t`; every nonzero gate has valuation
`≥ 0` on the matched column `f i` and `≥ H` elsewhere. -/
theorem template (he : e ≠ 0) (H : ℕ) : ∃ K J : ℕ,
    Function.Injective (fun u => pt p K J (Y.c u)) ∧
    Function.Injective (fun i => pt p K J (Y.c (B i)) + (p : ℤ) ^ K) ∧
    ∀ i j, gate (fun u => (pt p K J (Y.c u) : ℚ)) (fun i => ((pt p K J (Y.c (B i)) : ℚ) + (((p : ℤ) ^ K : ℤ) : ℚ))) e i j = 0 ∨
      ((j = f i → 0 ≤ padicValRat p (gate (fun u => (pt p K J (Y.c u) : ℚ))
          (fun i => ((pt p K J (Y.c (B i)) : ℚ) + (((p : ℤ) ^ K : ℤ) : ℚ))) e i j)) ∧
       (j ≠ f i → (H : ℤ) ≤ padicValRat p (gate (fun u => (pt p K J (Y.c u) : ℚ))
          (fun i => ((pt p K J (Y.c (B i)) : ℚ) + (((p : ℤ) ^ K : ℤ) : ℚ))) e i j))) := by
  -- scales
  set L := Finset.univ.sup (fun u => (Y.c u).1 + (Y.c u).2.1 + (Y.c u).2.2) + 2 with hLdef
  have hp2 : 2 ≤ p := hp.out.two_le
  have hLp : L < p ^ L := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp2 L)
  have hle : ∀ u, (Y.c u).1 + (Y.c u).2.1 + (Y.c u).2.2 + 2 ≤ L := fun u =>
    Nat.add_le_add_right (Finset.le_sup (f := fun u => (Y.c u).1 + (Y.c u).2.1 + (Y.c u).2.2)
      (Finset.mem_univ u)) 2
  have hbc : ∀ u, Bd p L (Y.c u) := fun u => by
    have := hle u; refine ⟨?_, ?_, ?_⟩ <;> omega
  have hbt : ∀ k, Bd p L (Y.tau k) :=
    Y.Bd_tau hbc (fun u => by have := hle u; omega)
  obtain ⟨J, hJdef⟩ : ∃ J, J = H + (m + e * r) * L + L + 1 := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K, K = H + (m + e * r) * (J + L) + L + 1 := ⟨_, rfl⟩
  have hJ : L ≤ J := by omega
  have hK : L ≤ K := by omega
  refine ⟨K, J, ?_, ?_, ?_⟩
  · intro u v h
    by_contra hne
    exact (pt_sub_ne (p := p) K J L hJ hK _ _ (fun h' => hne (Y.inj h')) (hbc u).1 (hbc u).2.1
      (hbc u).2.2 (hbc v).1 (hbc v).2.1 (hbc v).2.2).1 (sub_eq_zero.2 h)
  · intro i k h
    simp only at h
    rw [← pt_tau, ← pt_tau] at h
    by_contra hne
    exact (pt_sub_ne (p := p) K J L hJ hK _ _ (fun h' => hne (Y.tau_inj h')) (hbt i).1 (hbt i).2.1
      (hbt i).2.2 (hbt k).1 (hbt k).2.1 (hbt k).2.2).1 (sub_eq_zero.2 h)
  intro i j
  have hT : (fun i => ((pt p K J (Y.c (B i)) : ℚ) + (((p : ℤ) ^ K : ℤ) : ℚ))) =
      fun i => (pt p K J (Y.tau i) : ℚ) := by
    funext i; rw [pt_tau]; push_cast; ring
  rw [hT]
  have hS : Function.Injective (fun u => (pt p K J (Y.c u) : ℚ)) := by
    intro u v h
    simp only at h
    by_contra hne
    exact (pt_sub_ne (p := p) K J L hJ hK _ _ (fun h' => hne (Y.inj h')) (hbc u).1 (hbc u).2.1
      (hbc u).2.2 (hbc v).1 (hbc v).2.1 (hbc v).2.2).1 (sub_eq_zero.2 (Int.cast_injective h))
  have hTi : Function.Injective (fun i => (pt p K J (Y.tau i) : ℚ)) := by
    intro u v h
    simp only at h
    by_contra hne
    exact (pt_sub_ne (p := p) K J L hJ hK _ _ (fun h' => hne (Y.tau_inj h')) (hbt u).1 (hbt u).2.1
      (hbt u).2.2 (hbt v).1 (hbt v).2.1 (hbt v).2.2).1 (sub_eq_zero.2 (Int.cast_injective h))
  set S : Fin m → ℚ := fun u => (pt p K J (Y.c u) : ℚ)
  set T : Fin r → ℚ := fun i => (pt p K J (Y.tau i) : ℚ)
  by_cases hQ : gate S T e i j = 0
  · exact Or.inl hQ
  right
  rcases Y.row i with hcard | hi
  · -- cardinal row: the target coincides with the source `f i`
    have hco : T i = S (f i) := by
      simp only [T, S]; congr 2; rw [hcard]; rfl
    by_cases hj : j = f i
    · subst hj
      rw [gate_coincide_self S T e i (f i) hS hTi hco]
      simp
    · exact absurd (gate_coincide_other S T e i (f i) j hco hj) hQ
  · -- closing row
    have hv := pv_gate (p := p) S T e he i j hS hTi hQ
    simp only [S, T, pvr_sub_pt] at hv
    have hnz : ∀ k, k ≠ i → Y.c j ≠ Y.tau k := by
      intro k hk h
      apply (gate_ne_zero_num S T e he i j hQ).2 k hk
      simp only [S, T, h, sub_self]
    by_cases hj : j = f i
    · subst hj
      have := Y.head_sum hJ hK hbc hbt hi
      refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      rw [hv, this]
    · refine ⟨fun h => absurd h hj, fun _ => ?_⟩
      rw [hv]
      by_cases hg : (Y.c j).1 = (Y.c (B i)).1
      · have := Y.same_sum hJ hK hbc hbt hi j hj hg hnz
        have : (J : ℤ) = H + (m + e * r) * L + L + 1 := by rw [hJdef]; push_cast; ring
        have hL0 : (0 : ℤ) ≤ L := by positivity
        linarith
      · have := Y.cross_sum hJ hK hbc hbt hi j hg hnz
        have : (K : ℤ) = H + (m + e * r) * (J + L) + L + 1 := by rw [hKdef]; push_cast; ring
        have hL0 : (0 : ℤ) ≤ L := by positivity
        linarith

end Layout

/-! ## Combinatorics: paths and cycles of the edges `B i → f i` -/

namespace Comb

open Classical

variable {m r : ℕ} (B f : Fin r ↪ Fin m)

/-- A permutation extending the partial injection `B i ↦ f i`. -/
noncomputable def sig : Equiv.Perm (Fin m) :=
  Equiv.extendSubtype (p := fun x => x ∈ Set.range B) (q := fun x => x ∈ Set.range f)
    ((Equiv.ofInjective B B.injective).symm.trans (Equiv.ofInjective f f.injective))

lemma sig_B (i : Fin r) : sig B f (B i) = f i := by
  unfold sig
  rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨i, rfl⟩]
  simp only [Equiv.trans_apply]
  have : (Equiv.ofInjective B B.injective).symm ⟨B i, ⟨i, rfl⟩⟩ = i :=
    (Equiv.ofInjective B B.injective).symm_apply_apply i
  rw [this]; rfl

/-- backward step along the edges -/
noncomputable def rho : Equiv.Perm (Fin m) := (sig B f).symm

lemma rho_f (i : Fin r) : rho B f (f i) = B i := by
  unfold rho; rw [Equiv.symm_apply_eq, sig_B]

lemma inF_iff (v : Fin m) : v ∈ Set.range f ↔ rho B f v ∈ Set.range B := by
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, (rho_f B f i).symm⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [← sig_B, hi]; unfold rho; simp

lemma exists_period : ∃ N, 1 ≤ N ∧ rho B f ^ N = 1 :=
  ⟨orderOf (rho B f), orderOf_pos _, pow_orderOf_eq_one _⟩

lemma pow_succ_apply (n : ℕ) (v : Fin m) :
    (rho B f ^ (n + 1)) v = (rho B f ^ n) (rho B f v) := by
  rw [pow_succ, Equiv.Perm.mul_apply]

lemma pow_add_apply (a b : ℕ) (v : Fin m) :
    (rho B f ^ (a + b)) v = (rho B f ^ a) ((rho B f ^ b) v) := by
  rw [pow_add, Equiv.Perm.mul_apply]

/-- `v` lies on a cycle of edges -/
def cyc (v : Fin m) : Prop := ∀ n, (rho B f ^ (n + 1)) v ∈ Set.range B

/-- `w` lies on the backward orbit of `v` -/
def orb (v w : Fin m) : Prop := ∃ n, (rho B f ^ n) v = w

lemma orb_symm {v w : Fin m} (h : orb B f v w) : orb B f w v := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨N, hN, hP⟩ := exists_period B f
  refine ⟨N * n - n, ?_⟩
  rw [← pow_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hN), pow_mul, hP, one_pow]
  rfl

lemma orb_trans {u v w : Fin m} (h1 : orb B f u v) (h2 : orb B f v w) : orb B f u w := by
  obtain ⟨a, rfl⟩ := h1; obtain ⟨b, rfl⟩ := h2
  exact ⟨b + a, pow_add_apply B f b a u⟩

lemma cyc_of_orb {v w : Fin m} (hv : cyc B f v) (h : orb B f v w) : cyc B f w := by
  obtain ⟨k, rfl⟩ := h
  intro n
  rw [← pow_add_apply, show n + 1 + k = (n + k) + 1 by omega]
  exact hv _

lemma cyc_inB {v : Fin m} (hv : cyc B f v) : v ∈ Set.range B := by
  obtain ⟨N, hN, hP⟩ := exists_period B f
  have := hv (N - 1)
  rwa [Nat.sub_add_cancel hN, hP] at this

lemma cyc_inF {v : Fin m} (hv : cyc B f v) : v ∈ Set.range f := by
  rw [inF_iff]; have := hv 0; simpa using this

/-- head of a cycle: its least label -/
noncomputable def hd (v : Fin m) : Fin m :=
  (Finset.univ.filter (orb B f v)).min' ⟨v, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨0, rfl⟩⟩

lemma hd_orb (v : Fin m) : orb B f v (hd B f v) := by
  unfold hd; exact (Finset.mem_filter.1 (Finset.min'_mem _ _)).2

lemma hd_eq {v w : Fin m} (h : orb B f v w) : hd B f w = hd B f v := by
  unfold hd
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h' => orb_trans B f h h', fun h' => orb_trans B f (orb_symm B f h) h'⟩

/-- cut points: starts of paths and heads of cycles -/
def cut (w : Fin m) : Prop := w ∉ Set.range f ∨ (cyc B f w ∧ hd B f w = w)

lemma ex_cut (v : Fin m) : ∃ n, cut B f ((rho B f ^ n) v) := by
  by_cases hv : cyc B f v
  · obtain ⟨n, hn⟩ := hd_orb B f v
    refine ⟨n, Or.inr ⟨cyc_of_orb B f hv ⟨n, rfl⟩, ?_⟩⟩
    rw [hd_eq B f ⟨n, rfl⟩, hn]
  · simp only [cyc, not_forall] at hv
    obtain ⟨n, hn⟩ := hv
    refine ⟨n, Or.inl ?_⟩
    rw [inF_iff]
    rwa [show (rho B f) ((rho B f ^ n) v) = (rho B f ^ (n + 1)) v by
      rw [pow_succ', Equiv.Perm.mul_apply]]

/-- position of `v` in its path or cut cycle -/
noncomputable def pos (v : Fin m) : ℕ := Nat.find (ex_cut B f v)

/-- start (path) or head (cycle) of the component of `v` -/
noncomputable def grp (v : Fin m) : Fin m := (rho B f ^ pos B f v) v

lemma cut_grp (v : Fin m) : cut B f (grp B f v) := Nat.find_spec (ex_cut B f v)

lemma not_cut_lt (v : Fin m) {n : ℕ} (hn : n < pos B f v) : ¬ cut B f ((rho B f ^ n) v) :=
  Nat.find_min (ex_cut B f v) hn

lemma pos_eq_zero_iff (v : Fin m) : pos B f v = 0 ↔ cut B f v := by
  unfold pos; rw [Nat.find_eq_zero]; simp

/-- a non-cut edge moves one step forward in the same group -/
lemma step (i : Fin r) (h : ¬ cut B f (f i)) :
    pos B f (f i) = pos B f (B i) + 1 ∧ grp B f (f i) = grp B f (B i) := by
  have key : ∀ n, (rho B f ^ (n + 1)) (f i) = (rho B f ^ n) (B i) := fun n => by
    rw [pow_succ_apply, rho_f]
  have hp : pos B f (f i) = pos B f (B i) + 1 := by
    unfold pos
    rw [Nat.find_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [key]; exact Nat.find_spec (ex_cut B f (B i))
    · intro n hn
      cases n with
      | zero => simpa using h
      | succ k => rw [key]; exact Nat.find_min (ex_cut B f (B i)) (by omega)
  refine ⟨hp, ?_⟩
  unfold grp; rw [hp, key]

lemma cut_iff_of_cyc {u : Fin m} (hu : cyc B f u) (n : ℕ) :
    cut B f ((rho B f ^ n) u) ↔ (rho B f ^ n) u = hd B f u := by
  have hc := cyc_of_orb B f hu ⟨n, rfl⟩
  have hh := hd_eq B f (v := u) ⟨n, rfl⟩
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact absurd (cyc_inF B f hc) h
    · exact h.symm.trans hh
  · intro h; exact Or.inr ⟨hc, by rw [hh, h]⟩

lemma grp_of_cyc {u : Fin m} (hu : cyc B f u) : grp B f u = hd B f u :=
  (cut_iff_of_cyc B f hu _).1 (cut_grp B f u)

lemma pos_le_of_cyc {u : Fin m} (hu : cyc B f u) {n : ℕ} (hn : (rho B f ^ n) u = hd B f u) :
    pos B f u ≤ n := Nat.find_min' _ ((cut_iff_of_cyc B f hu n).2 hn)

lemma closing_basic (i : Fin r) (h : cut B f (f i)) :
    cyc B f (f i) ∧ hd B f (f i) = f i ∧ cyc B f (B i) ∧ pos B f (f i) = 0 ∧
      grp B f (f i) = f i ∧ grp B f (B i) = f i ∧ hd B f (B i) = f i := by
  have h' : cyc B f (f i) ∧ hd B f (f i) = f i := h.resolve_left (fun h0 => h0 ⟨i, rfl⟩)
  have hB : orb B f (f i) (B i) := ⟨1, by rw [pow_one, rho_f]⟩
  have hcB := cyc_of_orb B f h'.1 hB
  have hp0 : pos B f (f i) = 0 := (pos_eq_zero_iff B f _).2 h
  have hhB : hd B f (B i) = f i := by rw [hd_eq B f hB, h'.2]
  refine ⟨h'.1, h'.2, hcB, hp0, ?_, ?_, hhB⟩
  · unfold grp; rw [hp0]; rfl
  · rw [grp_of_cyc B f hcB, hhB]

lemma closing_pos_le (i : Fin r) (h : cut B f (f i)) (u : Fin m) (hu : grp B f u = f i) :
    pos B f u ≤ pos B f (B i) := by
  obtain ⟨hcw, hhw, hcB, -, -, hgB, -⟩ := closing_basic B f i h
  have hou : orb B f u (f i) := ⟨pos B f u, hu⟩
  have hcu := cyc_of_orb B f hcw (orb_symm B f hou)
  have hhu : hd B f u = f i := by rw [← hd_eq B f hou, hhw]
  have hper : (rho B f ^ (pos B f (B i) + 1)) (f i) = f i := by
    rw [pow_succ_apply, rho_f]; exact hgB
  by_contra hlt
  replace hlt := not_le.1 hlt
  have hpu : (rho B f ^ pos B f u) u = f i := hu
  have hback : (rho B f ^ (pos B f u - (pos B f (B i) + 1))) u = f i := by
    apply (rho B f ^ (pos B f (B i) + 1)).injective
    rw [← pow_add_apply, Nat.add_sub_cancel' (by omega), hpu, hper]
  have := pos_le_of_cyc B f hcu (n := pos B f u - (pos B f (B i) + 1)) (by rw [hback, hhu])
  omega

lemma cycle_vertex (i : Fin r) (h : cut B f (f i)) (n : ℕ) (hn : n ≤ pos B f (B i)) :
    pos B f ((rho B f ^ (pos B f (B i) + 1 - n)) (f i)) = n ∧
      grp B f ((rho B f ^ (pos B f (B i) + 1 - n)) (f i)) = f i := by
  obtain ⟨hcw, hhw, hcB, -, -, hgB, hhB⟩ := closing_basic B f i h
  have hper : (rho B f ^ (pos B f (B i) + 1)) (f i) = f i := by
    rw [pow_succ_apply, rho_f]; exact hgB
  set z := (rho B f ^ (pos B f (B i) + 1 - n)) (f i) with hzdef
  have hz : (rho B f ^ n) z = f i := by
    rw [hzdef, ← pow_add_apply, Nat.add_sub_cancel' (by omega), hper]
  have hcz := cyc_of_orb B f hcw ⟨_, hzdef.symm⟩
  have hhz : hd B f z = f i := by rw [hd_eq B f ⟨_, hzdef.symm⟩, hhw]
  have hgz : grp B f z = f i := by rw [grp_of_cyc B f hcz, hhz]
  refine ⟨?_, hgz⟩
  apply le_antisymm (pos_le_of_cyc B f hcz (by rw [hz, hhz]))
  by_contra hlt; replace hlt := not_le.1 hlt
  have h1 : (rho B f ^ (pos B f z + (pos B f (B i) + 1 - n))) (f i) = f i := by
    rw [pow_add_apply, ← hzdef]; exact hgz
  have h2 : (rho B f ^ (pos B f z + (pos B f (B i) - n))) (B i) = f i := by
    rw [← h1, show pos B f z + (pos B f (B i) + 1 - n) = (pos B f z + (pos B f (B i) - n)) + 1 by omega,
      pow_succ_apply, rho_f]
  have := pos_le_of_cyc B f hcB (by rw [h2, hhB])
  omega

lemma grp_pos_inj {u u' : Fin m} (hg : grp B f u = grp B f u') (hp : pos B f u = pos B f u') :
    u = u' := by
  unfold grp at hg; rw [hp] at hg; exact (rho B f ^ pos B f u').injective hg

lemma pred_of_pos (u : Fin m) (hu : 1 ≤ pos B f u) :
    ∃ k, grp B f (B k) = grp B f u ∧ pos B f (B k) + 1 = pos B f u := by
  have hnc : ¬ cut B f u := by
    intro hc; have := (pos_eq_zero_iff B f u).2 hc; omega
  have hf : u ∈ Set.range f := by
    by_contra h0; exact hnc (Or.inl h0)
  obtain ⟨k, rfl⟩ := hf
  obtain ⟨h1, h2⟩ := step B f k hnc
  exact ⟨k, h2.symm, h1.symm⟩


/-! ### Satellite supply -/

/-- non-head cycle vertices (anchors needing satellites) -/
noncomputable def Anc : Finset (Fin m) := Finset.univ.filter fun z => cyc B f z ∧ hd B f z ≠ z

/-- isolated labels (no edge at all) -/
noncomputable def Iso : Finset (Fin m) :=
  Finset.univ.filter fun v => v ∉ Set.range B ∧ v ∉ Set.range f

lemma anc_pos {z : Fin m} (hz : z ∈ Anc B f) : 1 ≤ pos B f z := by
  simp only [Anc, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  by_contra h0
  have hc := (pos_eq_zero_iff B f z).1 (by omega)
  rcases hc with h | h
  · exact h (cyc_inF B f hz.1)
  · exact hz.2 h.2

/-- **Supply count** `m - r - q - (e-1)(r_c - c) ≥ 0`, in the form `(e-1)|Anc| ≤ |Iso|`. -/
lemma card_anc_le {e : ℕ} (hm : e * (r - 1) + 1 ≤ m) :
    (e - 1) * (Anc B f).card ≤ (Iso B f).card := by
  rcases Nat.eq_zero_or_pos (Anc B f).card with h0 | hpos
  · rw [h0]; simp
  -- the three classes of labels
  set A := Finset.univ.filter fun v : Fin m => v ∈ Set.range B
  set Fq := Finset.univ.filter fun v : Fin m => v ∉ Set.range B ∧ v ∈ Set.range f
  have hA : A.card = r := by
    have : A = Finset.univ.map B := by
      ext v; simp [A]
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hpart : A.card + Fq.card + (Iso B f).card = m := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (fun v => v ∈ Set.range B)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun v : Fin m => v ∉ Set.range B) (fun v => v ∈ Set.range f)
    simp only [Finset.filter_filter, Finset.card_univ, Fintype.card_fin] at h1 h2
    simp only [Iso, A, Fq]
    omega
  -- path ends inject into non-cycle sources
  have hq : Fq.card ≤ (A.filter fun v => ¬ cyc B f v).card := by
    apply Finset.card_le_card_of_injOn (rho B f)
    · intro v hv
      simp only [Fq, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv
      simp only [A, Finset.coe_filter, Finset.filter_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]
      refine ⟨(inF_iff B f v).1 hv.2, fun hc => hv.1 ?_⟩
      exact cyc_inB B f (cyc_of_orb B f hc (orb_symm B f ⟨1, by rw [pow_one]⟩))
    · intro u _ v _ h; exact (rho B f).injective h
  -- anchors plus one head inside cycle sources
  have hanc : (Anc B f).card + 1 ≤ (A.filter fun v => cyc B f v).card := by
    obtain ⟨z, hz⟩ := Finset.card_pos.1 hpos
    have hz' := hz
    simp only [Anc, Finset.mem_filter, Finset.mem_univ, true_and] at hz'
    have hh : orb B f z (hd B f z) := hd_orb B f z
    have hch := cyc_of_orb B f hz'.1 hh
    have hhh : hd B f (hd B f z) = hd B f z := hd_eq B f hh
    have hsub : insert (hd B f z) (Anc B f) ⊆ A.filter fun v => cyc B f v := by
      intro v hv
      rw [Finset.mem_insert] at hv
      simp only [A, Finset.filter_filter, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv with rfl | hv
      · exact ⟨cyc_inB B f hch, hch⟩
      · simp only [Anc, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨cyc_inB B f hv.1, hv.1⟩
    have hnot : hd B f z ∉ Anc B f := by
      simp only [Anc, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
      exact fun _ => hhh
    have := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem hnot] at this
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun v => cyc B f v)
  -- arithmetic
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he; simp
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hR : (Anc B f).card + Fq.card + 1 ≤ r := by omega
  obtain ⟨R, hRr⟩ : ∃ R, r = R + 1 := ⟨r - 1, by omega⟩
  rw [hRr, Nat.add_sub_cancel] at hm
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  have h1 : k * ((Anc B f).card + Fq.card) ≤ k * R := Nat.mul_le_mul_left k (by omega)
  have h2 : Fq.card ≤ k * Fq.card := Nat.le_mul_of_pos_left _ hk
  nlinarith


/-! ### The explicit layout -/

section layout

variable {e : ℕ} (sat : {z // z ∈ Anc B f} × Fin (e - 1) ↪ {v // v ∈ Iso B f})

/-- Coordinates of the explicit layout: chain vertices keep `(group, position, 0)`; the
satellite `sat (z, l)` sits at `(group z, position z, l + 1)`. -/
noncomputable def coords (v : Fin m) : ℕ × ℕ × ℕ :=
  if h : ∃ a, (sat a).1 = v then
    ((grp B f h.choose.1.1).val, pos B f h.choose.1.1, h.choose.2.val + 1)
  else ((grp B f v).val, pos B f v, 0)

lemma coords_sat (a : {z // z ∈ Anc B f} × Fin (e - 1)) :
    coords B f sat (sat a).1 = ((grp B f a.1.1).val, pos B f a.1.1, a.2.val + 1) := by
  rw [coords]; split
  · next h =>
    have hc : h.choose = a := sat.injective (Subtype.ext h.choose_spec)
    rw [hc]
  · next h => exact absurd ⟨a, rfl⟩ h

lemma coords_nonsat {v : Fin m} (hv : ¬ ∃ a, (sat a).1 = v) :
    coords B f sat v = ((grp B f v).val, pos B f v, 0) := by
  rw [coords]; split
  · next h => exact absurd h hv
  · rfl

lemma not_sat_B (i : Fin r) : ¬ ∃ a, (sat a).1 = B i := by
  rintro ⟨a, ha⟩
  have := (sat a).2
  simp only [Iso, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this.1 ⟨i, ha.symm⟩

lemma not_sat_f (i : Fin r) : ¬ ∃ a, (sat a).1 = f i := by
  rintro ⟨a, ha⟩
  have := (sat a).2
  simp only [Iso, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this.2 ⟨i, ha.symm⟩

lemma coords_B (i : Fin r) : coords B f sat (B i) = ((grp B f (B i)).val, pos B f (B i), 0) :=
  coords_nonsat B f sat (not_sat_B B f sat i)

lemma coords_f (i : Fin r) : coords B f sat (f i) = ((grp B f (f i)).val, pos B f (f i), 0) :=
  coords_nonsat B f sat (not_sat_f B f sat i)

lemma coords_inj : Function.Injective (coords B f sat) := by
  intro u v h
  by_cases hu : ∃ a, (sat a).1 = u <;> by_cases hv : ∃ a, (sat a).1 = v
  · obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv
    rw [coords_sat, coords_sat] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hz : a.1 = b.1 := Subtype.ext (grp_pos_inj B f (Fin.ext h1) h2)
    have hl : a.2 = b.2 := Fin.ext (by omega)
    rw [show a = b from Prod.ext hz hl]
  · obtain ⟨a, rfl⟩ := hu
    rw [coords_sat, coords_nonsat B f sat hv] at h
    simp at h
  · obtain ⟨b, rfl⟩ := hv
    rw [coords_sat, coords_nonsat B f sat hu] at h
    simp at h
  · rw [coords_nonsat B f sat hu, coords_nonsat B f sat hv] at h
    simp only [Prod.mk.injEq] at h
    exact grp_pos_inj B f (Fin.ext h.1) h.2.1

lemma coords_lt_e (he : 1 ≤ e) (u : Fin m) : (coords B f sat u).2.2 < e := by
  by_cases hu : ∃ a, (sat a).1 = u
  · obtain ⟨a, rfl⟩ := hu
    rw [coords_sat]; have := a.2.isLt; simp only; omega
  · rw [coords_nonsat B f sat hu]; simp only; omega

lemma coords_l0 (u : Fin m) (h : (coords B f sat u).2.1 = 0) : (coords B f sat u).2.2 = 0 := by
  by_cases hu : ∃ a, (sat a).1 = u
  · obtain ⟨a, rfl⟩ := hu
    rw [coords_sat] at h ⊢; simp only at h
    have := anc_pos B f a.1.2; omega
  · rw [coords_nonsat B f sat hu]

lemma coords_pred (u : Fin m) (hu1 : 1 ≤ (coords B f sat u).2.1) :
    ∃ k, (coords B f sat (B k)).1 = (coords B f sat u).1 ∧
      (coords B f sat (B k)).2.1 + 1 = (coords B f sat u).2.1 := by
  by_cases hu : ∃ a, (sat a).1 = u
  · obtain ⟨a, rfl⟩ := hu
    rw [coords_sat] at hu1 ⊢; simp only at hu1
    obtain ⟨k, hk1, hk2⟩ := pred_of_pos B f a.1.1 hu1
    exact ⟨k, by rw [coords_B, hk1], by rw [coords_B]; exact hk2⟩
  · rw [coords_nonsat B f sat hu] at hu1 ⊢; simp only at hu1
    obtain ⟨k, hk1, hk2⟩ := pred_of_pos B f u hu1
    exact ⟨k, by rw [coords_B, hk1], by rw [coords_B]; exact hk2⟩

lemma coords_closing (he : 1 ≤ e) (i : Fin r) (hc : cut B f (f i)) :
    Closing e B f (coords B f sat) i := by
  obtain ⟨hcw, hhw, hcB, hp0, hgw, hgB, hhB⟩ := closing_basic B f i hc
  have hcBi : coords B f sat (B i) = ((f i).val, pos B f (B i), 0) := by rw [coords_B, hgB]
  unfold Closing
  rw [hcBi]
  refine ⟨?_, ?_, ?_⟩
  · rw [coords_f, hgw, hp0]
  · intro u hu
    simp only at hu ⊢
    by_cases hs : ∃ a, (sat a).1 = u
    · obtain ⟨a, rfl⟩ := hs
      rw [coords_sat] at hu ⊢
      exact closing_pos_le B f i hc _ (Fin.ext hu)
    · rw [coords_nonsat B f sat hs] at hu ⊢
      exact closing_pos_le B f i hc _ (Fin.ext hu)
  · intro a ha1 ha2
    simp only at ha2 ⊢
    -- the anchor at position `a` and the target base at position `a - 1`
    obtain ⟨hpa, hga⟩ := cycle_vertex B f i hc a ha2
    obtain ⟨hpb, hgb⟩ := cycle_vertex B f i hc (a - 1) (by omega)
    set za := (rho B f ^ (pos B f (B i) + 1 - a)) (f i) with hza
    set zb := (rho B f ^ (pos B f (B i) + 1 - (a - 1))) (f i) with hzb
    have hcza : cyc B f za := cyc_of_orb B f hcw ⟨_, hza.symm⟩
    have hczb : cyc B f zb := cyc_of_orb B f hcw ⟨_, hzb.symm⟩
    have hzaA : za ∈ Anc B f := by
      simp only [Anc, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hcza, fun h => ?_⟩
      rw [← grp_of_cyc B f hcza, hga] at h
      rw [← h, hp0] at hpa; omega
    have hnza : ¬ ∃ b, (sat b).1 = za := by
      obtain ⟨k, hk⟩ := cyc_inB B f hcza; rw [← hk]; exact not_sat_B B f sat k
    obtain ⟨k0, hk0⟩ := cyc_inB B f hczb
    -- targets: exactly one
    have hR : (Finset.univ.filter fun k =>
        (coords B f sat (B k)).1 = (f i).val ∧ (coords B f sat (B k)).2.1 + 1 = a) = {k0} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, coords_B]
      constructor
      · rintro ⟨h1, h2⟩
        apply B.injective; rw [hk0]
        exact grp_pos_inj B f (by rw [hgb]; exact Fin.ext h1) (by rw [hpb]; omega)
      · rintro rfl
        rw [hk0, hgb, hpb]; exact ⟨rfl, by omega⟩
    -- sources: the anchor and its `e - 1` satellites
    have hL : (Finset.univ.filter fun u =>
        (coords B f sat u).1 = (f i).val ∧ (coords B f sat u).2.1 = a) =
        insert za ((Finset.univ : Finset (Fin (e - 1))).image
          fun l => (sat (⟨za, hzaA⟩, l)).1) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hs : ∃ b, (sat b).1 = u
        · obtain ⟨b, rfl⟩ := hs
          rw [coords_sat] at h1 h2
          have hb : b.1.1 = za := grp_pos_inj B f (by rw [hga]; exact Fin.ext h1) (by rw [hpa]; exact h2)
          right
          refine ⟨b.2, ?_⟩
          congr 2
          exact Prod.ext (Subtype.ext hb.symm) rfl
        · rw [coords_nonsat B f sat hs] at h1 h2
          left
          exact grp_pos_inj B f (by rw [hga]; exact Fin.ext h1) (by rw [hpa]; exact h2)
      · rintro (rfl | ⟨l, rfl⟩)
        · rw [coords_nonsat B f sat hnza, hga, hpa]; exact ⟨rfl, rfl⟩
        · rw [coords_sat]; simp only; rw [hga, hpa]; exact ⟨rfl, rfl⟩
    have hinj : Function.Injective (fun l : Fin (e - 1) => (sat (⟨za, hzaA⟩, l)).1) := by
      intro l l' h
      have := sat.injective (Subtype.ext h)
      simp only [Prod.mk.injEq, true_and] at this
      exact this
    have hnot : za ∉ (Finset.univ : Finset (Fin (e - 1))).image fun l => (sat (⟨za, hzaA⟩, l)).1 := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro l h
      exact hnza ⟨_, h⟩
    rw [hR, hL, Finset.card_singleton, mul_one, Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    omega

/-- The explicit layout built from a satellite allocation. -/
noncomputable def mkLayout (he : 1 ≤ e) : Layout e B f where
  c := coords B f sat
  inj := coords_inj B f sat
  lB := fun i => by rw [coords_B]
  lt_e := coords_lt_e B f sat he
  l0 := coords_l0 B f sat
  pred := coords_pred B f sat
  row := fun i => by
    by_cases hc : cut B f (f i)
    · exact Or.inr (coords_closing B f sat he i hc)
    · left
      obtain ⟨h1, h2⟩ := step B f i hc
      rw [coords_f, coords_B, h1, h2]

end layout

/-- **Combinatorial part of Prop. 3.4**: for `e ≥ 1` and `m ≥ e (r - 1) + 1` every pair of
injections `B, f` admits a layout (paths, cut cycles, and `e - 1` satellites per anchor). -/
theorem exists_layout {e : ℕ} (he : 1 ≤ e) (hm : e * (r - 1) + 1 ≤ m) :
    Nonempty (Layout e B f) := by
  have hcard : Fintype.card ({z // z ∈ Anc B f} × Fin (e - 1)) ≤ Fintype.card {v // v ∈ Iso B f} := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin, mul_comm]
    exact card_anc_le B f hm
  obtain ⟨sat⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨mkLayout B f sat he⟩

end Comb

/-! ## Prop. 3.4: ordered local templates -/

/-- **Prop. 3.4 (local template, prime modulus).** Fix any ordered distinct source labels `B` and
an injection `f` with `α (f i) ≤ β i`. Then there are distinct integer sources `S` and a shift
`t` (targets `T i = S (B i) + t`, also distinct) such that every gate
`Q i j = P_j(T_i) L_i(S_j)^(d-1)` is zero or satisfies `α j ≤ v_p(Q i j) + β i`.
(Only `d ≥ 2` is used.) -/
theorem local_template {d m r : ℕ} (hd : 3 ≤ d) (hr : 1 ≤ r) (hm : (d - 1) * (r - 1) + 1 ≤ m)
    (p : ℕ) [Fact p.Prime] (α : Fin m → ℕ) (β : Fin r → ℕ) (f : Fin r ↪ Fin m)
    (hf : ∀ i, α (f i) ≤ β i) (B : Fin r ↪ Fin m) :
    ∃ (S : Fin m → ℤ) (t : ℤ), Function.Injective S ∧
      Function.Injective (fun i => S (B i) + t) ∧
      ∀ i j, let Q := gate (fun j => (S j : ℚ)) (fun i => (S (B i) + t : ℚ)) (d - 1) i j
        Q = 0 ∨ (α j : ℤ) ≤ padicValRat p Q + β i := by
  obtain ⟨Y⟩ := Comb.exists_layout B f (e := d - 1) (by omega) hm
  obtain ⟨K, J, h1, h2, h3⟩ := Y.template (p := p) (by omega) (∑ j, α j)
  refine ⟨fun u => pt p K J (Y.c u), (p : ℤ) ^ K, h1, h2, fun i j => ?_⟩
  dsimp only
  rcases h3 i j with h | ⟨ha, hb⟩
  · exact Or.inl h
  · right
    by_cases hj : j = f i
    · subst hj
      have h0 := ha rfl
      have h4 : (α (f i) : ℤ) ≤ β i := by exact_mod_cast hf i
      linarith
    · have h0 := hb hj
      have h4 : (α j : ℤ) ≤ ((∑ j, α j : ℕ) : ℤ) := by
        exact_mod_cast Finset.single_le_sum (fun k _ => Nat.zero_le (α k)) (Finset.mem_univ j)
      have h5 : (0 : ℤ) ≤ β i := by positivity
      linarith

end IDT
