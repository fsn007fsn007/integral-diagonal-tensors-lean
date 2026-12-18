import IDT.Basic

/-!
# Local necessity: an integral restriction forces the valuation matching condition

Paper: Lemma 2.3 (local criterion), necessity half.

* `card_le_of_factor`: if `X * Y = diag(g) * (diag(c) + p E)` with `g u ≠ 0` and `p ∤ c u`,
  then the outer dimension is at most the inner one (determinant mod `p`, then rank over `ℚ`).
* `count_le`: flattening along the first leg and keeping pure targets in the other legs
  gives `#{i : p^k ∤ b i} ≤ #{j : p^k ∤ a j}` for every `k`.
* `localMatch_of_count`: these counting inequalities give a valuation-monotone injection
  (Hall's theorem, the neighbourhoods being nested).
* `necessity`.
-/

open Finset Matrix

namespace IDT

/-- Rank counting: if `X * Y = diag(g) * (diag(c) + p E)` with every `g u ≠ 0` and every
`c u` a unit mod `p`, then the outer dimension is at most the inner dimension. -/
theorem card_le_of_factor {n q : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    (p : ℕ) (hp : p.Prime) (X : Matrix n q ℤ) (Y : Matrix q n ℤ) (g c : n → ℤ)
    (hg : ∀ u, g u ≠ 0) (hc : ∀ u, ¬ (p : ℤ) ∣ c u)
    (h : ∀ u v, ∃ e : ℤ, (X * Y) u v = g u * ((if u = v then c u else 0) + p * e)) :
    Fintype.card n ≤ Fintype.card q := by
  have := Fact.mk hp
  choose E hE using h
  set C : Matrix n n ℤ := Matrix.of fun u v => (if u = v then c u else 0) + p * E u v
    with hCdef
  have hXY : X * Y = diagonal g * C := by
    ext u v; rw [hE, diagonal_mul]; rfl
  have hdetC : C.det ≠ 0 := by
    intro h0
    have h1 := congrArg (Int.castRingHom (ZMod p)) h0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_zero] at h1
    have h2 : C.map (Int.castRingHom (ZMod p)) = diagonal (fun u => (c u : ZMod p)) := by
      ext u v
      by_cases huv : u = v
      · subst huv; simp [hCdef]
      · simp [hCdef, huv]
    rw [h2, det_diagonal, Finset.prod_eq_zero_iff] at h1
    obtain ⟨u, -, hu⟩ := h1
    exact hc u ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hu)
  have hdet : (X * Y).det ≠ 0 := by
    rw [hXY, det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun u _ => hg u) hdetC
  set f := Int.castRingHom ℚ
  have hMdet : (f.mapMatrix (X * Y)).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff f (RingHom.injective_int f)).2 hdet
  have hrank : (f.mapMatrix (X * Y)).rank = Fintype.card n :=
    rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hMdet))
  rw [← hrank]
  show ((X * Y).map f).rank ≤ _
  rw [Matrix.map_mul]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

/-- The multi-index with first leg `u` and all other legs `v`. -/
def flatIdx {d r : ℕ} (u v : Fin r) : Fin d → Fin r := fun l => if l.val = 0 then u else v

theorem diagT_flatIdx {d r : ℕ} (hd : 2 ≤ d) (b : Fin r → ℤ) (u v : Fin r) :
    diagT d b (flatIdx u v) = if u = v then b u else 0 := by
  unfold diagT
  have key : ∀ k, flatIdx (d := d) u v = (fun _ => k) ↔ u = k ∧ v = k := by
    intro k
    constructor
    · intro hk
      have h0 := congrFun hk ⟨0, by omega⟩
      have h1 := congrFun hk ⟨1, by omega⟩
      simp [flatIdx] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨rfl, rfl⟩
      funext l; simp [flatIdx]
  simp only [key]
  split_ifs with huv
  · subst huv
    rw [Finset.sum_eq_single u]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  · apply Finset.sum_eq_zero
    intro k _
    simp only [ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd rfl huv

/-- Flattening identity: `∑ j, a j * A₀[u,j] * W[v,j] = δ_{uv} b u`. -/
theorem flatten_identity {d m r : ℕ} (hd : 2 ≤ d) (a : Fin m → ℤ) (b : Fin r → ℤ)
    (A : Fin d → Fin r → Fin m → ℤ)
    (hA : ∀ i : Fin d → Fin r, ∑ j, (a j : ℤ) * ∏ l, A l (i l) j = (diagT d b i : ℤ))
    (u v : Fin r) :
    ∑ j, a j * A ⟨0, by omega⟩ u j * ∏ l ∈ univ.erase ⟨0, by omega⟩, A l v j =
      if u = v then b u else 0 := by
  rw [← diagT_flatIdx hd b u v, ← hA (flatIdx u v)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d)), mul_assoc]
  have hP : ∏ l ∈ univ.erase (⟨0, by omega⟩ : Fin d), A l v j =
      ∏ l ∈ univ.erase (⟨0, by omega⟩ : Fin d), A l (flatIdx u v l) j := by
    apply Finset.prod_congr rfl
    intro l hl
    have : l.val ≠ 0 := by
      intro h0; apply (Finset.mem_erase.1 hl).1; ext; simpa using h0
    simp [flatIdx, this]
  rw [hP]
  rfl

/-- The counting inequality `#{i : p^k ∤ b i} ≤ #{j : p^k ∤ a j}`. -/
theorem count_le {d m r : ℕ} (hd : 2 ≤ d) (a : Fin m → ℤ) (b : Fin r → ℤ)
    (hb : ∀ i, b i ≠ 0) (h : Restricts ℤ d m r a b) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (univ.filter fun i => ¬ (p : ℤ) ^ k ∣ b i).card ≤
      (univ.filter fun j => ¬ (p : ℤ) ^ k ∣ a j).card := by
  have := Fact.mk hp
  obtain ⟨A, hA⟩ := h
  have hA' : ∀ i : Fin d → Fin r, ∑ j, (a j : ℤ) * ∏ l, A l (i l) j = (diagT d b i : ℤ) := by
    intro i; simpa using hA i
  set l0 : Fin d := ⟨0, by omega⟩
  set W : Fin r → Fin m → ℤ := fun v j => ∏ l ∈ univ.erase l0, A l v j
  have hflat := flatten_identity hd a b A hA'
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  -- `p ^ v_p(b i)` and the unit part `c i` of each target weight
  choose c hc using fun i => padicValInt_dvd (p := p) (b i)
  have htk : ∀ i, ¬ (p : ℤ) ^ k ∣ b i → padicValInt p (b i) + 1 ≤ k := by
    intro i hi
    by_contra hlt
    exact hi ((padicValInt_dvd_iff k (b i)).2 (Or.inr (by omega)))
  have hcp : ∀ i, ¬ (p : ℤ) ∣ c i := by
    intro i hpc
    have : (p : ℤ) ^ (padicValInt p (b i) + 1) ∣ b i := by
      rw [pow_succ]; exact (mul_dvd_mul_left _ hpc).trans (dvd_of_eq (hc i).symm)
    rcases (padicValInt_dvd_iff (padicValInt p (b i) + 1) (b i)).1 this with h0 | h0
    · exact hb i h0
    · omega
  let n := {i : Fin r // ¬ (p : ℤ) ^ k ∣ b i}
  let q := {j : Fin m // ¬ (p : ℤ) ^ k ∣ a j}
  let X : Matrix n q ℤ := fun u j => a j.1 * A l0 u.1 j.1
  let Y : Matrix q n ℤ := fun j v => W v.1 j.1
  refine card_le_of_factor p hp X Y (fun u => (p : ℤ) ^ padicValInt p (b u.1)) (fun u => c u.1)
    (fun u => pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) (fun u => hcp u.1) ?_
  intro u v
  -- split the full sum into surviving sources and sources divisible by `p ^ k`
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun j : Fin m => ¬ (p : ℤ) ^ k ∣ a j)
    (fun j => a j * A l0 u.1 j * W v.1 j)
  rw [hflat u.1 v.1] at hsplit
  have hXY : (X * Y) u v = ∑ j : q, a j.1 * A l0 u.1 j.1 * W v.1 j.1 := by
    rw [Matrix.mul_apply]
  set S := ∑ j : {j : Fin m // ¬¬ (p : ℤ) ^ k ∣ a j}, a j.1 * A l0 u.1 j.1 * W v.1 j.1
  have hS : (p : ℤ) ^ (padicValInt p (b u.1) + 1) ∣ S := by
    apply dvd_trans (pow_dvd_pow _ (htk u.1 u.2))
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (not_not.1 j.2) _) _
  obtain ⟨e, he⟩ := hS
  refine ⟨-e, ?_⟩
  have huv : (if u = v then c u.1 else 0) * (p : ℤ) ^ padicValInt p (b u.1) =
      if u.1 = v.1 then b u.1 else 0 := by
    by_cases h' : u = v
    · subst h'
      simp only [↓reduceIte]
      rw [mul_comm]; exact (hc u.1).symm
    · have : u.1 ≠ v.1 := fun h'' => h' (Subtype.ext h'')
      simp only [h', this, ↓reduceIte, zero_mul]
  rw [hXY]
  rw [pow_succ] at he
  linear_combination hsplit - huv - he

/-- Counting inequalities for every `k` give a valuation-monotone injection (Hall). -/
theorem localMatch_of_count {m r : ℕ} (p : ℕ) (hp : p.Prime) (a : Fin m → ℤ) (b : Fin r → ℤ)
    (hb : ∀ i, b i ≠ 0)
    (hcount : ∀ k : ℕ, (univ.filter fun i => ¬ (p : ℤ) ^ k ∣ b i).card ≤
      (univ.filter fun j => ¬ (p : ℤ) ^ k ∣ a j).card) :
    LocalMatch p a b := by
  have := Fact.mk hp
  set v : Fin r → ℕ := fun i => padicValInt p (b i)
  have hv : ∀ i k, (p : ℤ) ^ k ∣ b i ↔ k ≤ v i := by
    intro i k
    rw [padicValInt_dvd_iff k (b i)]
    simp [hb i, v]
  let T : Fin r → Finset (Fin m) := fun i => univ.filter fun j => ¬ (p : ℤ) ^ (v i + 1) ∣ a j
  have hall : ∀ s : Finset (Fin r), s.card ≤ (s.biUnion T).card := by
    intro s
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [hs]
    obtain ⟨i0, hi0, hmax⟩ := s.exists_max_image v hs
    have hsub : s ⊆ univ.filter fun i => ¬ (p : ℤ) ^ (v i0 + 1) ∣ b i := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv]
      have := hmax i hi
      omega
    calc s.card ≤ _ := Finset.card_le_card hsub
      _ ≤ (T i0).card := hcount _
      _ ≤ _ := Finset.card_le_card (Finset.subset_biUnion_of_mem T hi0)
  obtain ⟨f, hf, hfT⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective T).1 hall
  refine ⟨⟨f, hf⟩, fun i k hk => ?_⟩
  have hfi := hfT i
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hfi
  by_contra hbk
  rw [hv] at hbk
  exact hfi (dvd_trans (pow_dvd_pow _ (by omega)) hk)

/-- **Local necessity.** An integral restriction `D_d(a) → D_d(b)` (with `d ≥ 2` and nonzero
target weights) forces the valuation matching condition at every prime. -/
theorem necessity {d m r : ℕ} (hd : 2 ≤ d) (a : Fin m → ℤ) (b : Fin r → ℤ)
    (hb : ∀ i, b i ≠ 0) : Restricts ℤ d m r a b → ValCond a b := by
  intro h p hp
  exact localMatch_of_count p hp a b hb (count_le hd a b hb h p hp)

end IDT
