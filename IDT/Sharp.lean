import IDT.Basic

/-!
# Sharpness of the threshold `m ≥ (d-1)(r-1)+1` (Thm. 1.2)

For `d ≥ 3`, `r ≥ 2` there are nonzero integer weights `a` (of size `(d-1)(r-1)`) and `b`
satisfying the valuation matching condition at every prime, such that `D_d(a)` does not
restrict to `D_d(b)` over `ℤ`.

Write `r = n + 1`, `d = q + 2`, `m = (q+1) n`. Apart from `(d,r) = (3,2)` (handled by
`sharp_3_2`) we have `m ≥ r + 1`, and we use unit targets `b = 1` and
`a_j = ∏_{S r-subset, j ∉ S} p_S` with distinct primes `p_S`.

1. `fullSpark_of_reduction`: reducing modulo `p_S` kills every source outside `S`, so the
   flattening identity `X * Y = 1` forces the `S`-columns of every leg to have unit
   determinant mod `p_S`; hence every leg is full spark over `ℤ` (and over `ℚ`).
2. `hyperplane`: contracting the legs `2, …, d-1` with covectors vanishing exactly on
   `d-2` blocks of `n` columns leaves a diagonal matrix supported on the remaining block of
   `n` columns; it is singular, so some row of leg `0` vanishes on that block.
3. `no_zero_pattern`: if every `n` columns of a full-spark `(n+1) × m` matrix share a zero row,
   the map (n-subset ↦ zero row) is injective (two distinct subsets cover `n+1` columns),
   but `C(m,n) > n+1` for `m ≥ n+2`, `n ≥ 1`.
-/

open Finset

namespace IDT

/-! ## Multilinear contraction of a diagonal restriction -/

theorem contract {R : Type*} [CommRing R] {d r m : ℕ} (A : Fin d → Fin r → Fin m → R)
    (w : Fin m → R)
    (hA : ∀ i : Fin d → Fin r, ∑ j, w j * ∏ l, A l (i l) j =
      ∑ k, if i = (fun _ => k) then (1 : R) else 0)
    (u : Fin d → Fin r → R) :
    ∑ j, w j * ∏ l, (∑ i, u l i * A l i j) = ∑ k, ∏ l, u l k := by
  have h1 : ∀ j, w j * ∏ l, (∑ i, u l i * A l i j) =
      ∑ x : Fin d → Fin r, (∏ l, u l (x l)) * (w j * ∏ l, A l (x l) j) := by
    intro j
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hA, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_ite_eq']
  simp

/-! ## Linear algebra over a field -/

/-- Any `n` vectors in `K^(n+1)` have a common nonzero annihilating covector. -/
theorem exists_annihilator {K : Type*} [Field K] {n m : ℕ} (B : Fin (n + 1) → Fin m → K)
    (σ : Fin n → Fin m) : ∃ v : Fin (n + 1) → K, v ≠ 0 ∧ ∀ t, ∑ i, v i * B i (σ t) = 0 := by
  classical
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i k => Fin.cases (motive := fun _ => K) 0 (fun t => B i (σ t)) k
  have hM : M.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => by simp [M])
  obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hM
  refine ⟨v, hv, fun t => ?_⟩
  have := congrFun hvM t.succ
  simpa [Matrix.vecMul, dotProduct, M] using this

/-- For a full-spark matrix, a covector vanishing on `n` given columns vanishes on no other
column ("they vanish on no other column by full spark"). -/
theorem exists_exact_annihilator {K : Type*} [Field K] {n m : ℕ} (B : Fin (n + 1) → Fin m → K)
    (hFS : ∀ e : Fin (n + 1) → Fin m, Function.Injective e →
      (Matrix.of fun i k => B i (e k)).det ≠ 0)
    (g : Fin n → Fin m) (hg : Function.Injective g) :
    ∃ c : Fin (n + 1) → K, (∀ t, ∑ i, c i * B i (g t) = 0) ∧
      ∀ j, (∀ t, g t ≠ j) → ∑ i, c i * B i j ≠ 0 := by
  classical
  obtain ⟨c, hc0, hc⟩ := exists_annihilator B g
  refine ⟨c, hc, fun j hj h => ?_⟩
  have he : Function.Injective (Fin.cons j g : Fin (n + 1) → Fin m) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨t, ht⟩ => hj t ht, hg⟩
  apply hFS _ he
  refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨c, hc0, ?_⟩
  funext k
  refine Fin.cases ?_ (fun t => ?_) k
  · simpa [Matrix.vecMul, dotProduct] using h
  · simpa [Matrix.vecMul, dotProduct] using hc t

/-- **Hyperplane lemma.** If all legs are full spark and the remaining columns are covered by
blocks `g l` of `n` columns (one block per leg `l+2`), then some row of leg `0` vanishes on the
block `σ`. -/
theorem hyperplane {K : Type*} [Field K] {q n m : ℕ}
    (A : Fin (q + 2) → Fin (n + 1) → Fin m → K) (w : Fin m → K) (hw : ∀ j, w j ≠ 0)
    (hT : ∀ u : Fin (q + 2) → Fin (n + 1) → K,
      ∑ j, w j * ∏ l, (∑ i, u l i * A l i j) = ∑ k, ∏ l, u l k)
    (hFS : ∀ l (e : Fin (n + 1) → Fin m), Function.Injective e →
      (Matrix.of fun i k => A l i (e k)).det ≠ 0)
    (σ : Fin n → Fin m) (hσ : Function.Injective σ)
    (g : Fin q → Fin n → Fin m) (hg : ∀ l, Function.Injective (g l))
    (hgs : ∀ l t t', g l t ≠ σ t')
    (hcov : ∀ j, (∃ t, σ t = j) ∨ ∃ l t, g l t = j) (hnm : n < m) :
    ∃ i, ∀ t, A 0 i (σ t) = 0 := by
  classical
  have hc := fun l => exists_exact_annihilator (A l.succ.succ) (hFS _) (g l) (hg l)
  choose c hcv hcn using hc
  set κ : Fin m → K := fun j => ∏ l, ∑ i, c l i * A l.succ.succ i j with hκ
  have hκσ : ∀ t, κ (σ t) ≠ 0 := by
    intro t
    refine Finset.prod_ne_zero_iff.mpr fun l _ => hcn l _ fun t' => hgs l t' t
  have hκ0 : ∀ j, (∀ t, σ t ≠ j) → κ j = 0 := by
    intro j hj
    rcases hcov j with ⟨t, ht⟩ | ⟨l, t, ht⟩
    · exact absurd ht (hj t)
    · exact Finset.prod_eq_zero (Finset.mem_univ l) (ht ▸ hcv l t)
  -- contraction of legs `2, …` with the covectors `c`; legs 0 and 1 stay free
  have key : ∀ x y : Fin (n + 1) → K,
      ∑ j, w j * ((∑ i, x i * A 0 i j) * ((∑ i, y i * A 1 i j) * κ j)) =
        ∑ k, x k * (y k * ∏ l, c l k) := by
    intro x y
    have := hT (Fin.cons x (Fin.cons y c : Fin (q + 1) → Fin (n + 1) → K))
    simpa [Fin.prod_univ_succ, hκ] using this
  -- the contracted diagonal matrix is singular
  obtain ⟨v, hv0, hv⟩ := exists_annihilator (A 0) σ
  have hvγ : ∀ i1, v i1 * ∏ l, c l i1 = 0 := by
    intro i1
    have := key v (Pi.single i1 1)
    rw [Finset.sum_eq_zero] at this
    · rw [eq_comm, Finset.sum_eq_single i1] at this
      · simpa using this
      · intro k _ hk; simp [hk]
      · simp
    · intro j _
      by_cases hj : ∃ t, σ t = j
      · obtain ⟨t, rfl⟩ := hj; rw [hv t]; ring
      · rw [hκ0 j fun t ht => hj ⟨t, ht⟩]; ring
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hv0
  have hγ : ∏ l, c l i0 = 0 := (mul_eq_zero.mp (hvγ i0)).resolve_left hi0
  refine ⟨i0, ?_⟩
  set x : Fin n → K := fun t => w (σ t) * A 0 i0 (σ t) * κ (σ t) with hx
  have hrow : ∀ i1, ∑ t, A 1 i1 (σ t) * x t = 0 := by
    intro i1
    have := key (Pi.single i0 1) (Pi.single i1 1)
    have hr : ∑ k, (Pi.single i0 (1:K) : Fin (n+1) → K) k *
        ((Pi.single i1 (1:K) : Fin (n+1) → K) k * ∏ l, c l k) = 0 := by
      rw [Finset.sum_eq_single i0]
      · simp [hγ]
      · intro k _ hk; simp [Pi.single_apply, hk]
      · simp
    rw [hr] at this
    rw [← this]
    refine Fintype.sum_of_injective σ hσ _ _ ?_ ?_
    · intro j hj
      have : κ j = 0 := hκ0 j fun t ht => hj ⟨t, ht⟩
      rw [this]; ring
    · intro t; simp [hx, Pi.single_apply]; ring
  obtain ⟨j0, hj0⟩ : ∃ j0, ∀ t, σ t ≠ j0 := by
    by_contra h
    simp only [not_exists, not_forall, not_not] at h
    have : Function.Surjective σ := fun j => by obtain ⟨t, ht⟩ := h j; exact ⟨t, ht⟩
    have := Fintype.card_le_of_surjective σ this
    simp at this; omega
  have he : Function.Injective (Fin.cons j0 σ : Fin (n + 1) → Fin m) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨t, ht⟩ => hj0 t ht, hσ⟩
  have hx0 : (Fin.cons 0 x : Fin (n + 1) → K) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero (hFS 1 _ he) ?_
    funext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hrow i]
  intro t
  have := congrFun hx0 t.succ
  simp only [Fin.cons_succ, Pi.zero_apply, hx] at this
  rcases mul_eq_zero.mp this with h | h
  · exact (mul_eq_zero.mp h).resolve_left (hw _)
  · exact absurd h (hκσ t)

/-! ## Pigeonhole end -/

theorem lt_choose {n m : ℕ} (hn : 1 ≤ n) (hm : n + 2 ≤ m) : n + 1 < m.choose n := by
  have h1 : (n + 2).choose n ≤ m.choose n := Nat.choose_le_choose n hm
  have h2 : (n + 2).choose n = (n + 2).choose 2 := Nat.choose_symm_of_eq_add (by ring)
  have h3 : (n + 2).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 := Nat.choose_succ_succ _ _
  have h4 : 0 < (n + 1).choose 2 := Nat.choose_pos (by omega)
  rw [Nat.choose_one_right] at h3
  omega

/-- A full-spark `(n+1) × m` matrix with `m ≥ n+2` cannot have a common zero row on every
`n` columns. -/
theorem no_zero_pattern {K : Type*} [Field K] {n m : ℕ} (hn : 1 ≤ n) (hm : n + 2 ≤ m)
    (B : Fin (n + 1) → Fin m → K)
    (hFS : ∀ e : Fin (n + 1) → Fin m, Function.Injective e →
      (Matrix.of fun i k => B i (e k)).det ≠ 0)
    (hH : ∀ σ : Fin n → Fin m, Function.Injective σ → ∃ i, ∀ t, B i (σ t) = 0) : False := by
  classical
  have hH' : ∀ s : Finset (Fin m), s.card = n → ∃ i, ∀ j ∈ s, B i j = 0 := by
    intro s hs
    obtain ⟨i, hi⟩ := hH _ (s.orderEmbOfFin hs).injective
    refine ⟨i, fun j hj => ?_⟩
    have : j ∈ Set.range (s.orderEmbOfFin hs) := by
      rw [Finset.range_orderEmbOfFin]; exact hj
    obtain ⟨t, rfl⟩ := this
    exact hi t
  let f : Finset (Fin m) → Fin (n + 1) := fun s =>
    if h : s.card = n then Classical.choose (hH' s h) else 0
  have hf : ∀ s : Finset (Fin m), s.card = n → ∀ j ∈ s, B (f s) j = 0 := by
    intro s hs
    simp only [f, hs, ↓reduceDIte]
    exact Classical.choose_spec (hH' s hs)
  have hcard : (univ : Finset (Fin (n + 1))).card <
      (powersetCard n (univ : Finset (Fin m))).card := by
    simp only [card_univ, Fintype.card_fin, card_powersetCard]
    exact lt_choose hn hm
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := f) (fun _ _ => by simp)
  rw [mem_powersetCard] at hx hy
  have hu : n + 1 ≤ (x ∪ y).card := by
    by_contra hlt
    have h1 : x = x ∪ y := Finset.eq_of_subset_of_card_le subset_union_left (by omega)
    have h2 : y = x ∪ y := Finset.eq_of_subset_of_card_le subset_union_right (by omega)
    exact hxy (h1.trans h2.symm)
  obtain ⟨u, hu1, hu2⟩ := Finset.exists_subset_card_eq hu
  apply hFS _ (u.orderEmbOfFin hu2).injective
  refine Matrix.det_eq_zero_of_row_eq_zero (f x) fun k => ?_
  have hk : (u.orderEmbOfFin hu2) k ∈ x ∪ y := hu1 (Finset.orderEmbOfFin_mem _ _ _)
  simp only [Matrix.of_apply]
  rcases Finset.mem_union.mp hk with h | h
  · exact hf x hx.2 _ h
  · rw [hfxy]; exact hf y hy.2 _ h

/-- Partition of the columns outside `σ` into `q` blocks of `n` columns. -/
theorem exists_blocks {q n m : ℕ} (hm : m = (q + 1) * n) (σ : Fin n → Fin m)
    (hσ : Function.Injective σ) :
    ∃ g : Fin q → Fin n → Fin m, (∀ l, Function.Injective (g l)) ∧ (∀ l t t', g l t ≠ σ t') ∧
      ∀ j, (∃ t, σ t = j) ∨ ∃ l t, g l t = j := by
  classical
  set C : Finset (Fin m) := (univ.image σ)ᶜ with hC
  have hcard : C.card = q * n := by
    rw [hC, card_compl, card_image_of_injective _ hσ, card_univ, Fintype.card_fin,
      Fintype.card_fin, hm]
    rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
  let φ := C.equivFinOfCardEq hcard
  refine ⟨fun l t => (φ.symm (finProdFinEquiv (l, t))).1, fun l t t' h => ?_, ?_, ?_⟩
  · have := Subtype.val_injective h
    have := finProdFinEquiv.injective (φ.symm.injective this)
    simpa using this
  · intro l t t' h
    have hm' := (φ.symm (finProdFinEquiv (l, t))).2
    simp only at h
    rw [h, hC, mem_compl] at hm'
    exact hm' (mem_image_of_mem σ (mem_univ t'))
  · intro j
    by_cases hj : ∃ t, σ t = j
    · exact Or.inl hj
    · right
      have hjC : j ∈ C := by
        rw [hC, mem_compl, mem_image]
        rintro ⟨t, _, ht⟩; exact hj ⟨t, ht⟩
      refine ⟨(finProdFinEquiv.symm (φ ⟨j, hjC⟩)).1, (finProdFinEquiv.symm (φ ⟨j, hjC⟩)).2, ?_⟩
      show (φ.symm (finProdFinEquiv ((finProdFinEquiv.symm (φ ⟨j, hjC⟩)).1,
        (finProdFinEquiv.symm (φ ⟨j, hjC⟩)).2))).1 = j
      rw [Prod.mk.eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-! ## Reduction modulo a prime: full spark -/

/-- If every source outside the columns `e` is divisible by the prime `p`, the `e`-columns of
every leg have determinant prime to `p` (flattening identity `X * Y = 1` mod `p`). -/
theorem fullSpark_of_reduction {d r m : ℕ} (hd : 2 ≤ d) (a : Fin m → ℤ)
    (A : Fin d → Fin r → Fin m → ℤ)
    (hA : ∀ i : Fin d → Fin r, ∑ j, a j * ∏ l, A l (i l) j =
      ∑ k, if i = (fun _ => k) then (1 : ℤ) else 0)
    (l0 : Fin d) (e : Fin r → Fin m) (he : Function.Injective e) (p : ℕ) (hp : p.Prime)
    (hdiv : ∀ j, (∀ t, e t ≠ j) → (p : ℤ) ∣ a j) :
    (Matrix.of fun i k => A l0 i (e k)).det ≠ 0 := by
  classical
  have := Fact.mk hp
  obtain ⟨l1, hl1⟩ : ∃ l1 : Fin d, l1 ≠ l0 := by
    by_cases h : l0 = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h⟩
  let X : Matrix (Fin r) (Fin r) (ZMod p) := Matrix.of fun i t => (A l0 i (e t) : ZMod p)
  let Y : Matrix (Fin r) (Fin r) (ZMod p) := Matrix.of fun t k =>
    (a (e t) : ZMod p) * ∏ l ∈ univ.erase l0, (A l k (e t) : ZMod p)
  have hXY : X * Y = 1 := by
    ext i0 k
    let ι : Fin d → Fin r := Function.update (fun _ => k) l0 i0
    have h := congrArg (Int.cast : ℤ → ZMod p) (hA ι)
    push_cast at h
    have hR : (∑ k', if ι = (fun _ => k') then (1 : ZMod p) else 0) =
        (1 : Matrix _ _ _) i0 k := by
      rw [Matrix.one_apply]
      by_cases hik : i0 = k
      · subst hik
        have hι : ι = fun _ => i0 := by
          funext l; simp only [ι, Function.update_apply]; split_ifs <;> simp_all
        rw [hι, Finset.sum_eq_single i0]
        · simp
        · intro b _ hb; simp only [ite_eq_right_iff]
          intro hc; exact absurd (congrFun hc l0).symm hb
        · simp
      · simp only [hik]
        refine Finset.sum_eq_zero fun k' _ => ?_
        simp only [ite_eq_right_iff]
        intro hc
        have h0 := congrFun hc l0; have h1 := congrFun hc l1
        simp [ι, hl1] at h0 h1
        exact absurd (h0.trans h1.symm) hik
    rw [← hR, ← h, Matrix.mul_apply]
    refine Fintype.sum_of_injective e he _ _ ?_ ?_
    · intro j hj
      have : (a j : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hdiv j fun t ht => hj ⟨t, ht⟩)
      rw [this, zero_mul]
    · intro t
      simp only [X, Y, Matrix.of_apply]
      rw [← Finset.mul_prod_erase _ _ (mem_univ l0)]
      have : ∀ l ∈ univ.erase l0, (A l (ι l) (e t) : ZMod p) = A l k (e t) := by
        intro l hl
        simp [ι, (mem_erase.mp hl).1]
      rw [Finset.prod_congr rfl this]
      simp [ι]; ring
  intro h0
  have hdet : X.det * Y.det = 1 := by rw [← Matrix.det_mul, hXY, Matrix.det_one]
  have : X.det = ((Matrix.of fun i k => A l0 i (e k)).det : ZMod p) := by
    rw [show ((Matrix.of fun i k => A l0 i (e k)).det : ZMod p) =
      (Int.castRingHom (ZMod p)) (Matrix.of fun i k => A l0 i (e k)).det from rfl,
      RingHom.map_det]
    rfl
  rw [this, h0] at hdet
  simp at hdet

/-! ## The weights: one prime per `r`-subset of sources -/

/-- An injective family of primes indexed by subsets of `Fin m`. -/
noncomputable def primeOf (m : ℕ) (S : Finset (Fin m)) : ℕ :=
  Nat.nth Nat.Prime (Fintype.equivFin (Finset (Fin m)) S)

theorem primeOf_prime (m : ℕ) (S : Finset (Fin m)) : (primeOf m S).Prime :=
  Nat.prime_nth_prime _

theorem primeOf_injective (m : ℕ) : Function.Injective (primeOf m) :=
  (Nat.nth_injective Nat.infinite_setOfPred_prime).comp
    (Fin.val_injective.comp (Fintype.equivFin _).injective)

/-- `a_j = ∏_{S r-subset, j ∉ S} p_S` (the paper's `∏_{E ∋ j} p_E` with `E = Sᶜ`). -/
noncomputable def srcW (m r : ℕ) (j : Fin m) : ℤ :=
  ∏ S ∈ (univ.powersetCard r).filter (fun S => j ∉ S), (primeOf m S : ℤ)

theorem srcW_ne_zero (m r : ℕ) (j : Fin m) : srcW m r j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun S _ => Int.natCast_ne_zero.mpr (primeOf_prime m S).ne_zero

theorem srcW_dvd {m r : ℕ} (S : Finset (Fin m)) (hS : S.card = r) (j : Fin m) (hj : j ∉ S) :
    (primeOf m S : ℤ) ∣ srcW m r j :=
  Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hS⟩, hj⟩)

/-- (i) Local matching: at `p_S` exactly the sources in `S` are units; at any other prime
all sources are units. -/
theorem valCond_srcW {m r : ℕ} (hrm : r ≤ m) : ValCond (srcW m r) (fun _ : Fin r => (1 : ℤ)) := by
  classical
  intro p hp
  obtain ⟨S, hS, hSu⟩ : ∃ S : Finset (Fin m), S.card = r ∧ ∀ j ∈ S, ¬ (p : ℤ) ∣ srcW m r j := by
    have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have aux : ∀ (S : Finset (Fin m)) j, j ∈ S →
        (∀ S' : Finset (Fin m), S'.card = r → primeOf m S' = p → S' = S) →
        ¬ (p : ℤ) ∣ srcW m r j := by
      intro S j hj huniq hdvd
      obtain ⟨S', hS', hdv⟩ := hpI.exists_mem_finset_dvd hdvd
      simp only [mem_filter, mem_powersetCard] at hS'
      have h1 : p ∣ primeOf m S' := Int.natCast_dvd_natCast.mp hdv
      have hpe : p = primeOf m S' := (Nat.prime_dvd_prime_iff_eq hp (primeOf_prime _ _)).mp h1
      have h2 := huniq S' hS'.1.2 hpe.symm
      exact hS'.2 (h2 ▸ hj)
    by_cases h : ∃ S : Finset (Fin m), S.card = r ∧ primeOf m S = p
    · obtain ⟨S, hS, hSp⟩ := h
      exact ⟨S, hS, fun j hj => aux S j hj fun S' _ hS'p =>
        primeOf_injective m (hS'p.trans hSp.symm)⟩
    · obtain ⟨S, -, hS⟩ :=
        Finset.exists_subset_card_eq (s := (univ : Finset (Fin m))) (by simpa using hrm)
      exact ⟨S, hS, fun j hj => aux S j hj fun S' hS' hS'p => absurd ⟨S', hS', hS'p⟩ h⟩
  refine ⟨(S.orderEmbOfFin hS).toEmbedding, fun i k hk => ?_⟩
  have hmem : (S.orderEmbOfFin hS) i ∈ S := Finset.orderEmbOfFin_mem _ _ _
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · exact absurd (dvd_trans (dvd_pow_self _ hk0.ne') hk) (hSu _ hmem)

/-! ## No integral restriction -/

/-- (ii)+(iii): `D_{q+2}(a)` does not restrict to `D_{q+2}(1,…,1)` over `ℤ` when
`m = (q+1) n`, `n ≥ 1`, `m ≥ n + 2`. -/
theorem not_restricts_srcW {q n m : ℕ} (hm : m = (q + 1) * n) (hn : 1 ≤ n) (hmn : n + 2 ≤ m) :
    ¬ Restricts ℤ (q + 2) m (n + 1) (srcW m (n + 1)) (fun _ => 1) := by
  classical
  rintro ⟨A, hA⟩
  have hA' : ∀ i : Fin (q + 2) → Fin (n + 1), ∑ j, srcW m (n + 1) j * ∏ l, A l (i l) j =
      ∑ k, if i = (fun _ => k) then (1 : ℤ) else 0 := by
    intro i
    have := hA i
    simp only [Int.cast_id] at this
    rw [this]; rfl
  -- (ii) every leg is full spark over `ℤ`
  have hFSZ : ∀ l (e : Fin (n + 1) → Fin m), Function.Injective e →
      (Matrix.of fun i k => A l i (e k)).det ≠ 0 := by
    intro l e he
    refine fullSpark_of_reduction (by omega) _ A hA' l e he (primeOf m (univ.image e))
      (primeOf_prime _ _) fun j hj => srcW_dvd _ ?_ j ?_
    · rw [card_image_of_injective _ he]; simp
    · simp only [mem_image, mem_univ, true_and, not_exists]; exact hj
  -- pass to `ℚ`
  let Aq : Fin (q + 2) → Fin (n + 1) → Fin m → ℚ := fun l i j => (A l i j : ℚ)
  let wq : Fin m → ℚ := fun j => (srcW m (n + 1) j : ℚ)
  have hw : ∀ j, wq j ≠ 0 := fun j => Int.cast_ne_zero.mpr (srcW_ne_zero _ _ j)
  have hFSQ : ∀ l (e : Fin (n + 1) → Fin m), Function.Injective e →
      (Matrix.of fun i k => Aq l i (e k)).det ≠ 0 := by
    intro l e he
    have h := RingHom.map_det (Int.castRingHom ℚ) (Matrix.of fun i k => A l i (e k))
    have h' : (Matrix.of fun i k => Aq l i (e k)) =
        (Int.castRingHom ℚ).mapMatrix (Matrix.of fun i k => A l i (e k)) := rfl
    rw [h', ← h]
    exact Int.cast_ne_zero.mpr (hFSZ l e he)
  have hTQ := contract Aq wq (fun i => by
    have := congrArg (Int.cast : ℤ → ℚ) (hA' i)
    push_cast at this
    exact this)
  -- (iii) hyperplane lemma for every block, then the pigeonhole end
  refine no_zero_pattern hn hmn (Aq 0) (hFSQ 0) fun σ hσ => ?_
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_blocks hm σ hσ
  exact hyperplane Aq wq hw hTQ hFSQ σ hσ g hg1 hg2 hg3 (by omega)

/-! ## Sharpness -/

/-- **Sharpness (Thm. 1.2).** For `d ≥ 3`, `r ≥ 2` there are nonzero weights with
`m = (d-1)(r-1)` sources satisfying the matching condition at every prime, with no integral
restriction. -/
theorem sharp_general {d r : ℕ} (hd : 3 ≤ d) (hr : 2 ≤ r) :
    ∃ (a : Fin ((d - 1) * (r - 1)) → ℤ) (b : Fin r → ℤ), (∀ j, a j ≠ 0) ∧ (∀ i, b i ≠ 0) ∧
      ValCond a b ∧ ¬ Restricts ℤ d ((d - 1) * (r - 1)) r a b := by
  by_cases h32 : d = 3 ∧ r = 2
  · obtain ⟨rfl, rfl⟩ := h32
    exact ⟨![2, 3], ![1, 6], by decide, by decide, sharp_3_2.1, sharp_3_2.2⟩
  · obtain ⟨q, rfl⟩ : ∃ q, d = q + 2 := ⟨d - 2, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    have hm : (q + 2 - 1) * (n + 1 - 1) = (q + 1) * n := by
      rw [show q + 2 - 1 = q + 1 by omega, show n + 1 - 1 = n by omega]
    have hmn : n + 2 ≤ (q + 2 - 1) * (n + 1 - 1) := by
      rw [hm]
      rcases Nat.lt_or_ge 1 n with h | h
      · nlinarith
      · have hn1 : n = 1 := by omega
        subst hn1
        omega
    exact ⟨srcW _ (n + 1), fun _ => 1, srcW_ne_zero _ _, fun _ => one_ne_zero,
      valCond_srcW (by omega), not_restricts_srcW hm (by omega) hmn⟩

end IDT
