import IDT.Basic
import IDT.Lift

/-!
# Prop. 3.6: global gluing of local templates (existence form)

Paper: Proposition 3.6 (Gluing), existence form via prime factorization and the CRT.

The local template theorem Prop. 3.4 is taken as a hypothesis `TemplateSpec d m r` (it is
proved in a separate file). From it and the valuation matching condition we build integer
source nodes `S` and a shift `t` such that every weighted Lagrange gate
`(b_i / a_j) * gate S (S ∘ B + t) (d-1) i j` is an integer, and conclude with `lift` (Prop. 3.3).

This is an *existence* proof: it uses the finite set of primes dividing `∏ |a_j|` and the
prime factors of the gate denominators, together with Mathlib's ideal-theoretic CRT over `ℤ`.
It makes no claim about algorithms, running time or the size of the integers produced.

* `gateNum`, `gateDen`: the gate as an integer polynomial quotient (`gate_eq_div`).
* `gateNum_congr`, `gateDen_congr`: both are preserved by congruences of the nodes.
* `gateNum_zero`: at shift `0` the numerator is `δ_{j, B i}` times the denominator.
* `crt_prime_pow`, `dvd_of_local`, `padicValInt_eq_of_dvd_sub`: arithmetic tools.
* `template_dvd`: the Prop. 3.4 valuation bound in divisibility form.
* `exists_nodes`, `sufficiency_of_template`.
-/

open Finset

namespace IDT

/-- The local template statement Prop. 3.4, used here as a hypothesis. -/
def TemplateSpec (d m r : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (α : Fin m → ℕ) (β : Fin r → ℕ) (f : Fin r ↪ Fin m),
    (∀ i, α (f i) ≤ β i) → ∀ (B : Fin r ↪ Fin m),
      ∃ (S : Fin m → ℤ) (t : ℤ), Function.Injective S ∧
        Function.Injective (fun i => S (B i) + t) ∧
        ∀ i j, (let Q := gate (fun j => (S j : ℚ)) (fun i => (S (B i) + t : ℚ)) (d - 1) i j;
          Q = 0 ∨ (α j : ℤ) ≤ padicValRat p Q + β i)

/-! ## 1. The gate as a quotient of integer polynomials -/

/-- Gate numerator `∏_{u≠j} (T_i - S_u) * ∏_{k≠i} (S_j - T_k)^e` with `T = S ∘ B + t`. -/
def gateNum {R : Type*} [CommRing R] {m r : ℕ} (B : Fin r ↪ Fin m) (e : ℕ) (S : Fin m → R)
    (t : R) (i : Fin r) (j : Fin m) : R :=
  (∏ u ∈ univ.erase j, (S (B i) + t - S u)) * (∏ k ∈ univ.erase i, (S j - (S (B k) + t))) ^ e

/-- Gate denominator `∏_{u≠j} (S_j - S_u) * ∏_{k≠i} (S_{B i} - S_{B k})^e` (no shift). -/
def gateDen {R : Type*} [CommRing R] {m r : ℕ} (B : Fin r ↪ Fin m) (e : ℕ) (S : Fin m → R)
    (i : Fin r) (j : Fin m) : R :=
  (∏ u ∈ univ.erase j, (S j - S u)) * (∏ k ∈ univ.erase i, (S (B i) - S (B k))) ^ e

lemma map_gateNum {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') {m r : ℕ}
    (B : Fin r ↪ Fin m) (e : ℕ) (S : Fin m → R) (t : R) (i : Fin r) (j : Fin m) :
    φ (gateNum B e S t i j) = gateNum B e (fun u => φ (S u)) (φ t) i j := by
  simp [gateNum, map_prod]

lemma map_gateDen {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') {m r : ℕ}
    (B : Fin r ↪ Fin m) (e : ℕ) (S : Fin m → R) (i : Fin r) (j : Fin m) :
    φ (gateDen B e S i j) = gateDen B e (fun u => φ (S u)) i j := by
  simp [gateDen, map_prod]

lemma gate_eq_div {m r : ℕ} (B : Fin r ↪ Fin m) (e : ℕ) (S : Fin m → ℚ) (t : ℚ)
    (i : Fin r) (j : Fin m) :
    gate S (fun i => S (B i) + t) e i j = gateNum B e S t i j / gateDen B e S i j := by
  unfold gate gateNum gateDen
  rw [prod_div_distrib, prod_div_distrib, div_pow, div_mul_div_comm]
  congr 3
  exact prod_congr rfl fun k _ => by ring

lemma gateDen_ne_zero {R : Type*} [CommRing R] [IsDomain R] {m r : ℕ} (B : Fin r ↪ Fin m)
    (e : ℕ) (S : Fin m → R) (hS : Function.Injective S) (i : Fin r) (j : Fin m) :
    gateDen B e S i j ≠ 0 := by
  unfold gateDen
  refine mul_ne_zero (prod_ne_zero_iff.2 fun u hu => sub_ne_zero.2 fun h => ?_)
    (pow_ne_zero _ (prod_ne_zero_iff.2 fun k hk => sub_ne_zero.2 fun h => ?_))
  · exact (ne_of_mem_erase hu) (hS h).symm
  · exact (ne_of_mem_erase hk) (B.injective (hS h)).symm

/-- At shift `0` the gate numerator is the cardinal value `δ_{j, B i}` times the denominator. -/
lemma gateNum_zero {R : Type*} [CommRing R] {m r : ℕ} (B : Fin r ↪ Fin m) (e : ℕ)
    (S : Fin m → R) (i : Fin r) (j : Fin m) :
    gateNum B e S 0 i j = if j = B i then gateDen B e S i j else 0 := by
  split_ifs with h
  · subst h; simp [gateNum, gateDen]
  · unfold gateNum
    rw [prod_eq_zero (i := B i) (mem_erase.2 ⟨fun h' => h h'.symm, mem_univ _⟩) (by simp),
      zero_mul]

/-- The gate numerator is an integer polynomial: congruent nodes give congruent values. -/
lemma gateNum_congr {m r : ℕ} (B : Fin r ↪ Fin m) (e : ℕ) (M : ℕ) (S S' : Fin m → ℤ)
    (t t' : ℤ) (hS : ∀ u, (M : ℤ) ∣ S u - S' u) (ht : (M : ℤ) ∣ t - t') (i : Fin r)
    (j : Fin m) : (M : ℤ) ∣ gateNum B e S t i j - gateNum B e S' t' i j := by
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h1 := map_gateNum (Int.castRingHom (ZMod M)) B e S t i j
  have h2 := map_gateNum (Int.castRingHom (ZMod M)) B e S' t' i j
  simp only [eq_intCast] at h1 h2
  rw [h1, h2]
  have hS' : (fun u => ((S' u : ℤ) : ZMod M)) = fun u => ((S u : ℤ) : ZMod M) :=
    funext fun u => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (hS u)
  rw [hS', (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ht]

/-- The gate denominator is an integer polynomial: congruent nodes give congruent values. -/
lemma gateDen_congr {m r : ℕ} (B : Fin r ↪ Fin m) (e : ℕ) (M : ℕ) (S S' : Fin m → ℤ)
    (hS : ∀ u, (M : ℤ) ∣ S u - S' u) (i : Fin r) (j : Fin m) :
    (M : ℤ) ∣ gateDen B e S i j - gateDen B e S' i j := by
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h1 := map_gateDen (Int.castRingHom (ZMod M)) B e S i j
  have h2 := map_gateDen (Int.castRingHom (ZMod M)) B e S' i j
  simp only [eq_intCast] at h1 h2
  rw [h1, h2]
  have hS' : (fun u => ((S' u : ℤ) : ZMod M)) = fun u => ((S u : ℤ) : ZMod M) :=
    funext fun u => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (hS u)
  rw [hS']

/-! ## 2. Arithmetic tools -/

/-- CRT over `ℤ` for prime-power moduli at distinct primes. -/
lemma crt_prime_pow (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (k : ℕ → ℕ) (x : ℕ → ℤ) :
    ∃ y : ℤ, ∀ p ∈ s, (p : ℤ) ^ k p ∣ y - x p := by
  have hcop : Pairwise (Function.onFun IsCoprime
      (fun p : s => Ideal.span {((p : ℕ) : ℤ) ^ k p})) := by
    intro p q hpq
    simp only [Function.onFun, Ideal.isCoprime_span_singleton_iff]
    refine IsCoprime.pow ?_
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact (Nat.coprime_primes (hs _ p.2) (hs _ q.2)).2 fun h => hpq (Subtype.ext h)
  obtain ⟨y, hy⟩ := Ideal.exists_forall_sub_mem_ideal hcop (fun p => x p)
  exact ⟨y, fun p hp => Ideal.mem_span_singleton.1 (hy ⟨p, hp⟩)⟩

/-- Divisibility over `ℤ` is local: `A ∣ X` if `q ^ v_q(A) ∣ X` at every prime `q`. -/
lemma dvd_of_local (A X : ℤ) (hA : A ≠ 0)
    (h : ∀ q : ℕ, q.Prime → (q : ℤ) ^ padicValInt q A ∣ X) : A ∣ X := by
  rw [← Int.natAbs_dvd_natAbs, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro q k hq hk
  have : Fact q.Prime := ⟨hq⟩
  have hk' : (q : ℤ) ^ k ∣ A := by
    rw [← Int.natAbs_dvd_natAbs]; simpa [Int.natAbs_pow] using hk
  have hle := ((padicValInt_dvd_iff k A).1 hk').resolve_left hA
  have := (pow_dvd_pow (q : ℤ) hle).trans (h q hq)
  rw [← Int.natAbs_dvd_natAbs] at this
  simpa [Int.natAbs_pow] using this

/-- Valuation stability: a congruence modulo a high power of `p` preserves `v_p`. -/
lemma padicValInt_eq_of_dvd_sub (p : ℕ) [Fact p.Prime] (x y : ℤ) (hy : y ≠ 0) (K : ℕ)
    (hK : padicValInt p y < K) (h : (p : ℤ) ^ K ∣ x - y) :
    padicValInt p x = padicValInt p y := by
  have hdy : (p : ℤ) ^ padicValInt p y ∣ x - y := (pow_dvd_pow _ hK.le).trans h
  have hx : (p : ℤ) ^ padicValInt p y ∣ x := by
    have := dvd_add hdy (padicValInt_dvd (p := p) y); rwa [sub_add_cancel] at this
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := ((padicValInt_dvd_iff K y).1 (by simpa using h)).resolve_left hy
    omega
  have hle := ((padicValInt_dvd_iff _ x).1 hx).resolve_left hx0
  by_contra hne
  have hlt : padicValInt p y + 1 ≤ padicValInt p x := by omega
  have h1 : (p : ℤ) ^ (padicValInt p y + 1) ∣ x := (pow_dvd_pow _ hlt).trans (padicValInt_dvd x)
  have h2 : (p : ℤ) ^ (padicValInt p y + 1) ∣ x - y := (pow_dvd_pow _ (by omega)).trans h
  have h3 : (p : ℤ) ^ (padicValInt p y + 1) ∣ y := by
    have := dvd_sub h1 h2; rwa [sub_sub_cancel] at this
  have := ((padicValInt_dvd_iff _ y).1 h3).resolve_left hy
  omega

/-! ## 3. The template bound in divisibility form -/

lemma gate_cast_eq {m r : ℕ} (B : Fin r ↪ Fin m) (e : ℕ) (S : Fin m → ℤ) (t : ℤ)
    (i : Fin r) (j : Fin m) :
    gate (fun j => (S j : ℚ)) (fun i => (S (B i) + t : ℚ)) e i j =
      ((gateNum B e S t i j : ℤ) : ℚ) / ((gateDen B e S i j : ℤ) : ℚ) := by
  have h1 := map_gateNum (Int.castRingHom ℚ) B e S t i j
  have h2 := map_gateDen (Int.castRingHom ℚ) B e S i j
  simp only [eq_intCast] at h1 h2
  rw [h1, h2]
  exact gate_eq_div B e (fun j => (S j : ℚ)) (t : ℚ) i j

/-- The Prop. 3.4 valuation bound for a template, in divisibility form:
`p ^ (α_j + v_p(D_ij)) ∣ p ^ β_i * N_ij`. -/
lemma template_dvd {d m r : ℕ} (p : ℕ) [Fact p.Prime] (B : Fin r ↪ Fin m) (S : Fin m → ℤ)
    (t : ℤ) (hS : Function.Injective S) (α : Fin m → ℕ) (β : Fin r → ℕ) (i : Fin r)
    (j : Fin m)
    (h : let Q := gate (fun j => (S j : ℚ)) (fun i => (S (B i) + t : ℚ)) (d - 1) i j;
      Q = 0 ∨ (α j : ℤ) ≤ padicValRat p Q + β i) :
    (p : ℤ) ^ (α j + padicValInt p (gateDen B (d - 1) S i j)) ∣
      (p : ℤ) ^ β i * gateNum B (d - 1) S t i j := by
  dsimp only at h
  rw [gate_cast_eq] at h
  set N := gateNum B (d - 1) S t i j
  set D := gateDen B (d - 1) S i j
  have hD : D ≠ 0 := gateDen_ne_zero B _ S hS i j
  by_cases hN : N = 0
  · rw [hN, mul_zero]; exact dvd_zero _
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  rcases h with h | h
  · exact absurd h (div_ne_zero hNq hDq)
  rw [padicValRat.div hNq hDq, padicValRat.of_int, padicValRat.of_int] at h
  have hle : α j + padicValInt p D ≤ β i + padicValInt p N := by omega
  refine (pow_dvd_pow (p : ℤ) hle).trans ?_
  rw [pow_add]
  exact mul_dvd_mul_left _ (padicValInt_dvd N)

/-! ## 4. Size bookkeeping -/

lemma r_le_m {d m r : ℕ} (hd : 3 ≤ d) (hr : 1 ≤ r) (hm : (d - 1) * (r - 1) + 1 ≤ m) :
    r ≤ m := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 3 := ⟨d - 3, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel, show d' + 3 - 1 = d' + 2 by omega] at hm
  nlinarith

lemma lift_size {d m r : ℕ} (hd : 3 ≤ d) (hr : 1 ≤ r) (hm : (d - 1) * (r - 1) + 1 ≤ m) :
    d * (r - 1) + 2 ≤ m + r := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 3 := ⟨d - 3, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel, show d' + 3 - 1 = d' + 2 by omega] at hm ⊢
  nlinarith

/-! ## 5. Gluing -/

/-- **Prop. 3.6 (existence form).** Given the local template theorem Prop. 3.4 (`TemplateSpec`) and
the valuation matching condition, there are distinct rational source nodes `S`, distinct
target nodes `T` disjoint from `S`, such that every weighted gate `(b_i/a_j) Q_ij` is an
integer. The nodes are integers: `S` by CRT over the primes of `∏ |a_j|`, `T = S ∘ B + t`
with `t` by CRT over those primes and the primes of the gate denominators. -/
theorem exists_nodes {d m r : ℕ} (hd : 3 ≤ d) (hr : 1 ≤ r) (hm : (d - 1) * (r - 1) + 1 ≤ m)
    (htemp : TemplateSpec d m r) (a : Fin m → ℤ) (b : Fin r → ℤ) (ha : ∀ j, a j ≠ 0)
    (hb : ∀ i, b i ≠ 0) (hv : ValCond a b) :
    ∃ (S : Fin m → ℚ) (T : Fin r → ℚ), Function.Injective S ∧ Function.Injective T ∧
      (∀ i j, T i ≠ S j) ∧ ∀ i j, ∃ z : ℤ, ((b i : ℚ) / a j) * gate S T (d - 1) i j = z := by
  classical
  set e := d - 1 with he
  set B : Fin r ↪ Fin m := Fin.castLEEmb (r_le_m hd hr hm)
  -- local templates at every prime (Prop. 3.4), with one common label map `B`
  have htd : ∀ p : ℕ, ∃ (S' : Fin m → ℤ) (t' : ℤ), p.Prime → Function.Injective S' ∧
      ∀ i j, (p : ℤ) ^ (padicValInt p (a j) + padicValInt p (gateDen B e S' i j)) ∣
        (p : ℤ) ^ padicValInt p (b i) * gateNum B e S' t' i j := by
    intro p
    by_cases hp : p.Prime
    · have := Fact.mk hp
      obtain ⟨f, hf⟩ := hv p hp
      have hαβ : ∀ i, padicValInt p (a (f i)) ≤ padicValInt p (b i) := fun i =>
        ((padicValInt_dvd_iff _ _).1 (hf i _ (padicValInt_dvd _))).resolve_left (hb i)
      obtain ⟨S', t', hS', -, hQ⟩ := htemp p (fun j => padicValInt p (a j))
        (fun i => padicValInt p (b i)) f hαβ B
      exact ⟨S', t', fun _ => ⟨hS', fun i j => template_dvd (d := d) p B S' t' hS'
        (fun j => padicValInt p (a j)) (fun i => padicValInt p (b i)) i j (hQ i j)⟩⟩
    · exact ⟨0, 0, fun h => absurd h hp⟩
  choose SP tP hSP using htd
  -- controlled primes: those dividing some source weight
  set P := (∏ j, (a j).natAbs).primeFactors with hPdef
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  set K : ℕ → ℕ := fun p => ∑ j, padicValInt p (a j) +
    ∑ i, ∑ j, padicValInt p (gateDen B e (SP p) i j) + 1 with hKdef
  have hKa : ∀ p j, padicValInt p (a j) ≤ ∑ j, padicValInt p (a j) := fun p j =>
    single_le_sum (f := fun j => padicValInt p (a j)) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hKD : ∀ p i j, padicValInt p (gateDen B e (SP p) i j) ≤
      ∑ i, ∑ j, padicValInt p (gateDen B e (SP p) i j) := fun p i j =>
    (single_le_sum (f := fun j => padicValInt p (gateDen B e (SP p) i j))
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, padicValInt p (gateDen B e (SP p) i j))
        (fun _ _ => Nat.zero_le _) (mem_univ i))
  -- sources by CRT: `S_j ≡ S^(p)_j mod p^(K p)` for `p ∈ P`, made distinct by `+ j M`
  set M : ℤ := ∏ p ∈ P, (p : ℤ) ^ K p with hMdef
  have hMpos : 0 < M :=
    prod_pos fun p hp => pow_pos (by exact_mod_cast (hPprime p hp).pos) _
  have hy : ∀ j : Fin m, ∃ y : ℤ, ∀ p ∈ P, (p : ℤ) ^ K p ∣ y - SP p j :=
    fun j => crt_prime_pow P hPprime K (fun p => SP p j)
  choose y hy using hy
  set S : Fin m → ℤ := fun j => y j % M + ((j : ℕ) : ℤ) * M with hSdef
  have hSc : ∀ p ∈ P, ∀ u, (p : ℤ) ^ K p ∣ S u - SP p u := by
    intro p hp u
    have h1 : (p : ℤ) ^ K p ∣ M := dvd_prod_of_mem _ hp
    have : S u - SP p u = (y u - SP p u) + M * (((u : ℕ) : ℤ) - y u / M) := by
      simp only [hSdef]; rw [Int.emod_def]; ring
    rw [this]
    exact dvd_add (hy u p hp) (dvd_mul_of_dvd_left h1 _)
  have hSinj : Function.Injective S := by
    have key : ∀ u, S u / M = ((u : ℕ) : ℤ) := fun u => by
      simp only [hSdef]
      rw [Int.add_mul_ediv_right _ _ hMpos.ne',
        Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ hMpos.ne') (Int.emod_lt_of_pos _ hMpos),
        zero_add]
    intro u w h
    have := congrArg (· / M) h
    simp only [key] at this
    exact Fin.ext (by exact_mod_cast this)
  have hD0 : ∀ i j, gateDen B e S i j ≠ 0 := gateDen_ne_zero B e S hSinj
  -- denominator stability at controlled primes
  have hDstab : ∀ p ∈ P, ∀ i j,
      padicValInt p (gateDen B e S i j) = padicValInt p (gateDen B e (SP p) i j) := by
    intro p hp i j
    have := Fact.mk (hPprime p hp)
    refine padicValInt_eq_of_dvd_sub p _ _
      (gateDen_ne_zero B e (SP p) (hSP p (hPprime p hp)).1 i j) (K p) ?_ ?_
    · have := hKD p i j; simp only [hKdef]; omega
    · have := gateDen_congr B e (p ^ K p) S (SP p) (fun u => by push_cast; exact hSc p hp u) i j
      push_cast at this; exact this
  -- the shift by CRT: `t ≡ t_p mod p^(K p)` for `p ∈ P`, `t ≡ 0 mod q^(v_q(Dt))` otherwise
  set Dt : ℤ := ∏ i, ∏ j, gateDen B e S i j with hDtdef
  have hDt : Dt ≠ 0 := prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j _ => hD0 i j
  have hDdvd : ∀ i j, gateDen B e S i j ∣ Dt := fun i j =>
    (dvd_prod_of_mem (fun j => gateDen B e S i j) (mem_univ j)).trans
      (dvd_prod_of_mem (fun i => ∏ j, gateDen B e S i j) (mem_univ i))
  set Q := ((∏ j, (a j).natAbs) * Dt.natAbs).primeFactors with hQdef
  have hQprime : ∀ q ∈ Q, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
  have hA0 : (∏ j, (a j).natAbs) ≠ 0 :=
    prod_ne_zero_iff.2 fun j _ => Int.natAbs_ne_zero.2 (ha j)
  have hPQ : P ⊆ Q := Nat.primeFactors_mono (dvd_mul_right _ _)
    (mul_ne_zero hA0 (Int.natAbs_ne_zero.2 hDt))
  set E : ℕ → ℕ := fun q => if q ∈ P then K q else padicValInt q Dt with hEdef
  set x : ℕ → ℤ := fun q => if q ∈ P then tP q else 0 with hxdef
  obtain ⟨y0, hy0⟩ := crt_prime_pow Q hQprime E x
  set M' : ℤ := ∏ q ∈ Q, (q : ℤ) ^ E q with hM'def
  have hM'pos : 0 < M' :=
    prod_pos fun q hq => pow_pos (by exact_mod_cast (hQprime q hq).pos) _
  set Bd : ℤ := 2 * ∑ j, |S j| + 1 with hBd
  set t : ℤ := y0 + M' * (|y0| + Bd) with htdef
  have htc : ∀ q ∈ Q, (q : ℤ) ^ E q ∣ t - x q := by
    intro q hq
    have : t - x q = (y0 - x q) + M' * (|y0| + Bd) := by simp only [htdef]; ring
    rw [this]
    exact dvd_add (hy0 q hq) (dvd_mul_of_dvd_left (dvd_prod_of_mem _ hq) _)
  have htP : ∀ p ∈ P, (p : ℤ) ^ K p ∣ t - tP p := by
    intro p hp
    have := htc p (hPQ hp)
    simpa [hEdef, hxdef, hp] using this
  have ht0 : ∀ q : ℕ, q.Prime → q ∉ P → (q : ℤ) ^ padicValInt q Dt ∣ t := by
    intro q hq hqP
    by_cases hqQ : q ∈ Q
    · have := htc q hqQ
      simpa [hEdef, hxdef, hqP] using this
    · have : padicValInt q Dt = 0 := by
        refine padicValInt.eq_zero_of_not_dvd fun hdvd => hqQ ?_
        rw [hQdef, Nat.mem_primeFactors]
        refine ⟨hq, dvd_mul_of_dvd_right (Int.natCast_dvd.1 hdvd) _, ?_⟩
        exact mul_ne_zero hA0 (Int.natAbs_ne_zero.2 hDt)
      rw [this, pow_zero]; exact one_dvd _
  -- the shift is large, so targets avoid sources
  have htlarge : Bd ≤ t := by
    have h1 : 0 ≤ |y0| + Bd := by
      have : 0 ≤ ∑ j, |S j| := sum_nonneg fun j _ => abs_nonneg _
      positivity
    have h2 : |y0| + Bd ≤ M' * (|y0| + Bd) := le_mul_of_one_le_left h1 (by omega)
    have h3 := neg_abs_le y0
    simp only [htdef]; linarith
  have hSabs : ∀ u, |S u| ≤ ∑ j, |S j| := fun u =>
    single_le_sum (f := fun j => |S j|) (fun _ _ => abs_nonneg _) (mem_univ u)
  refine ⟨fun j => (S j : ℚ), fun i => (S (B i) + t : ℚ), ?_, ?_, ?_, ?_⟩
  · intro u w h
    simp only at h
    exact hSinj (by exact_mod_cast h)
  · intro i k h
    simp only at h
    have : S (B i) = S (B k) := by exact_mod_cast add_right_cancel h
    exact B.injective (hSinj this)
  · intro i j h
    simp only at h
    have h' : S (B i) + t = S j := by exact_mod_cast h
    have := hSabs j; have := hSabs (B i)
    have := le_abs_self (S j); have := neg_abs_le (S (B i))
    simp only [hBd] at htlarge
    linarith
  -- integrality of every weighted gate: `a_j D_ij ∣ b_i N_ij`, checked prime by prime
  intro i j
  have hdvd : a j * gateDen B e S i j ∣ b i * gateNum B e S t i j := by
    refine dvd_of_local _ _ (mul_ne_zero (ha j) (hD0 i j)) fun q hq => ?_
    have := Fact.mk hq
    rw [padicValInt.mul (ha j) (hD0 i j), pow_add]
    by_cases hqP : q ∈ P
    · -- controlled prime: compare with the template modulo `q ^ K q`
      rw [hDstab q hqP, ← pow_add]
      have h1 := (hSP q hq).2 i j
      have h2 := gateNum_congr B e (q ^ K q) S (SP q) t (tP q)
        (fun u => by push_cast; exact hSc q hqP u) (by push_cast; exact htP q hqP) i j
      push_cast at h2
      have hle : padicValInt q (a j) + padicValInt q (gateDen B e (SP q) i j) ≤ K q := by
        have := hKa q j; have := hKD q i j; simp only [hKdef]; omega
      have h3 : (q : ℤ) ^ (padicValInt q (a j) + padicValInt q (gateDen B e (SP q) i j)) ∣
          (q : ℤ) ^ padicValInt q (b i) * gateNum B e S t i j := by
        have : (q : ℤ) ^ padicValInt q (b i) * gateNum B e S t i j =
            (q : ℤ) ^ padicValInt q (b i) * gateNum B e (SP q) (tP q) i j +
            (q : ℤ) ^ padicValInt q (b i) *
              (gateNum B e S t i j - gateNum B e (SP q) (tP q) i j) := by ring
        rw [this]
        exact dvd_add h1 (dvd_mul_of_dvd_right ((pow_dvd_pow _ hle).trans h2) _)
      exact h3.trans (mul_dvd_mul_right (padicValInt_dvd _) _)
    · -- uncontrolled prime: `a_j` is a unit and `N(S,t) ≡ N(S,0) = δ D` modulo `q^v_q(Dt)`
      have hva : padicValInt q (a j) = 0 := by
        refine padicValInt.eq_zero_of_not_dvd fun hdvd => hqP ?_
        rw [hPdef, Nat.mem_primeFactors]
        refine ⟨hq, ?_, hA0⟩
        exact (Int.natCast_dvd.1 hdvd).trans
          (dvd_prod_of_mem (fun j => (a j).natAbs) (mem_univ j))
      rw [hva, pow_zero, one_mul]
      refine dvd_mul_of_dvd_right ?_ _
      have h2 := gateNum_congr B e (q ^ padicValInt q Dt) S S t 0 (fun u => by simp)
        (by push_cast; simpa using ht0 q hq hqP) i j
      push_cast at h2
      have hle : padicValInt q (gateDen B e S i j) ≤ padicValInt q Dt :=
        ((padicValInt_dvd_iff _ _).1 ((padicValInt_dvd _).trans (hDdvd i j))).resolve_left hDt
      have h3 : (q : ℤ) ^ padicValInt q (gateDen B e S i j) ∣ gateNum B e S 0 i j := by
        rw [gateNum_zero]
        split_ifs
        · exact padicValInt_dvd _
        · exact dvd_zero _
      have : gateNum B e S t i j = (gateNum B e S t i j - gateNum B e S 0 i j) +
          gateNum B e S 0 i j := by ring
      rw [this]
      exact dvd_add ((pow_dvd_pow _ hle).trans h2) h3
  obtain ⟨z, hz⟩ := hdvd
  refine ⟨z, ?_⟩
  rw [gate_cast_eq]
  have hzq : ((b i : ℤ) : ℚ) * (gateNum B e S t i j : ℤ) =
      (a j : ℚ) * (gateDen B e S i j : ℤ) * z := by exact_mod_cast hz
  have haq : (a j : ℚ) ≠ 0 := by exact_mod_cast ha j
  have hDq : ((gateDen B e S i j : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hD0 i j
  field_simp
  linear_combination hzq

/-- **Sufficiency modulo Prop. 3.4.** The local template theorem and the valuation matching
condition give an integral restriction (Prop. 3.6 followed by the lift Prop. 3.3). -/
theorem sufficiency_of_template {d m r : ℕ} (hd : 3 ≤ d) (hr : 1 ≤ r)
    (hm : (d - 1) * (r - 1) + 1 ≤ m) (htemp : TemplateSpec d m r) (a : Fin m → ℤ)
    (b : Fin r → ℤ) (ha : ∀ j, a j ≠ 0) (hb : ∀ i, b i ≠ 0) (hv : ValCond a b) :
    Restricts ℤ d m r a b := by
  obtain ⟨S, T, hS, hT, hST, hR⟩ := exists_nodes hd hr hm htemp a b ha hb hv
  exact lift (by omega) (lift_size hd hr hm) S T hS hT hST a b ha hb hR

end IDT
