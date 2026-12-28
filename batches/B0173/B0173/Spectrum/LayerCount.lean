module

public import B0173.Spectrum.LayerCommute
public import B0173.Matrix.LowSpectralSubspace
public import B0173.Matrix.OperatorInequalities
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace B0173

open Finset Matrix Function
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

def numberOperator (L : Finset (Fin n)) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  (((L.card : ℝ)⁻¹ : ℝ) : ℂ) • swapSum L + (((Lᶜ.card : ℝ)⁻¹ : ℝ) : ℂ) • swapSum Lᶜ

theorem posSemidef_swapSum (A : Finset (Fin n)) : (swapSum A).PosSemidef := by
  unfold swapSum
  refine posSemidef_sum _ fun i _ => posSemidef_sum _ fun j _ => ?_
  split_ifs
  · exact posSemidef_biasedPairOperator _ _ _
  · exact PosSemidef.zero

theorem posSemidef_numberOperator (L : Finset (Fin n)) : (numberOperator L).PosSemidef :=
  ((posSemidef_swapSum L).smul (Complex.zero_le_real.2 (inv_nonneg.2 (Nat.cast_nonneg _)))).add
    ((posSemidef_swapSum Lᶜ).smul (Complex.zero_le_real.2 (inv_nonneg.2 (Nat.cast_nonneg _))))

theorem eq_zero_of_eigen {m : Type} [Fintype m] {Q : Matrix m m ℂ} {u : m → ℂ} {μ r : ℝ}
    (hQu : Q *ᵥ u = (μ : ℂ) • u) (hle : (star u ⬝ᵥ (Q *ᵥ u)).re ≤ r * (star u ⬝ᵥ u).re)
    (hlt : r < μ) : u = 0 := by
  rw [hQu, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hle
  have hn : 0 ≤ (star u ⬝ᵥ u).re := by
    rw [re_star_dotProduct_self]
    exact sum_nonneg fun c _ => Complex.normSq_nonneg _
  refine eq_zero_of_re_le ?_
  by_contra h
  push Not at h
  have := mul_lt_mul_of_pos_right hlt h
  linarith

theorem swapSum_mulVec_of_lowering {A : Finset (Fin n)} {u : (Fin n → Fin 2) → ℂ} {p : ℕ}
    (hsupp : ∀ c, u c ≠ 0 → sideCount A c = p) (hD : lowering A *ᵥ u = 0) :
    swapSum A *ᵥ u = (((p * (A.card - p + 1) : ℕ) : ℝ) : ℂ) • u := by
  rw [Complex.ofReal_natCast]
  funext c
  have h := raising_lowering_add_swapSum A u c
  rw [hD, mulVec_zero, Pi.zero_apply, zero_add] at h
  rw [h, Pi.smul_apply, smul_eq_mul]
  by_cases hc : u c = 0
  · rw [hc, mul_zero, mul_zero]
  · rw [hsupp c hc]

theorem swapSum_mulVec_of_raising {A : Finset (Fin n)} {u : (Fin n → Fin 2) → ℂ} {p : ℕ}
    (hsupp : ∀ c, u c ≠ 0 → sideCount A c = p) (hU : raising A *ᵥ u = 0) :
    swapSum A *ᵥ u = ((((p + 1) * (A.card - p) : ℕ) : ℝ) : ℂ) • u := by
  rw [Complex.ofReal_natCast]
  funext c
  have h := lowering_raising_add_swapSum A u c
  rw [hU, mulVec_zero, Pi.zero_apply, zero_add] at h
  rw [h, Pi.smul_apply, smul_eq_mul]
  by_cases hc : u c = 0
  · rw [hc, mul_zero, mul_zero]
  · rw [hsupp c hc]

theorem finrank_le_of_injOn {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {E₁ E₂ : Submodule ℂ V} (T : V →ₗ[ℂ] V) (hmaps : ∀ u ∈ E₁, T u ∈ E₂)
    (hinj : ∀ u ∈ E₁, T u = 0 → u = 0) : Module.finrank ℂ E₁ ≤ Module.finrank ℂ E₂ := by
  set f : E₁ →ₗ[ℂ] E₂ := (T.comp E₁.subtype).codRestrict E₂ (fun u => hmaps u u.2)
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun u v huv => ?_
  have h0 : T (u : V) = T (v : V) := by
    have := congrArg Subtype.val huv
    exact this
  have h1 : T ((u : V) - v) = 0 := by rw [map_sub, h0, sub_self]
  have h2 := hinj _ (E₁.sub_mem u.2 v.2) h1
  exact Subtype.ext (sub_eq_zero.1 h2)

section Count

variable (L : Finset (Fin n)) (x : ℝ)

def layerSubspace (p q : ℕ) : Submodule ℂ ((Fin n → Fin 2) → ℂ) :=
  (lowSpectralSubspace (posSemidef_numberOperator L).1 x).map
    (Matrix.toLin' (layerProj L Lᶜ p q))

theorem commute_numberOperator {T : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hT : ∀ i j, (i ∈ L ↔ j ∈ L) → ∀ φ, T *ᵥ (swapAction i j *ᵥ φ) = swapAction i j *ᵥ (T *ᵥ φ)) :
    T * numberOperator L = numberOperator L * T := by
  have h1 : T * swapSum L = swapSum L * T :=
    commute_swapSum fun i hi j hj => hT i j (iff_of_true hi hj)
  have h2 : T * swapSum Lᶜ = swapSum Lᶜ * T :=
    commute_swapSum fun i hi j hj => hT i j
      (iff_of_false (fun h => (mem_compl.1 hi) h) (fun h => (mem_compl.1 hj) h))
  unfold numberOperator
  rw [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    h1, h2]

theorem compl_iff {i j : Fin n} (h : i ∈ L ↔ j ∈ L) : i ∈ Lᶜ ↔ j ∈ Lᶜ := by
  rw [mem_compl, mem_compl, h]

theorem layerProj_commute (p q : ℕ) :
    layerProj L Lᶜ p q * numberOperator L = numberOperator L * layerProj L Lᶜ p q :=
  commute_numberOperator L fun _ _ h φ =>
    layerProj_swapAction_mulVec h (compl_iff L h) p q φ

theorem mem_layerSubspace {p q : ℕ} {u : (Fin n → Fin 2) → ℂ} :
    u ∈ layerSubspace L x p q ↔
      u ∈ lowSpectralSubspace (posSemidef_numberOperator L).1 x ∧ layerProj L Lᶜ p q *ᵥ u = u := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [Matrix.toLin'_apply]
    refine ⟨mulVec_mem_low_of_commute _ (layerProj_commute L p q) hv, ?_⟩
    funext c
    rw [layerProj_mulVec, layerProj_mulVec]
    split_ifs <;> rfl
  · rintro ⟨hu, hP⟩
    exact ⟨u, hu, by rw [Matrix.toLin'_apply, hP]⟩

theorem layer_support {p q : ℕ} {u : (Fin n → Fin 2) → ℂ} (h : layerProj L Lᶜ p q *ᵥ u = u)
    (c : Fin n → Fin 2) (hc : u c ≠ 0) : sideCount L c = p ∧ sideCount Lᶜ c = q := by
  rw [← h, layerProj_mulVec] at hc
  split_ifs at hc with h'
  · exact h'
  · exact absurd rfl hc

theorem layerProj_eq_of_support {p q : ℕ} {u : (Fin n → Fin 2) → ℂ}
    (h : ∀ c, u c ≠ 0 → sideCount L c = p ∧ sideCount Lᶜ c = q) :
    layerProj L Lᶜ p q *ᵥ u = u := by
  funext c
  rw [layerProj_mulVec]
  split_ifs with h'
  · rfl
  · by_contra hne
    exact h' (h c (Ne.symm hne))

theorem re_swapSum_le (_hx : 0 ≤ x) {A : Finset (Fin n)} (hA : A = L ∨ A = Lᶜ)
    (hL : L.Nonempty) (hLc : Lᶜ.Nonempty) {u : (Fin n → Fin 2) → ℂ}
    (hu : u ∈ lowSpectralSubspace (posSemidef_numberOperator L).1 x) :
    (star u ⬝ᵥ (swapSum A *ᵥ u)).re ≤ A.card * x * (star u ⬝ᵥ u).re := by
  have hN := dotProduct_mulVec_le_of_mem_low (posSemidef_numberOperator L).1 hu
  have hQL := re_dotProduct_nonneg (posSemidef_swapSum L) u
  have hQR := re_dotProduct_nonneg (posSemidef_swapSum Lᶜ) u
  have ha : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  have hb : (0 : ℝ) < Lᶜ.card := by exact_mod_cast hLc.card_pos
  unfold numberOperator at hN
  rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hN
  have key : ∀ X Y : ℝ, 0 ≤ Y → ∀ a b : ℝ, 0 < a → 0 < b →
      a⁻¹ * X + b⁻¹ * Y ≤ x * (star u ⬝ᵥ u).re → X ≤ a * x * (star u ⬝ᵥ u).re := by
    intro X Y hY a b ha hb h
    have h3 : a⁻¹ * X ≤ x * (star u ⬝ᵥ u).re := by
      have := mul_nonneg (inv_nonneg.2 hb.le) hY
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 ha.le
    rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at h4
    linarith [show a * (x * (star u ⬝ᵥ u).re) = a * x * (star u ⬝ᵥ u).re by ring]
  rcases hA with h | h <;> rw [h]
  · exact key _ _ hQR _ _ ha hb hN
  · exact key _ _ hQL _ _ hb ha (by linarith)

variable {L x}

theorem finrank_layer_succ_le (hx : 0 ≤ x) (hL : L.Nonempty) (hLc : Lᶜ.Nonempty) {p q : ℕ}
    (_hpa : p + 1 ≤ L.card) (hp : (L.card : ℝ) * x < ((p + 1) * (L.card - (p + 1) + 1) : ℕ)) :
    Module.finrank ℂ (layerSubspace L x (p + 1) q) ≤ Module.finrank ℂ (layerSubspace L x p q) := by
  refine finrank_le_of_injOn (Matrix.toLin' (lowering L)) (fun u hu => ?_) (fun u hu h0 => ?_)
  · rw [mem_layerSubspace] at hu ⊢
    rw [Matrix.toLin'_apply]
    refine ⟨mulVec_mem_low_of_commute _ (commute_numberOperator L fun _ _ h φ =>
      lowering_swapAction_mulVec h φ) hu.1, layerProj_eq_of_support L ?_⟩
    exact lowering_support disjoint_compl_right (layer_support L hu.2)
  · rw [mem_layerSubspace] at hu
    rw [Matrix.toLin'_apply] at h0
    have hsupp : ∀ c, u c ≠ 0 → sideCount L c = p + 1 := fun c hc => (layer_support L hu.2 c hc).1
    exact eq_zero_of_eigen (swapSum_mulVec_of_lowering hsupp h0)
      (re_swapSum_le L x hx (Or.inl rfl) hL hLc hu.1) hp

theorem finrank_layer_le_succ (hx : 0 ≤ x) (hL : L.Nonempty) (hLc : Lᶜ.Nonempty) {p q : ℕ}
    (hp : (L.card : ℝ) * x < ((p + 1) * (L.card - p) : ℕ)) :
    Module.finrank ℂ (layerSubspace L x p q) ≤ Module.finrank ℂ (layerSubspace L x (p + 1) q) := by
  refine finrank_le_of_injOn (Matrix.toLin' (raising L)) (fun u hu => ?_) (fun u hu h0 => ?_)
  · rw [mem_layerSubspace] at hu ⊢
    rw [Matrix.toLin'_apply]
    refine ⟨mulVec_mem_low_of_commute _ (commute_numberOperator L fun _ _ h φ =>
      raising_swapAction_mulVec h φ) hu.1, layerProj_eq_of_support L ?_⟩
    exact raising_support disjoint_compl_right (layer_support L hu.2)
  · rw [mem_layerSubspace] at hu
    rw [Matrix.toLin'_apply] at h0
    have hsupp : ∀ c, u c ≠ 0 → sideCount L c = p := fun c hc => (layer_support L hu.2 c hc).1
    exact eq_zero_of_eigen (swapSum_mulVec_of_raising hsupp h0)
      (re_swapSum_le L x hx (Or.inl rfl) hL hLc hu.1) hp

theorem finrank_layer_succ_le' (hx : 0 ≤ x) (hL : L.Nonempty) (hLc : Lᶜ.Nonempty) {p q : ℕ}
    (_hqb : q + 1 ≤ Lᶜ.card)
    (hq : (Lᶜ.card : ℝ) * x < ((q + 1) * (Lᶜ.card - (q + 1) + 1) : ℕ)) :
    Module.finrank ℂ (layerSubspace L x p (q + 1)) ≤ Module.finrank ℂ (layerSubspace L x p q) := by
  refine finrank_le_of_injOn (Matrix.toLin' (lowering Lᶜ)) (fun u hu => ?_) (fun u hu h0 => ?_)
  · rw [mem_layerSubspace] at hu ⊢
    rw [Matrix.toLin'_apply]
    refine ⟨mulVec_mem_low_of_commute _ (commute_numberOperator L fun _ _ h φ =>
      lowering_swapAction_mulVec (compl_iff L h) φ) hu.1, layerProj_eq_of_support L ?_⟩
    intro c hc
    have := lowering_support (A := Lᶜ) (B := L) disjoint_compl_left
      (fun c hc => (layer_support L hu.2 c hc).symm) c hc
    exact this.symm
  · rw [mem_layerSubspace] at hu
    rw [Matrix.toLin'_apply] at h0
    have hsupp : ∀ c, u c ≠ 0 → sideCount Lᶜ c = q + 1 := fun c hc =>
      (layer_support L hu.2 c hc).2
    exact eq_zero_of_eigen (swapSum_mulVec_of_lowering hsupp h0)
      (re_swapSum_le L x hx (Or.inr rfl) hL hLc hu.1) hq

theorem finrank_layer_le_succ' (hx : 0 ≤ x) (hL : L.Nonempty) (hLc : Lᶜ.Nonempty) {p q : ℕ}
    (hq : (Lᶜ.card : ℝ) * x < ((q + 1) * (Lᶜ.card - q) : ℕ)) :
    Module.finrank ℂ (layerSubspace L x p q) ≤ Module.finrank ℂ (layerSubspace L x p (q + 1)) := by
  refine finrank_le_of_injOn (Matrix.toLin' (raising Lᶜ)) (fun u hu => ?_) (fun u hu h0 => ?_)
  · rw [mem_layerSubspace] at hu ⊢
    rw [Matrix.toLin'_apply]
    refine ⟨mulVec_mem_low_of_commute _ (commute_numberOperator L fun _ _ h φ =>
      raising_swapAction_mulVec (compl_iff L h) φ) hu.1, layerProj_eq_of_support L ?_⟩
    intro c hc
    have := raising_support (A := Lᶜ) (B := L) disjoint_compl_left
      (fun c hc => (layer_support L hu.2 c hc).symm) c hc
    exact this.symm
  · rw [mem_layerSubspace] at hu
    rw [Matrix.toLin'_apply] at h0
    have hsupp : ∀ c, u c ≠ 0 → sideCount Lᶜ c = q := fun c hc => (layer_support L hu.2 c hc).2
    exact eq_zero_of_eigen (swapSum_mulVec_of_raising hsupp h0)
      (re_swapSum_le L x hx (Or.inr rfl) hL hLc hu.1) hq

theorem step_down_cond {A P x : ℝ} (hx : 0 ≤ x) (h2 : 2 * (P + 1) ≤ A) (hp : 2 * x < P + 1) :
    A * x < (P + 1) * (A - (P + 1) + 1) := by
  have h1 : 0 < A - P := by linarith
  have h3 := mul_lt_mul_of_pos_left hp h1
  have h4 : A * x ≤ (A - P) * (2 * x) := by nlinarith
  linarith

theorem step_up_cond {A P x : ℝ} (hx : 0 ≤ x) (h2 : A ≤ 2 * P) (hp : 2 * x < A - P) :
    A * x < (P + 1) * (A - P) := by
  have h1 : 0 < P + 1 := by linarith
  have h3 := mul_lt_mul_of_pos_left hp h1
  have h4 : A * x ≤ (P + 1) * (2 * x) := by nlinarith
  linarith

theorem finrank_layer_down (hx : 0 ≤ x) (hL : L.Nonempty) (hLc : Lᶜ.Nonempty) (q : ℕ) :
    ∀ p, 2 * p ≤ L.card → Module.finrank ℂ (layerSubspace L x p q) ≤
      Module.finrank ℂ (layerSubspace L x (min p ⌊2 * x⌋₊) q) := by
  intro p
  induction p with
  | zero => intro _; rw [Nat.zero_min]
  | succ p ih =>
    intro h2
    by_cases hpm : p + 1 ≤ ⌊2 * x⌋₊
    · rw [min_eq_left hpm]
    · have hmp : ⌊2 * x⌋₊ ≤ p := by omega
      rw [min_eq_right (by omega)]
      have hfl : 2 * x < (p : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (2 * x)
        have h' : ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ p := by exact_mod_cast hmp
        linarith
      have hcond : (L.card : ℝ) * x < ((p + 1) * (L.card - (p + 1) + 1) : ℕ) := by
        have hle : p + 1 ≤ L.card := by omega
        push_cast [Nat.cast_sub hle]
        exact step_down_cond hx (by exact_mod_cast (show 2 * (p + 1) ≤ L.card by omega)) hfl
      calc Module.finrank ℂ (layerSubspace L x (p + 1) q)
          ≤ Module.finrank ℂ (layerSubspace L x p q) :=
            finrank_layer_succ_le hx hL hLc (by omega) hcond
        _ ≤ Module.finrank ℂ (layerSubspace L x (min p ⌊2 * x⌋₊) q) := ih (by omega)
        _ = Module.finrank ℂ (layerSubspace L x ⌊2 * x⌋₊ q) := by rw [min_eq_right hmp]

theorem finrank_layer_up (hx : 0 ≤ x) (hL : L.Nonempty) (hLc : Lᶜ.Nonempty) (q : ℕ) :
    ∀ d p, p + d = L.card → L.card ≤ 2 * p → Module.finrank ℂ (layerSubspace L x p q) ≤
      Module.finrank ℂ (layerSubspace L x (max p (L.card - ⌊2 * x⌋₊)) q) := by
  intro d
  induction d with
  | zero => intro p hp _; rw [max_eq_left (by omega)]
  | succ d ih =>
    intro p hp h2
    by_cases hpm : L.card - ⌊2 * x⌋₊ ≤ p
    · rw [max_eq_left hpm]
    · have hfl : 2 * x < (L.card : ℝ) - p := by
        have := Nat.lt_floor_add_one (2 * x)
        have h' : ⌊2 * x⌋₊ + 1 ≤ L.card - p := by omega
        have h'' : ((⌊2 * x⌋₊ + 1 : ℕ) : ℝ) ≤ ((L.card - p : ℕ) : ℝ) := by exact_mod_cast h'
        push_cast [Nat.cast_sub (show p ≤ L.card by omega)] at h''
        linarith
      have hcond : (L.card : ℝ) * x < ((p + 1) * (L.card - p) : ℕ) := by
        push_cast [Nat.cast_sub (show p ≤ L.card by omega)]
        exact step_up_cond hx (by exact_mod_cast h2) hfl
      calc Module.finrank ℂ (layerSubspace L x p q)
          ≤ Module.finrank ℂ (layerSubspace L x (p + 1) q) :=
            finrank_layer_le_succ hx hL hLc hcond
        _ ≤ Module.finrank ℂ (layerSubspace L x (max (p + 1) (L.card - ⌊2 * x⌋₊)) q) :=
            ih (p + 1) (by omega) (by omega)
        _ = Module.finrank ℂ (layerSubspace L x (max p (L.card - ⌊2 * x⌋₊)) q) := by
            rw [max_eq_right (by omega), max_eq_right (by omega)]

theorem finrank_layer_down' (hx : 0 ≤ x) (hL : L.Nonempty) (hLc : Lᶜ.Nonempty) (p : ℕ) :
    ∀ q, 2 * q ≤ Lᶜ.card → Module.finrank ℂ (layerSubspace L x p q) ≤
      Module.finrank ℂ (layerSubspace L x p (min q ⌊2 * x⌋₊)) := by
  intro q
  induction q with
  | zero => intro _; rw [Nat.zero_min]
  | succ q ih =>
    intro h2
    by_cases hqm : q + 1 ≤ ⌊2 * x⌋₊
    · rw [min_eq_left hqm]
    · have hmq : ⌊2 * x⌋₊ ≤ q := by omega
      rw [min_eq_right (by omega)]
      have hfl : 2 * x < (q : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (2 * x)
        have h' : ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ q := by exact_mod_cast hmq
        linarith
      have hcond : (Lᶜ.card : ℝ) * x < ((q + 1) * (Lᶜ.card - (q + 1) + 1) : ℕ) := by
        have hle : q + 1 ≤ Lᶜ.card := by omega
        push_cast [Nat.cast_sub hle]
        exact step_down_cond hx (by exact_mod_cast (show 2 * (q + 1) ≤ Lᶜ.card by omega)) hfl
      calc Module.finrank ℂ (layerSubspace L x p (q + 1))
          ≤ Module.finrank ℂ (layerSubspace L x p q) :=
            finrank_layer_succ_le' hx hL hLc (by omega) hcond
        _ ≤ Module.finrank ℂ (layerSubspace L x p (min q ⌊2 * x⌋₊)) := ih (by omega)
        _ = Module.finrank ℂ (layerSubspace L x p ⌊2 * x⌋₊) := by rw [min_eq_right hmq]

theorem finrank_layer_up' (hx : 0 ≤ x) (hL : L.Nonempty) (hLc : Lᶜ.Nonempty) (p : ℕ) :
    ∀ d q, q + d = Lᶜ.card → Lᶜ.card ≤ 2 * q → Module.finrank ℂ (layerSubspace L x p q) ≤
      Module.finrank ℂ (layerSubspace L x p (max q (Lᶜ.card - ⌊2 * x⌋₊))) := by
  intro d
  induction d with
  | zero => intro q hq _; rw [max_eq_left (by omega)]
  | succ d ih =>
    intro q hq h2
    by_cases hqm : Lᶜ.card - ⌊2 * x⌋₊ ≤ q
    · rw [max_eq_left hqm]
    · have hfl : 2 * x < (Lᶜ.card : ℝ) - q := by
        have := Nat.lt_floor_add_one (2 * x)
        have h' : ⌊2 * x⌋₊ + 1 ≤ Lᶜ.card - q := by omega
        have h'' : ((⌊2 * x⌋₊ + 1 : ℕ) : ℝ) ≤ ((Lᶜ.card - q : ℕ) : ℝ) := by exact_mod_cast h'
        push_cast [Nat.cast_sub (show q ≤ Lᶜ.card by omega)] at h''
        linarith
      have hcond : (Lᶜ.card : ℝ) * x < ((q + 1) * (Lᶜ.card - q) : ℕ) := by
        push_cast [Nat.cast_sub (show q ≤ Lᶜ.card by omega)]
        exact step_up_cond hx (by exact_mod_cast h2) hfl
      calc Module.finrank ℂ (layerSubspace L x p q)
          ≤ Module.finrank ℂ (layerSubspace L x p (q + 1)) :=
            finrank_layer_le_succ' hx hL hLc hcond
        _ ≤ Module.finrank ℂ (layerSubspace L x p (max (q + 1) (Lᶜ.card - ⌊2 * x⌋₊))) :=
            ih (q + 1) (by omega) (by omega)
        _ = Module.finrank ℂ (layerSubspace L x p (max q (Lᶜ.card - ⌊2 * x⌋₊))) := by
            rw [max_eq_right (by omega), max_eq_right (by omega)]

theorem exists_layer_le (hx : 0 ≤ x) (hL : L.Nonempty) (hLc : Lᶜ.Nonempty) {p q : ℕ}
    (hp : p ≤ L.card) (hq : q ≤ Lᶜ.card) :
    ∃ p' q', p' ≤ L.card ∧ q' ≤ Lᶜ.card ∧ (p' ≤ ⌊2 * x⌋₊ ∨ L.card - p' ≤ ⌊2 * x⌋₊) ∧
      (q' ≤ ⌊2 * x⌋₊ ∨ Lᶜ.card - q' ≤ ⌊2 * x⌋₊) ∧
      Module.finrank ℂ (layerSubspace L x p q) ≤ Module.finrank ℂ (layerSubspace L x p' q') := by
  obtain ⟨p', hp'a, hp'm, hp'⟩ : ∃ p', p' ≤ L.card ∧
      (p' ≤ ⌊2 * x⌋₊ ∨ L.card - p' ≤ ⌊2 * x⌋₊) ∧
      Module.finrank ℂ (layerSubspace L x p q) ≤ Module.finrank ℂ (layerSubspace L x p' q) := by
    by_cases h2 : 2 * p ≤ L.card
    · exact ⟨min p ⌊2 * x⌋₊, by omega, Or.inl (min_le_right _ _),
        finrank_layer_down hx hL hLc q p h2⟩
    · exact ⟨max p (L.card - ⌊2 * x⌋₊), by omega, Or.inr (by omega),
        finrank_layer_up hx hL hLc q (L.card - p) p (by omega) (by omega)⟩
  obtain ⟨q', hq'b, hq'm, hq'⟩ : ∃ q', q' ≤ Lᶜ.card ∧
      (q' ≤ ⌊2 * x⌋₊ ∨ Lᶜ.card - q' ≤ ⌊2 * x⌋₊) ∧
      Module.finrank ℂ (layerSubspace L x p' q) ≤ Module.finrank ℂ (layerSubspace L x p' q') := by
    by_cases h2 : 2 * q ≤ Lᶜ.card
    · exact ⟨min q ⌊2 * x⌋₊, by omega, Or.inl (min_le_right _ _),
        finrank_layer_down' hx hL hLc p' q h2⟩
    · exact ⟨max q (Lᶜ.card - ⌊2 * x⌋₊), by omega, Or.inr (by omega),
        finrank_layer_up' hx hL hLc p' (Lᶜ.card - q) q (by omega) (by omega)⟩
  exact ⟨p', q', hp'a, hq'b, hp'm, hq'm, hp'.trans hq'⟩

theorem finrank_layer_le_card (p q : ℕ) :
    Module.finrank ℂ (layerSubspace L x p q) ≤
      (univ.filter fun c : Fin n → Fin 2 => sideCount L c = p ∧ sideCount Lᶜ c = q).card := by
  set S := univ.filter fun c : Fin n → Fin 2 => sideCount L c = p ∧ sideCount Lᶜ c = q
  set f : layerSubspace L x p q →ₗ[ℂ] (S → ℂ) :=
    (LinearMap.funLeft ℂ ℂ (Subtype.val : S → (Fin n → Fin 2))).comp
      (layerSubspace L x p q).subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hP := ((mem_layerSubspace L x).1 u.2).2
    apply Subtype.ext
    funext c
    by_contra hc
    have hl := layer_support L hP c hc
    have := congrFun hu ⟨c, mem_filter.2 ⟨mem_univ _, hl⟩⟩
    simp only [f, LinearMap.comp_apply, LinearMap.funLeft_apply, Submodule.subtype_apply,
      Pi.zero_apply] at this
    exact hc this
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  exact h

theorem card_layer_le (p q : ℕ) :
    (univ.filter fun c : Fin n → Fin 2 => sideCount L c = p ∧ sideCount Lᶜ c = q).card ≤
      L.card.choose p * Lᶜ.card.choose q := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_le_card_of_injOn (fun c => (L.filter fun y => c y = 1, Lᶜ.filter fun y => c y = 1))
    (fun c hc => ?_) (fun c _ c' _ h => ?_)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    exact ⟨⟨filter_subset _ _, hc.1⟩, ⟨filter_subset _ _, hc.2⟩⟩
  · simp only [Prod.mk.injEq] at h
    funext y
    have key : c y = 1 ↔ c' y = 1 := by
      by_cases hy : y ∈ L
      · have := congrArg (fun s => y ∈ s) h.1
        simpa [hy] using this
      · have := congrArg (fun s => y ∈ s) h.2
        simpa [hy] using this
    rcases fin_two_cases (c y) with h1 | h1 <;> rcases fin_two_cases (c' y) with h2 | h2
    · rw [h1, h2]
    · exact absurd (key.2 h2) (by rw [h1]; decide)
    · exact absurd (key.1 h1) (by rw [h2]; decide)
    · rw [h1, h2]

theorem choose_le_pow_of_min {a p m : ℕ} (hp : p ≤ a) (h : p ≤ m ∨ a - p ≤ m) :
    a.choose p ≤ (a + 1) ^ m := by
  rcases h with h | h
  · exact (Nat.choose_le_pow a p).trans ((Nat.pow_le_pow_left (by omega) p).trans
      (Nat.pow_le_pow_right (by omega) h))
  · rw [← Nat.choose_symm hp]
    exact (Nat.choose_le_pow a (a - p)).trans ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) h))

theorem finrank_low_le_sum :
    Module.finrank ℂ (lowSpectralSubspace (posSemidef_numberOperator L).1 x) ≤
      ∑ pq : Fin (L.card + 1) × Fin (Lᶜ.card + 1),
        Module.finrank ℂ (layerSubspace L x pq.1 pq.2) := by
  set E := lowSpectralSubspace (posSemidef_numberOperator L).1 x
  set F : E →ₗ[ℂ] (∀ pq : Fin (L.card + 1) × Fin (Lᶜ.card + 1),
      layerSubspace L x pq.1 pq.2) := LinearMap.pi fun pq =>
    ((Matrix.toLin' (layerProj L Lᶜ pq.1 pq.2)).comp E.subtype).codRestrict
      (layerSubspace L x pq.1 pq.2) (fun u => ⟨u.1, u.2, rfl⟩)
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    apply Subtype.ext
    funext c
    set pq : Fin (L.card + 1) × Fin (Lᶜ.card + 1) :=
      (⟨sideCount L c, Nat.lt_succ_of_le (sideCount_le L c)⟩,
        ⟨sideCount Lᶜ c, Nat.lt_succ_of_le (sideCount_le Lᶜ c)⟩) with hpqdef
    have hpq := congrFun hu pq
    have h2 : (((F u) pq : layerSubspace L x pq.1 pq.2) : (Fin n → Fin 2) → ℂ) =
        layerProj L Lᶜ pq.1 pq.2 *ᵥ (u : (Fin n → Fin 2) → ℂ) := rfl
    rw [hpq] at h2
    have h3 := congrFun h2 c
    rw [layerProj_mulVec, ite_eq_left ⟨rfl, rfl⟩] at h3
    rw [← h3]
    rfl
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_pi_fintype] at h

theorem eigenvalueCount_numberOperator_le (hx : 0 ≤ x) (hL : L.Nonempty) (hLc : Lᶜ.Nonempty) :
    eigenvalueCount (posSemidef_numberOperator L).1 x ≤
      (L.card + 1) ^ (⌊2 * x⌋₊ + 1) * (Lᶜ.card + 1) ^ (⌊2 * x⌋₊ + 1) := by
  refine (eigenvalueCount_le_finrank _ x).trans (finrank_low_le_sum.trans ?_)
  have hterm : ∀ pq : Fin (L.card + 1) × Fin (Lᶜ.card + 1),
      Module.finrank ℂ (layerSubspace L x pq.1 pq.2) ≤
        (L.card + 1) ^ ⌊2 * x⌋₊ * (Lᶜ.card + 1) ^ ⌊2 * x⌋₊ := by
    intro pq
    obtain ⟨p', q', hp', hq', hpm, hqm, hle⟩ := exists_layer_le hx hL hLc
      (Nat.lt_succ_iff.1 pq.1.2) (Nat.lt_succ_iff.1 pq.2.2)
    exact hle.trans ((finrank_layer_le_card p' q').trans ((card_layer_le p' q').trans
      (Nat.mul_le_mul (choose_le_pow_of_min hp' hpm) (choose_le_pow_of_min hq' hqm))))
  calc ∑ pq : Fin (L.card + 1) × Fin (Lᶜ.card + 1),
        Module.finrank ℂ (layerSubspace L x pq.1 pq.2)
      ≤ ∑ _pq : Fin (L.card + 1) × Fin (Lᶜ.card + 1),
        (L.card + 1) ^ ⌊2 * x⌋₊ * (Lᶜ.card + 1) ^ ⌊2 * x⌋₊ := sum_le_sum fun pq _ => hterm pq
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        smul_eq_mul]
      ring

end Count

end

end B0173
