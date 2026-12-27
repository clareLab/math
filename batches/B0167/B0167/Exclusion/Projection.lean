module

public import B0167.Permanent.Labelling

@[expose] public section

namespace B0167

open Finset Real
open B0118 (IsWeight)

noncomputable section

variable {n : ℕ}

def positionLift (a₀ : Fin n) (g : Fin n → ℝ) (σ : Fin n → Fin n) : ℝ :=
  ∑ x, if σ x = a₀ then g x else 0

theorem fieldLaw_unit_eq (σ : Fin n → Fin n) :
    fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) σ =
      if σ ∈ colourings (fun _ : Fin n => 1) then
        (((colourings (n := n) (fun _ : Fin n => 1)).card : ℝ))⁻¹ else 0 := by
  unfold fieldLaw
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one, one_div]

theorem fieldLaw_unit_nonneg (σ : Fin n → Fin n) :
    0 ≤ fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) σ := by
  rw [fieldLaw_unit_eq]
  split_ifs
  · positivity
  · exact le_rfl

theorem id_mem_colourings_unit : (id : Fin n → Fin n) ∈ colourings (fun _ : Fin n => 1) := by
  refine mem_filter.2 ⟨mem_univ _, fun a => ?_⟩
  simp only [id]
  rw [Finset.filter_eq' univ a, ite_eq_left (mem_univ a), Finset.card_singleton]

theorem sum_fieldLaw_unit :
    ∑ σ : Fin n → Fin n, fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) σ = 1 := by
  simp only [fieldLaw_unit_eq]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]
  have hc : (0 : ℝ) < (colourings (n := n) (fun _ : Fin n => 1)).card := by
    exact_mod_cast Finset.card_pos.2 ⟨id, id_mem_colourings_unit⟩
  exact mul_inv_cancel₀ hc.ne'

theorem fieldLaw_unit_comp (p : Equiv.Perm (Fin n)) (σ : Fin n → Fin n) :
    fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) (σ ∘ p) =
      fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) σ := by
  rw [fieldLaw_unit_eq, fieldLaw_unit_eq]
  by_cases hσ : σ ∈ colourings (fun _ : Fin n => 1)
  · rw [ite_eq_left (comp_mem_colourings hσ p), ite_eq_left hσ]
  · have : σ ∘ p ∉ colourings (fun _ : Fin n => 1) := fun h => by
      have h' := comp_mem_colourings h p⁻¹
      have e : (σ ∘ ⇑p) ∘ ⇑p⁻¹ = σ := by
        funext z
        simp
      rw [e] at h'
      exact hσ h'
    rw [ite_eq_right this, ite_eq_right hσ]

theorem apply_positionLift {σ : Fin n → Fin n} (hσ : σ ∈ colourings (fun _ : Fin n => 1))
    (a₀ : Fin n) (H : ℝ → ℝ) (g : Fin n → ℝ) :
    H (positionLift a₀ g σ) = ∑ x, if σ x = a₀ then H (g x) else 0 := by
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.1 (card_filter_eq_of_mem_colourings hσ a₀)
  have e : ∀ f : Fin n → ℝ, (∑ x, if σ x = a₀ then f x else 0) = f x₀ := fun f => by
    rw [← Finset.sum_filter, hx₀, Finset.sum_singleton]
  unfold positionLift
  rw [e g, e fun x => H (g x)]

theorem sum_fieldLaw_unit_position (_hn : 0 < n) (a₀ x : Fin n) :
    ∑ σ, fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) σ * (if σ x = a₀ then 1 else 0) =
      (n : ℝ)⁻¹ := by
  set q : Fin n → ℝ := fun x => ∑ σ, fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) σ *
    (if σ x = a₀ then 1 else 0) with hq
  have hsym : ∀ x x', q x' = q x := by
    intro x x'
    let e : (Fin n → Fin n) ≃ (Fin n → Fin n) :=
      ⟨fun σ => σ ∘ Equiv.swap x x', fun σ => σ ∘ Equiv.swap x x',
        fun σ => by funext z; simp, fun σ => by funext z; simp⟩
    simp only [hq]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 : fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) (e σ) =
        fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) σ :=
      fieldLaw_unit_comp (Equiv.swap x x') σ
    rw [h1]
    simp only [e, Equiv.coe_fn_mk, Function.comp_apply, Equiv.swap_apply_right]
  have htot : ∑ x, q x = 1 := by
    refine Eq.trans ?_ (sum_fieldLaw_unit (n := n))
    simp only [hq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum]
    by_cases hσ : σ ∈ colourings (fun _ : Fin n => 1)
    · have h1 := apply_positionLift hσ a₀ (fun _ => (1 : ℝ)) (fun _ => 0)
      beta_reduce at h1
      rw [← h1, mul_one]
    · have h0 : fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) σ = 0 := by
        rw [fieldLaw_unit_eq, ite_eq_right hσ]
      rw [h0, zero_mul]
  have : (n : ℝ) * q x = 1 := by
    rw [← htot, Finset.sum_congr rfl fun x' _ => hsym x x', Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  show q x = (n : ℝ)⁻¹
  exact eq_inv_of_mul_eq_one_right this

theorem sum_fieldLaw_unit_positionLift (hn : 0 < n) (a₀ : Fin n) (H : ℝ → ℝ) (g : Fin n → ℝ) :
    ∑ σ, fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) σ * H (positionLift a₀ g σ) =
      ∑ x, (n : ℝ)⁻¹ * H (g x) := by
  have e : ∀ σ, fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) σ * H (positionLift a₀ g σ) =
      ∑ x, H (g x) * (fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) σ *
        (if σ x = a₀ then 1 else 0)) := by
    intro σ
    by_cases hσ : σ ∈ colourings (fun _ : Fin n => 1)
    · rw [apply_positionLift hσ a₀ H g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    · have h0 : fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) σ = 0 := by
        rw [fieldLaw_unit_eq, ite_eq_right hσ]
      simp [h0]
  rw [Finset.sum_congr rfl fun σ _ => e σ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, sum_fieldLaw_unit_position hn a₀ x, mul_comm]

theorem positionLift_comp_swap (a₀ : Fin n) (g : Fin n → ℝ) (σ : Fin n → Fin n) (x y : Fin n) :
    positionLift a₀ g (σ ∘ Equiv.swap x y) = positionLift a₀ (fun z => g (Equiv.swap x y z)) σ := by
  unfold positionLift
  rw [← Equiv.sum_comp (Equiv.swap x y) fun z => if σ z = a₀ then g (Equiv.swap x y z) else 0]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Function.comp_apply, Equiv.swap_apply_self]

theorem positionLift_sub (a₀ : Fin n) (g g' : Fin n → ℝ) (σ : Fin n → Fin n) :
    positionLift a₀ g σ - positionLift a₀ g' σ = positionLift a₀ (fun z => g z - g' z) σ := by
  unfold positionLift
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

theorem sum_sq_sub_swap {g : Fin n → ℝ} {x y : Fin n} (hxy : x ≠ y) :
    ∑ z, (g z - g (Equiv.swap x y z)) ^ 2 = 2 * (g x - g y) ^ 2 := by
  rw [Fintype.sum_eq_add x y hxy fun c hc => by
    rw [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2, sub_self]
    ring]
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

theorem fieldDirichletForm_positionLift (hn : 0 < n) (a₀ : Fin n) (w : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) :
    fieldDirichletForm (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) w (positionLift a₀ g) =
      edgeEnergy w g / n := by
  unfold fieldDirichletForm edgeEnergy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hxy
  · have hne : x ≠ y := ne_of_lt hxy
    have h := sum_fieldLaw_unit_positionLift hn a₀ (fun t => t ^ 2)
      (fun z => g z - g (Equiv.swap x y z))
    have e : ∀ σ : Fin n → Fin n,
        fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) σ *
          (positionLift a₀ g σ - positionLift a₀ g (σ ∘ Equiv.swap x y)) ^ 2 / (1 * 1) =
        fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) σ *
          (positionLift a₀ (fun z => g z - g (Equiv.swap x y z)) σ) ^ 2 := by
      intro σ
      rw [positionLift_comp_swap, positionLift_sub, mul_one, div_one]
    simp only [e]
    rw [h, ← Finset.mul_sum, sum_sq_sub_swap hne]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  · rw [zero_div]

theorem ent_positionLift (hn : 0 < n) (a₀ : Fin n) (g : Fin n → ℝ) :
    ent (fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)))
        (fun σ => positionLift a₀ g σ ^ 2) =
      ent (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => g x ^ 2) := by
  have h1 := sum_fieldLaw_unit_positionLift hn a₀ (fun t => t ^ 2 * log (t ^ 2)) g
  have h2 := sum_fieldLaw_unit_positionLift hn a₀ (fun t => t ^ 2) g
  unfold ent
  rw [h1, h2]

theorem fieldDirichletForm_unit_nonneg {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (f : (Fin n → Fin n) → ℝ) :
    0 ≤ fieldDirichletForm (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) w f := by
  unfold fieldDirichletForm
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · refine mul_nonneg (hw x y) (div_nonneg (Finset.sum_nonneg fun σ _ => ?_) zero_le_two)
    exact div_nonneg (mul_nonneg (fieldLaw_unit_nonneg σ) (sq_nonneg _)) (by norm_num)
  · exact le_rfl

theorem ent_indicator_pos (hn : 2 ≤ n) (a₀ : Fin n) :
    0 < ent (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => (if x = a₀ then (1 : ℝ) else 0) ^ 2) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ x : Fin n, (n : ℝ)⁻¹ * ((if x = a₀ then (1 : ℝ) else 0) ^ 2 *
      log ((if x = a₀ then (1 : ℝ) else 0) ^ 2)) = 0 := by
    intro x
    split_ifs <;> simp
  have h2 : ∑ x : Fin n, (n : ℝ)⁻¹ * (if x = a₀ then (1 : ℝ) else 0) ^ 2 = (n : ℝ)⁻¹ := by
    simp
  unfold ent
  rw [Finset.sum_eq_zero fun x _ => h1 x, h2, log_inv, zero_sub, mul_neg, neg_neg]
  exact mul_pos (inv_pos.2 (by linarith)) (log_pos hn')

theorem interchangeConstant_le_oneParticleConstant (hn : 2 ≤ n) {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : IsWeight w) : interchangeConstant w ≤ oneParticleConstant w := by
  have hn0 : 0 < n := by omega
  set a₀ : Fin n := ⟨0, hn0⟩
  unfold interchangeConstant exchangeConstant oneParticleConstant logSobolevConstant
  refine le_csInf ⟨_, ⟨fun x => if x = a₀ then (1 : ℝ) else 0, ent_indicator_pos hn a₀, rfl⟩⟩ ?_
  rintro b ⟨g, hg, rfl⟩
  refine csInf_le ⟨0, ?_⟩ ⟨positionLift a₀ g, ?_, ?_⟩
  · rintro b ⟨f, hf, rfl⟩
    exact div_nonneg (fieldDirichletForm_unit_nonneg hw.2.2 f) (le_of_lt hf)
  · show 0 < ent (fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)))
      (fun σ => positionLift a₀ g σ ^ 2)
    rw [ent_positionLift hn0]
    exact hg
  · show fieldDirichletForm (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ)) w (positionLift a₀ g) /
      ent (fieldLaw (fun _ : Fin n => 1) (fun _ _ => (1 : ℝ))) (fun σ => positionLift a₀ g σ ^ 2) =
      edgeEnergy w g / n / ent (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => g x ^ 2)
    rw [fieldDirichletForm_positionLift hn0, ent_positionLift hn0]

end

end B0167
