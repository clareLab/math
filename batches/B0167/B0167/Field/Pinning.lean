module

public import B0167.Field.Retention
public import B0167.Field.SiteRestriction
public import B0167.Exclusion.Reveal
public import B0167.Entropy.Basic

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n s : ℕ}

def retentionProbability (A A' : Fin n → Fin s → ℝ) (σ : Fin n → Fin s) (x : Fin n) : ℝ :=
  A x (σ x) / A' x (σ x)

def jointWeight (k : Fin s → ℕ) (A A' : Fin n → Fin s → ℝ) (B : Finset (Fin n))
    (σ : Fin n → Fin s) : ℝ :=
  fieldLaw k A' σ * retentionWeight (retentionProbability A A' σ) B

def fibreFactor (k : Fin s → ℕ) (A A' : Fin n → Fin s → ℝ) (B : Finset (Fin n))
    (τ : Fin n → Fin s) : ℝ :=
  (∏ x ∈ Bᶜ, A' x (τ x) * (1 - A x (τ x) / A' x (τ x)) / A x (τ x)) /
    ∑ ρ ∈ colourings k, ∏ x, A' x (ρ x)

def revealedPart (k : Fin s → ℕ) (A A' : Fin n → Fin s → ℝ) (c : Fin s)
    (F : (Fin n → Fin s) → ℝ) : ℝ :=
  ∑ B, ∑ τ, classMass B c (fun σ => jointWeight k A A' B σ * F σ) τ *
      log (classMass B c (fun σ => jointWeight k A A' B σ * F σ) τ /
        classMass B c (jointWeight k A A' B) τ) -
    (∑ σ, fieldLaw k A' σ * F σ) * log (∑ σ, fieldLaw k A' σ * F σ)

theorem sum_mul_restrictCompl (B : Finset (Fin n)) (c : Fin s) (G : (Fin n → Fin s) → ℝ)
    (L : (Fin n → Fin s) → ℝ) :
    ∑ σ, G σ * L (restrictCompl B c σ) = ∑ τ, classMass B c G τ * L τ := by
  unfold classMass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem sum_mul_eq_sum_classMass (B : Finset (Fin n)) (c : Fin s) (G L : (Fin n → Fin s) → ℝ)
    (hL : ∀ σ, L (restrictCompl B c σ) = L σ) :
    ∑ σ, G σ * L σ = ∑ τ, classMass B c G τ * L τ := by
  rw [← sum_mul_restrictCompl]
  exact Finset.sum_congr rfl fun σ _ => by rw [hL]

theorem sum_classMass (B : Finset (Fin n)) (c : Fin s) (G : (Fin n → Fin s) → ℝ) :
    ∑ τ, classMass B c G τ = ∑ σ, G σ := by
  have h := sum_mul_restrictCompl B c G fun _ => 1
  simp only [mul_one] at h
  exact h.symm

theorem sum_ite_restrictCompl (B : Finset (Fin n)) (c : Fin s) (L : (Fin n → Fin s) → ℝ)
    (g : (Fin n → Fin s) → ℝ) :
    ∑ τ, L τ * ∑ σ, (if restrictCompl B c σ = τ then g σ else 0) =
      ∑ σ, L (restrictCompl B c σ) * g σ := by
  have h := sum_mul_restrictCompl B c g L
  unfold classMass at h
  rw [Finset.sum_congr rfl fun σ _ => mul_comm (L (restrictCompl B c σ)) (g σ), h]
  exact Finset.sum_congr rfl fun τ _ => mul_comm _ _

theorem classMass_nonneg {B : Finset (Fin n)} {c : Fin s} {G : (Fin n → Fin s) → ℝ}
    (hG : ∀ σ, 0 ≤ G σ) (τ : Fin n → Fin s) : 0 ≤ classMass B c G τ :=
  Finset.sum_nonneg fun σ _ => by split_ifs <;> first | exact hG σ | exact le_rfl

theorem restrictCompl_eq_iff_agree {B : Finset (Fin n)} {c : Fin s} {σ σ₀ : Fin n → Fin s} :
    restrictCompl B c σ = restrictCompl B c σ₀ ↔ ∀ x ∈ Bᶜ, σ x = restrictCompl B c σ₀ x := by
  rw [restrictCompl_eq_iff]
  refine forall_congr' fun x => ?_
  rw [Finset.mem_compl]
  constructor
  · intro h hx
    rw [h hx]
    unfold restrictCompl
    rw [ite_eq_right hx]
  · intro h hx
    rw [h hx]
    unfold restrictCompl
    rw [ite_eq_right hx]

variable {k : Fin s → ℕ} {A A' : Fin n → Fin s → ℝ}

theorem retentionProbability_bounds {δ : ℝ}
    (hp : ∀ x a, 1 - δ ≤ A x a / A' x a ∧ A x a / A' x a ≤ 1) (hδ : δ ≤ 1)
    (σ : Fin n → Fin s) (x : Fin n) :
    0 ≤ retentionProbability A A' σ x ∧ retentionProbability A A' σ x ≤ 1 :=
  ⟨by
    have := (hp x (σ x)).1
    unfold retentionProbability
    linarith, (hp x (σ x)).2⟩

theorem jointWeight_nonneg {δ : ℝ} (hA' : ∀ x a, 0 < A' x a)
    (hp : ∀ x a, 1 - δ ≤ A x a / A' x a ∧ A x a / A' x a ≤ 1) (hδ : δ ≤ 1)
    (B : Finset (Fin n)) (σ : Fin n → Fin s) : 0 ≤ jointWeight k A A' B σ :=
  mul_nonneg (fieldLaw_nonneg hA' σ)
    (retentionWeight_nonneg (retentionProbability_bounds hp hδ σ) B)

theorem jointWeight_eq_of_mem_fibre (hA : ∀ x a, 0 < A x a) (hA' : ∀ x a, 0 < A' x a)
    {B : Finset (Fin n)} {τ σ : Fin n → Fin s} (hσ : σ ∈ fibre k B τ) :
    jointWeight k A A' B σ = fibreFactor k A A' B τ * ∏ x, A x (σ x) := by
  obtain ⟨hσc, hσB⟩ := mem_filter.1 hσ
  unfold jointWeight fieldLaw retentionWeight retentionProbability fibreFactor
  rw [ite_eq_left hσc]
  have e1 : ∏ x, A' x (σ x) = (∏ x ∈ B, A' x (σ x)) * ∏ x ∈ Bᶜ, A' x (τ x) := by
    rw [← Finset.prod_mul_prod_compl B]
    congr 1
    exact Finset.prod_congr rfl fun x hx => by rw [hσB x hx]
  have e2 : ∏ x, A x (σ x) = (∏ x ∈ B, A x (σ x)) * ∏ x ∈ Bᶜ, A x (τ x) := by
    rw [← Finset.prod_mul_prod_compl B]
    congr 1
    exact Finset.prod_congr rfl fun x hx => by rw [hσB x hx]
  have e3 : ∏ x ∈ Bᶜ, (1 - A x (σ x) / A' x (σ x)) = ∏ x ∈ Bᶜ, (1 - A x (τ x) / A' x (τ x)) :=
    Finset.prod_congr rfl fun x hx => by rw [hσB x hx]
  have e4 : ∏ x ∈ B, A x (σ x) / A' x (σ x) = (∏ x ∈ B, A x (σ x)) / ∏ x ∈ B, A' x (σ x) :=
    by rw [Finset.prod_div_distrib]
  have e5 : ∏ x ∈ Bᶜ, A' x (τ x) * (1 - A x (τ x) / A' x (τ x)) / A x (τ x) =
      (∏ x ∈ Bᶜ, A' x (τ x)) * (∏ x ∈ Bᶜ, (1 - A x (τ x) / A' x (τ x))) /
        ∏ x ∈ Bᶜ, A x (τ x) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  rw [e1, e2, e3, e4, e5]
  have h1 : (∏ x ∈ B, A' x (σ x)) ≠ 0 := (Finset.prod_pos fun x _ => hA' x (σ x)).ne'
  have h2 : (∏ x ∈ Bᶜ, A x (τ x)) ≠ 0 := (Finset.prod_pos fun x _ => hA x (τ x)).ne'
  have h3 : (∑ ρ ∈ colourings k, ∏ x, A' x (ρ x)) ≠ 0 :=
    (Finset.sum_pos (fun ρ _ => Finset.prod_pos fun x _ => hA' x (ρ x)) ⟨σ, hσc⟩).ne'
  field_simp

theorem jointWeight_eq_zero {B : Finset (Fin n)} {σ : Fin n → Fin s} (hσ : σ ∉ colourings k) :
    jointWeight k A A' B σ = 0 := by
  unfold jointWeight
  rw [fieldLaw_eq_zero hσ, zero_mul]

theorem ite_jointWeight_eq (hA : ∀ x a, 0 < A x a) (hA' : ∀ x a, 0 < A' x a)
    (B : Finset (Fin n)) (c : Fin s) (τ σ : Fin n → Fin s) :
    (if restrictCompl B c σ = τ then jointWeight k A A' B σ else 0) =
      classMass B c (jointWeight k A A' B) τ * condLaw (fieldLaw k A) (fibre k B τ) σ := by
  by_cases hrec : ∃ σ₀, restrictCompl B c σ₀ = τ
  · obtain ⟨σ₀, rfl⟩ := hrec
    have hiff : ∀ σ', restrictCompl B c σ' = restrictCompl B c σ₀ ↔
        (σ' ∈ colourings k → σ' ∈ fibre k B (restrictCompl B c σ₀)) ∧
          ∀ x ∈ Bᶜ, σ' x = restrictCompl B c σ₀ x := fun σ' => by
      rw [restrictCompl_eq_iff_agree]
      constructor
      · intro h
        exact ⟨fun hc => mem_filter.2 ⟨hc, h⟩, h⟩
      · exact fun h => h.2
    have hcm : classMass B c (jointWeight k A A' B) (restrictCompl B c σ₀) =
        ∑ ρ ∈ fibre k B (restrictCompl B c σ₀), jointWeight k A A' B ρ := by
      unfold classMass
      rw [← Finset.sum_filter]
      refine (Finset.sum_subset (fun ρ hρ => mem_filter.2 ⟨mem_univ _,
        (restrictCompl_eq_iff_agree).2 (mem_filter.1 hρ).2⟩) fun ρ hρ hρ' => ?_).symm
      have h1 := (mem_filter.1 hρ).2
      refine jointWeight_eq_zero fun hc => hρ' ?_
      exact mem_filter.2 ⟨hc, (restrictCompl_eq_iff_agree).1 h1⟩
    by_cases hne : (fibre k B (restrictCompl B c σ₀)).Nonempty
    · have hsum : ∑ ρ ∈ fibre k B (restrictCompl B c σ₀), jointWeight k A A' B ρ =
          fibreFactor k A A' B (restrictCompl B c σ₀) *
            ∑ ρ ∈ fibre k B (restrictCompl B c σ₀), ∏ x, A x (ρ x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ρ hρ => jointWeight_eq_of_mem_fibre hA hA' hρ
      have hZpos : 0 < ∑ ρ ∈ fibre k B (restrictCompl B c σ₀), ∏ x, A x (ρ x) := by
        obtain ⟨ρ₀, hρ₀⟩ := hne
        exact Finset.sum_pos (fun ρ _ => Finset.prod_pos fun x _ => hA x (ρ x)) ⟨ρ₀, hρ₀⟩
      have hZA : 0 < ∑ ρ ∈ colourings k, ∏ x, A x (ρ x) := by
        obtain ⟨ρ₀, hρ₀⟩ := hne
        exact Finset.sum_pos (fun ρ _ => Finset.prod_pos fun x _ => hA x (ρ x))
          ⟨ρ₀, (mem_filter.1 hρ₀).1⟩
      have hcond : ∀ ρ ∈ fibre k B (restrictCompl B c σ₀),
          condLaw (fieldLaw k A) (fibre k B (restrictCompl B c σ₀)) ρ =
            (∏ x, A x (ρ x)) / ∑ ρ' ∈ fibre k B (restrictCompl B c σ₀), ∏ x, A x (ρ' x) := by
        intro ρ hρ
        unfold condLaw
        rw [ite_eq_left hρ]
        have e : ∑ ρ' ∈ fibre k B (restrictCompl B c σ₀), fieldLaw k A ρ' =
            (∑ ρ' ∈ fibre k B (restrictCompl B c σ₀), ∏ x, A x (ρ' x)) /
              ∑ ρ ∈ colourings k, ∏ x, A x (ρ x) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun ρ' hρ' => ?_
          unfold fieldLaw
          rw [ite_eq_left (mem_filter.1 hρ').1]
        rw [e]
        unfold fieldLaw
        rw [ite_eq_left (mem_filter.1 hρ).1]
        have h1 := hZpos.ne'
        have h2 := hZA.ne'
        field_simp
      by_cases hσ : σ ∈ fibre k B (restrictCompl B c σ₀)
      · rw [ite_eq_left ((restrictCompl_eq_iff_agree).2 (mem_filter.1 hσ).2), hcm, hsum,
          hcond σ hσ, jointWeight_eq_of_mem_fibre hA hA' hσ]
        have h1 := hZpos.ne'
        field_simp
      · have hz : condLaw (fieldLaw k A) (fibre k B (restrictCompl B c σ₀)) σ = 0 :=
          condLaw_fieldLaw_eq_zero hσ
        rw [hz, mul_zero]
        split_ifs with h
        · exact jointWeight_eq_zero fun hc => hσ (((hiff σ).1 h).1 hc)
        · rfl
    · have hz : condLaw (fieldLaw k A) (fibre k B (restrictCompl B c σ₀)) σ = 0 :=
        condLaw_fieldLaw_eq_zero fun h => hne ⟨σ, h⟩
      rw [hz, mul_zero]
      split_ifs with h
      · exact jointWeight_eq_zero fun hc => hne ⟨σ, ((hiff σ).1 h).1 hc⟩
      · rfl
  · have h0 : classMass B c (jointWeight k A A' B) τ = 0 := by
      unfold classMass
      exact Finset.sum_eq_zero fun σ' _ => ite_eq_right fun h => hrec ⟨σ', h⟩
    rw [h0, zero_mul, ite_eq_right fun h => hrec ⟨σ, h⟩]

theorem classMass_mul_sum_condLaw (hA : ∀ x a, 0 < A x a) (hA' : ∀ x a, 0 < A' x a)
    (B : Finset (Fin n)) (c : Fin s) (τ : Fin n → Fin s) (g : (Fin n → Fin s) → ℝ) :
    classMass B c (jointWeight k A A' B) τ *
        ∑ σ, condLaw (fieldLaw k A) (fibre k B τ) σ * g σ =
      ∑ σ, (if restrictCompl B c σ = τ then jointWeight k A A' B σ * g σ else 0) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mul_assoc, ← ite_jointWeight_eq hA hA' B c τ σ, ite_mul, zero_mul]

theorem classMass_mul_ent_add (hA : ∀ x a, 0 < A x a) (hA' : ∀ x a, 0 < A' x a) {δ : ℝ}
    (_hp : ∀ x a, 1 - δ ≤ A x a / A' x a ∧ A x a / A' x a ≤ 1) (_hδ : δ ≤ 1)
    (B : Finset (Fin n)) (c : Fin s) (τ : Fin n → Fin s) (F : (Fin n → Fin s) → ℝ) :
    classMass B c (jointWeight k A A' B) τ * ent (condLaw (fieldLaw k A) (fibre k B τ)) F +
        classMass B c (fun σ => jointWeight k A A' B σ * F σ) τ *
          log (classMass B c (fun σ => jointWeight k A A' B σ * F σ) τ /
            classMass B c (jointWeight k A A' B) τ) =
      ∑ σ, (if restrictCompl B c σ = τ then jointWeight k A A' B σ * (F σ * log (F σ))
        else 0) := by
  have h1 := classMass_mul_sum_condLaw (k := k) hA hA' B c τ (fun σ => F σ * log (F σ))
  have h2 := classMass_mul_sum_condLaw (k := k) hA hA' B c τ F
  have hcm : classMass B c (fun σ => jointWeight k A A' B σ * F σ) τ =
      classMass B c (jointWeight k A A' B) τ *
        ∑ σ, condLaw (fieldLaw k A) (fibre k B τ) σ * F σ := by
    rw [h2]
    rfl
  rw [hcm, ← h1]
  unfold ent
  by_cases hM0 : classMass B c (jointWeight k A A' B) τ = 0
  · rw [hM0]
    simp
  · rw [mul_div_cancel_left₀ _ hM0]
    ring

theorem ent_eq_sum_add_revealedPart (hA : ∀ x a, 0 < A x a) (hA' : ∀ x a, 0 < A' x a)
    {δ : ℝ} (hp : ∀ x a, 1 - δ ≤ A x a / A' x a ∧ A x a / A' x a ≤ 1) (hδ : δ ≤ 1)
    (c : Fin s) (F : (Fin n → Fin s) → ℝ) :
    ent (fieldLaw k A') F = ∑ B, ∑ τ, classMass B c (jointWeight k A A' B) τ *
        ent (condLaw (fieldLaw k A) (fibre k B τ)) F + revealedPart k A A' c F := by
  have h : ∀ B : Finset (Fin n), ∑ τ, (classMass B c (jointWeight k A A' B) τ *
      ent (condLaw (fieldLaw k A) (fibre k B τ)) F +
        classMass B c (fun σ => jointWeight k A A' B σ * F σ) τ *
          log (classMass B c (fun σ => jointWeight k A A' B σ * F σ) τ /
            classMass B c (jointWeight k A A' B) τ)) =
      ∑ σ, jointWeight k A A' B σ * (F σ * log (F σ)) := fun B => by
    rw [Finset.sum_congr rfl fun τ _ => classMass_mul_ent_add hA hA' hp hδ B c τ F]
    have := sum_classMass B c (fun σ => jointWeight k A A' B σ * (F σ * log (F σ)))
    unfold classMass at this
    exact this
  have h2 : ∑ B : Finset (Fin n), ∑ σ, jointWeight k A A' B σ * (F σ * log (F σ)) =
      ∑ σ, fieldLaw k A' σ * (F σ * log (F σ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold jointWeight
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_retentionWeight, mul_one]
  have hent : ent (fieldLaw k A') F = ∑ σ, fieldLaw k A' σ * (F σ * log (F σ)) -
      (∑ σ, fieldLaw k A' σ * F σ) * log (∑ σ, fieldLaw k A' σ * F σ) := rfl
  rw [hent, revealedPart, ← h2, ← Finset.sum_congr rfl fun B _ => h B]
  simp only [Finset.sum_add_distrib]
  ring

def bregmanDivergence (u Z : ℝ) : ℝ := u * log u - u * log Z - u + Z

theorem bregmanDivergence_nonneg {u Z : ℝ} (hu : 0 ≤ u) (hZ : 0 < Z) :
    0 ≤ bregmanDivergence u Z := by
  have h := sub_le_mul_log_div hu hZ.le fun h => absurd h hZ.ne'
  unfold bregmanDivergence
  rcases hu.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp
    linarith
  · rw [log_div hpos.ne' hZ.ne'] at h
    nlinarith

theorem sum_mul_bregmanDivergence {Ω : Type} [Fintype Ω] {p F : Ω → ℝ} (hp : IsLaw p)
    (Z : ℝ) : ∑ ω, p ω * bregmanDivergence (F ω) Z =
      ∑ ω, p ω * (F ω * log (F ω)) - (∑ ω, p ω * F ω) * log Z - ∑ ω, p ω * F ω + Z := by
  unfold bregmanDivergence
  have e1 : ∑ ω, p ω * (F ω * log Z) = (∑ ω, p ω * F ω) * log Z := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have e2 : ∑ ω, p ω * Z = Z := by rw [← Finset.sum_mul, hp.2, one_mul]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, e1, e2]

theorem ent_le_sum_bregmanDivergence {Ω : Type} [Fintype Ω] {p F : Ω → ℝ} (hp : IsLaw p)
    (hF : ∀ ω, 0 ≤ F ω) {Z : ℝ} (hZ : 0 < Z) :
    ent p F ≤ ∑ ω, p ω * bregmanDivergence (F ω) Z := by
  have hm0 : 0 ≤ ∑ ω, p ω * F ω := Finset.sum_nonneg fun ω _ => mul_nonneg (hp.1 ω) (hF ω)
  rw [sum_mul_bregmanDivergence hp]
  unfold ent
  have h := sub_le_mul_log_div hm0 hZ.le fun h => absurd h hZ.ne'
  rcases hm0.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp only [zero_mul, log_zero, mul_zero, sub_zero]
    linarith
  · rw [log_div hpos.ne' hZ.ne'] at h
    nlinarith

theorem sum_bregmanDivergence_eq {Ω : Type} [Fintype Ω] {p F : Ω → ℝ} (hp : IsLaw p) :
    ∑ ω, p ω * bregmanDivergence (F ω) (∑ ω, p ω * F ω) = ent p F := by
  rw [sum_mul_bregmanDivergence hp]
  unfold ent
  ring

end

end B0167
