module

public import B0167.Field.Sampling
public import B0167.Field.BadEvent
public import B0167.Field.ConditionalEntropy
public import B0167.Field.ConditionalEnergy
public import B0167.Exclusion.UpperBound

@[expose] public section

namespace B0167

open Finset Real B0118

noncomputable section

variable {n s : ℕ}

def conditionalEnergy (k : Fin s → ℕ) (A : Fin n → Fin s → ℝ) (w : Matrix (Fin n) (Fin n) ℝ)
    (B : Finset (Fin n)) (τ : Fin n → Fin s) (f : (Fin n → Fin s) → ℝ) : ℝ :=
  ∑ x, ∑ y, (if x < y then kronReduction w B x y *
    ((∑ σ, condLaw (fieldLaw k A) (fibre k B τ) σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 /
      (A x (σ x) * A y (σ y))) / 2) else 0)

theorem sum_mul_sum_lt {ι : Type} [Fintype ι] (M : ι → ℝ) (v : Fin n → Fin n → ℝ)
    (S : ι → Fin n → Fin n → ℝ) :
    ∑ τ, M τ * ∑ x, ∑ y, (if x < y then v x y * (S τ x y / 2) else 0) =
      ∑ x, ∑ y, (if x < y then v x y * ((∑ τ, M τ * S τ x y) / 2) else 0) := by
  calc ∑ τ, M τ * ∑ x, ∑ y, (if x < y then v x y * (S τ x y / 2) else 0) =
        ∑ τ, ∑ x, ∑ y, M τ * (if x < y then v x y * (S τ x y / 2) else 0) :=
        Finset.sum_congr rfl fun τ _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    _ = ∑ x, ∑ τ, ∑ y, M τ * (if x < y then v x y * (S τ x y / 2) else 0) := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ τ, M τ * (if x < y then v x y * (S τ x y / 2) else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        by_cases h : x < y
        · simp only [ite_eq_left h]
          rw [Finset.sum_div, Finset.mul_sum]
          exact Finset.sum_congr rfl fun τ _ => by ring
        · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]

theorem sum_classMass_mul_conditionalEnergy {k : Fin s → ℕ} {A A' : Fin n → Fin s → ℝ}
    (hA : ∀ x a, 0 < A x a) (hA' : ∀ x a, 0 < A' x a) (B : Finset (Fin n)) (c : Fin s)
    (w : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → Fin s) → ℝ) :
    ∑ τ, classMass B c (jointWeight k A A' B) τ * conditionalEnergy k A w B τ f =
      ∑ σ, jointWeight k A A' B σ * ∑ x, ∑ y, (if x < y then kronReduction w B x y *
        ((f σ - f (σ ∘ Equiv.swap x y)) ^ 2 / (A x (σ x) * A y (σ y)) / 2) else 0) := by
  set g : (Fin n → Fin s) → Fin n → Fin n → ℝ := fun σ x y =>
    (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 / (A x (σ x) * A y (σ y)) with hg
  have h1 : ∀ τ, conditionalEnergy k A w B τ f = ∑ x, ∑ y, (if x < y then
      kronReduction w B x y * ((∑ σ, condLaw (fieldLaw k A) (fibre k B τ) σ * g σ x y) / 2)
        else 0) := fun τ => by
    unfold conditionalEnergy
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    congr 3
    exact Finset.sum_congr rfl fun σ _ => by simp only [hg]; ring
  simp only [h1]
  rw [sum_mul_sum_lt (fun τ => classMass B c (jointWeight k A A' B) τ)
    (fun x y => kronReduction w B x y)
    (fun τ x y => ∑ σ, condLaw (fieldLaw k A) (fibre k B τ) σ * g σ x y),
    sum_mul_sum_lt (fun σ => jointWeight k A A' B σ) (fun x y => kronReduction w B x y) g]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 3
  simp only [classMass_mul_sum_condLaw hA hA' B c]
  have := sum_classMass B c (fun σ => jointWeight k A A' B σ * g σ x y)
  unfold classMass at this
  exact this

theorem sum_classMass_mul_conditionalMean {k : Fin s → ℕ} {A A' : Fin n → Fin s → ℝ}
    (hA : ∀ x a, 0 < A x a) (hA' : ∀ x a, 0 < A' x a) (B : Finset (Fin n)) (c : Fin s)
    (β : (Fin n → Fin s) → ℝ) (ψ : (Fin n → Fin s) → ℝ) :
    ∑ τ, classMass B c (jointWeight k A A' B) τ *
        (β τ * ∑ σ, condLaw (fieldLaw k A) (fibre k B τ) σ * ψ σ) =
      ∑ σ, β (restrictCompl B c σ) * (jointWeight k A A' B σ * ψ σ) := by
  rw [← sum_ite_restrictCompl B c β]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← classMass_mul_sum_condLaw hA hA' B c τ ψ]
  ring

theorem ent_nonneg_of_isLaw {Ω : Type} [Fintype Ω] {μ F : Ω → ℝ} (hμ : IsLaw μ)
    (hF : ∀ ω, 0 ≤ F ω) : 0 ≤ ent μ F := by
  rcases (Finset.sum_nonneg fun ω (_ : ω ∈ univ) => mul_nonneg (hμ.1 ω) (hF ω)).eq_or_lt
    with h0 | hpos
  · have hz : ∀ ω, μ ω * F ω = 0 := fun ω =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hμ.1 j) (hF j)).1 h0.symm ω
        (mem_univ ω)
    unfold ent
    rw [← h0, zero_mul, sub_zero]
    exact le_of_eq (Finset.sum_eq_zero fun ω _ => by rw [← mul_assoc, hz ω, zero_mul]).symm
  · rw [ent_eq_mul_relEntropy hμ hF hpos]
    refine mul_nonneg hpos.le (relEntropy_nonneg ⟨fun ω => div_nonneg (mul_nonneg (hμ.1 ω)
      (hF ω)) hpos.le, ?_⟩ hμ fun ω h => by simp [h])
    show ∑ ω, μ ω * F ω / (∑ ω, μ ω * F ω) = 1
    rw [← Finset.sum_div, div_self hpos.ne']

theorem fieldLogSobolevBound_step {K c L C : ℝ} (hK : 1 ≤ K) (hc : 1 ≤ c) (hL : 1 ≤ L)
    (hcLK : c * L ≤ K) (hcδ : 1 - 1 / c ≤ 1 / (256 * K ^ 6)) (hC : 0 ≤ C)
    (hbound : FieldLogSobolevBound L C) : FieldLogSobolevBound (c * L) (511200 * C) := by
  intro n s k hs hk1 hk w hw hconn A' hA' f
  have hK6 : 1 ≤ K ^ 6 := one_le_pow₀ hK
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / (256 * K ^ 6) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  have hδ256 : δ ≤ 1 / 256 := by
    rw [hδdef]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hδ24 : δ ≤ 1 / (24 * K ^ 6) := by
    rw [hδdef]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hδ1 : δ ≤ 1 := by linarith
  have hc0 : 0 < c := by linarith
  have hA'0 : ∀ x a, 0 < A' x a := fun x a => lt_of_lt_of_le one_pos (hA' x a).1
  obtain ⟨A, hAdef⟩ : ∃ A : Fin n → Fin s → ℝ, A = fun x a => max 1 (A' x a / c) := ⟨_, rfl⟩
  have hAb : ∀ x a, 1 ≤ A x a ∧ A x a ≤ L := fun x a => by
    rw [hAdef]
    refine ⟨le_max_left _ _, max_le hL ?_⟩
    rw [div_le_iff₀ hc0]
    nlinarith [(hA' x a).2]
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hAb x a).1
  have hA'K : ∀ x a, 1 ≤ A' x a ∧ A' x a ≤ K := fun x a => ⟨(hA' x a).1, (hA' x a).2.trans hcLK⟩
  have hp : ∀ x a, 1 - δ ≤ A x a / A' x a ∧ A x a / A' x a ≤ 1 := fun x a => by
    have h1 := (hA' x a).1
    have hA'x := hA'0 x a
    constructor
    · have h2 : 1 / c ≤ A x a / A' x a := by
        rw [div_le_div_iff₀ hc0 hA'x, one_mul]
        have h3 := le_max_right 1 (A' x a / c)
        rw [div_le_iff₀ hc0] at h3
        rw [hAdef]
        exact h3
      rw [hδdef]
      linarith
    · rw [div_le_one hA'x, hAdef]
      exact max_le h1 (div_le_self hA'x.le hc)
  have hμ := isLaw_fieldLaw (k := k) hA'0 hk
  have hn := two_le_of_sum hs hk1 hk
  obtain ⟨a₀, ha₀, -⟩ := exists_minCount hs k
  have hk₀1 : 1 ≤ minCount k := by
    rw [← ha₀]
    exact hk1 a₀
  have hk₀n : minCount k ≤ n := (minCount_le k a₀).trans
    (hk ▸ Finset.single_le_sum (fun a _ => Nat.zero_le _) (mem_univ a₀))
  have hR0 : 0 ≤ truncatedProfile w (minCount k) := truncatedProfile_nonneg hw hconn hk₀n hn
  have hE0 : 0 ≤ fieldDirichletForm k A' w f := fieldDirichletForm_nonneg hw.2.2 hA'0 f
  have hF0 : ∀ σ, 0 ≤ f σ ^ 2 := fun σ => sq_nonneg _
  have hfin : 0 ≤ 511200 * C * truncatedProfile w (minCount k) * fieldDirichletForm k A' w f :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hR0) hE0
  rcases (Finset.sum_nonneg fun σ (_ : σ ∈ univ) =>
    mul_nonneg (hμ.1 σ) (hF0 σ)).eq_or_lt with hZ0 | hZpos
  · have hz : ∀ σ, fieldLaw k A' σ * f σ ^ 2 = 0 := fun σ =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hμ.1 j) (hF0 j)).1 hZ0.symm σ
        (mem_univ σ)
    have hent : ent (fieldLaw k A') (fun σ => f σ ^ 2) = 0 := by
      unfold ent
      rw [← hZ0, zero_mul, sub_zero]
      exact Finset.sum_eq_zero fun σ _ => by rw [← mul_assoc, hz σ, zero_mul]
    rw [hent]
    exact hfin
  set Z := ∑ σ, fieldLaw k A' σ * f σ ^ 2 with hZdef
  have c₀ : Fin s := ⟨0, by omega⟩
  have hent0 := ent_nonneg_of_isLaw hμ hF0
  have hdec := ent_eq_sum_add_revealedPart (k := k) hA0 hA'0 hp hδ1 c₀ (fun σ => f σ ^ 2)
  have hrev := revealedPart_le hK hk (by omega) hA'K hp hδ0 hδ1 c₀ hF0
  have hθ : (2 * min (4 * K ^ 6 + 4) (2 * K ^ 4 + 10) + 2) * δ ≤ 1 / 4 := by
    have hm := min_le_left (4 * K ^ 6 + 4) (2 * K ^ 4 + 10)
    rw [hδdef, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hrev' : revealedPart k A A' c₀ (fun σ => f σ ^ 2) ≤
      1 / 4 * ent (fieldLaw k A') (fun σ => f σ ^ 2) :=
    hrev.trans (mul_le_mul_of_nonneg_right hθ hent0)
  have hJ0 : ∀ B σ, 0 ≤ jointWeight k A A' B σ := fun B σ => jointWeight_nonneg hA'0 hp hδ1 B σ
  set Cc := C * (127800 * truncatedProfile w (minCount k)) with hCc
  have hCc0 : 0 ≤ Cc := mul_nonneg hC (mul_nonneg (by norm_num) hR0)
  set β : Finset (Fin n) → (Fin n → Fin s) → ℝ := fun B τ =>
    if n < minCount k ^ 2 then badEventIndicator k B τ else 0 with hβ
  have hβ0 : ∀ B τ, 0 ≤ β B τ := fun B τ => by
    simp only [hβ]
    split_ifs
    · exact badEventIndicator_nonneg k B τ
    · exact le_rfl
  set ψ : (Fin n → Fin s) → ℝ := fun σ => bregmanDivergence (f σ ^ 2) Z with hψ
  have hψ0 : ∀ σ, 0 ≤ ψ σ := fun σ => bregmanDivergence_nonneg (hF0 σ) hZpos
  have hrec : ∀ B τ, classMass B c₀ (jointWeight k A A' B) τ *
      ent (condLaw (fieldLaw k A) (fibre k B τ)) (fun σ => f σ ^ 2) ≤
      Cc * (classMass B c₀ (jointWeight k A A' B) τ * conditionalEnergy k A w B τ f) +
        classMass B c₀ (jointWeight k A A' B) τ *
          (β B τ * ∑ σ, condLaw (fieldLaw k A) (fibre k B τ) σ * ψ σ) := by
    intro B τ
    have hM0 := classMass_nonneg (hJ0 B) (B := B) (c := c₀) τ
    rcases hM0.eq_or_lt with h0 | hMpos
    · rw [← h0]
      simp
    have hne : (fibre k B τ).Nonempty := by
      have hM' : ∑ σ, (if restrictCompl B c₀ σ = τ then jointWeight k A A' B σ else 0) ≠ 0 :=
        hMpos.ne'
      obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM'
      have hr : restrictCompl B c₀ σ = τ := by
        by_contra h
        exact hσ (ite_eq_right h)
      rw [ite_eq_left hr] at hσ
      have hσc : σ ∈ colourings k := by
        by_contra h
        exact hσ (jointWeight_eq_zero h)
      refine ⟨σ, mem_filter.2 ⟨hσc, fun x hx => ?_⟩⟩
      rw [← hr]
      unfold restrictCompl
      rw [ite_eq_right (Finset.mem_compl.1 hx)]
    have hcond : IsLaw (condLaw (fieldLaw k A) (fibre k B τ)) := by
      refine isLaw_condLaw (fieldLaw_nonneg hA0) ?_
      obtain ⟨σ, hσ⟩ := hne
      have hpos : 0 < fieldLaw k A σ := by
        unfold fieldLaw
        rw [ite_eq_left (mem_filter.1 hσ).1]
        exact div_pos (Finset.prod_pos fun x _ => hA0 x (σ x))
          (Finset.sum_pos (fun ρ _ => Finset.prod_pos fun x _ => hA0 x (ρ x))
            ⟨σ, (mem_filter.1 hσ).1⟩)
      exact (lt_of_lt_of_le hpos (Finset.single_le_sum (fun ρ _ => fieldLaw_nonneg hA0 ρ)
        hσ)).ne'
    have hEc0 : 0 ≤ conditionalEnergy k A w B τ f := by
      unfold conditionalEnergy
      refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
      split_ifs
      · refine mul_nonneg ((isWeight_kronReduction hw B).2.2 x y) (div_nonneg
          (Finset.sum_nonneg fun σ _ => div_nonneg (mul_nonneg (hcond.1 σ) (sq_nonneg _))
            (mul_pos (hA0 x (σ x)) (hA0 y (σ y))).le) zero_le_two)
      · exact le_rfl
    have hsumψ : 0 ≤ ∑ σ, condLaw (fieldLaw k A) (fibre k B τ) σ * ψ σ :=
      Finset.sum_nonneg fun σ _ => mul_nonneg (hcond.1 σ) (hψ0 σ)
    have e : Cc * (classMass B c₀ (jointWeight k A A' B) τ * conditionalEnergy k A w B τ f) +
        classMass B c₀ (jointWeight k A A' B) τ *
          (β B τ * ∑ σ, condLaw (fieldLaw k A) (fibre k B τ) σ * ψ σ) =
        classMass B c₀ (jointWeight k A A' B) τ * (Cc * conditionalEnergy k A w B τ f +
          β B τ * ∑ σ, condLaw (fieldLaw k A) (fibre k B τ) σ * ψ σ) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hMpos.le
    by_cases hb : n < minCount k ^ 2 ∧ ∃ a, 2 * restrictedCounts k B τ a < k a
    · have hβ1 : β B τ = 1 := by
        simp only [hβ, badEventIndicator, ite_eq_left hb.1, ite_eq_left hb.2]
      have h1 : ent (condLaw (fieldLaw k A) (fibre k B τ)) (fun σ => f σ ^ 2) ≤
          ∑ σ, condLaw (fieldLaw k A) (fibre k B τ) σ * ψ σ :=
        ent_le_sum_bregmanDivergence hcond hF0 hZpos
      rw [hβ1, one_mul]
      have h2 : 0 ≤ Cc * conditionalEnergy k A w B τ f := mul_nonneg hCc0 hEc0
      linarith
    · have hgood : minCount k ^ 2 ≤ n ∨ ∀ a, k a ≤ 2 * restrictedCounts k B τ a := by
        by_cases h1 : n < minCount k ^ 2
        · right
          intro a
          by_contra h2
          push Not at h2
          exact hb ⟨h1, a, h2⟩
        · left
          omega
      have h1 := ent_condLaw_le_of_good hbound hC hs hk1 hk hw hconn hAb hne hgood f
      have h2 : ent (condLaw (fieldLaw k A) (fibre k B τ)) (fun σ => f σ ^ 2) ≤
          Cc * conditionalEnergy k A w B τ f := h1
      have h3 := mul_nonneg (hβ0 B τ) hsumψ
      linarith
  have hS : ∑ B, ∑ τ, classMass B c₀ (jointWeight k A A' B) τ *
      ent (condLaw (fieldLaw k A) (fibre k B τ)) (fun σ => f σ ^ 2) ≤
      Cc * ∑ B, ∑ τ, classMass B c₀ (jointWeight k A A' B) τ * conditionalEnergy k A w B τ f +
        ∑ B, ∑ τ, classMass B c₀ (jointWeight k A A' B) τ *
          (β B τ * ∑ σ, condLaw (fieldLaw k A) (fibre k B τ) σ * ψ σ) := by
    refine (Finset.sum_le_sum fun B _ => Finset.sum_le_sum fun τ _ => hrec B τ).trans
      (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hSE : ∑ B, ∑ τ, classMass B c₀ (jointWeight k A A' B) τ * conditionalEnergy k A w B τ f =
      ∑ σ, fieldLaw k A' σ * ∑ B, retentionWeight (fun x => A x (σ x) / A' x (σ x)) B *
        ∑ x, ∑ y, (if x < y then kronReduction w B x y *
          ((f σ - f (σ ∘ Equiv.swap x y)) ^ 2 / (A x (σ x) * A y (σ y)) / 2) else 0) := by
    rw [Finset.sum_congr rfl fun B _ => sum_classMass_mul_conditionalEnergy hA0 hA'0 B c₀ w f,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [jointWeight, mul_assoc, ← Finset.mul_sum]
    rfl
  have hLE := conditionalEnergy_le (k := k) hK hA'K hA0 hp hδ0 hδ24 hw f
  have hSB : ∑ B, ∑ τ, classMass B c₀ (jointWeight k A A' B) τ *
      (β B τ * ∑ σ, condLaw (fieldLaw k A) (fibre k B τ) σ * ψ σ) ≤
      1 / 8 * ent (fieldLaw k A') (fun σ => f σ ^ 2) := by
    rw [Finset.sum_congr rfl fun B _ => sum_classMass_mul_conditionalMean hA0 hA'0 B c₀ (β B) ψ,
      Finset.sum_comm]
    have hσ : ∀ σ, ∑ B, β B (restrictCompl B c₀ σ) * (jointWeight k A A' B σ * ψ σ) ≤
        1 / 8 * (fieldLaw k A' σ * ψ σ) := by
      intro σ
      have e : ∑ B, β B (restrictCompl B c₀ σ) * (jointWeight k A A' B σ * ψ σ) =
          (fieldLaw k A' σ * ψ σ) * ∑ B, retentionWeight (retentionProbability A A' σ) B *
            β B (restrictCompl B c₀ σ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        unfold jointWeight
        ring
      rw [e]
      by_cases hσc : σ ∈ colourings k
      · have hb : ∑ B, retentionWeight (retentionProbability A A' σ) B *
            β B (restrictCompl B c₀ σ) ≤ 1 / 8 := by
          by_cases hkn : n < minCount k ^ 2
          · simp only [hβ, ite_eq_left hkn]
            exact sum_retentionWeight_badEventIndicator_le hs hk1 hk hkn hδ0 hδ256
              (fun x => hp x (σ x)) hσc c₀
          · simp only [hβ, ite_eq_right hkn, mul_zero, Finset.sum_const_zero]
            norm_num
        rw [mul_comm (1 / 8 : ℝ)]
        exact mul_le_mul_of_nonneg_left hb (mul_nonneg (hμ.1 σ) (hψ0 σ))
      · rw [fieldLaw_eq_zero hσc]
        simp
    refine (Finset.sum_le_sum fun σ _ => hσ σ).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    congr 1
    exact sum_bregmanDivergence_eq hμ
  have hc2 : 2 / (1 - δ) ^ 2 ≤ 5 / 2 := by
    have h1 : (0 : ℝ) < (1 - δ) ^ 2 := by
      have : (0 : ℝ) < 1 - δ := by linarith
      positivity
    rw [div_le_iff₀ h1]
    nlinarith
  have hEb := mul_le_mul_of_nonneg_left (hLE.trans (mul_le_mul_of_nonneg_right hc2 hE0)) hCc0
  rw [hSE] at hS
  have hfinal : ent (fieldLaw k A') (fun σ => f σ ^ 2) ≤ 8 / 5 * (Cc * (5 / 2 *
      fieldDirichletForm k A' w f)) := by
    linarith
  calc ent (fieldLaw k A') (fun σ => f σ ^ 2) ≤ 8 / 5 * (Cc * (5 / 2 *
        fieldDirichletForm k A' w f)) := hfinal
    _ = 511200 * C * truncatedProfile w (minCount k) * fieldDirichletForm k A' w f := by
        rw [hCc]
        ring

end

end B0167
