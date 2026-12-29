module

public import B0189.ProjectiveRank.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

namespace B0189

open Statements Module Matrix
open scoped Kronecker

theorem le_mul_csInf {B : Set ℝ} {x c : ℝ} (hB : B.Nonempty) (hc : 0 ≤ c)
    (h : ∀ b ∈ B, x ≤ c * b) : x ≤ c * sInf B := by
  rcases hc.eq_or_lt with h0 | hpos
  · obtain ⟨b, hb⟩ := hB
    simpa [← h0] using h b hb
  · have : x / c ≤ sInf B := le_csInf hB fun b hb => by
      rw [div_le_iff₀ hpos, mul_comm]
      exact h b hb
    rwa [div_le_iff₀ hpos, mul_comm] at this

theorem csInf_le_mul {S A B : Set ℝ} (hA : A.Nonempty) (hB : B.Nonempty) (hS : BddBelow S)
    (hA0 : ∀ a ∈ A, 0 ≤ a) (hB0 : ∀ b ∈ B, 0 ≤ b)
    (h : ∀ a ∈ A, ∀ b ∈ B, a * b ∈ S) : sInf S ≤ sInf A * sInf B := by
  have h1 : ∀ b ∈ B, sInf S ≤ sInf A * b := fun b hb => by
    rw [mul_comm]
    exact le_mul_csInf hA (hB0 b hb) fun a ha => by
      rw [mul_comm]
      exact csInf_le hS (h a ha b hb)
  exact le_mul_csInf hB (le_csInf hA hA0) h1

theorem csInf_le_add {S A B : Set ℝ} (hA : A.Nonempty) (hB : B.Nonempty) (hS : BddBelow S)
    (h : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ S) : sInf S ≤ sInf A + sInf B := by
  have h1 : ∀ a ∈ A, sInf S - a ≤ sInf B := fun a ha =>
    le_csInf hB fun b hb => by linarith [csInf_le hS (h a ha b hb)]
  have h2 : sInf S - sInf B ≤ sInf A := le_csInf hA fun a ha => by linarith [h1 a ha]
  linarith

section Matrices

variable {κ ν : Type} [Fintype κ] [Fintype ν]

theorem isStarProjection_kronecker {A : Matrix κ κ ℂ} {B : Matrix ν ν ℂ}
    (hA : IsStarProjection A) (hB : IsStarProjection B) : IsStarProjection (A ⊗ₖ B) := by
  rw [isStarProjection_iff] at *
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, ← mul_kronecker_mul, hA.1.eq, hB.1.eq]
  · rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_kronecker, ← star_eq_conjTranspose,
      ← star_eq_conjTranspose, hA.2.star_eq, hB.2.star_eq]

theorem trace_fromBlocks (A : Matrix κ κ ℂ) (B : Matrix κ ν ℂ) (C : Matrix ν κ ℂ)
    (D : Matrix ν ν ℂ) : (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

theorem isStarProjection_fromBlocks {A : Matrix κ κ ℂ} {B : Matrix ν ν ℂ}
    (hA : IsStarProjection A) (hB : IsStarProjection B) :
    IsStarProjection (fromBlocks A 0 0 B) := by
  rw [isStarProjection_iff] at *
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, fromBlocks_multiply, hA.1.eq, hB.1.eq]
    simp
  · rw [IsSelfAdjoint, star_eq_conjTranspose, fromBlocks_conjTranspose, ← star_eq_conjTranspose,
      ← star_eq_conjTranspose, hA.2.star_eq, hB.2.star_eq]
    simp

end Matrices

section Values

variable {ι : Type}

theorem div_mem_projectiveValues_of_matrix {κ : Type} [Fintype κ] [DecidableEq κ]
    {R : ι → ι → Prop} {r : ℕ} (hr : 0 < r) (P : ι → Matrix κ κ ℂ)
    (hP : ∀ v, IsStarProjection (P v)) (htr : ∀ v, (P v).trace = r)
    (hR : ∀ v w, ¬ R v w → P v * P w = 0) :
    (Fintype.card κ : ℝ) / r ∈ projectiveValues R := by
  have h := div_mem_projectiveValues (R := R) (E := EuclideanSpace ℂ κ) hr
    (fun v => LinearMap.range (toEuclideanLin (P v))) (fun v => by
      rw [← rank_eq_finrank_range]
      exact_mod_cast (trace_eq_rank (hP v).isIdempotentElem).symm.trans (htr v))
    (fun v w h => isOrtho_range (by
      rw [← star_eq_conjTranspose, (hP v).isSelfAdjoint.star_eq]
      exact hR v w h))
  simpa [finrank_euclideanSpace] using h

theorem exists_matrix_of_mem_projectiveValues {R : ι → ι → Prop} {c : ℝ}
    (hc : c ∈ projectiveValues R) :
    ∃ (d r : ℕ) (P : ι → Matrix (Fin d) (Fin d) ℂ), 0 < r ∧
      (∀ v, IsStarProjection (P v) ∧ (P v).trace = r) ∧
      (∀ v w, ¬ R v w → P v * P w = 0) ∧ c = (d : ℝ) / r := by
  obtain ⟨d, r, U, hr, hU, hR, rfl⟩ := hc
  refine ⟨d, r, fun v => (toEuclideanCLM (𝕜 := ℂ) (n := Fin d)).symm (U v).starProjection,
    hr, fun v => ⟨isStarProjection_starProjection.map _, ?_⟩, fun v w h => ?_, rfl⟩
  · rw [trace_eq_rank (isStarProjection_starProjection.map _).isIdempotentElem,
      rank_starProjection, hU v]
  · rw [← map_mul, ContinuousLinearMap.mul_def,
      (hR v w h).starProjection_comp_starProjection, map_zero]

theorem zero_mem_projectiveValues [IsEmpty ι] (R : ι → ι → Prop) :
    (0 : ℝ) ∈ projectiveValues R := by
  have h := div_mem_projectiveValues (R := R) (E := EuclideanSpace ℂ (Fin 0)) one_pos
    (fun _ => ⊥) (fun v => isEmptyElim v) (fun v => isEmptyElim v)
  simpa using h

theorem sInf_projectiveValues_nonneg (R : ι → ι → Prop) : 0 ≤ sInf (projectiveValues R) := by
  rcases (projectiveValues R).eq_empty_or_nonempty with h | h
  · simp [h]
  · exact le_csInf h fun _ hc => projectiveValues_nonneg hc

theorem sInf_projectiveValues_of_isEmpty [IsEmpty ι] (R : ι → ι → Prop) :
    sInf (projectiveValues R) = 0 :=
  le_antisymm (csInf_le (projectiveValues_bddBelow R) (zero_mem_projectiveValues R))
    (sInf_projectiveValues_nonneg R)

theorem exists_le_finrank_eq {E : Type} [AddCommGroup E] [Module ℂ E]
    (W : Submodule ℂ E) [FiniteDimensional ℂ W] {t : ℕ} (ht : t ≤ finrank ℂ W) :
    ∃ X : Submodule ℂ E, X ≤ W ∧ finrank ℂ X = t := by
  let b := Module.finBasis ℂ W
  have hli : LinearIndependent ℂ (fun i : Fin t => (b (Fin.castLE ht i) : E)) :=
    (b.linearIndependent.comp _ (Fin.castLE_injective ht)).map' W.subtype W.ker_subtype
  refine ⟨Submodule.span ℂ (Set.range fun i : Fin t => (b (Fin.castLE ht i) : E)), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b _).2
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

end Values

section Graphs

variable (G H : Graph)

theorem add_mem_projectiveValues_sumRel {a b : ℝ} (ha : a ∈ projectiveValues G.rel)
    (hb : b ∈ projectiveValues H.rel) : a + b ∈ projectiveValues (sumRel G H) := by
  obtain ⟨d₁, r₁, P, hr₁, hP, hG, rfl⟩ := exists_matrix_of_mem_projectiveValues ha
  obtain ⟨d₂, r₂, Q, hr₂, hQ, hH, rfl⟩ := exists_matrix_of_mem_projectiveValues hb
  let M : Fin G.n ⊕ Fin H.n → Matrix ((Fin r₂ × Fin d₁) ⊕ (Fin r₁ × Fin d₂))
      ((Fin r₂ × Fin d₁) ⊕ (Fin r₁ × Fin d₂)) ℂ
    | .inl v => fromBlocks ((1 : Matrix (Fin r₂) (Fin r₂) ℂ) ⊗ₖ P v) 0 0 0
    | .inr y => fromBlocks 0 0 0 ((1 : Matrix (Fin r₁) (Fin r₁) ℂ) ⊗ₖ Q y)
  have h := div_mem_projectiveValues_of_matrix (R := sumRel G H) (r := r₁ * r₂)
    (Nat.mul_pos hr₁ hr₂) M (fun x => ?_) (fun x => ?_) (fun x z hxz => ?_)
  · convert h using 1
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    push_cast
    field_simp
  · rcases x with v | y
    · exact isStarProjection_fromBlocks
        (isStarProjection_kronecker (IsStarProjection.one _) (hP v).1)
        (IsStarProjection.zero _)
    · exact isStarProjection_fromBlocks (IsStarProjection.zero _)
        (isStarProjection_kronecker (IsStarProjection.one _) (hQ y).1)
  · rcases x with v | y
    · simp [M, trace_fromBlocks, trace_kronecker, (hP v).2, mul_comm]
    · simp [M, trace_fromBlocks, trace_kronecker, (hQ y).2]
  · rcases x with v | y <;> rcases z with w | z
    · simp [M, fromBlocks_multiply, ← mul_kronecker_mul, hG v w hxz]
    · simp [M, fromBlocks_multiply]
    · simp [M, fromBlocks_multiply]
    · simp [M, fromBlocks_multiply, ← mul_kronecker_mul, hH y z hxz]

theorem mul_mem_projectiveValues_prod {a b : ℝ} (ha : a ∈ projectiveValues G.rel)
    (hb : b ∈ projectiveValues H.rel) :
    a * b ∈ projectiveValues (fun x y : Fin G.n × Fin H.n => G.rel x.1 y.1 ∧ H.rel x.2 y.2) := by
  obtain ⟨d₁, r₁, P, hr₁, hP, hG, rfl⟩ := exists_matrix_of_mem_projectiveValues ha
  obtain ⟨d₂, r₂, Q, hr₂, hQ, hH, rfl⟩ := exists_matrix_of_mem_projectiveValues hb
  have h := div_mem_projectiveValues_of_matrix
    (R := fun x y : Fin G.n × Fin H.n => G.rel x.1 y.1 ∧ H.rel x.2 y.2) (r := r₁ * r₂)
    (Nat.mul_pos hr₁ hr₂) (fun x => P x.1 ⊗ₖ Q x.2)
    (fun x => isStarProjection_kronecker (hP x.1).1 (hQ x.2).1)
    (fun x => by simp [trace_kronecker, (hP x.1).2, (hQ x.2).2]) (fun x z hxz => ?_)
  · convert h using 1
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    field_simp
  · rw [← mul_kronecker_mul]
    by_cases h1 : G.rel x.1 z.1
    · rw [hH _ _ fun h2 => hxz ⟨h1, h2⟩, kronecker_zero]
    · rw [hG _ _ h1, zero_kronecker]

theorem le_of_mem_projectiveValues_sumRel {c : ℝ} (hc : c ∈ projectiveValues (sumRel G H)) :
    sInf (projectiveValues G.rel) + sInf (projectiveValues H.rel) ≤ c := by
  obtain ⟨d, r, U, hr, hU, hR, rfl⟩ := hc
  let W₁ := ⨆ v, U (Sum.inl v)
  let W₂ := ⨆ y, U (Sum.inr y)
  have h₁ : sInf (projectiveValues G.rel) ≤ finrank ℂ W₁ / r :=
    csInf_le (projectiveValues_bddBelow _) (div_mem_projectiveValues_of_le hr
      (fun v => U (Sum.inl v)) W₁ (fun v => le_iSup (fun v => U (Sum.inl v)) v)
      (fun v => hU _) (fun v w h => hR _ _ h))
  have h₂ : sInf (projectiveValues H.rel) ≤ finrank ℂ W₂ / r :=
    csInf_le (projectiveValues_bddBelow _) (div_mem_projectiveValues_of_le hr
      (fun y => U (Sum.inr y)) W₂ (fun y => le_iSup (fun y => U (Sum.inr y)) y)
      (fun y => hU _) (fun y z h => hR _ _ h))
  have hortho : W₁ ⟂ W₂ :=
    Submodule.isOrtho_iSup_left.2 fun v => Submodule.isOrtho_iSup_right.2 fun y =>
      hR (Sum.inl v) (Sum.inr y) (by simp [sumRel])
  have hdim : finrank ℂ W₁ + finrank ℂ W₂ ≤ d := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    rw [disjoint_iff.1 hortho.disjoint, finrank_bot, add_zero] at h
    rw [← h]
    exact (Submodule.finrank_le _).trans (by simp)
  have hdim' : (finrank ℂ W₁ : ℝ) / r + finrank ℂ W₂ / r ≤ d / r := by
    rw [← add_div]
    gcongr
    exact_mod_cast hdim
  linarith

theorem le_of_mem_projectiveValues_prod {c : ℝ}
    (hc : c ∈ projectiveValues (fun x y : Fin G.n × Fin H.n => G.rel x.1 y.1 ∧ H.rel x.2 y.2)) :
    sInf (projectiveValues G.rel) * sInf (projectiveValues H.rel) ≤ c := by
  have hc0 := projectiveValues_nonneg hc
  rcases isEmpty_or_nonempty (Fin G.n) with hG | hG
  · rw [sInf_projectiveValues_of_isEmpty, zero_mul]
    exact hc0
  rcases isEmpty_or_nonempty (Fin H.n) with hH | hH
  · rw [sInf_projectiveValues_of_isEmpty H.rel, mul_zero]
    exact hc0
  obtain ⟨d, r, U, hr, hU, hR, rfl⟩ := hc
  let W : Fin G.n → Submodule ℂ (EuclideanSpace ℂ (Fin d)) := fun v => ⨆ y, U (v, y)
  have hW : ∀ v, sInf (projectiveValues H.rel) ≤ finrank ℂ (W v) / r := fun v =>
    csInf_le (projectiveValues_bddBelow _) (div_mem_projectiveValues_of_le hr
      (fun y => U (v, y)) (W v) (fun y => le_iSup (fun y => U (v, y)) y)
      (fun y => hU _) (fun y z h => hR _ _ fun h' => h h'.2))
  obtain ⟨v₀, hv₀⟩ := Finite.exists_min (fun v => finrank ℂ (W v))
  set t := finrank ℂ (W v₀)
  obtain ⟨y₀⟩ := hH
  have ht : r ≤ t := by
    rw [← hU (v₀, y₀)]
    exact Submodule.finrank_mono (le_iSup (fun y => U (v₀, y)) y₀)
  have hX : ∀ v, ∃ X : Submodule ℂ (EuclideanSpace ℂ (Fin d)), X ≤ W v ∧ finrank ℂ X = t :=
    fun v => exists_le_finrank_eq (W v) (hv₀ v)
  choose X hXW hXt using hX
  have hG' : sInf (projectiveValues G.rel) ≤ d / t := by
    have h := div_mem_projectiveValues (R := G.rel) (hr.trans_le ht) X hXt fun v w h =>
      (Submodule.isOrtho_iSup_left.2 fun y => Submodule.isOrtho_iSup_right.2 fun z =>
        hR (v, y) (w, z) fun h' => h h'.1).mono (hXW v) (hXW w)
    simpa [finrank_euclideanSpace] using csInf_le (projectiveValues_bddBelow _) h
  have htpos : (0 : ℝ) < t := by exact_mod_cast hr.trans_le ht
  calc sInf (projectiveValues G.rel) * sInf (projectiveValues H.rel)
      ≤ (d / t) * (t / r) :=
        mul_le_mul hG' (hW v₀) (sInf_projectiveValues_nonneg _) (by positivity)
    _ = d / r := by field_simp

end Graphs

end B0189

end
