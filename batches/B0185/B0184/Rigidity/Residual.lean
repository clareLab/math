module

public import B0184.Rigidity.Sides

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical Extraction

section Pairs

variable {Ω α β γ : Type} [Fintype Ω] {μ : Ω → ℝ}

theorem mutualInfo_pair_le (hμ : IsLaw μ) (f : Ω → α) (g : Ω → β) (R : Ω → γ) :
    mutualInfo μ (fun ω => (f ω, R ω)) (fun ω => (g ω, R ω)) ≤
      mutualInfo μ f g + 2 * entropy μ R := by
  have h1 := entropy_pair_le_add hμ f R
  have h2 := entropy_pair_le_add hμ g R
  have h3 : entropy μ (fun ω => (f ω, g ω)) ≤
      entropy μ (fun ω => ((f ω, R ω), (g ω, R ω))) :=
    entropy_le_of_isFnOf hμ fun i k _ _ e => by
      simp only [Prod.mk.injEq] at e ⊢
      exact ⟨e.1.1, e.2.1⟩
  unfold mutualInfo
  linarith

end Pairs

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V] {P : Table A B} {n : ℕ}
variable (r : Extension (power P n)) {K : A × B → V → ℝ}

def outputExtension (hK : IsChannel K) (C D : r.Ω → ℕ) : Extension (power P n) where
  Ω := r.Ω × (Fin n → V)
  μ := blockLaw r K
  isLaw := isLaw_blockLaw r hK
  X := fun ω => r.X ω.1
  Y := fun ω => r.Y ω.1
  C := fun ω => Nat.pair (C ω.1) (code ω.2)
  D := fun ω => Nat.pair (D ω.1) (code ω.2)
  marginal := by
    funext z
    exact (law_attach_fst (fun _ a => hK a) (fun ω => (r.X ω, r.Y ω)) z).trans
      (congrFun r.marginal z)

def joinRecord (C R : r.Ω → ℕ) (ω : r.Ω) : ℕ := Nat.pair (C ω) (R ω)

omit [Fintype A] [Fintype B] in
theorem costTOf_join (C D R : r.Ω → ℕ) :
    costTOf r.μ r.X r.Y (joinRecord r C R) (joinRecord r D R) ≤
      costTOf r.μ r.X r.Y C D + 4 * entropy r.μ R := by
  have hc : ∀ F : r.Ω → ℕ, ∀ ω ω', 0 < r.μ ω → 0 < r.μ ω' →
      (joinRecord r F R ω = joinRecord r F R ω' ↔ (F ω, R ω) = (F ω', R ω')) :=
    fun F ω ω' _ _ => by rw [joinRecord, joinRecord, Nat.pair_eq_pair, Prod.mk.injEq]
  have e1 := condMutualInfo_congr r.isLaw r.X r.Y (hc C)
  have e2 := condMutualInfo_congr r.isLaw r.X r.Y (hc D)
  have e3 : mutualInfo r.μ (joinRecord r C R) (joinRecord r D R) =
      mutualInfo r.μ (fun ω => (C ω, R ω)) (fun ω => (D ω, R ω)) := by
    unfold mutualInfo
    rw [entropy_congr r.isLaw.1 (hc C), entropy_congr r.isLaw.1 (hc D),
      entropy_congr r.isLaw.1 (f := fun ω => (joinRecord r C R ω, joinRecord r D R ω))
        (g := fun ω => ((C ω, R ω), (D ω, R ω))) fun ω ω' hω hω' => by
          rw [Prod.mk.injEq, Prod.mk.injEq, hc C ω ω' hω hω', hc D ω ω' hω hω']]
  have b1 := condMutualInfo_pair_le r.isLaw r.X r.Y C R
  have b2 := condMutualInfo_pair_le r.isLaw r.X r.Y D R
  have b3 := mutualInfo_pair_le r.isLaw C D R
  unfold costTOf
  rw [e1, e2, e3]
  linarith

theorem blockGap_join (C D R : r.Ω → ℕ) :
    blockGap r K (joinRecord r C R) (joinRecord r D R) ≤ blockGap r K C D + 4 * entropy r.μ R := by
  have h := costTOf_join r C D R
  unfold blockGap
  linarith

theorem coordinateInformation_output (hK : IsChannel K) (C D : r.Ω → ℕ)
    (S : Finset (Fin n)) (j : Fin n) :
    coordinateInformation (outputExtension r hK C D)
        (setRecord (fun _ => 0) (coord (outputExtension r hK C D)) S) j =
      condMutualInfo (blockLaw r K) (fun ω => r.X ω.1 j) (fun ω => r.Y ω.1 j)
          (fun ω => (joinRecord r C (setRecord (fun _ => 0) (coord r) S) ω.1, ω.2)) +
        condMutualInfo (blockLaw r K) (fun ω => r.X ω.1 j) (fun ω => r.Y ω.1 j)
          (fun ω => (joinRecord r D (setRecord (fun _ => 0) (coord r) S) ω.1, ω.2)) := by
  have hc : ∀ F : r.Ω → ℕ, ∀ ω ω' : r.Ω × (Fin n → V), 0 < blockLaw r K ω →
      0 < blockLaw r K ω' →
      ((Nat.pair (F ω.1) (code ω.2), setRecord (fun _ => 0) (coord r) S ω.1) =
          (Nat.pair (F ω'.1) (code ω'.2), setRecord (fun _ => 0) (coord r) S ω'.1) ↔
        (joinRecord r F (setRecord (fun _ => 0) (coord r) S) ω.1, ω.2) =
          (joinRecord r F (setRecord (fun _ => 0) (coord r) S) ω'.1, ω'.2)) := by
    intro F ω ω' _ _
    simp only [joinRecord, Prod.mk.injEq, Nat.pair_eq_pair, code_inj]
    tauto
  exact congrArg₂ (· + ·) (condMutualInfo_congr (isLaw_blockLaw r hK) _ _ (hc C))
    (condMutualInfo_congr (isLaw_blockLaw r hK) _ _ (hc D))

theorem blockInformation_output (hP : IsLaw P) (hK : IsChannel K) (C D : r.Ω → ℕ) :
    blockInformation (outputExtension r hK C D)
        (setRecord (fun _ => 0) (coord (outputExtension r hK C D)) ∅) ≤ blockGap r K C D := by
  have hc : ∀ F : r.Ω → ℕ, ∀ ω ω' : r.Ω × (Fin n → V), 0 < blockLaw r K ω →
      0 < blockLaw r K ω' →
      ((Nat.pair (F ω.1) (code ω.2), setRecord (fun _ => 0) (coord r) ∅ ω.1) =
          (Nat.pair (F ω'.1) (code ω'.2), setRecord (fun _ => 0) (coord r) ∅ ω'.1) ↔
        (ω.2, F ω.1) = (ω'.2, F ω'.1)) := by
    intro F ω ω' _ _
    rw [Prod.mk.injEq, setRecord_empty, Nat.pair_eq_pair, code_inj, Prod.mk.injEq]
    tauto
  have hb : blockInformation (outputExtension r hK C D)
      (setRecord (fun _ => 0) (coord (outputExtension r hK C D)) ∅) =
      condMutualInfo (blockLaw r K) (fun ω => r.X ω.1) (fun ω => r.Y ω.1)
          (fun ω => (ω.2, C ω.1)) +
        condMutualInfo (blockLaw r K) (fun ω => r.X ω.1) (fun ω => r.Y ω.1)
          (fun ω => (ω.2, D ω.1)) :=
    congrArg₂ (· + ·) (condMutualInfo_congr (isLaw_blockLaw r hK) _ _ (hc C))
      (condMutualInfo_congr (isLaw_blockLaw r hK) _ _ (hc D))
  have ht := block_terms r hP hK C D
  have n3 := condMutualInfo_nonneg (isLaw_blockLaw r hK) (fun ω => C ω.1) (fun ω => D ω.1)
    (fun ω => ω.2)
  have n4 := condMutualInfo_nonneg (isLaw_blockLaw r hK) (fun ω => ω.2)
    (fun ω => (r.X ω.1, r.Y ω.1)) (fun ω => (C ω.1, D ω.1))
  have n5 := condMutualInfo_nonneg (isLaw_blockLaw r hK) (fun ω => ω.2) (fun ω => C ω.1)
    (fun ω => r.X ω.1)
  have n6 := condMutualInfo_nonneg (isLaw_blockLaw r hK) (fun ω => ω.2) (fun ω => C ω.1)
    (fun ω => r.Y ω.1)
  have n7 := condMutualInfo_nonneg (isLaw_blockLaw r hK) (fun ω => ω.2) (fun ω => D ω.1)
    (fun ω => r.X ω.1)
  have n8 := condMutualInfo_nonneg (isLaw_blockLaw r hK) (fun ω => ω.2) (fun ω => D ω.1)
    (fun ω => r.Y ω.1)
  rw [hb]
  linarith

theorem residual_reveal (hP : IsLaw P) (hK : IsChannel K) (C D : r.Ω → ℕ) {η : ℝ}
    (hη : 0 < η) : ∃ R : r.Ω → ℕ,
      (∀ j, condMutualInfo (blockLaw r K) (fun ω => r.X ω.1 j) (fun ω => r.Y ω.1 j)
          (fun ω => (joinRecord r C R ω.1, ω.2)) +
        condMutualInfo (blockLaw r K) (fun ω => r.X ω.1 j) (fun ω => r.Y ω.1 j)
          (fun ω => (joinRecord r D R ω.1, ω.2)) ≤ η) ∧
      η * entropy r.μ R ≤ log (Fintype.card (A × B)) * blockGap r K C D := by
  obtain ⟨S, h1, h2⟩ := reveal (outputExtension r hK C D) hη (fun _ => 0)
  refine ⟨setRecord (fun _ => 0) (coord r) S, fun j => ?_, ?_⟩
  · rw [← coordinateInformation_output r hK C D S j]
    exact h1 j
  · have hstart := blockInformation_output r hP hK C D
    have he := entropy_setRecord r.isLaw (fun _ => 0) (coord r) S
    rw [entropy_const r.isLaw, zero_add] at he
    have hd : 0 ≤ log (Fintype.card (A × B) : ℝ) := log_natCast_nonneg _
    have hS : (S.card : ℝ) * η ≤ blockGap r K C D := h2.trans hstart
    calc η * entropy r.μ (setRecord (fun _ => 0) (coord r) S)
        ≤ η * (S.card * log (Fintype.card (A × B))) := mul_le_mul_of_nonneg_left he hη.le
      _ = log (Fintype.card (A × B)) * ((S.card : ℝ) * η) := by ring
      _ ≤ log (Fintype.card (A × B)) * blockGap r K C D := mul_le_mul_of_nonneg_left hS hd

end B0184
