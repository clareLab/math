module

public import B0201.Gluing
public import B0201.Statements.Main

@[expose] public section

noncomputable section

namespace B0201

open B0184 Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem copyInfo_nonneg {Q : A × A × B → ℝ} (hQ : IsLaw Q) : 0 ≤ copyInfo Q :=
  mutualInfo_nonneg hQ _ _

theorem copyInfo_law {Ω : Type} [Fintype Ω] {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω)
    (X₁ X₂ : Ω → A) (Y : Ω → B) :
    copyInfo (law ν (fun ω => (X₁ ω, X₂ ω, Y ω))) = mutualInfo ν X₁ X₂ := by
  simp only [copyInfo, mutualInfo, entropy_law hν]

theorem isCopyCoupling_law {Ω : Type} [Fintype Ω] {ν : Ω → ℝ} (hν : IsLaw ν)
    (X₁ X₂ : Ω → A) (Y : Ω → B) (h₁ : law ν (fun ω => (X₁ ω, Y ω)) = P)
    (h₂ : law ν (fun ω => (X₂ ω, Y ω)) = P) :
    IsCopyCoupling P (law ν (fun ω => (X₁ ω, X₂ ω, Y ω))) :=
  ⟨isLaw_law hν _, by rw [law_law]; exact h₁, by rw [law_law]; exact h₂⟩

theorem exists_copyCoupling_le (r : Extension P) :
    ∃ Q, IsCopyCoupling P Q ∧ copyInfo Q ≤ r.costT := by
  have hμ := r.isLaw
  let k₁ : r.Ω → ℕ × B := fun i => (r.C i, r.Y i)
  have h₁ : ∀ k, law r.μ k₁ k = law r.μ k₁ k := fun _ => rfl
  let ν₁ := glue r.μ k₁ r.μ k₁
  have hν₁ : IsLaw ν₁ := isLaw_glue hμ hμ h₁
  let k₂ : r.Ω × r.Ω → ℕ × B := fun ω => (r.D ω.1, r.Y ω.1)
  let k₂' : r.Ω → ℕ × B := fun i => (r.D i, r.Y i)
  have h₂ : ∀ k, law ν₁ k₂ k = law r.μ k₂' k := law_glue_fst hμ.1 hμ.1 h₁ k₂'
  let ν := glue ν₁ k₂ r.μ k₂'
  have hν : IsLaw ν := isLaw_glue hν₁ hμ h₂
  let c : (r.Ω × r.Ω) × r.Ω → ℕ := fun w => r.C w.1.1
  let d : (r.Ω × r.Ω) × r.Ω → ℕ := fun w => r.D w.1.1
  let y : (r.Ω × r.Ω) × r.Ω → B := fun w => r.Y w.1.1
  let x₁ : (r.Ω × r.Ω) × r.Ω → A := fun w => r.X w.1.2
  let x₂ : (r.Ω × r.Ω) × r.Ω → A := fun w => r.X w.2
  have l₁ : ∀ z, law ν₁ (fun ω => (r.X ω.2, k₁ ω.1)) z = law r.μ (fun j => (r.X j, k₁ j)) z :=
    law_glue_snd_pair hμ.1 hμ.1 h₁ r.X
  have l₂ : ∀ z, law ν (fun w => (r.X w.2, k₂ w.1)) z = law r.μ (fun j => (r.X j, k₂' j)) z :=
    law_glue_snd_pair hν₁.1 hμ.1 h₂ r.X
  have m₁ : law ν (fun w => (x₁ w, y w)) = P := by
    funext z
    have e := law_glue_fst hν₁.1 hμ.1 h₂ (fun ω => (r.X ω.2, r.Y ω.1)) z
    have e' := law_comp_eq hν₁.1 hμ.1 l₁ (fun p => (p.1, p.2.2)) z
    rw [← congrFun r.marginal z]
    exact e.trans e'
  have m₂ : law ν (fun w => (x₂ w, y w)) = P := by
    funext z
    have e' := law_comp_eq hν.1 hμ.1 l₂ (fun p => (p.1, p.2.2)) z
    rw [← congrFun r.marginal z]
    exact e'
  have e₁ : condMutualInfo ν x₁ y c = condMutualInfo r.μ r.X r.Y r.C := by
    have e := condMutualInfo_glue_fst hν₁.1 hμ.1 h₂ (fun ω => r.X ω.2) (fun ω => r.Y ω.1)
      (fun ω => r.C ω.1)
    refine e.trans (condMutualInfo_eq_of_law hν₁.1 hμ.1 fun z => ?_)
    exact law_comp_eq hν₁.1 hμ.1 l₁ (fun p => (p.1, p.2.2, p.2.1)) z
  have e₂ : condMutualInfo ν x₂ y d = condMutualInfo r.μ r.X r.Y r.D :=
    condMutualInfo_eq_of_law hν.1 hμ.1 fun z =>
      law_comp_eq hν.1 hμ.1 l₂ (fun p => (p.1, p.2.2, p.2.1)) z
  have e₃ : mutualInfo ν c d = mutualInfo r.μ r.C r.D := by
    have e := mutualInfo_glue_fst hν₁.1 hμ.1 h₂ (fun ω => r.C ω.1) (fun ω => r.D ω.1)
    exact e.trans (mutualInfo_glue_fst hμ.1 hμ.1 h₁ r.C r.D)
  have ma : condMutualInfo ν d x₁ (fun w => (c w, y w)) = 0 := by
    have e := condMutualInfo_glue_fst hν₁.1 hμ.1 h₂ (fun ω => r.D ω.1) (fun ω => r.X ω.2)
      (fun ω => k₁ ω.1)
    exact e.trans (condMutualInfo_glue_markov hμ.1 hμ.1 h₁ r.D r.X)
  have mb : condMutualInfo ν (fun w => (c w, x₁ w)) x₂ (fun w => (d w, y w)) = 0 :=
    condMutualInfo_glue_markov hν₁.1 hμ.1 h₂ (fun ω => (r.C ω.1, r.X ω.2)) r.X
  refine ⟨law ν (fun w => (x₁ w, x₂ w, y w)), isCopyCoupling_law hν x₁ x₂ y m₁ m₂, ?_⟩
  rw [copyInfo_law hν.1, Extension.costT_eq]
  simp only [costTOf]
  rw [← e₁, ← e₂, ← e₃]
  let v : Fin 5 → (r.Ω × r.Ω) × r.Ω → ℕ :=
    ![c, d, fun w => code (y w), fun w => code (x₁ w), fun w => code (x₂ w)]
  have d0 : Determines v {0} c := determines_eq fun _ => rfl
  have d1 : Determines v {1} d := determines_eq fun _ => rfl
  have d2 : Determines v {2} y := determines_code fun _ => rfl
  have d3 : Determines v {3} x₁ := determines_code fun _ => rfl
  have d4 : Determines v {4} x₂ := determines_code fun _ => rfl
  have d02 : Determines v {0, 2} (fun w => (c w, y w)) :=
    determines_congr (determines_pair d0 d2) (by decide)
  have d12 : Determines v {1, 2} (fun w => (d w, y w)) :=
    determines_congr (determines_pair d1 d2) (by decide)
  have d03 : Determines v {0, 3} (fun w => (c w, x₁ w)) :=
    determines_congr (determines_pair d0 d3) (by decide)
  rw [mi_sets hν.1 d3 d4 {3, 4}, cmi_sets hν.1 d3 d2 d0 {0, 3} {0, 2} {0, 2, 3},
    cmi_sets hν.1 d4 d2 d1 {1, 4} {1, 2} {1, 2, 4}, mi_sets hν.1 d0 d1 {0, 1}]
  rw [cmi_sets hν.1 d1 d3 d02 {0, 1, 2} {0, 2, 3} {0, 1, 2, 3}] at ma
  rw [cmi_sets hν.1 d03 d4 d12 {0, 1, 2, 3} {1, 2, 4} {0, 1, 2, 3, 4}] at mb
  have n1 := cmi_sets_nonneg hν v {0} {4} {3} {0, 3} {3, 4} {0, 3, 4}
  have n2 := cmi_sets_nonneg hν v {0, 3} {1} {4} {0, 3, 4} {1, 4} {0, 1, 3, 4}
  have n3 := cmi_sets_nonneg hν v {3} {2} {0, 1} {0, 1, 3} {0, 1, 2} {0, 1, 2, 3}
  have n4 := cmi_sets_nonneg hν v {2} {4} {0, 1, 3} {0, 1, 2, 3} {0, 1, 3, 4} {0, 1, 2, 3, 4}
  linarith

end B0201
