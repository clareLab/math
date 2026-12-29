module

public import B0184.Continuity.Conditional

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω A B U V W : Type} [Fintype Ω] {μ : Ω → ℝ}

variable {F : Ω → U} {G : Ω → V}

theorem condEntropy_chain (hμ : IsLaw μ) (X : Ω → A) (Y : Ω → B) (F : Ω → U) :
    condEntropy μ (fun i => (X i, Y i)) F =
      condEntropy μ X F + condEntropy μ Y (fun i => (X i, F i)) := by
  unfold condEntropy
  rw [entropy_congr hμ.1 (f := fun i => ((X i, Y i), F i)) (g := fun i => (Y i, X i, F i))
    (fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto)]
  ring

theorem condEntropy_swap (hμ : IsLaw μ) (X : Ω → A) (Y : Ω → B) (F : Ω → U) :
    condEntropy μ (fun i => (X i, Y i)) F = condEntropy μ (fun i => (Y i, X i)) F := by
  unfold condEntropy
  congr 1
  exact entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto

theorem condEntropy_loss_le (hμ : IsLaw μ) (X : Ω → A) (Y : Ω → B) (h : IsFnOf μ G F) :
    condEntropy μ X G - condEntropy μ X F ≤
      condEntropy μ (fun i => (X i, Y i)) G - condEntropy μ (fun i => (X i, Y i)) F := by
  rw [condEntropy_chain hμ X Y G, condEntropy_chain hμ X Y F]
  have hr : IsFnOf μ (fun i => (X i, G i)) (fun i => (X i, F i)) := by
    intro i j hi hj e
    exact Prod.ext (Prod.mk.inj e).1 (h i j hi hj (Prod.mk.inj e).2)
  linarith [condEntropy_mono hμ Y hr]

theorem condInfo_loss_le (hμ : IsLaw μ) (X : Ω → A) (Y : Ω → B) (h : IsFnOf μ G F) :
    condMutualInfo μ X Y G ≤ condMutualInfo μ X Y F +
      (condEntropy μ (fun i => (X i, Y i)) G - condEntropy μ (fun i => (X i, Y i)) F) := by
  have hh := condEntropy_loss_le hμ Y X h
  rw [condEntropy_swap hμ Y X G, condEntropy_swap hμ Y X F] at hh
  rw [condInfo_expansion hμ, condInfo_expansion hμ]
  linarith [condEntropy_loss_le hμ X Y h]

theorem mutualInfo_process_right (hμ : IsLaw μ) (X : Ω → A) (h : IsFnOf μ G F) :
    mutualInfo μ X G ≤ mutualInfo μ X F := by
  have hh := condEntropy_mono hμ X h
  unfold mutualInfo
  unfold condEntropy at hh
  linarith

theorem mutualInfo_comm (hμ : IsLaw μ) (X : Ω → A) (Y : Ω → B) :
    mutualInfo μ X Y = mutualInfo μ Y X := by
  unfold mutualInfo
  rw [add_comm, entropy_congr hμ.1 (f := fun i => (X i, Y i)) (g := fun i => (Y i, X i))
    (fun _ _ _ _ => by simp [and_comm])]

theorem mutualInfo_process {X : Ω → A} {Y : Ω → B} (hμ : IsLaw μ)
    (hx : IsFnOf μ X F) (hy : IsFnOf μ Y G) : mutualInfo μ X Y ≤ mutualInfo μ F G := by
  refine (mutualInfo_process_right hμ X hy).trans ?_
  rw [mutualInfo_comm hμ X G, mutualInfo_comm hμ F G]
  exact mutualInfo_process_right hμ G hx

theorem condInfo_diff (hμ : IsLaw μ) (X : Ω → A) (Y : Ω → B) (F : Ω → U) :
    condMutualInfo μ X Y F = condEntropy μ X F - condEntropy μ X (fun i => (Y i, F i)) := by
  rw [condInfo_expansion hμ, condEntropy_swap hμ X Y F, condEntropy_chain hμ Y X F]
  ring

theorem condInfo_comm (hμ : IsLaw μ) (X : Ω → A) (Y : Ω → B) (F : Ω → U) :
    condMutualInfo μ X Y F = condMutualInfo μ Y X F := by
  rw [condInfo_expansion hμ, condInfo_expansion hμ, condEntropy_swap hμ X Y F, add_comm]

end B0184
