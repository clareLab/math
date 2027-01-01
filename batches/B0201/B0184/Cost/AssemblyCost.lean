module

public import B0184.Cost.Assembly

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

namespace Components

variable (r : Family P)

theorem cmi (hP : IsLaw P) {α β γ : Type} {F : Sample r → α} {G : Sample r → β}
    {L : Sample r → γ} (hf : Separates (μ r) F) (hg : Separates (μ r) G)
    (hl : Separates (μ r) L) :
    condMutualInfo (sigmaWeight (weight P) (μ r)) F G L =
      ∑ j, weight P j * condMutualInfo (μ r j) (fun u => F ⟨j, u⟩) (fun u => G ⟨j, u⟩)
        (fun u => L ⟨j, u⟩) := by
  have hw := weight_law hP
  have hh : ∀ i, IsLaw (μ r i) := fun j => (r j).isLaw
  unfold condMutualInfo
  rw [(hf.pair L).entropy hw hh, (hg.pair L).entropy hw hh, hl.entropy hw hh,
    (hf.pair (fun z => (G z, L z))).entropy hw hh]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

theorem mi (hP : IsLaw P) :
    mutualInfo (sigmaWeight (weight P) (μ r)) (C r) (D r) =
      componentEntropy P + ∑ j, weight P j * mutualInfo (μ r j)
        (fun u => C r ⟨j, u⟩) (fun u => D r ⟨j, u⟩) := by
  have hw := weight_law hP
  have hh : ∀ i, IsLaw (μ r i) := fun j => (r j).isLaw
  unfold mutualInfo
  rw [(separate_C r).entropy hw hh, (separate_D r).entropy hw hh,
    ((separate_C r).pair (D r)).entropy hw hh, weight_entropy hP]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

theorem assemble_costE (hP : IsLaw P) :
    (assemble r hP).costE = ∑ j, weight P j * (r j).costE := by
  change costEOf (sigmaWeight (weight P) (μ r)) (X r) (Y r) (C r) = _
  rw [costEOf, cmi r hP (separate_X r hP) (separate_Y r hP) (separate_C r),
    cmi r hP (separate_C r) (separate_X r hP) (separate_Y r hP),
    cmi r hP (separate_C r) (separate_Y r hP) (separate_X r hP),
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_add, ← mul_add]
  exact congrArg (fun x => weight P j * x)
    (costEOf_comp_aux (r j).isLaw.1 (r j).X (r j).Y (r j).C
      (χ := Nat.pair (code j)) (fun _ _ h => (Nat.pair_eq_pair.mp h).2))

theorem assemble_costT (hP : IsLaw P) :
    (assemble r hP).costT = componentEntropy P + ∑ j, weight P j * (r j).costT := by
  change costTOf (sigmaWeight (weight P) (μ r)) (X r) (Y r) (C r) (D r) = _
  have he : ∀ j : Part P, (r j).costT = costTOf (μ r j) (fun u => X r ⟨j, u⟩)
      (fun u => Y r ⟨j, u⟩) (fun u => C r ⟨j, u⟩) (fun u => D r ⟨j, u⟩) := by
    intro j
    have hi : Function.Injective (Nat.pair (code j)) := fun _ _ h => (Nat.pair_eq_pair.mp h).2
    exact (costTOf_comp_aux (r j).isLaw.1 (r j).X (r j).Y (r j).C (r j).D hi hi).symm
  simp only [he, costTOf, mul_add, sum_add_distrib]
  rw [cmi r hP (separate_X r hP) (separate_Y r hP) (separate_C r),
    cmi r hP (separate_X r hP) (separate_Y r hP) (separate_D r), mi r hP,
    add_left_comm]

end Components

end B0184
