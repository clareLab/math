module

public import B0184.Finite.Conditioning

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω ι α β γ : Type} [Fintype Ω] {μ : Ω → ℝ}

variable {J : Ω → ι} {X : Ω → α} {Y : Ω → β}

theorem IsFnOf.mutualInfo_eq (hμ : IsLaw μ) (hx : IsFnOf μ J X) (hy : IsFnOf μ J Y) :
    mutualInfo μ X Y = entropy μ J +
      ∑ j ∈ supportImage μ J, law μ J j * mutualInfo (given μ J j) X Y := by
  unfold mutualInfo
  rw [hx.entropy_eq hμ, hy.entropy_eq hμ, (hx.pair_left Y).entropy_eq hμ]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

theorem IsFnOf.costE (hμ : IsLaw μ) (hx : IsFnOf μ J X) (hy : IsFnOf μ J Y) (C : Ω → γ) :
    costEOf μ X Y C = entropy μ (fun i => (J i, C i)) - entropy μ C +
      ∑ j ∈ supportImage μ J, law μ J j * costEOf (given μ J j) X Y C := by
  unfold costEOf condMutualInfo
  rw [(hx.pair_left C).entropy_eq hμ, (hy.pair_left C).entropy_eq hμ,
    (hx.pair_left (fun i => (Y i, C i))).entropy_eq hμ, (hy.pair_right C).entropy_eq hμ,
    (hx.pair_left Y).entropy_eq hμ, hy.entropy_eq hμ,
    ((hx.pair_left Y).pair_right C).entropy_eq hμ, (hx.pair_right C).entropy_eq hμ,
    (hy.pair_left X).entropy_eq hμ, hx.entropy_eq hμ,
    ((hy.pair_left X).pair_right C).entropy_eq hμ, entropy_given hμ J C]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

theorem IsFnOf.costT {δ : Type} (hμ : IsLaw μ) (hx : IsFnOf μ J X) (hy : IsFnOf μ J Y)
    (C : Ω → γ) (D : Ω → δ) :
    costTOf μ X Y C D = entropy μ J +
      (entropy μ (fun i => (J i, C i, D i)) - entropy μ (fun i => (C i, D i))) +
      ∑ j ∈ supportImage μ J, law μ J j * costTOf (given μ J j) X Y C D := by
  unfold costTOf condMutualInfo mutualInfo
  rw [(hx.pair_left C).entropy_eq hμ, (hy.pair_left C).entropy_eq hμ,
    (hx.pair_left (fun i => (Y i, C i))).entropy_eq hμ,
    (hx.pair_left D).entropy_eq hμ, (hy.pair_left D).entropy_eq hμ,
    (hx.pair_left (fun i => (Y i, D i))).entropy_eq hμ,
    entropy_given hμ J (fun i => (C i, D i))]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

end B0184
