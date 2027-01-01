module

public import B0199.Moment.Means.RowCharacter
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Group

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open Finset

variable {G M : Type} [Group G] [AddCommGroup M] (N : Subgroup G)

abbrev IsTransversal (r : G ⧸ N → G) : Prop :=
  ∀ c, ((r c : G) : G ⧸ N) = c

def cosetFactor (r : G ⧸ N → G) (g : G) (c : G ⧸ N) : G :=
  (r (g • c))⁻¹ * g * r c

variable {N} {r : G ⧸ N → G}

theorem cosetFactor_mem (hr : IsTransversal N r) (g : G) (c : G ⧸ N) :
    cosetFactor N r g c ∈ N := by
  have h : ((r (g • c) : G) : G ⧸ N) = ((g * r c : G) : G ⧸ N) := by
    rw [hr, ← smul_eq_mul, ← MulAction.Quotient.smul_coe, hr]
  have := QuotientGroup.eq.mp h
  unfold cosetFactor
  rwa [mul_assoc]

theorem cosetFactor_mul (g g' : G) (c : G ⧸ N) :
    cosetFactor N r (g * g') c = cosetFactor N r g (g' • c) * cosetFactor N r g' c := by
  unfold cosetFactor
  rw [mul_smul]
  group

theorem rep_mul_cosetFactor (g : G) (c : G ⧸ N) :
    r (g • c) * cosetFactor N r g c = g * r c := by
  unfold cosetFactor
  group

variable (N r) in
def corestriction [Fintype (G ⧸ N)] (act : G → M → M) (f : G → M) (g : G) : M :=
  ∑ c : G ⧸ N, act (r (g • c)) (f (cosetFactor N r g c))

variable [Fintype (G ⧸ N)] {act : G → M → M} {f : G → M}

theorem corestriction_cocycle (hact : IsDistribAction act) (hr : IsTransversal N r)
    (hf : ∀ h ∈ N, ∀ h' ∈ N, f (h * h') = f h + act h (f h')) :
    IsCocycle act (corestriction N r act f) := by
  intro g g'
  have key : ∀ c, act (r ((g * g') • c)) (f (cosetFactor N r (g * g') c)) =
      act (r (g • (g' • c))) (f (cosetFactor N r g (g' • c))) +
        act g (act (r (g' • c)) (f (cosetFactor N r g' c))) := by
    intro c
    rw [cosetFactor_mul, hf _ (cosetFactor_mem hr g _) _ (cosetFactor_mem hr g' c), hact.2.2,
      mul_smul]
    congr 1
    rw [← hact.2.1, ← hact.2.1, rep_mul_cosetFactor]
  unfold corestriction
  rw [Finset.sum_congr rfl fun c _ => key c, Finset.sum_add_distrib]
  congr 1
  · exact Equiv.sum_comp (MulAction.toPerm g')
      (fun c => act (r (g • c)) (f (cosetFactor N r g c)))
  · exact (map_sum (AddMonoidHom.mk' (act g) (hact.2.2 g)) _ _).symm

omit [Fintype (G ⧸ N)] in
theorem smul_eq_of_normal [N.Normal] {τ : G} (hτ : τ ∈ N) (c : G ⧸ N) : τ • c = c := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq, mul_inv_rev]
  have := ‹N.Normal›.conj_mem τ⁻¹ (N.inv_mem hτ) a⁻¹
  simpa only [inv_inv, mul_assoc] using this

omit [Fintype (G ⧸ N)] in
theorem cosetFactor_of_normal [N.Normal] {τ : G} (hτ : τ ∈ N) (c : G ⧸ N) :
    cosetFactor N r τ c = (r c)⁻¹ * τ * r c := by
  unfold cosetFactor
  rw [smul_eq_of_normal hτ c]

theorem corestriction_of_normal [N.Normal] {τ : G} (hτ : τ ∈ N) :
    corestriction N r act f τ = ∑ c : G ⧸ N, act (r c) (f ((r c)⁻¹ * τ * r c)) := by
  unfold corestriction
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [cosetFactor_of_normal hτ c, smul_eq_of_normal hτ c]

theorem corestriction_single [N.Normal] (hact : IsDistribAction act) {τ : G} (hτ : τ ∈ N)
    (c₀ : G ⧸ N) (hzero : ∀ c, c ≠ c₀ → f ((r c)⁻¹ * τ * r c) = 0) :
    corestriction N r act f τ = act (r c₀) (f ((r c₀)⁻¹ * τ * r c₀)) := by
  rw [corestriction_of_normal hτ, Finset.sum_eq_single c₀]
  · intro c _ hc
    rw [hzero c hc, act_zero hact]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem corestriction_eq_zero (hact : IsDistribAction act) {g : G}
    (hzero : ∀ c, f (cosetFactor N r g c) = 0) : corestriction N r act f g = 0 := by
  unfold corestriction
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [hzero c, act_zero hact]

end B0199.Moment.Means
