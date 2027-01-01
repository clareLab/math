module

public import B0203.Violation

@[expose] public noncomputable section

namespace B0203

open B0177 B0177.RankProfile B0179 B0179.RankProfile

universe u

variable {N : ℕ}

theorem closedCone_subset {D : Set (Profile N)} {a : Form N} (h : ∀ x ∈ D, 0 ≤ evaluate a x) :
    closedCone D ⊆ {x | 0 ≤ evaluate a x} := by
  refine closure_minimal ?_ (isClosed_le continuous_const (continuous_evaluate a))
  intro x hx
  rw [SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp [evaluate_zero_profile]
  | add x y _ _ hx hy =>
    simp only [Set.mem_ofPred_eq, evaluate_add_profile] at hx hy ⊢
    linarith
  | smul c x _ hx =>
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [show c • x = (c : ℝ) • x from rfl, evaluate_smul_profile]
    exact mul_nonneg c.2 hx

theorem closedCone_ssubset {D₀ D : Set (Profile N)} (hsub : D₀ ⊆ D) {a : Form N}
    (h₀ : ∀ x ∈ D₀, 0 ≤ evaluate a x) {y : Profile N} (hy : y ∈ D) (hneg : evaluate a y < 0) :
    closedCone D₀ ⊂ closedCone D := by
  refine (Set.ssubset_iff_of_subset (closure_mono fun x hx => Submodule.span_mono hsub hx)).2
    ⟨y, subset_closure (Submodule.subset_span hy), fun hc => ?_⟩
  exact absurd (closedCone_subset h₀ hc) (not_le.2 hneg)

theorem regularIdempotentProfiles_eq (N : ℕ) :
    regularIdempotentProfiles.{u} N = regularProfiles.{u} N := by
  ext h
  constructor
  · rintro ⟨R, _, r, m, e, hr, -, rfl⟩
    exact mem_regularProfiles e hr
  · rintro ⟨U, _, s, m, e, hU, -, he, rfl⟩
    exact ⟨U, inferInstance, s, m, e, isRegular_self hU s, he, rfl⟩

theorem exists_not_isRegular :
    ∃ (R : Type u) (_ : Ring R) (r : SylvesterRank R), ¬ r.IsRegular := by
  obtain ⟨s, -, hs, -⟩ := matrixInequality.{0}.2 2 Nat.prime_two
  exact ⟨ULift.{u} (ZMod (2 ^ 2)), inferInstance, comapRank ULift.ringEquiv.toRingHom s,
    not_isRegular_comapRank ULift.ringEquiv s hs⟩

end B0203
