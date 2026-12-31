/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Basic
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Nyll.JannsenWingberg.Tame.TameInertia

/-!
# Cofinal finite tame quotients

At stage `m` the two marked generators have periods dividing `M * m!` and
`q ^ (M * m!) - 1`. A finite image factors through this stage once the
Frobenius period divides `M * m!`. Iterating the tame relation then gives
the required inertia period.
-/

@[expose] public section

noncomputable section

namespace JannsenWingberg.TamePresentation

open ClassFormation ProCGroups ProCGroups.Presentations

/-- The Frobenius period of the factorial stage `m`. -/
def frobeniusPeriod (M m : ℕ) : ℕ := M * m.factorial

/-- The inertia period of the factorial stage `m`. -/
def inertiaPeriod (q M m : ℕ) : ℕ := q ^ frobeniusPeriod M m - 1

/-- Frobenius periods are ordered by divisibility. -/
theorem frobeniusPeriod_dvd (M : ℕ) {m n : ℕ} (h : m ≤ n) :
    frobeniusPeriod M m ∣ frobeniusPeriod M n :=
  Nat.mul_dvd_mul_left M (Nat.factorial_dvd_factorial h)

/-- Inertia periods are ordered by divisibility. -/
theorem inertiaPeriod_dvd {q : ℕ} (hq : 1 < q) (M : ℕ) {m n : ℕ} (h : m ≤ n) :
    inertiaPeriod q M m ∣ inertiaPeriod q M n :=
  (Nat.pow_sub_one_dvd_pow_sub_one_iff hq).2 (frobeniusPeriod_dvd M h)

/-- Every positive Frobenius period is a positive stage degree. -/
theorem frobeniusPeriod_pos {M : ℕ} (hM : 0 < M) (m : ℕ) : 0 < frobeniusPeriod M m :=
  Nat.mul_pos hM (Nat.factorial_pos m)

/-- Every stage with positive Frobenius period and `q > 1` has positive inertia period. -/
theorem inertiaPeriod_pos {q M : ℕ} (hq : 1 < q) (hM : 0 < M) (m : ℕ) :
    0 < inertiaPeriod q M m := by
  apply Nat.sub_pos_of_lt
  rw [← pow_zero q]
  exact Nat.pow_lt_pow_right hq (frobeniusPeriod_pos hM m)

/-- Iterating the tame relation raises inertia to successive powers of `q`. -/
theorem conjugate_iterate_of_tame_relation {G : Type*} [Group G]
    {σ τ : G} {q : ℕ} (h : σ * τ * σ⁻¹ = τ ^ q) (n : ℕ) :
    σ ^ n * τ * (σ ^ n)⁻¹ = τ ^ (q ^ n) := by
  induction n with
  | zero => simp only [pow_zero, inv_one, one_mul, mul_one, pow_one]
  | succ n ih =>
    calc
      σ ^ (n + 1) * τ * (σ ^ (n + 1))⁻¹ =
          σ * (σ ^ n * τ * (σ ^ n)⁻¹) * σ⁻¹ := by
        rw [pow_succ' σ n, mul_inv_rev]
        simp only [mul_assoc]
      _ = σ * τ ^ (q ^ n) * σ⁻¹ := by rw [ih]
      _ = τ ^ (q ^ (n + 1)) := by
        rw [← conj_pow, h, ← pow_mul, pow_succ']

/-- A period `n` of Frobenius forces `q ^ n - 1` to be a period of inertia. -/
theorem inertia_pow_eq_one_of_frobenius_pow_eq_one {G : Type*} [Group G]
    {σ τ : G} {q n : ℕ} (hq : 0 < q) (h : σ * τ * σ⁻¹ = τ ^ q)
    (hσ : σ ^ n = 1) : τ ^ (q ^ n - 1) = 1 := by
  have hconj := conjugate_iterate_of_tame_relation h n
  rw [hσ, inv_one, one_mul, mul_one] at hconj
  apply mul_right_cancel (b := τ)
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel (pow_pos hq n)]
  exact hconj.symm

/-- Factorial stages eventually impose only periods already satisfied in any finite image. -/
theorem eventually_finite_image_periods {G : Type*} [Group G] [Finite G]
    {σ τ : G} {q : ℕ} (hq : 0 < q) (h : σ * τ * σ⁻¹ = τ ^ q) (M : ℕ) :
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n →
      σ ^ frobeniusPeriod M n = 1 ∧ τ ^ inertiaPeriod q M n = 1 := by
  refine ⟨orderOf σ, fun n hn => ?_⟩
  have hd : orderOf σ ∣ frobeniusPeriod M n :=
    (Nat.dvd_factorial (orderOf_pos σ) hn).trans (Nat.dvd_mul_left _ _)
  have hσ : σ ^ frobeniusPeriod M n = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
  exact ⟨hσ, inertia_pow_eq_one_of_frobenius_pow_eq_one hq h hσ⟩

/-- The closed normal subgroup defining the finite tame stage. -/
def stageKernel (q M m : ℕ) : Subgroup (Carrier q) :=
  closedNormalClosure (insert (sigma q ^ frobeniusPeriod M m)
    (Set.singleton (tau q ^ inertiaPeriod q M m)))

/-- The stage kernel is normal by construction. -/
instance stageKernel_normal (q M m : ℕ) : (stageKernel q M m).Normal := by
  unfold stageKernel
  infer_instance

/-- The finite stage kernel is closed. -/
theorem stageKernel_isClosed (q M m : ℕ) : IsClosed (stageKernel q M m : Set (Carrier q)) :=
  closedNormalClosure_isClosed _

/-- The marked tame quotient with the two stage periods imposed. -/
abbrev Stage (q M m : ℕ) : Type := Carrier q ⧸ stageKernel q M m

/-- The stage carries the Hausdorff quotient topology. -/
instance stage_t2Space (q M m : ℕ) : T2Space (Stage q M m) := by
  have : IsClosed (stageKernel q M m : Set (Carrier q)) := stageKernel_isClosed q M m
  infer_instance

/-- The stage quotient is totally disconnected. -/
instance stage_totallyDisconnectedSpace (q M m : ℕ) : TotallyDisconnectedSpace (Stage q M m) :=
  totallyDisconnectedSpace_quotient_closedNormal _ (stageKernel_isClosed q M m)

/-- The continuous projection to the finite tame stage. -/
def stageProjection (q M m : ℕ) : Carrier q →ₜ* Stage q M m where
  toMonoidHom := QuotientGroup.mk' (stageKernel q M m)
  continuous_toFun := QuotientGroup.continuous_mk

/-- The stage projection is onto. -/
theorem stageProjection_surjective (q M m : ℕ) : Function.Surjective (stageProjection q M m) :=
  QuotientGroup.mk'_surjective _

/-- The marked Frobenius at a stage satisfies its defining period. -/
theorem stage_sigma_pow (q M m : ℕ) :
    stageProjection q M m (sigma q) ^ frobeniusPeriod M m = 1 := by
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff (N := stageKernel q M m) _).2
  apply subset_closedNormalClosure
  exact Set.mem_insert _ _

/-- The marked inertia element at a stage satisfies its defining period. -/
theorem stage_tau_pow (q M m : ℕ) :
    stageProjection q M m (tau q) ^ inertiaPeriod q M m = 1 := by
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff (N := stageKernel q M m) _).2
  apply subset_closedNormalClosure
  exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

/-- A map satisfying the two defining periods kills the corresponding stage kernel. -/
theorem stageKernel_le_ker {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    {q M m : ℕ} (f : Carrier q →ₜ* G)
    (hσ : f (sigma q) ^ frobeniusPeriod M m = 1)
    (hτ : f (tau q) ^ inertiaPeriod q M m = 1) :
    stageKernel q M m ≤ f.toMonoidHom.ker := by
  unfold stageKernel
  apply closedNormalClosure_le_closed_normal (ContinuousMonoidHom.isClosed_ker f)
  intro x hx
  rw [Set.mem_insert_iff] at hx
  apply MonoidHom.mem_ker.mpr
  rcases hx with rfl | rfl
  · rw [map_pow]
    exact hσ
  · rw [map_pow]
    exact hτ

/-- A cyclotomic marking whose two orders divide `M` and `q - 1` factors
through every stage. -/
theorem stageKernel_le_ker_of_orderOf_dvd {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] {q M : ℕ} (hq : 1 < q) (f : Carrier q →ₜ* G)
    (hσ : orderOf (f (sigma q)) ∣ M) (hτ : orderOf (f (tau q)) ∣ q - 1) (m : ℕ) :
    stageKernel q M m ≤ f.toMonoidHom.ker := by
  have hI : q - 1 ∣ inertiaPeriod q M m := by
    simpa only [pow_one, inertiaPeriod] using
      ((Nat.pow_sub_one_dvd_pow_sub_one_iff hq).2 (one_dvd (frobeniusPeriod M m)))
  exact stageKernel_le_ker f
    (orderOf_dvd_iff_pow_eq_one.mp (hσ.trans (Nat.dvd_mul_right _ _)))
    (orderOf_dvd_iff_pow_eq_one.mp (hτ.trans hI))

/-- Every finite continuous image factors through a factorial stage. -/
theorem exists_factor_through_stage {G : Type*} [Group G] [Finite G]
    [TopologicalSpace G] [T2Space G] {q : ℕ} (hq : 0 < q) (M : ℕ)
    (f : Carrier q →ₜ* G) :
    ∃ m : ℕ, ∃ g : Stage q M m →ₜ* G, g.comp (stageProjection q M m) = f := by
  have h : f (sigma q) * f (tau q) * (f (sigma q))⁻¹ = f (tau q) ^ q := by
    simpa only [map_mul, map_inv, map_pow] using congrArg f (relation q)
  obtain ⟨m, hm⟩ := eventually_finite_image_periods hq h M
  obtain ⟨hσ, hτ⟩ := hm m le_rfl
  let g := QuotientGroup.liftₜ (stageKernel q M m) f (stageKernel_le_ker f hσ hτ)
  exact ⟨m, g, rfl⟩

/-- Each element is an inertia power followed by a Frobenius power. -/
theorem exists_profinitePower_tau_mul_sigma (q : ℕ) (g : Carrier q) :
    ∃ a b : ZHat, g = profinitePower (tau q) a * profinitePower (sigma q) b := by
  let I := (profinitePowerHom (tau q)).toMonoidHom.range
  have hclosed : IsClosed (I : Set (Carrier q)) := by
    change IsClosed (Set.range (profinitePowerHom (tau q)))
    exact (isCompact_range (profinitePowerHom (tau q)).continuous_toFun).isClosed
  have htau : tau q ∈ I := ⟨Multiplicative.ofAdd (1 : ZHat), profinitePower_one _⟩
  have hI : inertiaSubgroup q ≤ I :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr htau) hclosed
  have hker : g * (frobeniusSection q (degree q g))⁻¹ ∈ (degree q).toMonoidHom.ker := by
    apply MonoidHom.mem_ker.mpr
    rw [map_mul, map_inv]
    change degree q g * (degree q (frobeniusSection q (degree q g)))⁻¹ = 1
    rw [degree_frobeniusSection, mul_inv_cancel]
  rw [degree_kernel_eq_inertiaSubgroup] at hker
  obtain ⟨a, ha⟩ := hI hker
  refine ⟨Multiplicative.toAdd a, Multiplicative.toAdd (degree q g), ?_⟩
  change g = (profinitePowerHom (tau q)).toMonoidHom a * frobeniusSection q (degree q g)
  rw [ha, inv_mul_cancel_right]

/-- Every element of a tame stage is a product of inertia and Frobenius powers in the
specified ranges. -/
theorem stage_powers_surjective {q M : ℕ} (hq : 1 < q) (hM : 0 < M) (m : ℕ) :
    Function.Surjective (fun ij : Fin (inertiaPeriod q M m) × Fin (frobeniusPeriod M m) =>
      stageProjection q M m (tau q) ^ ij.1.val * stageProjection q M m (sigma q) ^ ij.2.val) := by
  let I := stageProjection q M m (tau q)
  let F := stageProjection q M m (sigma q)
  intro x
  obtain ⟨g, rfl⟩ := stageProjection_surjective q M m x
  obtain ⟨a, b, hg⟩ := exists_profinitePower_tau_mul_sigma q g
  have he := inertiaPeriod_pos hq hM m
  have hf := frobeniusPeriod_pos hM m
  have : NeZero (inertiaPeriod q M m) := ⟨he.ne'⟩
  have : NeZero (frobeniusPeriod M m) := ⟨hf.ne'⟩
  refine ⟨(⟨(zHatReduction _ he a).val, ZMod.val_lt _⟩,
    ⟨(zHatReduction _ hf b).val, ZMod.val_lt _⟩), ?_⟩
  change I ^ (zHatReduction _ he a).val * F ^ (zHatReduction _ hf b).val =
    stageProjection q M m g
  rw [hg, map_mul, map_profinitePower (stageProjection q M m) (tau q) a,
    map_profinitePower (stageProjection q M m) (sigma q) b]
  exact congrArg₂ (· * ·)
    (profinitePower_eq_pow_reduction I he (stage_tau_pow q M m) a).symm
    (profinitePower_eq_pow_reduction F hf (stage_sigma_pow q M m) b).symm

/-- A tame stage is finite because its two cyclic factors have the specified periods. -/
theorem stage_finite {q M : ℕ} (hq : 1 < q) (hM : 0 < M) (m : ℕ) :
    Finite (Stage q M m) :=
  Finite.of_surjective _ (stage_powers_surjective hq hM m)

/-- The defining subgroups become smaller as the stage increases. -/
theorem stageKernel_antitone {q : ℕ} (hq : 1 < q) (M : ℕ) :
    Antitone (stageKernel q M) := by
  intro m n hmn
  obtain ⟨a, ha⟩ := frobeniusPeriod_dvd M hmn
  obtain ⟨b, hb⟩ := inertiaPeriod_dvd hq M hmn
  have hσ : stageProjection q M m (sigma q) ^ frobeniusPeriod M n = 1 := by
    rw [ha, pow_mul, stage_sigma_pow, one_pow]
  have hτ : stageProjection q M m (tau q) ^ inertiaPeriod q M n = 1 := by
    rw [hb, pow_mul, stage_tau_pow, one_pow]
  intro x hx
  exact (QuotientGroup.eq_one_iff (N := stageKernel q M m) x).mp
    (MonoidHom.mem_ker.mp (stageKernel_le_ker (stageProjection q M m) hσ hτ hx))

/-- The natural continuous transition from a later factorial stage to an earlier one. -/
def stageTransition {q : ℕ} (hq : 1 < q) (M : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    Stage q M n →ₜ* Stage q M m :=
  QuotientGroup.liftₜ (stageKernel q M n) (stageProjection q M m) (fun x hx =>
    MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff (N := stageKernel q M m) x).mpr
      (stageKernel_antitone hq M hmn hx)))

/-- Every transition commutes with the canonical projections from the marked tame group. -/
theorem stageTransition_comp_projection {q : ℕ} (hq : 1 < q) (M : ℕ) {m n : ℕ}
    (hmn : m ≤ n) :
    (stageTransition hq M hmn).comp (stageProjection q M n) = stageProjection q M m :=
  rfl

/-- The stage kernels are open since the stage quotient is finite and Hausdorff. -/
theorem stageKernel_isOpen {q M : ℕ} (hq : 1 < q) (hM : 0 < M) (m : ℕ) :
    IsOpen (stageKernel q M m : Set (Carrier q)) := by
  have : Finite (Stage q M m) := stage_finite hq hM m
  have hpreimage : (stageKernel q M m : Set (Carrier q)) =
      stageProjection q M m ⁻¹' ({1} : Set (Stage q M m)) := by
    ext x
    change x ∈ stageKernel q M m ↔ stageProjection q M m x = 1
    exact (QuotientGroup.eq_one_iff (N := stageKernel q M m) x).symm
  rw [hpreimage]
  exact (isOpen_discrete _).preimage (stageProjection q M m).continuous_toFun

/-- The stage kernels are cofinal among the open normal subgroups. -/
theorem exists_stageKernel_le_openNormalSubgroup {q : ℕ} (hq : 0 < q) (M : ℕ)
    (U : OpenNormalSubgroup (Carrier q)) :
    ∃ m, stageKernel q M m ≤ (U : Subgroup (Carrier q)) := by
  obtain ⟨m, g, hg⟩ := exists_factor_through_stage hq M (ProC.OpenNormalSubgroup.quotientProj U)
  refine ⟨m, ?_⟩
  intro x hx
  apply ProC.OpenNormalSubgroup.quotientProj_eq_one_iff.mp
  rw [← hg]
  change g (stageProjection q M m x) = 1
  exact (congrArg g ((QuotientGroup.eq_one_iff (N := stageKernel q M m) x).mpr hx)).trans
    (map_one g)

end JannsenWingberg.TamePresentation

end
