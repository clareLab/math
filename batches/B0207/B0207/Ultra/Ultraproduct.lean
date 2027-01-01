module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Filter.Ultrafilter.Defs

@[expose] public section

namespace B0207

noncomputable section

open Filter Topology
open scoped RealInnerProductSpace ENNReal

def ultraLimit (𝒰 : Ultrafilter ℕ) (f : ℕ → ℝ) : ℝ :=
  limUnder (𝒰 : Filter ℕ) f

theorem tendsto_ultraLimit (𝒰 : Ultrafilter ℕ) {f : ℕ → ℝ} {B : ℝ} (hf : ∀ n, |f n| ≤ B) :
    Tendsto f 𝒰 (𝓝 (ultraLimit 𝒰 f)) := by
  refine tendsto_nhds_limUnder ?_
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds (𝒰.map f) (by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact Filter.mem_map.mpr (univ_mem' fun n => abs_le.mp (hf n)))
  exact ⟨x, by rwa [Ultrafilter.coe_map] at hx⟩

theorem ultraLimit_eq (𝒰 : Ultrafilter ℕ) {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f 𝒰 (𝓝 a)) :
    ultraLimit 𝒰 f = a :=
  h.limUnder_eq

theorem ultraLimit_add (𝒰 : Ultrafilter ℕ) {f g : ℕ → ℝ} {B B' : ℝ} (hf : ∀ n, |f n| ≤ B)
    (hg : ∀ n, |g n| ≤ B') : ultraLimit 𝒰 (fun n => f n + g n) =
      ultraLimit 𝒰 f + ultraLimit 𝒰 g :=
  ultraLimit_eq 𝒰 ((tendsto_ultraLimit 𝒰 hf).add (tendsto_ultraLimit 𝒰 hg))

theorem ultraLimit_const_mul (𝒰 : Ultrafilter ℕ) {f : ℕ → ℝ} {B : ℝ} (hf : ∀ n, |f n| ≤ B)
    (c : ℝ) : ultraLimit 𝒰 (fun n => c * f n) = c * ultraLimit 𝒰 f :=
  ultraLimit_eq 𝒰 ((tendsto_ultraLimit 𝒰 hf).const_mul c)

theorem ultraLimit_le (𝒰 : Ultrafilter ℕ) {f g : ℕ → ℝ} {B B' : ℝ} (hf : ∀ n, |f n| ≤ B)
    (hg : ∀ n, |g n| ≤ B') (h : ∀ n, f n ≤ g n) : ultraLimit 𝒰 f ≤ ultraLimit 𝒰 g :=
  le_of_tendsto_of_tendsto' (tendsto_ultraLimit 𝒰 hf) (tendsto_ultraLimit 𝒰 hg) h

theorem ultraLimit_const (𝒰 : Ultrafilter ℕ) (c : ℝ) : ultraLimit 𝒰 (fun _ => c) = c :=
  ultraLimit_eq 𝒰 tendsto_const_nhds

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]

theorem norm_apply_le_lpNorm (x : lp E ∞) (n : ℕ) : ‖x n‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by simp) x n

theorem abs_norm_apply_le (x : lp E ∞) (n : ℕ) : |‖x n‖| ≤ ‖x‖ := by
  rw [abs_of_nonneg (norm_nonneg _)]
  exact norm_apply_le_lpNorm x n

def ultraSeminorm (𝒰 : Ultrafilter ℕ) (x : lp E ∞) : ℝ :=
  ultraLimit 𝒰 fun n => ‖x n‖

theorem ultraSeminorm_nonneg (𝒰 : Ultrafilter ℕ) (x : lp E ∞) : 0 ≤ ultraSeminorm 𝒰 x := by
  rw [← ultraLimit_const 𝒰 0]
  exact ultraLimit_le 𝒰 (B := 0) (fun _ => by simp) (abs_norm_apply_le x) fun n => norm_nonneg _

theorem ultraSeminorm_le_norm (𝒰 : Ultrafilter ℕ) (x : lp E ∞) : ultraSeminorm 𝒰 x ≤ ‖x‖ := by
  rw [← ultraLimit_const 𝒰 ‖x‖]
  exact ultraLimit_le 𝒰 (abs_norm_apply_le x) (B' := |‖x‖|) (fun _ => le_rfl)
    (norm_apply_le_lpNorm x)

theorem ultraSeminorm_add_le (𝒰 : Ultrafilter ℕ) (x y : lp E ∞) :
    ultraSeminorm 𝒰 (x + y) ≤ ultraSeminorm 𝒰 x + ultraSeminorm 𝒰 y := by
  rw [ultraSeminorm, ultraSeminorm, ultraSeminorm,
    ← ultraLimit_add 𝒰 (abs_norm_apply_le x) (abs_norm_apply_le y)]
  refine ultraLimit_le 𝒰 (abs_norm_apply_le (x + y))
    (B' := ‖x‖ + ‖y‖) (fun n => ?_) fun n => ?_
  · rw [abs_of_nonneg (by positivity)]
    exact add_le_add (norm_apply_le_lpNorm x n) (norm_apply_le_lpNorm y n)
  · rw [lp.coeFn_add, Pi.add_apply]
    exact norm_add_le _ _

variable [∀ n, NormedSpace ℝ (E n)]

theorem ultraSeminorm_smul (𝒰 : Ultrafilter ℕ) (c : ℝ) (x : lp E ∞) :
    ultraSeminorm 𝒰 (c • x) = |c| * ultraSeminorm 𝒰 x := by
  rw [ultraSeminorm, ultraSeminorm, ← ultraLimit_const_mul 𝒰 (abs_norm_apply_le x)]
  congr 1
  funext n
  rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs]

theorem ultraSeminorm_neg (𝒰 : Ultrafilter ℕ) (x : lp E ∞) :
    ultraSeminorm 𝒰 (-x) = ultraSeminorm 𝒰 x := by
  rw [show -x = (-1 : ℝ) • x by simp, ultraSeminorm_smul, abs_neg, abs_one, one_mul]

variable (E) in
def UltraSequence (_ : Ultrafilter ℕ) : Type _ := lp E ∞

instance (𝒰 : Ultrafilter ℕ) : AddCommGroup (UltraSequence E 𝒰) :=
  inferInstanceAs (AddCommGroup (lp E ∞))

instance (𝒰 : Ultrafilter ℕ) : Module ℝ (UltraSequence E 𝒰) :=
  inferInstanceAs (Module ℝ (lp E ∞))

def ultraGroupSeminorm (𝒰 : Ultrafilter ℕ) : AddGroupSeminorm (UltraSequence E 𝒰) where
  toFun x := ultraSeminorm 𝒰 (x : lp E ∞)
  map_zero' := le_antisymm ((ultraSeminorm_le_norm 𝒰 (0 : lp E ∞)).trans_eq norm_zero)
    (ultraSeminorm_nonneg 𝒰 0)
  add_le' x y := ultraSeminorm_add_le 𝒰 x y
  neg' x := ultraSeminorm_neg 𝒰 x

instance (𝒰 : Ultrafilter ℕ) : SeminormedAddCommGroup (UltraSequence E 𝒰) :=
  (ultraGroupSeminorm 𝒰).toSeminormedAddCommGroup

theorem norm_ultraSequence {𝒰 : Ultrafilter ℕ} (x : UltraSequence E 𝒰) :
    ‖x‖ = ultraSeminorm 𝒰 (x : lp E ∞) := rfl

instance (𝒰 : Ultrafilter ℕ) : NormedSpace ℝ (UltraSequence E 𝒰) where
  norm_smul_le c x := by
    rw [norm_ultraSequence, norm_ultraSequence, Real.norm_eq_abs]
    exact (ultraSeminorm_smul 𝒰 c x).le

variable (E) in
abbrev Ultraproduct (𝒰 : Ultrafilter ℕ) : Type _ := SeparationQuotient (UltraSequence E 𝒰)

def toUltraSequence (𝒰 : Ultrafilter ℕ) : lp E ∞ ≃ₗ[ℝ] UltraSequence E 𝒰 :=
  LinearEquiv.refl ℝ (lp E ∞)

def ultraClass (𝒰 : Ultrafilter ℕ) : lp E ∞ →ₗ[ℝ] Ultraproduct E 𝒰 :=
  (SeparationQuotient.mkCLM ℝ (UltraSequence E 𝒰)).toLinearMap ∘ₗ
    (toUltraSequence 𝒰).toLinearMap

theorem norm_ultraClass (𝒰 : Ultrafilter ℕ) (x : lp E ∞) :
    ‖ultraClass 𝒰 x‖ = ultraLimit 𝒰 fun n => ‖x n‖ := by
  simp only [ultraClass, LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
    SeparationQuotient.mkCLM_apply, SeparationQuotient.norm_mk]
  rfl

theorem ultraClass_surjective (𝒰 : Ultrafilter ℕ) : Function.Surjective (ultraClass (E := E) 𝒰) :=
  fun y => by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk y
    exact ⟨x, rfl⟩

end

end B0207
