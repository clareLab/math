module

public import B0207.Ultra.Hilbert
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.Cofinite

@[expose] public section

namespace B0207

noncomputable section

open Filter Topology
open scoped RealInnerProductSpace ENNReal

abbrev hyperfilterNat : Ultrafilter ℕ := hyperfilter ℕ

theorem tendsto_hyperfilterNat {α : Type*} {f : ℕ → α} {l : Filter α}
    (h : Tendsto f atTop l) : Tendsto f (hyperfilterNat : Filter ℕ) l :=
  h.mono_left (by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite)

theorem eventually_hyperfilterNat {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) :
    ∀ᶠ n in (hyperfilterNat : Filter ℕ), p n :=
  tendsto_hyperfilterNat (f := id) (l := atTop) tendsto_id h

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]

def IsBoundedSequence (f : ∀ n, E n) : Prop :=
  ∃ B : ℝ, ∀ n, ‖f n‖ ≤ B

theorem IsBoundedSequence.memℓp {f : ∀ n, E n} (hf : IsBoundedSequence f) : Memℓp f ∞ := by
  obtain ⟨B, hB⟩ := hf
  exact memℓp_infty_iff.mpr ⟨B, by rintro _ ⟨n, rfl⟩; exact hB n⟩

theorem IsBoundedSequence.add {f g : ∀ n, E n} (hf : IsBoundedSequence f)
    (hg : IsBoundedSequence g) : IsBoundedSequence (f + g) := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨B', hB'⟩ := hg
  exact ⟨B + B', fun n => (norm_add_le _ _).trans (add_le_add (hB n) (hB' n))⟩

theorem IsBoundedSequence.neg {f : ∀ n, E n} (hf : IsBoundedSequence f) :
    IsBoundedSequence (-f) := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨B, fun n => by rw [Pi.neg_apply, norm_neg]; exact hB n⟩

theorem IsBoundedSequence.sub {f g : ∀ n, E n} (hf : IsBoundedSequence f)
    (hg : IsBoundedSequence g) : IsBoundedSequence (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem isBoundedSequence_zero : IsBoundedSequence (0 : ∀ n, E n) :=
  ⟨0, fun n => by simp⟩

variable [∀ n, NormedSpace ℝ (E n)]

theorem IsBoundedSequence.smul {f : ∀ n, E n} (hf : IsBoundedSequence f) (c : ℝ) :
    IsBoundedSequence (c • f) := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨|c| * B, fun n => by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB n) (abs_nonneg c)⟩

def ultraOf (f : ∀ n, E n) (hf : IsBoundedSequence f) : Ultraproduct E hyperfilterNat :=
  ultraClass hyperfilterNat ⟨f, hf.memℓp⟩

theorem tendsto_norm_ultraOf (f : ∀ n, E n) (hf : IsBoundedSequence f) :
    Tendsto (fun n => ‖f n‖) (hyperfilterNat : Filter ℕ) (𝓝 ‖ultraOf f hf‖) := by
  rw [ultraOf, norm_ultraClass]
  obtain ⟨B, hB⟩ := hf
  exact tendsto_ultraLimit hyperfilterNat (B := B) fun n => by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact hB n

theorem ultraOf_add (f g : ∀ n, E n) (hf : IsBoundedSequence f) (hg : IsBoundedSequence g) :
    ultraOf (f + g) (hf.add hg) = ultraOf f hf + ultraOf g hg := by
  rw [ultraOf, ultraOf, ultraOf, ← map_add]
  rfl

theorem ultraOf_neg (f : ∀ n, E n) (hf : IsBoundedSequence f) :
    ultraOf (-f) hf.neg = -ultraOf f hf := by
  rw [ultraOf, ultraOf, ← map_neg]
  rfl

theorem ultraOf_sub (f g : ∀ n, E n) (hf : IsBoundedSequence f) (hg : IsBoundedSequence g) :
    ultraOf (f - g) (hf.sub hg) = ultraOf f hf - ultraOf g hg := by
  rw [ultraOf, ultraOf, ultraOf, ← map_sub]
  rfl

theorem ultraOf_smul (f : ∀ n, E n) (hf : IsBoundedSequence f) (c : ℝ) :
    ultraOf (c • f) (hf.smul c) = c • ultraOf f hf := by
  rw [ultraOf, ultraOf, ← map_smul]
  rfl

theorem ultraOf_zero : ultraOf (0 : ∀ n, E n) isBoundedSequence_zero = 0 := by
  rw [ultraOf, ← map_zero (ultraClass (E := E) hyperfilterNat)]
  rfl

theorem ultraOf_congr {f g : ∀ n, E n} (hf : IsBoundedSequence f) (hg : IsBoundedSequence g)
    (h : f = g) : ultraOf f hf = ultraOf g hg := by
  subst h
  rfl

theorem norm_ultraOf_le {f : ∀ n, E n} (hf : IsBoundedSequence f) {B : ℝ}
    (hB : ∀ᶠ n in (hyperfilterNat : Filter ℕ), ‖f n‖ ≤ B) : ‖ultraOf f hf‖ ≤ B :=
  le_of_tendsto (tendsto_norm_ultraOf f hf) hB

theorem le_norm_ultraOf {f : ∀ n, E n} (hf : IsBoundedSequence f) {B : ℝ}
    (hB : ∀ᶠ n in (hyperfilterNat : Filter ℕ), B ≤ ‖f n‖) : B ≤ ‖ultraOf f hf‖ :=
  ge_of_tendsto (tendsto_norm_ultraOf f hf) hB

theorem ultraOf_eq_of_tendsto {f g : ∀ n, E n} (hf : IsBoundedSequence f)
    (hg : IsBoundedSequence g)
    (h : Tendsto (fun n => ‖f n - g n‖) (hyperfilterNat : Filter ℕ) (𝓝 0)) :
    ultraOf f hf = ultraOf g hg := by
  rw [← sub_eq_zero, ← ultraOf_sub, ← norm_eq_zero]
  exact tendsto_nhds_unique (tendsto_norm_ultraOf _ _) h

theorem tendsto_norm_sub_of_ultraOf_eq {f g : ∀ n, E n} (hf : IsBoundedSequence f)
    (hg : IsBoundedSequence g) (h : ultraOf f hf = ultraOf g hg) :
    Tendsto (fun n => ‖f n - g n‖) (hyperfilterNat : Filter ℕ) (𝓝 0) := by
  have := tendsto_norm_ultraOf (f - g) (hf.sub hg)
  rwa [ultraOf_sub, h, sub_self, norm_zero] at this

theorem exists_ultraOf (y : Ultraproduct E hyperfilterNat) :
    ∃ f : ∀ n, E n, ∃ hf : IsBoundedSequence f, ultraOf f hf = y := by
  obtain ⟨x, rfl⟩ := ultraClass_surjective hyperfilterNat y
  refine ⟨x, ⟨‖x‖, fun n => norm_apply_le_lpNorm x n⟩, rfl⟩

def representative (y : Ultraproduct E hyperfilterNat) : ∀ n, E n :=
  (exists_ultraOf y).choose

theorem isBoundedSequence_representative (y : Ultraproduct E hyperfilterNat) :
    IsBoundedSequence (representative y) :=
  (exists_ultraOf y).choose_spec.choose

theorem ultraOf_representative (y : Ultraproduct E hyperfilterNat) :
    ultraOf (representative y) (isBoundedSequence_representative y) = y :=
  (exists_ultraOf y).choose_spec.choose_spec

variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, NormedSpace ℝ (F n)]

theorem IsBoundedSequence.map_isometry {f : ∀ n, E n} (hf : IsBoundedSequence f)
    (A : ∀ n, E n →ₗᵢ[ℝ] F n) : IsBoundedSequence fun n => A n (f n) := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨B, fun n => by rw [LinearIsometry.norm_map]; exact hB n⟩

def ultraMap (A : ∀ n, E n →ₗᵢ[ℝ] F n) (y : Ultraproduct E hyperfilterNat) :
    Ultraproduct F hyperfilterNat :=
  ultraOf (fun n => A n (representative y n))
    ((isBoundedSequence_representative y).map_isometry A)

theorem ultraMap_ultraOf (A : ∀ n, E n →ₗᵢ[ℝ] F n) (f : ∀ n, E n) (hf : IsBoundedSequence f) :
    ultraMap A (ultraOf f hf) = ultraOf (fun n => A n (f n)) (hf.map_isometry A) := by
  refine ultraOf_eq_of_tendsto _ _ ?_
  have h := tendsto_norm_sub_of_ultraOf_eq _ hf (ultraOf_representative (ultraOf f hf))
  refine h.congr fun n => ?_
  rw [← map_sub, LinearIsometry.norm_map]

theorem ultraMap_sub (A : ∀ n, E n →ₗᵢ[ℝ] F n) (y z : Ultraproduct E hyperfilterNat) :
    ultraMap A (y - z) = ultraMap A y - ultraMap A z := by
  obtain ⟨f, hf, rfl⟩ := exists_ultraOf y
  obtain ⟨g, hg, rfl⟩ := exists_ultraOf z
  rw [← ultraOf_sub, ultraMap_ultraOf, ultraMap_ultraOf, ultraMap_ultraOf, ← ultraOf_sub]
  exact ultraOf_congr _ _ (funext fun n => map_sub (A n) (f n) (g n))

theorem ultraMap_add (A : ∀ n, E n →ₗᵢ[ℝ] F n) (y z : Ultraproduct E hyperfilterNat) :
    ultraMap A (y + z) = ultraMap A y + ultraMap A z := by
  obtain ⟨f, hf, rfl⟩ := exists_ultraOf y
  obtain ⟨g, hg, rfl⟩ := exists_ultraOf z
  rw [← ultraOf_add, ultraMap_ultraOf, ultraMap_ultraOf, ultraMap_ultraOf, ← ultraOf_add]
  exact ultraOf_congr _ _ (funext fun n => map_add (A n) (f n) (g n))

theorem ultraMap_smul (A : ∀ n, E n →ₗᵢ[ℝ] F n) (c : ℝ) (y : Ultraproduct E hyperfilterNat) :
    ultraMap A (c • y) = c • ultraMap A y := by
  obtain ⟨f, hf, rfl⟩ := exists_ultraOf y
  rw [← ultraOf_smul, ultraMap_ultraOf, ultraMap_ultraOf, ← ultraOf_smul]
  exact ultraOf_congr _ _ (funext fun n => map_smul (A n) c (f n))

theorem norm_ultraMap (A : ∀ n, E n →ₗᵢ[ℝ] F n) (y : Ultraproduct E hyperfilterNat) :
    ‖ultraMap A y‖ = ‖y‖ := by
  obtain ⟨f, hf, rfl⟩ := exists_ultraOf y
  rw [ultraMap_ultraOf]
  exact tendsto_nhds_unique (tendsto_norm_ultraOf _ _)
    ((tendsto_norm_ultraOf f hf).congr fun n => (LinearIsometry.norm_map _ _).symm)

end

end B0207
