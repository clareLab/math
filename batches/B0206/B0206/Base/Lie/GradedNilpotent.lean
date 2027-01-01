module

public import B0206.Base.Definitions
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Prod

@[expose] public section

namespace B0206.Base

namespace Stratification

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (σ : Stratification 𝔤)

noncomputable def gradedPiece (k : ℕ) : Submodule ℝ 𝔤 :=
  if 1 ≤ k ∧ k ≤ σ.step then σ.layer k else ⊥

theorem gradedPiece_of {k : ℕ} (h : 1 ≤ k ∧ k ≤ σ.step) : σ.gradedPiece k = σ.layer k := by
  rw [gradedPiece, ite_eq_left h]

theorem gradedPiece_of_not {k : ℕ} (h : ¬ (1 ≤ k ∧ k ≤ σ.step)) : σ.gradedPiece k = ⊥ := by
  rw [gradedPiece, ite_eq_right h]

theorem eq_zero_of_mem_gradedPiece {k : ℕ} (h : ¬ (1 ≤ k ∧ k ≤ σ.step)) {x : 𝔤}
    (hx : x ∈ σ.gradedPiece k) : x = 0 := by
  rwa [σ.gradedPiece_of_not h, Submodule.mem_bot] at hx

theorem lie_mem_gradedPiece_one {x y : 𝔤} {j : ℕ} (hx : x ∈ σ.gradedPiece 1)
    (hy : y ∈ σ.gradedPiece j) : ⁅x, y⁆ ∈ σ.gradedPiece (1 + j) := by
  by_cases h1 : 1 ≤ 1 ∧ 1 ≤ σ.step
  · rw [σ.gradedPiece_of h1] at hx
    by_cases hj : 1 ≤ j ∧ j ≤ σ.step
    · rw [σ.gradedPiece_of hj] at hy
      by_cases hjs : j < σ.step
      · rw [σ.gradedPiece_of ⟨by omega, by omega⟩, add_comm, ← σ.span_bracket j hj.1 hjs]
        exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
      · have : j = σ.step := by omega
        subst this
        rw [σ.bracket_top x hx y hy]
        exact zero_mem _
    · rw [σ.eq_zero_of_mem_gradedPiece hj hy, lie_zero]
      exact zero_mem _
  · rw [σ.eq_zero_of_mem_gradedPiece h1 hx, zero_lie]
    exact zero_mem _

theorem lie_mem_gradedPiece : ∀ (i : ℕ) {x : 𝔤}, x ∈ σ.gradedPiece i →
    ∀ (j : ℕ) {y : 𝔤}, y ∈ σ.gradedPiece j → ⁅x, y⁆ ∈ σ.gradedPiece (i + j)
  | 0, x, hx, j, y, _ => by
    rw [σ.eq_zero_of_mem_gradedPiece (by omega) hx, zero_lie]
    exact zero_mem _
  | 1, x, hx, j, y, hy => σ.lie_mem_gradedPiece_one hx hy
  | i + 2, x, hx, j, y, hy => by
    by_cases hi : 1 ≤ i + 2 ∧ i + 2 ≤ σ.step
    · rw [σ.gradedPiece_of hi, ← σ.span_bracket (i + 1) (by omega) (by omega)] at hx
      induction hx using Submodule.span_induction generalizing y j with
      | mem z hz =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hz
        have ha' : a ∈ σ.gradedPiece 1 := by
          rw [σ.gradedPiece_of ⟨le_rfl, by omega⟩]; exact ha
        have hb' : b ∈ σ.gradedPiece (i + 1) := by
          rw [σ.gradedPiece_of ⟨by omega, by omega⟩]; exact hb
        rw [lie_lie]
        refine sub_mem ?_ ?_
        · have h1 := σ.lie_mem_gradedPiece_one ha'
            (lie_mem_gradedPiece (i + 1) hb' j hy)
          rwa [show 1 + (i + 1 + j) = i + 2 + j by omega] at h1
        · have h1 := lie_mem_gradedPiece (i + 1) hb' (1 + j)
            (σ.lie_mem_gradedPiece_one ha' hy)
          rwa [show i + 1 + (1 + j) = i + 2 + j by omega] at h1
      | zero => rw [zero_lie]; exact zero_mem _
      | add a b _ _ ha hb => rw [add_lie]; exact add_mem (ha j y hy) (hb j y hy)
      | smul c a _ ha => rw [smul_lie]; exact Submodule.smul_mem _ c (ha j y hy)
    · rw [σ.eq_zero_of_mem_gradedPiece hi hx, zero_lie]
      exact zero_mem _

abbrev layerFamily : Fin σ.step → Submodule ℝ 𝔤 :=
  fun j => σ.layer ((j : ℕ) + 1)

theorem layer_le_gradedPiece (j : Fin σ.step) :
    σ.layer ((j : ℕ) + 1) ≤ σ.gradedPiece ((j : ℕ) + 1) := by
  rw [σ.gradedPiece_of ⟨by omega, by omega⟩]

theorem mem_iSup_layer (x : 𝔤) : x ∈ ⨆ j, σ.layerFamily j := by
  rw [σ.isInternal.submodule_iSup_eq_top]
  exact Submodule.mem_top

set_option backward.isDefEq.respectTransparency false in
theorem bijective_coeLinearMap : Function.Bijective (DirectSum.coeLinearMap σ.layerFamily) :=
  σ.isInternal

noncomputable def decomposition : 𝔤 ≃ₗ[ℝ] DirectSum (Fin σ.step) fun j => σ.layerFamily j :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap σ.layerFamily) σ.bijective_coeLinearMap).symm

theorem decomposition_of_mem {j : Fin σ.step} {x : 𝔤} (hx : x ∈ σ.layer ((j : ℕ) + 1)) :
    σ.decomposition x = DirectSum.of (fun i => σ.layerFamily i) j ⟨x, hx⟩ := by
  apply (LinearEquiv.ofBijective (DirectSum.coeLinearMap σ.layerFamily)
    σ.bijective_coeLinearMap).injective
  rw [decomposition, LinearEquiv.apply_symm_apply, LinearEquiv.ofBijective_apply,
    DirectSum.coeLinearMap_of]

noncomputable def gradingDerivation : 𝔤 →ₗ[ℝ] 𝔤 :=
  DirectSum.coeLinearMap σ.layerFamily ∘ₗ
    DirectSum.lmap (fun j : Fin σ.step => (((j : ℕ) + 1 : ℕ) : ℝ) • LinearMap.id) ∘ₗ
      σ.decomposition.toLinearMap

theorem gradingDerivation_of_mem {j : Fin σ.step} {x : 𝔤} (hx : x ∈ σ.layer ((j : ℕ) + 1)) :
    σ.gradingDerivation x = (((j : ℕ) + 1 : ℕ) : ℝ) • x := by
  rw [gradingDerivation, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, σ.decomposition_of_mem hx, ← DirectSum.lof_eq_of ℝ,
    DirectSum.lmap_lof, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  rfl

theorem gradingDerivation_of_mem_gradedPiece {k : ℕ} {x : 𝔤} (hx : x ∈ σ.gradedPiece k) :
    σ.gradingDerivation x = (k : ℝ) • x := by
  by_cases hk : 1 ≤ k ∧ k ≤ σ.step
  · rw [σ.gradedPiece_of hk] at hx
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact σ.gradingDerivation_of_mem (j := ⟨m, by omega⟩) hx
  · rw [σ.eq_zero_of_mem_gradedPiece hk hx, map_zero, smul_zero]

theorem gradingDerivation_injective : Function.Injective σ.gradingDerivation := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h1 : DirectSum.lmap (fun j : Fin σ.step => (((j : ℕ) + 1 : ℕ) : ℝ) • LinearMap.id)
      (σ.decomposition x) = 0 :=
    σ.bijective_coeLinearMap.1 (by rw [map_zero]; exact hx)
  have h2 : σ.decomposition x = 0 := by
    ext j
    have := congrArg (fun y => (y j : 𝔤)) h1
    simp only [DirectSum.lmap_apply, LinearMap.smul_apply, LinearMap.id_apply,
      DirectSum.zero_apply, Submodule.coe_smul, ZeroMemClass.coe_zero] at this
    simp at this
    rw [this.resolve_left (by positivity)]
    simp
  simpa using congrArg σ.decomposition.symm h2

theorem gradingDerivation_lie (x y : 𝔤) :
    σ.gradingDerivation ⁅x, y⁆ = ⁅σ.gradingDerivation x, y⁆ + ⁅x, σ.gradingDerivation y⁆ := by
  refine Submodule.iSup_induction (motive := fun x => ∀ y, σ.gradingDerivation ⁅x, y⁆ =
    ⁅σ.gradingDerivation x, y⁆ + ⁅x, σ.gradingDerivation y⁆) _ (σ.mem_iSup_layer x)
    (fun i a ha y => ?_) (fun y => by simp) (fun a c ha hc y => ?_) y
  · refine Submodule.iSup_induction (motive := fun y => σ.gradingDerivation ⁅a, y⁆ =
      ⁅σ.gradingDerivation a, y⁆ + ⁅a, σ.gradingDerivation y⁆) _ (σ.mem_iSup_layer y)
      (fun j b hb => ?_) (by simp) (fun b c hb hc => ?_)
    · have ha' := σ.layer_le_gradedPiece i ha
      have hb' := σ.layer_le_gradedPiece j hb
      rw [σ.gradingDerivation_of_mem_gradedPiece (σ.lie_mem_gradedPiece _ ha' _ hb'),
        σ.gradingDerivation_of_mem_gradedPiece ha', σ.gradingDerivation_of_mem_gradedPiece hb',
        smul_lie, lie_smul, ← add_smul]
      push_cast
      ring_nf
    · rw [lie_add, map_add, hb, hc, map_add, lie_add, lie_add]; abel
  · rw [add_lie, map_add, ha, hc, map_add, add_lie, add_lie]; abel

noncomputable def lowerCentralPiece (k : ℕ) : Submodule ℝ 𝔤 :=
  ⨆ m : ℕ, σ.gradedPiece (k + m)

theorem gradedPiece_le_lowerCentralPiece {k m : ℕ} (h : k ≤ m) :
    σ.gradedPiece m ≤ σ.lowerCentralPiece k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  exact le_iSup (fun m => σ.gradedPiece (k + m)) n

theorem lowerCentralPiece_antitone {a b : ℕ} (h : a ≤ b) :
    σ.lowerCentralPiece b ≤ σ.lowerCentralPiece a :=
  iSup_le fun m => σ.gradedPiece_le_lowerCentralPiece (by omega)

theorem lowerCentralPiece_one : σ.lowerCentralPiece 1 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  exact Submodule.iSup_induction (motive := fun x => x ∈ σ.lowerCentralPiece 1) _
    (σ.mem_iSup_layer x)
    (fun j a ha => σ.gradedPiece_le_lowerCentralPiece (by omega) (σ.layer_le_gradedPiece j ha))
    (zero_mem _) (fun a b ha hb => add_mem ha hb)

theorem lowerCentralPiece_step_succ : σ.lowerCentralPiece (σ.step + 1) = ⊥ := by
  refine eq_bot_iff.2 (iSup_le fun m => ?_)
  rw [σ.gradedPiece_of_not (by omega)]

theorem lie_mem_lowerCentralPiece (x : 𝔤) {k : ℕ} {u : 𝔤} (hu : u ∈ σ.lowerCentralPiece k) :
    ⁅x, u⁆ ∈ σ.lowerCentralPiece (k + 1) := by
  refine Submodule.iSup_induction (motive := fun x => ⁅x, u⁆ ∈ σ.lowerCentralPiece (k + 1)) _
    (σ.mem_iSup_layer x) (fun j a ha => ?_) (by rw [zero_lie]; exact zero_mem _)
    (fun a b ha hb => by rw [add_lie]; exact add_mem ha hb)
  exact Submodule.iSup_induction (motive := fun u => ⁅a, u⁆ ∈ σ.lowerCentralPiece (k + 1)) _ hu
    (fun m b hb => σ.gradedPiece_le_lowerCentralPiece (by omega)
      (σ.lie_mem_gradedPiece _ (σ.layer_le_gradedPiece j ha) _ hb))
    (by rw [lie_zero]; exact zero_mem _) (fun b c hb hc => by rw [lie_add]; exact add_mem hb hc)

noncomputable def extendedAdjoint (x : 𝔤) : Module.End ℝ (ℝ × 𝔤) where
  toFun w := (0, ⁅x, w.2⁆ - w.1 • σ.gradingDerivation x)
  map_add' v w := by
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Prod.snd_add, lie_add, Prod.fst_add, add_smul]; abel
  map_smul' c w := by
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Prod.smul_snd, lie_smul, Prod.smul_fst, smul_eq_mul, RingHom.id_apply,
        Prod.smul_mk, smul_sub, mul_smul]

theorem extendedAdjoint_apply (x : 𝔤) (w : ℝ × 𝔤) :
    σ.extendedAdjoint x w = (0, ⁅x, w.2⁆ - w.1 • σ.gradingDerivation x) := rfl

noncomputable def extendedAdjointLinear : 𝔤 →ₗ[ℝ] Module.End ℝ (ℝ × 𝔤) where
  toFun := σ.extendedAdjoint
  map_add' x y := by
    refine LinearMap.ext fun w => Prod.ext ?_ ?_
    · simp [extendedAdjoint_apply]
    · simp only [extendedAdjoint_apply, add_lie, map_add, smul_add, LinearMap.add_apply,
        Prod.snd_add]
      abel
  map_smul' c x := by
    refine LinearMap.ext fun w => Prod.ext ?_ ?_
    · simp [extendedAdjoint_apply]
    · simp only [extendedAdjoint_apply, smul_lie, map_smul, LinearMap.smul_apply,
        RingHom.id_apply, Prod.smul_snd, smul_sub, smul_comm c w.1]

theorem extendedAdjoint_lie (x y : 𝔤) :
    σ.extendedAdjoint ⁅x, y⁆ =
      σ.extendedAdjoint x * σ.extendedAdjoint y - σ.extendedAdjoint y * σ.extendedAdjoint x := by
  refine LinearMap.ext fun w => Prod.ext ?_ ?_
  · simp [extendedAdjoint_apply]
  · simp only [LinearMap.sub_apply, mul_apply_eq_comp, extendedAdjoint_apply, Prod.snd_sub,
      zero_smul, sub_zero, lie_sub, lie_smul, σ.gradingDerivation_lie, lie_lie, smul_add]
    rw [← lie_skew y (σ.gradingDerivation x), smul_neg]
    abel

theorem extendedAdjoint_injective : Function.Injective σ.extendedAdjoint := by
  intro x y h
  have := congrArg (fun T => (T (1, 0)).2) h
  simp only [extendedAdjoint_apply, lie_zero, one_smul, zero_sub, neg_inj] at this
  exact σ.gradingDerivation_injective this

def IsFiltered (k : ℕ) (w : ℝ × 𝔤) : Prop :=
  k = 0 ∨ (w.1 = 0 ∧ w.2 ∈ σ.lowerCentralPiece k)

theorem isFiltered_extendedAdjoint (x : 𝔤) {k : ℕ} {w : ℝ × 𝔤} (hw : σ.IsFiltered k w) :
    σ.IsFiltered (k + 1) (σ.extendedAdjoint x w) := by
  refine Or.inr ⟨rfl, ?_⟩
  rw [extendedAdjoint_apply]
  rcases hw with rfl | ⟨h1, h2⟩
  · rw [σ.lowerCentralPiece_one]
    exact Submodule.mem_top
  · rw [h1, zero_smul, sub_zero]
    exact σ.lie_mem_lowerCentralPiece x h2

theorem isFiltered_prod (l : List 𝔤) (w : ℝ × 𝔤) :
    σ.IsFiltered l.length ((l.map σ.extendedAdjoint).prod w) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, List.length_cons]
    exact σ.isFiltered_extendedAdjoint x ih

theorem prod_extendedAdjoint_eq_zero (l : List 𝔤) (hl : σ.step + 1 ≤ l.length) :
    (l.map σ.extendedAdjoint).prod = 0 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hl
  rw [← List.take_append_drop (σ.step + 1) l, List.map_append, List.prod_append]
  have hlen : (l.take (σ.step + 1)).length = σ.step + 1 := by
    rw [List.length_take]; omega
  have : (List.map σ.extendedAdjoint (l.take (σ.step + 1))).prod = 0 := by
    refine LinearMap.ext fun w => ?_
    rcases σ.isFiltered_prod (l.take (σ.step + 1)) w with h | ⟨h1, h2⟩
    · omega
    · rw [hlen, σ.lowerCentralPiece_step_succ, Submodule.mem_bot] at h2
      exact Prod.ext h1 h2
  rw [this, zero_mul]

end Stratification

end B0206.Base
