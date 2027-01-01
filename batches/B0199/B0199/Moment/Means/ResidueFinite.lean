module

public import B0199.Moment.Means.ResidueTorsion
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0199.Moment B0199.Cyclic Topology Filter

variable (D : Datum) (T : Set (SpaceP D.p D.n))

theorem mem_lat_of_mem {x : SpaceP D.p D.n} (hx : x ∈ T) : x ∈ Lat D T :=
  Submodule.subset_span ⟨0, 1, x, hx, by simp⟩

theorem mem_of_symm_norm_le (M : SpaceP D.p D.n ≃ₗ[ℚ_[D.p]] SpaceP D.p D.n)
    (hM : T = M '' {x | ∀ i, ‖x i‖ ≤ 1}) {y : SpaceP D.p D.n} (hy : ∀ i, ‖M.symm y i‖ ≤ 1) :
    y ∈ T := by
  rw [hM]
  exact ⟨M.symm y, hy, M.apply_symm_apply y⟩

theorem symm_norm_le_of_mem (M : SpaceP D.p D.n ≃ₗ[ℚ_[D.p]] SpaceP D.p D.n)
    (hM : T = M '' {x | ∀ i, ‖x i‖ ≤ 1}) {y : SpaceP D.p D.n} (hy : y ∈ T) (i : Fin D.n) :
    ‖M.symm y i‖ ≤ 1 := by
  rw [hM] at hy
  obtain ⟨b, hb, rfl⟩ := hy
  rw [M.symm_apply_apply]
  exact hb i

theorem lat_subset (hT : IsStableLatticeP D.p D.ρ D.Z T) {y : SpaceP D.p D.n}
    (hy : y ∈ Lat D T) : y ∈ T := by
  obtain ⟨⟨M, hM⟩, hρ, hZ⟩ := hT
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, g, x, hx, rfl⟩ := hy
    have h : ∀ k : ℕ, ∀ v ∈ T, (D.Z ^ k) v ∈ T := by
      intro k
      induction k with
      | zero => intro v hv; simpa using hv
      | succ k ih =>
        intro v hv
        rw [pow_succ', mul_apply_eq_comp]
        exact hZ _ (ih v hv)
    exact h i _ (hρ g x hx)
  | zero =>
    refine mem_of_symm_norm_le D T M hM fun i => ?_
    simp
  | add y z _ _ hy hz =>
    refine mem_of_symm_norm_le D T M hM fun i => ?_
    rw [map_add, Pi.add_apply]
    exact (Padic.nonarchimedean _ _).trans
      (max_le (symm_norm_le_of_mem D T M hM hy i) (symm_norm_le_of_mem D T M hM hz i))
  | smul a y _ hy =>
    refine mem_of_symm_norm_le D T M hM fun i => ?_
    have e : M.symm (a • y) = a • M.symm y := M.symm.toLinearMap.map_smul_of_tower a y
    rw [e]
    change ‖a • M.symm y i‖ ≤ 1
    rw [Algebra.smul_def, norm_mul]
    have ha : ‖(algebraMap ℤ_[D.p] ℚ_[D.p] a)‖ ≤ 1 := a.2
    calc ‖algebraMap ℤ_[D.p] ℚ_[D.p] a‖ * ‖M.symm y i‖ ≤ 1 * 1 :=
          mul_le_mul ha (symm_norm_le_of_mem D T M hM hy i) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem residue_mk_eq_of_sub (u v : Lat D T) (w : SpaceP D.p D.n) (hw : w ∈ Lat D T)
    (h : (u : SpaceP D.p D.n) - v = D.p • w) :
    (Submodule.Quotient.mk u : Residue D T 1) = Submodule.Quotient.mk v := by
  have e : u - v = D.p • (⟨w, hw⟩ : Lat D T) := Subtype.ext (by
    rw [Submodule.coe_sub, h]
    rfl)
  have h0 := residue_p_smul D T (Submodule.Quotient.mk (⟨w, hw⟩ : Lat D T))
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, e, Submodule.Quotient.mk_smul]
  exact h0

theorem residue_finite (hT : IsStableLatticeP D.p D.ρ D.Z T) : Finite (Residue D T 1) := by
  obtain ⟨M, hM⟩ := hT.1
  have hint : ∀ c : Fin D.n → ZMod D.p,
      M (fun i => ((ZMod.cast (c i) : ℤ_[D.p]) : ℚ_[D.p])) ∈ Lat D T := by
    intro c
    refine mem_lat_of_mem D T (mem_of_symm_norm_le D T M hM fun i => ?_)
    rw [M.symm_apply_apply]
    exact (ZMod.cast (c i) : ℤ_[D.p]).2
  let f : (Fin D.n → ZMod D.p) → Residue D T 1 := fun c =>
    Submodule.Quotient.mk ⟨_, hint c⟩
  refine Finite.of_surjective f fun x => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hyT := lat_subset D T hT y.2
  let z : Fin D.n → ℤ_[D.p] := fun i => ⟨M.symm y i, symm_norm_le_of_mem D T M hM hyT i⟩
  have hz : ∀ i, ∃ w : ℤ_[D.p], w * D.p = z i - ZMod.cast (PadicInt.toZMod (z i)) := by
    intro i
    have h := PadicInt.toZMod_spec (z i)
    rw [PadicInt.maximalIdeal_eq_span_p] at h
    exact Ideal.mem_span_singleton'.mp h
  choose w hw using hz
  let W : SpaceP D.p D.n := fun i => (w i : ℚ_[D.p])
  have hWT : M W ∈ Lat D T := by
    refine mem_lat_of_mem D T (mem_of_symm_norm_le D T M hM fun i => ?_)
    rw [M.symm_apply_apply]
    exact (w i).2
  refine ⟨fun i => PadicInt.toZMod (z i), (residue_mk_eq_of_sub D T _ _ (M W) hWT ?_).symm⟩
  have hb : M.symm y - (fun i => ((ZMod.cast (PadicInt.toZMod (z i)) : ℤ_[D.p]) : ℚ_[D.p])) =
      D.p • W := by
    funext i
    have e := congrArg (fun t : ℤ_[D.p] => (t : ℚ_[D.p])) (hw i)
    simp only [PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_natCast] at e
    have hzi : ((z i : ℤ_[D.p]) : ℚ_[D.p]) = M.symm y i := rfl
    rw [hzi] at e
    simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, W]
    rw [← e]
    ring
  calc (y : SpaceP D.p D.n) - M (fun i => ((ZMod.cast (PadicInt.toZMod (z i)) : ℤ_[D.p]) :
        ℚ_[D.p])) = M (M.symm y - (fun i => ((ZMod.cast (PadicInt.toZMod (z i)) : ℤ_[D.p]) :
          ℚ_[D.p]))) := by rw [map_sub, M.apply_symm_apply]
    _ = D.p • M W := by rw [hb, map_nsmul]

theorem residueAct_locallyConstant (hT : IsStableLatticeP D.p D.ρ D.Z T)
    (x : Residue D T 1) : IsLocallyConstant fun g => residueAct D T 1 g x := by
  obtain ⟨M, hM⟩ := hT.1
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let N : Set (SpaceP D.p D.n) := {v | ∀ i, ‖M.symm v i‖ < 1}
  have hcont : Continuous fun v : SpaceP D.p D.n => M.symm v :=
    LinearMap.continuous_of_finiteDimensional M.symm.toLinearMap
  have hN : IsOpen N := by
    have e : N = ⋂ i, {v | ‖M.symm v i‖ < 1} := by
      ext v
      simp [N]
    rw [e]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_norm.comp ((continuous_apply i).comp hcont)) continuous_const
  have hN0 : (0 : SpaceP D.p D.n) ∈ N := fun i => by simp
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g₀
  have hρ : Continuous fun g : Gal(D.L/D.F) => D.ρ g y :=
    D.cont.comp (continuous_id.prodMk continuous_const)
  have ht : Tendsto (fun g => D.ρ g y - D.ρ g₀ y) (𝓝 g₀) (𝓝 0) := by
    have hc : Continuous fun _ : Gal(D.L/D.F) => D.ρ g₀ y := continuous_const
    have h : Tendsto (fun g => D.ρ g y - D.ρ g₀ y) (𝓝 g₀) (𝓝 (D.ρ g₀ y - D.ρ g₀ y)) :=
      (hρ.sub hc).tendsto g₀
    rwa [sub_self] at h
  filter_upwards [ht (hN.mem_nhds hN0)] with g hg
  rw [residueAct_mk, residueAct_mk]
  have hp : (0 : ℝ) < D.p := by exact_mod_cast (Fact.out : D.p.Prime).pos
  let W : SpaceP D.p D.n := fun i => M.symm (D.ρ g y - D.ρ g₀ y) i / D.p
  have hW : ∀ i, ‖W i‖ ≤ 1 := by
    intro i
    have h1 : ‖M.symm (D.ρ g y - D.ρ g₀ y) i‖ ≤ (D.p : ℝ) ^ (-1 : ℤ) :=
      (Padic.norm_le_pow_iff_norm_lt_pow_add_one _ (-1)).mpr (by simpa using hg i)
    simp only [W, norm_div, Padic.norm_p]
    rw [div_le_one (inv_pos.mpr hp)]
    simpa using h1
  have hWT : M W ∈ Lat D T := mem_lat_of_mem D T (mem_of_symm_norm_le D T M hM fun i => by
    rw [M.symm_apply_apply]
    exact hW i)
  refine residue_mk_eq_of_sub D T _ _ (M W) hWT ?_
  have e : D.p • W = M.symm (D.ρ g y - D.ρ g₀ y) := by
    funext i
    simp only [Pi.smul_apply, nsmul_eq_mul, W]
    have hp0 : (D.p : ℚ_[D.p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : D.p.Prime).ne_zero
    field_simp
  change D.ρ g y - D.ρ g₀ y = D.p • M W
  rw [← map_nsmul, e, M.apply_symm_apply]

end B0199.Moment.Means
