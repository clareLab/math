module

public import B0151.Game.FinDim
public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

namespace B0151

open B0040 B0064

theorem LinList.exists_finite_isSol_of_hasFinOpSol {m : ℕ} (hm : 2 ≤ m) (L : LinList m)
    (h : L.HasFinOpSol) : ∃ (F : Type) (_ : Group F) (_ : Finite F) (Y : L.V → F) (j : F),
      LinList.IsSol L Y j ∧ orderOf j = m := by
  obtain ⟨W, _, _, _, _, _, Y, hY1, hY2⟩ := h
  have hsol : LinList.IsSol L Y (ωU m W) :=
    ⟨hY1, ωU_pow_self (by omega) W, fun _ => ωU_central W _, hY2⟩
  let b := Module.finBasis ℂ W
  let Φ : (W →L[ℂ] W) →* Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
    ((LinearMap.toMatrixAlgEquiv b : (W →ₗ[ℂ] W) ≃ₐ[ℂ] _) : (W →ₗ[ℂ] W) →* _).comp
      (ContinuousLinearMap.toLinearMapRingHom : (W →L[ℂ] W) →+* (W →ₗ[ℂ] W)).toMonoidHom
  have hΦ : Function.Injective Φ := fun x y hxy =>
    ContinuousLinearMap.coe_injective ((LinearMap.toMatrixAlgEquiv b).injective hxy)
  have hinj : Function.Injective ((Units.map Φ).comp Unitary.toUnits :
      unitary (W →L[ℂ] W) →* GL (Fin (Module.finrank ℂ W)) ℂ) := fun u v huv =>
    Subtype.ext (hΦ (congrArg (fun x : GL (Fin (Module.finrank ℂ W)) ℂ =>
      (x : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ)) huv))
  have hψ : orderOf ((((Units.map Φ).comp Unitary.toUnits).comp (LinList.lift hsol))
      (IntSys.J m L.denseA L.denseB)) = m := by
    rw [MonoidHom.comp_apply, LinList.lift_J hsol, orderOf_injective _ hinj,
      orderOf_ωU (by omega) W]
  obtain ⟨F, _, _, χ, hχ⟩ := exists_finite_orderOf (by omega) (IntSys.pow_J m _ _) _ hψ
  exact ⟨F, inferInstance, inferInstance, _, _, (LinList.isSol_intSys L).map χ, hχ⟩

namespace Constraint

variable {m : ℕ}

def HoldsAt {G : Type*} [Group G] (u : ℕ → G) (j : G) : Constraint m → Prop
  | .zero x => u x = 1
  | .tri x y z b => Commute (u x) (u y) ∧ Commute (u y) (u z) ∧ Commute (u x) (u z) ∧
      u x * u y * u z = j ^ (b : ℕ)

end Constraint

namespace Instance

variable {m : ℕ} (X : Instance m)

def IsSolution {G : Type*} [Group G] (u : ℕ → G) (j : G) : Prop :=
  j ^ m = 1 ∧ (∀ x ∈ X.flatMap Constraint.vars, u x ^ m = 1 ∧ Commute (u x) j) ∧
    ∀ c ∈ X, c.HoldsAt u j

theorem mem_flatMap_vars (x : X.vars) : x.1 ∈ X.flatMap Constraint.vars := by
  simpa [vars] using x.2

theorem isSol_of_isSolution {G : Type*} [Group G] {u : ℕ → G} {j : G}
    (h : X.IsSolution u j) : LinList.IsSol X.toLin (fun v => u v.1) j := by
  obtain ⟨hj, hv, hc⟩ := h
  refine ⟨fun v => (hv _ (X.mem_flatMap_vars v)).1, hj,
    fun v => (hv _ (X.mem_flatMap_vars v)).2, fun c hc' => ?_⟩
  obtain ⟨c', h, -, -, rfl⟩ := X.mem_toLin hc'
  have hh := hc c' h
  cases c' with
  | zero x => exact hh
  | tri x y z b =>
    obtain ⟨h1, h2, h3, h4⟩ := hh
    refine (LinCons.holds_tri _ _ _ _ _ _).mpr ⟨h1, h2, h3, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt]
    exact h4

theorem isSolution_of_isSol {G : Type*} [Group G] {Y : X.vars → G} {j : G}
    (h : LinList.IsSol X.toLin Y j) {u : ℕ → G} (hu : ∀ v : X.vars, u v.1 = Y v) :
    X.IsSolution u j := by
  refine ⟨h.pow_j, fun x hx => ?_, fun c hc => ?_⟩
  · have hx' : x ∈ X.vars := by simpa [vars] using hx
    have e : u x = Y ⟨x, hx'⟩ := hu ⟨x, hx'⟩
    rw [e]
    exact ⟨h.pow_X _, h.comm_j _⟩
  · have hh := h.holds _ (List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩)
    cases c with
    | zero x =>
      have hxm : x ∈ X.vars := mem_vars hc (by simp [Constraint.vars])
      have e : u x = Y ⟨x, hxm⟩ := hu ⟨x, hxm⟩
      show u x = 1
      rw [e]
      exact hh
    | tri x y z b =>
      obtain ⟨h1, h2, h3, h4⟩ := (LinCons.holds_tri _ _ _ _ _ _).mp hh
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt] at h4
      have hxm : x ∈ X.vars := mem_vars hc (by simp [Constraint.vars])
      have hym : y ∈ X.vars := mem_vars hc (by simp [Constraint.vars])
      have hzm : z ∈ X.vars := mem_vars hc (by simp [Constraint.vars])
      have ex : u x = Y ⟨x, hxm⟩ := hu ⟨x, hxm⟩
      have ey : u y = Y ⟨y, hym⟩ := hu ⟨y, hym⟩
      have ez : u z = Y ⟨z, hzm⟩ := hu ⟨z, hzm⟩
      show Commute (u x) (u y) ∧ Commute (u y) (u z) ∧ Commute (u x) (u z) ∧
        u x * u y * u z = j ^ (b : ℕ)
      rw [ex, ey, ez]
      exact ⟨h1, h2, h3, h4⟩

theorem hasFinOpSol_iff_exists_perm (hm : 2 ≤ m) :
    X.toLin.HasFinOpSol ↔ ∃ (k : ℕ) (u : ℕ → Equiv.Perm (Fin k)) (j : Equiv.Perm (Fin k)),
      X.IsSolution u j ∧ orderOf j = m := by
  classical
  constructor
  · intro h
    obtain ⟨F, _, _, Y, j, hY, hj⟩ := LinList.exists_finite_isSol_of_hasFinOpSol hm _ h
    have := Fintype.ofFinite F
    let ι : F →* Equiv.Perm (Fin (Fintype.card F)) :=
      (Equiv.permCongrHom (Fintype.equivFin F)).toMonoidHom.comp (MulAction.toPermHom F F)
    have hι : Function.Injective ι := by
      intro a b hab
      have e := DFunLike.congr_fun ((Equiv.permCongrHom (Fintype.equivFin F)).injective hab) 1
      simpa using e
    refine ⟨Fintype.card F, fun x => if hx : x ∈ X.vars then ι (Y ⟨x, hx⟩) else 1, ι j,
      X.isSolution_of_isSol (hY.map ι) fun v => dite_eq_left v.2, ?_⟩
    rw [orderOf_injective ι hι, hj]
  · rintro ⟨k, u, j, hu, hj⟩
    exact (LinList.opSol_of_isSol (by omega) X.toLin (X.isSol_of_isSolution hu) hj).2
      inferInstance

end Instance

end B0151
