module

public import B0064.Basic.SolutionList
public import B0040.Analysis.Operator
public import B0040.Main.LinM

@[expose] public section

namespace B0064

open B0040

theorem eig_nonzero_of_orderOf {Ω : Type} [Group Ω] [DecidableEq Ω] {q : ℕ} (hq : 0 < q)
    {j : Ω} (hord : orderOf j = q) : ∃ f : L2 Ω, f ∈ eig j (ω q) ∧ f ≠ 0 := by
  have hjq : j ^ q = 1 := hord ▸ pow_orderOf_eq_one j
  have hωq : ω q ^ q = 1 := (ω_prim hq).pow_eq_one
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  set f : L2 Ω := ∑ i ∈ Finset.range (n + 1), (ω (n + 1) ^ (n + 1 - i)) • lp.single 2 (j ^ i) 1
    with hf
  refine ⟨f, ?_, ?_⟩
  · show lreg Ω j f = ω (n + 1) • f
    rw [hf, map_sum, Finset.smul_sum]
    simp only [map_smul, lreg_single, smul_smul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [← pow_succ', show n + 1 - i = n + 1 - (i + 1) + 1 by omega, pow_succ]
      congr 1
      rw [mul_comm]
    · have e1 : j * j ^ n = j ^ 0 := by rw [← pow_succ', hjq, pow_zero]
      have e2 : ω (n + 1) ^ (n + 1 - n) = ω (n + 1) * ω (n + 1) ^ (n + 1 - 0) := by
        rw [Nat.sub_zero, hωq, mul_one, show n + 1 - n = 1 by omega, pow_one]
      rw [e1, e2]
  · intro h0
    have e := congrArg (evalAt (1 : Ω)) h0
    rw [map_zero, hf, map_sum] at e
    have hterm : ∀ i ∈ Finset.range (n + 1),
        evalAt (1 : Ω) ((ω (n + 1) ^ (n + 1 - i)) • (lp.single 2 (j ^ i) 1 : L2 Ω)) =
          if i = 0 then 1 else 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      show ((ω (n + 1) ^ (n + 1 - i)) • (lp.single 2 (j ^ i) 1 : L2 Ω)) 1 = _
      rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul]
      by_cases hi0 : i = 0
      · subst hi0
        rw [pow_zero, ite_eq_left rfl, ite_eq_left rfl, mul_one, Nat.sub_zero, hωq]
      · have hne : (1 : Ω) ≠ j ^ i := fun h =>
          pow_ne_one_of_lt_orderOf hi0 (by rw [hord]; exact hi) h.symm
        rw [ite_eq_right hne, ite_eq_right hi0, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (n + 1)) 0 (fun _ => (1 : ℂ)),
      ite_eq_left (Finset.mem_range.mpr (by omega))] at e
    exact one_ne_zero e

theorem holds_of_injective {V : Type} {m : ℕ} {G K : Type*} [Group G] [Group K] (f : G →* K)
    (hf : Function.Injective f) {X : V → G} {j : G} {c : LinCons V m}
    (h : c.Holds (f ∘ X) (f j)) : c.Holds X j := by
  cases c with
  | zero x => exact hf (by rw [map_one]; exact h)
  | tri x y z c =>
    obtain ⟨h1, h2, h3, h4⟩ := (LinCons.holds_tri _ _ _ _ _ _).mp h
    refine (LinCons.holds_tri _ _ _ _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩
    · exact hf (by rw [map_mul, map_mul]; exact h1.eq)
    · exact hf (by rw [map_mul, map_mul]; exact h2.eq)
    · exact hf (by rw [map_mul, map_mul]; exact h3.eq)
    · exact hf (by rw [map_mul, map_mul, map_pow]; exact h4)

theorem LinList.opSol_of_isSol {m : ℕ} (hm : 0 < m) (L : LinList m) {H : Type} [Group H]
    {X : L.V → H} {j : H} (h : LinList.IsSol L X j) (hj : orderOf j = m) :
    L.HasOpSol ∧ (Finite H → L.HasFinOpSol) := by
  set C := Subgroup.centralizer ({j} : Set H) with hC
  have hXC : ∀ v, X v ∈ C := fun v => Subgroup.mem_centralizer_iff.mpr fun x hx => by
    rw [Set.mem_singleton_iff.mp hx]
    exact (h.comm_j v).symm
  have hsolC : LinList.IsSol L (fun v => (⟨X v, hXC v⟩ : C)) ⟨j, self_mem_centralizer j⟩ := by
    refine ⟨fun v => Subtype.ext ?_, Subtype.ext ?_, fun v => ?_, fun c hc => ?_⟩
    · simp [h.pow_X v]
    · simp [h.pow_j]
    · show _ * _ = _ * _
      exact Subtype.ext (h.comm_j v).eq
    · exact holds_of_injective C.subtype Subtype.val_injective (h.holds c hc)
  classical
  obtain ⟨f, hfW, hf0⟩ := eig_nonzero_of_orderOf hm hj
  have hnt : Nontrivial (eig j (ω m)) :=
    ⟨⟨⟨f, hfW⟩, 0, fun e => hf0 (congrArg Subtype.val e)⟩⟩
  have hY := hsolC.map (resU j (ω m))
  rw [resU_j] at hY
  have hop : L.IsOpSol (fun v => resU j (ω m) ⟨X v, hXC v⟩) := ⟨hY.pow_X, hY.holds⟩
  refine ⟨⟨eig j (ω m), inferInstance, inferInstance, inferInstance, hnt, _, hop⟩,
    fun hfin => ⟨eig j (ω m), inferInstance, inferInstance, inferInstance, ?_, hnt, _, hop⟩⟩
  have : Finite H := hfin
  have hcoe : Function.Injective (fun g : L2 H => (g : H → ℂ)) := fun a b e => lp.ext e
  let cl : L2 H →ₗ[ℂ] (H → ℂ) :=
    { toFun := fun g => (g : H → ℂ)
      map_add' := fun a b => lp.coeFn_add a b
      map_smul' := fun c a => lp.coeFn_smul c a }
  have : FiniteDimensional ℂ (L2 H) := Module.Finite.of_injective cl hcoe
  infer_instance

theorem LinList.nontrivialInFiniteQuotient_J_of_hasFinOpSol {m : ℕ} (hm : 2 ≤ m) (L : LinList m)
    (h : L.HasFinOpSol) : NontrivialInFiniteQuotient (IntSys.J m L.denseA L.denseB) := by
  obtain ⟨W, _, _, _, _, _, Y, hY1, hY2⟩ := h
  have hsol : LinList.IsSol L Y (ωU m W) :=
    ⟨hY1, ωU_pow_self (by omega) W, fun _ => ωU_central W _, hY2⟩
  let b := Module.finBasis ℂ W
  let Φ : (W →L[ℂ] W) →* Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
    ((LinearMap.toMatrixAlgEquiv b : (W →ₗ[ℂ] W) ≃ₐ[ℂ] _) : (W →ₗ[ℂ] W) →* _).comp
      (ContinuousLinearMap.toLinearMapRingHom : (W →L[ℂ] W) →+* (W →ₗ[ℂ] W)).toMonoidHom
  have hΦ : Function.Injective Φ := fun x y hxy =>
    ContinuousLinearMap.coe_injective ((LinearMap.toMatrixAlgEquiv b).injective hxy)
  refine malcev (((Units.map Φ).comp Unitary.toUnits).comp (LinList.lift hsol)) fun h1 => ?_
  apply ωU_ne_one m W hm
  rw [MonoidHom.comp_apply, LinList.lift_J hsol] at h1
  have h2 := congrArg (fun x : GL (Fin (Module.finrank ℂ W)) ℂ =>
    (x : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ)) h1
  have h3 : Φ ((ωU m W : unitary (W →L[ℂ] W)) : W →L[ℂ] W) = Φ 1 := by
    rw [map_one]
    exact h2
  exact Subtype.ext (hΦ h3)

end B0064
