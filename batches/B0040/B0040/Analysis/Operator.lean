module

public import B0040.Basic.LinSys
public import B0040.Analysis.Malcev
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

namespace B0040

open scoped commutatorElement

theorem ω_prim {q : ℕ} (hq : 0 < q) : IsPrimitiveRoot (ω q) q :=
  Complex.isPrimitiveRoot_exp q (by omega)

theorem ω_ne_one {q : ℕ} (hq : 2 ≤ q) : ω q ≠ 1 := (ω_prim (by omega)).ne_one (by omega)

section Unit

variable (q : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem ωU_coe : ((ωU q H : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = ω q • 1 := rfl

theorem ωU_pow_coe (n : ℕ) :
    ((ωU q H ^ n : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = ω q ^ n • 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Submonoid.coe_mul, ih, ωU_coe, smul_mul_smul_comm, mul_one, pow_succ]

theorem ωU_ne_one [Nontrivial H] (hq : 2 ≤ q) : ωU q H ≠ 1 := by
  intro h
  have e2 := congrArg (fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H)) h
  change ω q • (1 : H →L[ℂ] H) = 1 at e2
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have e3 : ω q • v = v := congrArg (fun f : H →L[ℂ] H => f v) e2
  have e4 : (ω q - 1) • v = 0 := by rw [sub_smul, one_smul, e3, sub_self]
  rcases smul_eq_zero.mp e4 with h1 | h1
  · exact ω_ne_one hq (sub_eq_zero.mp h1)
  · exact hv h1

end Unit

theorem J_ne_one_of_hasOpSol {q : ℕ} (hq : 2 ≤ q) (S : LinSys q) (h : S.HasOpSol) :
    S.J ≠ 1 := by
  obtain ⟨H, _, _, _, _, X, hX⟩ := h
  intro hJ
  have e := S.lift_J hX
  rw [hJ, map_one] at e
  exact ωU_ne_one q H hq e.symm

theorem IsSol.of_injective {q : ℕ} (S : LinSys q) {G K : Type*} [Group G] [Group K]
    (f : G →* K) (hf : Function.Injective f) {X : S.V → G} {j : G}
    (h : S.IsSol (f ∘ X) (f j)) : S.IsSol X j where
  pow_X v := hf (by rw [map_pow, map_one]; exact h.pow_X v)
  pow_j := hf (by rw [map_pow, map_one]; exact h.pow_j)
  comm_j v := hf (by rw [map_mul, map_mul]; exact h.comm_j v)
  comm_row r x hx y hy := hf (by rw [map_mul, map_mul]; exact h.comm_row r x hx y hy)
  prod_row r := hf (by rw [LinSys.map_rowProd, map_pow]; exact h.prod_row r)

noncomputable abbrev L2 (Ω : Type) := lp (fun _ : Ω => ℂ) 2

theorem two_toReal_pos : 0 < (2 : ENNReal).toReal := by norm_num

theorem memℓp_comp {Ω : Type} (e : Ω ≃ Ω) (f : L2 Ω) : Memℓp (fun x => f (e x)) 2 :=
  (memℓp_gen_iff two_toReal_pos).2 ((e.summable_iff).2 ((memℓp_gen_iff two_toReal_pos).1
    (lp.memℓp f)))

noncomputable def lpComp {Ω : Type} (e : Ω ≃ Ω) : L2 Ω ≃ₗᵢ[ℂ] L2 Ω where
  toFun f := ⟨fun x => f (e x), memℓp_comp e f⟩
  invFun f := ⟨fun x => f (e.symm x), memℓp_comp e.symm f⟩
  map_add' f g := lp.ext (funext fun x => by
    show (f + g) (e x) = (⟨fun x => f (e x), memℓp_comp e f⟩ + ⟨fun x => g (e x), memℓp_comp e g⟩ :
      L2 Ω) x
    rw [lp.coeFn_add, lp.coeFn_add]
    rfl)
  map_smul' c f := lp.ext (funext fun x => by
    show (c • f) (e x) = (c • (⟨fun x => f (e x), memℓp_comp e f⟩ : L2 Ω)) x
    rw [lp.coeFn_smul, lp.coeFn_smul]
    rfl)
  left_inv f := lp.ext (funext fun x => by
    show f (e (e.symm x)) = f x
    rw [Equiv.apply_symm_apply])
  right_inv f := lp.ext (funext fun x => by
    show f (e.symm (e x)) = f x
    rw [Equiv.symm_apply_apply])
  norm_map' f := by
    show ‖(⟨fun x => f (e x), memℓp_comp e f⟩ : L2 Ω)‖ = ‖f‖
    rw [lp.norm_eq_tsum_rpow two_toReal_pos, lp.norm_eq_tsum_rpow two_toReal_pos]
    congr 1
    exact Equiv.tsum_eq e (fun y => ‖f y‖ ^ (2 : ENNReal).toReal)

noncomputable def lreg (Ω : Type) [Group Ω] : Ω →* (L2 Ω ≃ₗᵢ[ℂ] L2 Ω) where
  toFun g := lpComp (Equiv.mulLeft g⁻¹)
  map_one' := LinearIsometryEquiv.ext fun f => lp.ext (funext fun x => by
    show f (1⁻¹ * x) = f x
    rw [inv_one, one_mul])
  map_mul' g h := LinearIsometryEquiv.ext fun f => lp.ext (funext fun x => by
    show f ((g * h)⁻¹ * x) = f (h⁻¹ * (g⁻¹ * x))
    rw [mul_inv_rev, mul_assoc])

theorem lreg_apply {Ω : Type} [Group Ω] (g : Ω) (f : L2 Ω) (x : Ω) :
    lreg Ω g f x = f (g⁻¹ * x) := rfl

theorem lreg_mul_apply {Ω : Type} [Group Ω] (g h : Ω) (f : L2 Ω) :
    lreg Ω g (lreg Ω h f) = lreg Ω (g * h) f := by
  rw [map_mul]
  rfl

theorem lreg_one_apply {Ω : Type} [Group Ω] (f : L2 Ω) : lreg Ω 1 f = f := by
  rw [map_one]
  rfl

theorem lreg_single {Ω : Type} [Group Ω] [DecidableEq Ω] (g y : Ω) (c : ℂ) :
    lreg Ω g (lp.single 2 y c) = lp.single 2 (g * y) c := by
  refine lp.ext (funext fun x => ?_)
  rw [lreg_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  have : g⁻¹ * x = y ↔ x = g * y := by
    constructor
    · rintro rfl
      group
    · rintro rfl
      group
  by_cases hx : x = g * y
  · rw [ite_eq_left (this.mpr hx), ite_eq_left hx]
  · rw [ite_eq_right (fun h => hx (this.mp h)), ite_eq_right hx]

def evalAt {Ω : Type} (x : Ω) : L2 Ω →+ ℂ where
  toFun f := f x
  map_zero' := by rw [lp.coeFn_zero]; rfl
  map_add' f g := by rw [lp.coeFn_add]; rfl

section Eig

variable {Ω : Type} [Group Ω]

def eig (j : Ω) (c : ℂ) : Submodule ℂ (L2 Ω) where
  carrier := {f | lreg Ω j f = c • f}
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, hf, hg, smul_add]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    rw [map_zero, smul_zero]
  smul_mem' a f hf := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_smul, hf, smul_comm]

theorem isClosed_eig (j : Ω) (c : ℂ) : IsClosed (eig j c : Set (L2 Ω)) :=
  isClosed_eq (lreg Ω j).continuous (continuous_const_smul c)

instance (j : Ω) (c : ℂ) : CompleteSpace (eig j c) := (isClosed_eig j c).completeSpace_coe

theorem self_mem_centralizer (j : Ω) : j ∈ Subgroup.centralizer ({j} : Set Ω) :=
  Subgroup.mem_centralizer_iff.mpr fun h hh => by rw [Set.mem_singleton_iff.mp hh]

theorem eig_maps {j g : Ω} {c : ℂ} (hg : g ∈ Subgroup.centralizer ({j} : Set Ω)) {f : L2 Ω}
    (hf : f ∈ eig j c) : lreg Ω g f ∈ eig j c := by
  rw [Subgroup.mem_centralizer_iff] at hg
  have hjg := hg j (Set.mem_singleton j)
  show lreg Ω j (lreg Ω g f) = c • lreg Ω g f
  have hf' : lreg Ω j f = c • f := hf
  rw [lreg_mul_apply, hjg, ← lreg_mul_apply, hf', map_smul]

noncomputable def resEquiv (j : Ω) (c : ℂ) (g : Subgroup.centralizer ({j} : Set Ω)) :
    eig j c ≃ₗᵢ[ℂ] eig j c where
  toFun f := ⟨lreg Ω g f, eig_maps g.2 f.2⟩
  invFun f := ⟨lreg Ω (g⁻¹ : Subgroup.centralizer ({j} : Set Ω)) f, eig_maps (g⁻¹).2 f.2⟩
  map_add' f f' := Subtype.ext (map_add _ _ _)
  map_smul' a f := Subtype.ext (map_smul _ _ _)
  left_inv f := Subtype.ext (by
    show lreg Ω ((g : Ω)⁻¹) (lreg Ω g f) = f
    rw [lreg_mul_apply, inv_mul_cancel, lreg_one_apply])
  right_inv f := Subtype.ext (by
    show lreg Ω (g : Ω) (lreg Ω (g : Ω)⁻¹ f) = f
    rw [lreg_mul_apply, mul_inv_cancel, lreg_one_apply])
  norm_map' f := (lreg Ω g).norm_map f

noncomputable def resHom (j : Ω) (c : ℂ) :
    Subgroup.centralizer ({j} : Set Ω) →* (eig j c ≃ₗᵢ[ℂ] eig j c) where
  toFun := resEquiv j c
  map_one' := LinearIsometryEquiv.ext fun f => Subtype.ext (lreg_one_apply (f : L2 Ω))
  map_mul' g h := LinearIsometryEquiv.ext fun f => Subtype.ext (lreg_mul_apply (g : Ω) h f).symm

noncomputable def resU (j : Ω) (c : ℂ) :
    Subgroup.centralizer ({j} : Set Ω) →* unitary (eig j c →L[ℂ] eig j c) :=
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp (resHom j c)

theorem resU_apply (j : Ω) (c : ℂ) (g : Subgroup.centralizer ({j} : Set Ω)) (f : eig j c) :
    (((resU j c g : unitary _) : eig j c →L[ℂ] eig j c) f : L2 Ω) = lreg Ω g f := rfl

theorem resU_j (q : ℕ) (j : Ω) :
    resU j (ω q) ⟨j, self_mem_centralizer j⟩ = ωU q (eig j (ω q)) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun f => Subtype.ext ?_)
  rw [resU_apply]
  exact f.2

end Eig

theorem eig_nonzero {Ω : Type} [Group Ω] [DecidableEq Ω] {q : ℕ} (hq : q.Prime) {j : Ω}
    (hjq : j ^ q = 1) (hj1 : j ≠ 1) : ∃ f : L2 Ω, f ∈ eig j (ω q) ∧ f ≠ 0 := by
  have hord : orderOf j = q := by
    have : Fact q.Prime := ⟨hq⟩
    exact orderOf_eq_prime hjq hj1
  have hωq : ω q ^ q = 1 := (ω_prim hq.pos).pow_eq_one
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by have := hq.pos; omega⟩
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

theorem opSol_of_sol {q : ℕ} (hq : q.Prime) (S : LinSys q) {H : Type} [Group H] {X : S.V → H}
    {j : H} (h : S.IsSol X j) (hj : j ≠ 1) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W) (_ : CompleteSpace W)
      (_ : Nontrivial W) (Y : S.V → unitary (W →L[ℂ] W)),
      S.IsSol Y (ωU q W) ∧ (Finite H → FiniteDimensional ℂ W) := by
  set C := Subgroup.centralizer ({j} : Set H) with hC
  have hXC : ∀ v, X v ∈ C := fun v => Subgroup.mem_centralizer_iff.mpr fun x hx => by
    rw [Set.mem_singleton_iff.mp hx]
    exact (h.comm_j v).symm
  have hjC : j ∈ C := self_mem_centralizer j
  have hsolC : S.IsSol (fun v => (⟨X v, hXC v⟩ : C)) ⟨j, hjC⟩ :=
    IsSol.of_injective S C.subtype Subtype.val_injective h
  classical
  obtain ⟨f, hfW, hf0⟩ := eig_nonzero hq h.pow_j hj
  have hnt : Nontrivial (eig j (ω q)) :=
    ⟨⟨⟨f, hfW⟩, 0, fun e => hf0 (congrArg Subtype.val e)⟩⟩
  refine ⟨eig j (ω q), inferInstance, inferInstance, inferInstance, hnt,
    fun v => resU j (ω q) ⟨X v, hXC v⟩, ?_, fun hfin => ?_⟩
  · have := hsolC.map S (resU j (ω q))
    rw [resU_j] at this
    exact this
  · have : Finite H := hfin
    have hcoe : Function.Injective (fun g : L2 H => (g : H → ℂ)) := fun a b e => lp.ext e
    let cl : L2 H →ₗ[ℂ] (H → ℂ) :=
      { toFun := fun g => (g : H → ℂ)
        map_add' := fun a b => lp.coeFn_add a b
        map_smul' := fun c a => lp.coeFn_smul c a }
    have : FiniteDimensional ℂ (L2 H) := Module.Finite.of_injective cl hcoe
    infer_instance

theorem hasOpSol_of_J_ne_one {q : ℕ} (hq : q.Prime) (S : LinSys q) (h : S.J ≠ 1) :
    S.HasOpSol := by
  obtain ⟨W, i1, i2, i3, i4, Y, hY, -⟩ := opSol_of_sol hq S S.isSol_canonical h
  exact ⟨W, i1, i2, i3, i4, Y, hY⟩

theorem hasFinOpSol_of_survivesFin {q : ℕ} (hq : q.Prime) (S : LinSys q)
    (h : SurvivesFin S.J) : S.HasFinOpSol := by
  obtain ⟨F, _, hF, φ, hφ⟩ := h
  obtain ⟨W, i1, i2, i3, i4, Y, hY, hfd⟩ := opSol_of_sol hq S (S.isSol_canonical.map S φ) hφ
  exact ⟨W, i1, i2, i3, hfd hF, i4, Y, hY⟩

theorem survivesFin_of_hasFinOpSol {q : ℕ} (hq : 2 ≤ q) (S : LinSys q) (h : S.HasFinOpSol) :
    SurvivesFin S.J := by
  obtain ⟨W, _, _, _, _, _, Y, hY⟩ := h
  let b := Module.finBasis ℂ W
  let Φ : (W →L[ℂ] W) →* Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
    ((LinearMap.toMatrixAlgEquiv b : (W →ₗ[ℂ] W) ≃ₐ[ℂ] _) : (W →ₗ[ℂ] W) →* _).comp
      (ContinuousLinearMap.toLinearMapRingHom : (W →L[ℂ] W) →+* (W →ₗ[ℂ] W)).toMonoidHom
  have hΦ : Function.Injective Φ := fun x y hxy =>
    ContinuousLinearMap.coe_injective ((LinearMap.toMatrixAlgEquiv b).injective hxy)
  refine malcev (((Units.map Φ).comp Unitary.toUnits).comp (S.lift hY)) fun h1 => ?_
  apply ωU_ne_one q W hq
  rw [MonoidHom.comp_apply, S.lift_J hY] at h1
  have h2 := congrArg (fun x : GL (Fin (Module.finrank ℂ W)) ℂ =>
    (x : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ)) h1
  have h3 : Φ ((ωU q W : unitary (W →L[ℂ] W)) : W →L[ℂ] W) = Φ 1 := by
    rw [map_one]
    exact h2
  exact Subtype.ext (hΦ h3)

section Perm

variable {F : Type} [Group F] [Fintype F] [DecidableEq F]

noncomputable def permMat (g : F) : Matrix (Fin (Fintype.card F)) (Fin (Fintype.card F)) ℂ :=
  Matrix.of fun a b =>
    if g * (Fintype.equivFin F).symm b = (Fintype.equivFin F).symm a then 1 else 0

theorem permMat_mul (g h : F) : permMat (g * h) = permMat g * permMat h := by
  ext a b
  rw [Matrix.mul_apply,
    Finset.sum_eq_single ((Fintype.equivFin F) (h * (Fintype.equivFin F).symm b))]
  · simp [permMat, mul_assoc]
  · intro c _ hc
    have : h * (Fintype.equivFin F).symm b ≠ (Fintype.equivFin F).symm c := fun e =>
      hc (by rw [e, Equiv.apply_symm_apply])
    simp [permMat, this]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

theorem permMat_one : permMat (1 : F) = 1 := by
  ext a b
  simp only [permMat, Matrix.of_apply, one_mul, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  by_cases h : a = b
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

theorem permMat_unitary (g : F) : permMat g ∈ Matrix.unitaryGroup (Fin (Fintype.card F)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  rw [Matrix.mul_apply,
    Finset.sum_eq_single ((Fintype.equivFin F) (g⁻¹ * (Fintype.equivFin F).symm a))]
  · simp only [permMat, Matrix.star_apply, Matrix.of_apply, Equiv.symm_apply_apply,
      mul_inv_cancel_left, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
    by_cases h : a = b <;> simp [h]
  · intro c _ hc
    have : g * (Fintype.equivFin F).symm c ≠ (Fintype.equivFin F).symm a := fun e => hc (by
      rw [← e, inv_mul_cancel_left, Equiv.apply_symm_apply])
    simp [permMat, this]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

noncomputable def permRep : F →* Matrix.unitaryGroup (Fin (Fintype.card F)) ℂ where
  toFun g := ⟨permMat g, permMat_unitary g⟩
  map_one' := Subtype.ext permMat_one
  map_mul' g h := Subtype.ext (permMat_mul g h)

theorem permRep_ne_one {g : F} (hg : g ≠ 1) : permRep g ≠ 1 := by
  intro h
  have h1 := congrArg (fun u : Matrix.unitaryGroup (Fin (Fintype.card F)) ℂ =>
    (u : Matrix (Fin (Fintype.card F)) (Fin (Fintype.card F)) ℂ) ((Fintype.equivFin F) g)
      ((Fintype.equivFin F) 1)) h
  simp [permRep, permMat, hg] at h1

end Perm

theorem rep_of_survivesFin {q : ℕ} (S : LinSys q) (h : SurvivesFin S.J) :
    ∃ (d : ℕ) (φ : S.Γ →* Matrix.unitaryGroup (Fin d) ℂ), φ S.J ≠ 1 := by
  obtain ⟨F, _, hF, φ, hφ⟩ := h
  classical
  have := Fintype.ofFinite F
  exact ⟨Fintype.card F, permRep.comp φ, permRep_ne_one hφ⟩

theorem survivesFin_of_rep {q : ℕ} (S : LinSys q)
    (h : ∃ (d : ℕ) (φ : S.Γ →* Matrix.unitaryGroup (Fin d) ℂ), φ S.J ≠ 1) :
    SurvivesFin S.J := by
  obtain ⟨d, φ, hφ⟩ := h
  exact malcev_unitary φ hφ

end B0040
