module

public import B0151.Game.MaxEntangled
public import B0151.Game.Commuting

@[expose] public section

namespace B0151

open B0040 B0064

section RightRegular

variable {Ω : Type} [Group Ω]

noncomputable def rreg (Ω : Type) [Group Ω] : Ω →* (L2 Ω ≃ₗᵢ[ℂ] L2 Ω) where
  toFun g := lpComp (Equiv.mulRight g)
  map_one' := LinearIsometryEquiv.ext fun f => lp.ext (funext fun x => by
    show f (x * 1) = f x
    rw [mul_one])
  map_mul' g h := LinearIsometryEquiv.ext fun f => lp.ext (funext fun x => by
    show f (x * (g * h)) = f (x * g * h)
    rw [mul_assoc])

theorem rreg_apply (g : Ω) (f : L2 Ω) (x : Ω) : rreg Ω g f x = f (x * g) := rfl

theorem rreg_mul_apply (g h : Ω) (f : L2 Ω) : rreg Ω g (rreg Ω h f) = rreg Ω (g * h) f := by
  rw [map_mul]
  rfl

theorem rreg_one_apply (f : L2 Ω) : rreg Ω 1 f = f := by
  rw [map_one]
  rfl

theorem lreg_rreg (g h : Ω) (f : L2 Ω) : lreg Ω g (rreg Ω h f) = rreg Ω h (lreg Ω g f) :=
  lp.ext (funext fun x => by
    show f (g⁻¹ * x * h) = f (g⁻¹ * (x * h))
    rw [mul_assoc])

theorem rreg_single [DecidableEq Ω] (g y : Ω) (c : ℂ) :
    rreg Ω g (lp.single 2 y c) = lp.single 2 (y * g⁻¹) c := by
  refine lp.ext (funext fun x => ?_)
  rw [rreg_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  have : x * g = y ↔ x = y * g⁻¹ :=
    ⟨fun h => by rw [← h, mul_inv_cancel_right], fun h => by rw [h, inv_mul_cancel_right]⟩
  by_cases hx : x = y * g⁻¹
  · rw [ite_eq_left (this.mpr hx), ite_eq_left hx]
  · rw [ite_eq_right (fun h => hx (this.mp h)), ite_eq_right hx]

theorem rreg_mem_eig {j : Ω} {c : ℂ} (g : Ω) {f : L2 Ω} (hf : f ∈ eig j c) :
    rreg Ω g f ∈ eig j c := by
  show lreg Ω j (rreg Ω g f) = c • rreg Ω g f
  have hf' : lreg Ω j f = c • f := hf
  rw [lreg_rreg, hf', map_smul]

noncomputable def rresEquiv (j : Ω) (c : ℂ) (g : Ω) : eig j c ≃ₗᵢ[ℂ] eig j c where
  toFun f := ⟨rreg Ω g f, rreg_mem_eig g f.2⟩
  invFun f := ⟨rreg Ω g⁻¹ f, rreg_mem_eig g⁻¹ f.2⟩
  map_add' f f' := Subtype.ext (map_add _ _ _)
  map_smul' a f := Subtype.ext (map_smul _ _ _)
  left_inv f := Subtype.ext (by
    show rreg Ω g⁻¹ (rreg Ω g f) = f
    rw [rreg_mul_apply, inv_mul_cancel, rreg_one_apply])
  right_inv f := Subtype.ext (by
    show rreg Ω g (rreg Ω g⁻¹ f) = f
    rw [rreg_mul_apply, mul_inv_cancel, rreg_one_apply])
  norm_map' f := (rreg Ω g).norm_map f

noncomputable def rresHom (j : Ω) (c : ℂ) : Ω →* (eig j c ≃ₗᵢ[ℂ] eig j c) where
  toFun := rresEquiv j c
  map_one' := LinearIsometryEquiv.ext fun f => Subtype.ext (rreg_one_apply (f : L2 Ω))
  map_mul' g h := LinearIsometryEquiv.ext fun f => Subtype.ext (rreg_mul_apply g h f).symm

noncomputable def rresU (j : Ω) (c : ℂ) : Ω →* unitary (eig j c →L[ℂ] eig j c) :=
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp (rresHom j c)

theorem rresU_apply (j : Ω) (c : ℂ) (g : Ω) (f : eig j c) :
    (((rresU j c g : unitary _) : eig j c →L[ℂ] eig j c) f : L2 Ω) = rreg Ω g f := rfl

theorem commute_resU_rresU (j : Ω) (c : ℂ) (g : Subgroup.centralizer ({j} : Set Ω)) (h : Ω) :
    Commute ((resU j c g : unitary _) : eig j c →L[ℂ] eig j c)
      ((rresU j c h : unitary _) : eig j c →L[ℂ] eig j c) := by
  show _ * _ = _ * _
  refine ContinuousLinearMap.ext fun f => Subtype.ext ?_
  show lreg Ω g (rreg Ω h f) = rreg Ω h (lreg Ω g f)
  exact lreg_rreg _ _ _

noncomputable def classVector [DecidableEq Ω] (j : Ω) (n : ℕ) : L2 Ω :=
  ∑ i ∈ Finset.range (n + 1), (ω (n + 1) ^ (n + 1 - i)) • lp.single 2 (j ^ i) (1 : ℂ)

theorem classVector_mem_eig [DecidableEq Ω] {j : Ω} {n : ℕ} (hjq : j ^ (n + 1) = 1) :
    classVector j n ∈ eig j (ω (n + 1)) := by
  have hωq : ω (n + 1) ^ (n + 1) = 1 := (ω_prim (Nat.succ_pos n)).pow_eq_one
  show lreg Ω j (classVector j n) = ω (n + 1) • classVector j n
  rw [classVector, map_sum, Finset.smul_sum]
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

theorem classVector_ne_zero [DecidableEq Ω] {j : Ω} {n : ℕ} (hord : orderOf j = n + 1) :
    classVector j n ≠ 0 := by
  have hωq : ω (n + 1) ^ (n + 1) = 1 := (ω_prim (Nat.succ_pos n)).pow_eq_one
  intro h0
  have e := congrArg (evalAt (1 : Ω)) h0
  rw [map_zero, classVector, map_sum] at e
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

theorem lreg_classVector [DecidableEq Ω] {j g : Ω} (hg : Commute g j) (n : ℕ) :
    lreg Ω g (classVector j n) = rreg Ω g⁻¹ (classVector j n) := by
  have h' : ∀ i : ℕ, g * j ^ i = j ^ i * g := fun i => (hg.pow_right i).eq
  simp only [classVector, map_sum, map_smul, lreg_single, rreg_single, inv_inv, h']

end RightRegular

theorem pow_apply_eq_of_commute {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U V : H →L[ℂ] H} (hUV : Commute U V) {ψ : H} (h : U ψ = V ψ) (k : ℕ) :
    (U ^ k) ψ = (V ^ k) ψ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc (U ^ (k + 1)) ψ = (U ^ k) (U ψ) := by rw [pow_succ]; rfl
      _ = (U ^ k) (V ψ) := by rw [h]
      _ = V ((U ^ k) ψ) := by
          rw [← mul_apply_eq_comp, (hUV.pow_left k).eq, mul_apply_eq_comp]
      _ = V ((V ^ k) ψ) := by rw [ih]
      _ = (V ^ (k + 1)) ψ := by rw [pow_succ']; rfl

theorem spectralProjection_apply_eq {m : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {U V : H →L[ℂ] H} (hUV : Commute U V) {ψ : H} (h : U ψ = V ψ)
    (a : Fin m) : spectralProjection m U a ψ = spectralProjection m V a ψ := by
  simp only [spectralProjection, spectralIdempotent, smul_apply,
    sum_apply, pow_apply_eq_of_commute hUV h]

theorem commute_aliceOp {m : ℕ} {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄] {u : ℕ → 𝔄}
    {c : Constraint m} {T : 𝔄} (hT : ∀ x ∈ c.vars, Commute (u x) T)
    (y : Fin c.vars.length → Fin m) : Commute (aliceOp m u c y) T := by
  cases c with
  | zero x =>
    exact (commute_spectralProjection (hT x (by simp [Constraint.vars])).symm _).symm
  | tri x y' z b =>
    exact (((commute_spectralProjection (hT x (by simp [Constraint.vars])).symm _).symm.mul_left
      (commute_spectralProjection (hT y' (by simp [Constraint.vars])).symm _).symm).mul_left
      (commute_spectralProjection (hT z (by simp [Constraint.vars])).symm _).symm)

theorem orderOf_ωU {m : ℕ} (hm : 0 < m) (W : Type) [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] [Nontrivial W] : orderOf (ωU m W) = m := by
  rw [orderOf_eq_iff hm]
  refine ⟨ωU_pow_self hm W, fun k hk hk0 h => ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  have e := congrArg (fun T : unitary (W →L[ℂ] W) => (T : W →L[ℂ] W) v) h
  simp only [ωU_pow_coe, smul_apply, one_apply_eq_self,
    OneMemClass.coe_one] at e
  have h1 : (ω m ^ k - 1) • v = 0 := by rw [sub_smul, e, one_smul, sub_self]
  exact (ω_prim hm).pow_ne_one_of_pos_of_lt (Nat.pos_iff_ne_zero.mp hk0) hk
    (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hv))

theorem LinList.orderOf_J_of_hasOpSol {m : ℕ} (hm : 2 ≤ m) (L : LinList m) (h : L.HasOpSol) :
    orderOf (IntSys.J m L.denseA L.denseB) = m := by
  obtain ⟨W, _, _, _, _, Y, hY1, hY2⟩ := h
  have hsol : LinList.IsSol L Y (ωU m W) :=
    ⟨hY1, ωU_pow_self (by omega) W, fun _ => ωU_central W _, hY2⟩
  have h1 : orderOf (LinList.lift hsol (IntSys.J m L.denseA L.denseB)) = m := by
    rw [LinList.lift_J]
    exact orderOf_ωU (by omega) W
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (IntSys.pow_J m _ _)) ?_
  have e := orderOf_map_dvd (LinList.lift hsol) (IntSys.J m L.denseA L.denseB)
  rwa [h1] at e

namespace Instance

variable {m : ℕ} (X : Instance m)

theorem solution_hyps {G : Type*} [Group G] {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄] (φ : G →* 𝔄)
    {Y : X.vars → G} {j : G} (hpow : ∀ v, Y v ^ m = 1)
    (hholds : ∀ c (h : c ∈ X), (X.toLinCons c h).Holds Y j) (hj : φ j = ω m • 1)
    {u : ℕ → 𝔄} (hu : ∀ x (hx : x ∈ X.vars), u x = φ (Y ⟨x, hx⟩)) (i : Fin X.length) :
    (∀ x ∈ (X.get i).vars, u x ^ m = 1) ∧
      (∀ x ∈ (X.get i).vars, ∀ y ∈ (X.get i).vars, Commute (u x) (u y)) ∧
      (∀ x, X.get i = .zero x → u x = 1) ∧
      (∀ x y z b, X.get i = .tri x y z b → u x * u y * u z = ω m ^ (b : ℕ) • 1) := by
  have hmem : X.get i ∈ X := List.mem_iff_get.mpr ⟨i, rfl⟩
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_, fun x hi => ?_, fun x y z b hi => ?_⟩
  · rw [hu x (mem_vars hmem hx), ← map_pow, hpow, map_one]
  · rw [hu x (mem_vars hmem hx), hu y (mem_vars hmem hy)]
    exact (X.holds_commute hmem (hholds _ hmem) x hx y hy).map φ
  · have h' : Constraint.zero x ∈ X := hi ▸ hmem
    have e : Y ⟨x, mem_vars h' (by simp [Constraint.vars])⟩ = 1 := hholds _ h'
    rw [hu x (mem_vars h' (by simp [Constraint.vars])), e, map_one]
  · have h' : Constraint.tri x y z b ∈ X := hi ▸ hmem
    have e := X.holds_tri_prod h' (hholds _ h')
    rw [hu x (mem_vars h' (by simp [Constraint.vars])),
      hu y (mem_vars h' (by simp [Constraint.vars])),
      hu z (mem_vars h' (by simp [Constraint.vars])), ← map_mul, ← map_mul, e, map_pow, hj,
      smul_pow, one_pow]

theorem hasPerfectCommutingStrategy_of_operators {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hm0 : 0 < m) (u : ℕ → (H →L[ℂ] H))
    (w : X.vars → (H →L[ℂ] H)) (ψ : H) (hψ : ‖ψ‖ = 1)
    (hyps : ∀ i : Fin X.length, (∀ x ∈ (X.get i).vars, u x ^ m = 1) ∧
      (∀ x ∈ (X.get i).vars, ∀ y ∈ (X.get i).vars, Commute (u x) (u y)) ∧
      (∀ x, X.get i = .zero x → u x = 1) ∧
      (∀ x y z b, X.get i = .tri x y z b → u x * u y * u z = ω m ^ (b : ℕ) • 1))
    (hs : ∀ x ∈ X.vars, star (u x) * u x = 1) (hw_pow : ∀ v, w v ^ m = 1)
    (hw_star : ∀ v, star (w v) * w v = 1) (huw : ∀ x ∈ X.vars, ∀ v, Commute (u x) (w v))
    (hBψ : ∀ (x : X.vars) (a : Fin m),
      spectralProjection m (w x) a ψ = spectralProjection m (u x.1) a ψ) :
    HasPerfectCommutingStrategy X := by
  have hmem : ∀ i : Fin X.length, X.get i ∈ X := fun i => List.mem_iff_get.mpr ⟨i, rfl⟩
  refine ⟨H, inferInstance, inferInstance, inferInstance, ψ,
    fun i y => aliceOp m u (X.get i) y, fun x a => spectralProjection m (w x) a, hψ,
    fun i y => ?_, fun i => sum_aliceOp hm0 u _,
    fun x a => isStarProjection_spectralProjection hm0 (hw_pow x) (hw_star x) a,
    fun x => sum_spectralProjection hm0 _, fun i y x a => ?_, fun i y x a hl => ?_⟩
  · obtain ⟨hu, hc, -, -⟩ := hyps i
    exact isStarProjection_aliceOp hm0 hu (fun x hx => hs x (mem_vars (hmem i) hx)) hc y
  · exact commute_aliceOp (fun z hz =>
      commute_spectralProjection (huw z (mem_vars (hmem i) hz) x) a) y
  · obtain ⟨hu, hc, hzero, htri⟩ := hyps i
    have hA : aliceOp m u (X.get i) y * spectralProjection m (u x.1) a = 0 := by
      rcases hl with hns | ⟨p, hp, hya⟩
      · rw [aliceOp_eq_zero_of_not_sat hm0 hu hc hzero htri hns, zero_mul]
      · rw [← hp]
        exact aliceOp_mul_spectralProjection hm0 hu hc hya
    show inner ℂ ψ (aliceOp m u (X.get i) y (spectralProjection m (w x) a ψ)) = 0
    rw [hBψ x a, ← mul_apply_eq_comp, hA, zero_apply, inner_zero_right]

theorem hasPerfectCommutingStrategy (hm : 2 ≤ m) (h : X.toLin.HasOpSol) :
    HasPerfectCommutingStrategy X := by
  classical
  have hm0 : 0 < m := by omega
  have hord := LinList.orderOf_J_of_hasOpSol hm X.toLin h
  obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set J := IntSys.J m X.toLin.denseA X.toLin.denseB with hJ
  let gen : X.vars → IntSys.Γ m X.toLin.denseA X.toLin.denseB := fun v =>
    PresentedGroup.of (some (Fintype.equivFin X.toLin.V v))
  have hsol : LinList.IsSol X.toLin gen J := LinList.isSol_intSys X.toLin
  set C := Subgroup.centralizer ({J} : Set (IntSys.Γ m X.toLin.denseA X.toLin.denseB))
  have hC : ∀ v, gen v ∈ C := fun v => Subgroup.mem_centralizer_iff.mpr fun x hx => by
    rw [Set.mem_singleton_iff.mp hx]
    exact (hsol.comm_j v).symm
  have hsolC : LinList.IsSol X.toLin (fun v => (⟨gen v, hC v⟩ : C))
      ⟨J, self_mem_centralizer J⟩ := by
    refine ⟨fun v => Subtype.ext ?_, Subtype.ext ?_, fun v => ?_, fun c hc => ?_⟩
    · simp [hsol.pow_X v]
    · simp [hsol.pow_j]
    · show _ * _ = _ * _
      exact Subtype.ext (hsol.comm_j v).eq
    · exact holds_of_injective C.subtype Subtype.val_injective (hsol.holds c hc)
  set H := eig J (ω m)
  let φ : C →* (H →L[ℂ] H) := (unitary (H →L[ℂ] H)).subtype.comp (resU J (ω m))
  have hj : φ ⟨J, self_mem_centralizer J⟩ = ω m • 1 := by
    show ((resU J (ω m) ⟨J, self_mem_centralizer J⟩ : unitary _) : H →L[ℂ] H) = _
    rw [resU_j]
    rfl
  let u : ℕ → (H →L[ℂ] H) := fun x => if hx : x ∈ X.vars then φ ⟨gen ⟨x, hx⟩, hC _⟩ else 1
  have hu_def : ∀ x (hx : x ∈ X.vars), u x = φ ⟨gen ⟨x, hx⟩, hC _⟩ := fun x hx =>
    dite_eq_left hx
  have hholds : ∀ c (hc : c ∈ X), (X.toLinCons c hc).Holds (fun v => (⟨gen v, hC v⟩ : C))
      ⟨J, self_mem_centralizer J⟩ := fun c hc =>
    hsolC.holds _ (List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩)
  have hyps := X.solution_hyps φ (u := u) hsolC.pow_X hholds hj hu_def
  have hs : ∀ x (hx : x ∈ X.vars), star (u x) * u x = 1 := fun x hx => by
    rw [hu_def x hx]
    exact Unitary.coe_star_mul_self _
  let w : X.vars → (H →L[ℂ] H) := fun v =>
    ((rresU J (ω m) (gen v)⁻¹ : unitary _) : H →L[ℂ] H)
  have hgen : ∀ v, (gen v)⁻¹ ^ m = 1 := fun v => by rw [inv_pow, hsol.pow_X v, inv_one]
  have hw_pow : ∀ v, w v ^ m = 1 := fun v => by
    have e := congrArg (fun g => ((rresU J (ω m) g : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) (hgen v)
    simpa only [map_pow, map_one, SubmonoidClass.coe_pow, OneMemClass.coe_one] using e
  have hw_star : ∀ v, star (w v) * w v = 1 := fun v => Unitary.coe_star_mul_self _
  have huw : ∀ x (hx : x ∈ X.vars) v, Commute (u x) (w v) := fun x hx v => by
    rw [hu_def x hx]
    exact commute_resU_rresU J (ω m) _ _
  set f := classVector J n
  have hfmem : f ∈ H := by
    have e := classVector_mem_eig (j := J) (n := n) (by rw [← hn]; exact IntSys.pow_J m _ _)
    rwa [← hn] at e
  have hf0 : f ≠ 0 := classVector_ne_zero (hord.trans hn)
  set c : ℂ := ((‖f‖ : ℝ) : ℂ)⁻¹
  let ψ : H := ⟨c • f, H.smul_mem c hfmem⟩
  have hψ : ‖ψ‖ = 1 := by
    show ‖c • f‖ = 1
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf0)]
  have huψ : ∀ x (hx : x ∈ X.vars), u x ψ = w ⟨x, hx⟩ ψ := fun x hx => by
    rw [hu_def x hx]
    refine Subtype.ext ?_
    show lreg _ (gen ⟨x, hx⟩) (c • f) = rreg _ (gen ⟨x, hx⟩)⁻¹ (c • f)
    rw [map_smul, map_smul]
    exact congrArg (c • ·) (lreg_classVector (hsol.comm_j _) n)
  have hBψ : ∀ (x : X.vars) (a : Fin m),
      spectralProjection m (w x) a ψ = spectralProjection m (u x.1) a ψ := fun x a =>
    (spectralProjection_apply_eq (huw x.1 x.2 x) (huψ x.1 x.2) a).symm
  exact X.hasPerfectCommutingStrategy_of_operators hm0 u w ψ hψ hyps (fun x hx => hs x hx)
    hw_pow hw_star (fun x hx v => huw x hx v) hBψ

end Instance

end B0151
