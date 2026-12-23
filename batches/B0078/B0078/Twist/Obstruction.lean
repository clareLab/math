module

public import B0078.Twist.Theta
public import B0078.Bundles.NoSES

@[expose] public section

open Module Function

namespace B0078

noncomputable section

namespace Curve

open KMod WeierstrassCurve.Affine

variable {Q : Matrix (Fin 3) (Fin 3) ℂ} {X : KMod} (hQ : Q ∈ offDiag)

def f00 (ω : ΘV (τM Q) (twist Q X)) : X.V₀ →ₗ[ℂ] K := LinearMap.proj (Sum.inl 0) ∘ₗ cA ω 0

def f10 (ω : ΘV (τM Q) (twist Q X)) : X.V₀ →ₗ[ℂ] K := LinearMap.proj (Sum.inr 0) ∘ₗ cA ω 0

def f11 (ω : ΘV (τM Q) (twist Q X)) : X.V₁ →ₗ[ℂ] K := LinearMap.proj (Sum.inr 0) ∘ₗ cB ω 0

include hQ in
def fwd (ω : ΘV (τM Q) (twist Q X)) : ΩV (sumZeroSource X) :=
  ⟨(f00 ω ∘ₗ LinearMap.fst ℂ _ _, f11 ω ∘ₗ LinearMap.fst ℂ _ _ + f10 ω ∘ₗ LinearMap.snd ℂ _ _),
    fun j => LinearMap.ext fun v => by
      change f11 ω (X.arr j v.1) + f10 ω 0 = sec j * f00 ω v.1
      rw [map_zero, add_zero]
      exact cB_arr ω hQ j v.1⟩

lemma fwd_fst (ω : ΘV (τM Q) (twist Q X)) (v : (sumZeroSource X).V₀) :
    (fwd hQ ω).1.1 v = f00 ω v.1 := rfl

lemma fwd_snd (ω : ΘV (τM Q) (twist Q X)) (w : (sumZeroSource X).V₁) :
    (fwd hQ ω).1.2 w = f11 ω w.1 + f10 ω w.2 := rfl

def gmap (ω' : ΩV (sumZeroSource X)) : ((Fin 3 → X.V₀) × (Fin 3 → X.V₁)) →ₗ[ℂ] (ιM → K) where
  toFun y := Sum.elim (fun i => ω'.1.1 (y.1 i, 0))
    (fun i => ω'.1.2 (0, y.1 i) + ω'.1.2 (y.2 i, 0))
  map_add' y y' := by
    funext c
    cases c with
    | inl i =>
      change ω'.1.1 (y.1 i + y'.1 i, 0) = ω'.1.1 (y.1 i, 0) + ω'.1.1 (y'.1 i, 0)
      rw [← map_add, Prod.mk_add_mk, add_zero]
    | inr i =>
      change ω'.1.2 (0, y.1 i + y'.1 i) + ω'.1.2 (y.2 i + y'.2 i, 0) =
        (ω'.1.2 (0, y.1 i) + ω'.1.2 (y.2 i, 0)) + (ω'.1.2 (0, y'.1 i) + ω'.1.2 (y'.2 i, 0))
      rw [show ((0 : X.V₁), y.1 i + y'.1 i) = (0, y.1 i) + (0, y'.1 i) by simp,
        show (y.2 i + y'.2 i, (0 : X.V₀)) = (y.2 i, 0) + (y'.2 i, 0) by simp, map_add, map_add]
      abel
  map_smul' a y := by
    funext c
    cases c with
    | inl i =>
      change ω'.1.1 (a • y.1 i, 0) = a • ω'.1.1 (y.1 i, 0)
      rw [← map_smul, Prod.smul_mk, smul_zero]
    | inr i =>
      change ω'.1.2 (0, a • y.1 i) + ω'.1.2 (a • y.2 i, 0) =
        a • (ω'.1.2 (0, y.1 i) + ω'.1.2 (y.2 i, 0))
      rw [smul_add, ← map_smul, ← map_smul, Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero]

lemma gmap_inl (ω' : ΩV (sumZeroSource X)) (y : (Fin 3 → X.V₀) × (Fin 3 → X.V₁)) (i : Fin 3) :
    gmap ω' y (Sum.inl i) = ω'.1.1 (y.1 i, 0) := rfl

lemma gmap_inr (ω' : ΩV (sumZeroSource X)) (y : (Fin 3 → X.V₀) × (Fin 3 → X.V₁)) (i : Fin 3) :
    gmap ω' y (Sum.inr i) = ω'.1.2 (0, y.1 i) + ω'.1.2 (y.2 i, 0) := rfl

lemma sumZeroSource_rel (ω' : ΩV (sumZeroSource X)) (j : Fin 3) (x : X.V₀) :
    ω'.1.2 (X.arr j x, 0) = sec j * ω'.1.1 (x, 0) :=
  LinearMap.congr_fun (ω'.2 j) (x, 0)

def bwd (ω' : ΩV (sumZeroSource X)) : ΘV (τM Q) (twist Q X) :=
  ⟨(gmap ω', gmap ω'), fun j => LinearMap.ext fun y => funext fun c => by
    rcases fin3_cases j with rfl | rfl | rfl
    · rfl
    · cases c with
      | inl i =>
        change ω'.1.1 (dg _ y.1 i, 0) = ((i : ℕ) : ℂ) • ω'.1.1 (y.1 i, 0)
        rw [dg_apply, ← map_smul, Prod.smul_mk, smul_zero]
      | inr i =>
        change ω'.1.2 (0, dg _ y.1 i) + ω'.1.2 (dg _ y.2 i, 0) =
          ((i : ℕ) : ℂ) • (ω'.1.2 (0, y.1 i) + ω'.1.2 (y.2 i, 0))
        rw [dg_apply, dg_apply, smul_add, ← map_smul, ← map_smul, Prod.smul_mk, Prod.smul_mk,
          smul_zero, smul_zero]
    · cases c with
      | inl i =>
        change ω'.1.1 (qm Q _ y.1 i, 0) = ∑ j, Q i j • ω'.1.1 (y.1 j, 0)
        rw [qm_apply]
        have : ((∑ j, Q i j • y.1 j, (0 : Fin 0 → ℂ)) : X.V₀ × (Fin 0 → ℂ)) =
            ∑ j, Q i j • ((y.1 j, 0) : X.V₀ × (Fin 0 → ℂ)) := by
          refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
        rw [this, map_sum]
        exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
      | inr i =>
        change ω'.1.2 (0, qm Q _ y.1 i) + ω'.1.2 ((qm Q _ y.2 + nm X.arr y.1) i, 0) =
          ∑ j, Q i j • (ω'.1.2 (0, y.1 j) + ω'.1.2 (y.2 j, 0)) + sec i * ω'.1.1 (y.1 i, 0)
        rw [Pi.add_apply, nm_apply, qm_apply, qm_apply, ← sumZeroSource_rel]
        have h1 : ((0 : X.V₁), ∑ j, Q i j • y.1 j) = ∑ j, Q i j • ((0 : X.V₁), y.1 j) := by
          refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
        have h2 : (∑ j, Q i j • y.2 j + X.arr i (y.1 i), (0 : X.V₀)) =
            ∑ j, Q i j • (y.2 j, (0 : X.V₀)) + (X.arr i (y.1 i), 0) := by
          refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
        rw [h1, h2, map_add, map_sum, map_sum]
        simp only [map_smul, smul_add, Finset.sum_add_distrib]
        abel⟩

lemma bwd_fst (ω' : ΩV (sumZeroSource X)) : (bwd (Q := Q) ω').1.1 = gmap ω' := rfl

lemma bwd_snd (ω' : ΩV (sumZeroSource X)) : (bwd (Q := Q) ω').1.2 = gmap ω' := rfl

include hQ in
def thetaEquiv : ΘV (τM Q) (twist Q X) ≃ₗ[K] ΩV (sumZeroSource X) where
  toFun := fwd hQ
  invFun := bwd
  map_add' ω ω' := Subtype.ext (Prod.ext (LinearMap.ext fun v => rfl) (LinearMap.ext fun w => by
    change f11 (ω + ω') w.1 + f10 (ω + ω') w.2 =
      (f11 ω w.1 + f10 ω w.2) + (f11 ω' w.1 + f10 ω' w.2)
    have e1 : f11 (ω + ω') w.1 = f11 ω w.1 + f11 ω' w.1 := rfl
    have e2 : f10 (ω + ω') w.2 = f10 ω w.2 + f10 ω' w.2 := rfl
    rw [e1, e2]
    abel))
  map_smul' a ω := Subtype.ext (Prod.ext (LinearMap.ext fun v => rfl) (LinearMap.ext fun w => by
    change f11 (a • ω) w.1 + f10 (a • ω) w.2 = a • (f11 ω w.1 + f10 ω w.2)
    have e1 : f11 (a • ω) w.1 = a • f11 ω w.1 := rfl
    have e2 : f10 (a • ω) w.2 = a • f10 ω w.2 := rfl
    rw [e1, e2, smul_add]))
  left_inv ω := by
    apply Subtype.ext
    have key : gmap (fwd hQ ω) = ω.1.1 := by
      refine LinearMap.ext fun y => funext fun c => ?_
      cases c with
      | inl i =>
        rw [gmap_inl, fwd_fst, Θ_inl ω hQ]
        rfl
      | inr i =>
        rw [gmap_inr, fwd_snd, fwd_snd, Θ_inr ω hQ]
        simp only [map_zero, zero_add, add_zero]
        rfl
    refine Prod.ext (by rw [bwd_fst]; exact key) ?_
    rw [bwd_snd, key]
    exact LinearMap.ext fun y => (Θ_zero ω y).symm
  right_inv ω' := by
    apply Subtype.ext
    refine Prod.ext (LinearMap.ext fun v => ?_) (LinearMap.ext fun w => ?_)
    · change gmap ω' (Pi.single 0 v.1, 0) (Sum.inl 0) = ω'.1.1 v
      rw [gmap_inl]
      simp only [Pi.single_eq_same]
      congr 1
      exact Prod.ext rfl (Subsingleton.elim _ _)
    · change gmap ω' (0, Pi.single 0 w.1) (Sum.inr 0) +
        gmap ω' (Pi.single 0 w.2, 0) (Sum.inr 0) = ω'.1.2 w
      rw [gmap_inr, gmap_inr]
      simp only [Pi.single_eq_same, Pi.zero_apply, Prod.mk_zero_zero, map_zero, zero_add,
        add_zero]
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

lemma thetaEquiv_apply (ω : ΘV (τM Q) (twist Q X)) : thetaEquiv hQ ω = fwd hQ ω := rfl

include hQ in
theorem mem_PΘ_twist_iff (ω : ΘV (τM Q) (twist Q X)) :
    ω ∈ PΘ (τM Q) (twist Q X) ↔ thetaEquiv hQ ω ∈ PV (sumZeroSource X) := by
  constructor
  · intro h
    refine ⟨fun v => h.1 (Pi.single 0 v.1, 0) (Sum.inl 0), fun w => ?_⟩
    rw [thetaEquiv_apply, fwd_snd]
    exact Submodule.add_mem _ (h.1 (0, Pi.single 0 w.1) (Sum.inr 0))
      (h.1 (Pi.single 0 w.2, 0) (Sum.inr 0))
  · intro h
    have h0 : ∀ y c, ω.1.1 y c ∈ Paff 0 := by
      intro y c
      cases c with
      | inl i =>
        rw [Θ_inl ω hQ]
        exact h.1 (y.1 i, 0)
      | inr i =>
        rw [Θ_inr ω hQ, add_comm]
        exact h.2 (y.2 i, y.1 i)
    exact ⟨h0, fun w c => by rw [Θ_zero]; exact h0 w c⟩

include hQ in
theorem mem_ΛΘ_twist_iff (ω : ΘV (τM Q) (twist Q X)) :
    ω ∈ ΛΘ nM (τM Q) (twist Q X) ↔ thetaEquiv hQ ω ∈ ΛV (sumZeroSource X) := by
  constructor
  · intro h
    refine ⟨fun v => h.1 (Pi.single 0 v.1, 0) (Sum.inl 0), fun w => ?_⟩
    rw [thetaEquiv_apply, fwd_snd]
    exact Submodule.add_mem _ (h.1 (0, Pi.single 0 w.1) (Sum.inr 0))
      (h.1 (Pi.single 0 w.2, 0) (Sum.inr 0))
  · intro h
    have h0 : ∀ y c, ω.1.1 y c ∈ Λinf (nM c • oD) := by
      intro y c
      cases c with
      | inl i =>
        rw [Θ_inl ω hQ]
        exact h.1 (y.1 i, 0)
      | inr i =>
        rw [Θ_inr ω hQ, add_comm]
        exact h.2 (y.2 i, y.1 i)
    exact ⟨h0, fun w c => by rw [Θ_zero]; exact h0 w c⟩

include hQ in
theorem twist_data :
    finrank K (ΘV (τM Q) (twist Q X)) = finrank K (ΩV (sumZeroSource X)) ∧
      χΘ nM (τM Q) (twist Q X) = χΦ (sumZeroSource X) ∧
        cΘ (τM Q) (twist Q X) = cΦ (sumZeroSource X) :=
  Θ_transfer (thetaEquiv hQ) (mem_PΘ_twist_iff hQ) (mem_ΛΘ_twist_iff hQ)

def isoZeroSource : Iso (zeroSource Mk.V₀) (zeroSource Nk.V₀) where
  e₀ := LinearEquiv.refl ℂ _
  e₁ := eMN₀
  comm j := by rw [LinearMap.comp_zero, LinearMap.zero_comp]

include hQ in
theorem twist_obstruction (n : ℕ) (Z W' : KMod)
    (s : SES (sum (copies (n + 1) (twist Q Nk)) Z)
      (sum (sum (copies (n + 1) (twist Q Mk)) Z) W') W') :
    (n + 1) • pt = 0 := by
  obtain ⟨rM, χM, cM⟩ := twist_data (X := Mk) hQ
  obtain ⟨rN, χN, cN⟩ := twist_data (X := Nk) hQ
  unfold sumZeroSource at rM rN χM χN cM cN
  have hr : finrank K (ΘV (τM Q) (sum (sum (copies (n + 1) (twist Q Mk)) Z) W')) =
      finrank K (ΘV (τM Q) W') + finrank K (ΘV (τM Q) (sum (copies (n + 1) (twist Q Nk)) Z)) := by
    rw [finrank_ΘV_sum, finrank_ΘV_sum, finrank_ΘV_sum, finrank_ΘV_copies, finrank_ΘV_copies,
      rM, rN, finrank_ΩV_sum Mk (zeroSource Mk.V₀), finrank_ΩV_sum Nk (zeroSource Nk.V₀),
      finrank_ΩV_Mk, finrank_ΩV_Nk, finrank_ΩV_congr isoZeroSource]
  have hχ : χΘ nM (τM Q) (sum (sum (copies (n + 1) (twist Q Mk)) Z) W') =
      χΘ nM (τM Q) W' + χΘ nM (τM Q) (sum (copies (n + 1) (twist Q Nk)) Z) := by
    rw [χΘ_sum, χΘ_sum, χΘ_sum, χΘ_copies, χΘ_copies, χM, χN, χΦ_sum Mk (zeroSource Mk.V₀),
      χΦ_sum Nk (zeroSource Nk.V₀), χΦ_Mk_eq_Nk, χΦ_congr isoZeroSource]
  have hs := ΘCompatible_of_finrank_χ s hr hχ
  have hc := cΘ_mul s hs
  rw [cΘ_sum, cΘ_sum, cΘ_sum, cΘ_copies, cΘ_copies, cM, cN, cΦ_sum Mk (zeroSource Mk.V₀),
    cΦ_sum Nk (zeroSource Nk.V₀), cΦ_Mk, cΦ_Nk, cΦ_congr isoZeroSource, mul_one] at hc
  have h1 := mul_left_cancel (mul_left_cancel hc)
  rw [mul_pow] at h1
  have h2 : Additive.toMul (Point.toClass pt) ^ (n + 1) = 1 := by
    have h3 : cΦ (zeroSource Nk.V₀) ^ (n + 1) * 1 =
        cΦ (zeroSource Nk.V₀) ^ (n + 1) * Additive.toMul (Point.toClass pt) ^ (n + 1) := by
      rw [mul_one]; exact h1
    exact (mul_left_cancel h3).symm
  apply Point.toClass_injective (W := W.toAffine)
  rw [map_nsmul, map_zero]
  apply Additive.toMul.injective
  rw [toMul_nsmul, h2, toMul_zero]

include hQ in
theorem twist_no_ses (n : ℕ) (Z W' : KMod) :
    IsEmpty (SES (sum (copies (n + 1) (twist Q Nk)) Z)
      (sum (sum (copies (n + 1) (twist Q Mk)) Z) W') W') :=
  ⟨fun s => pt_nsmul_ne_zero (by omega) (twist_obstruction hQ n Z W' s)⟩

end Curve

end

end B0078
