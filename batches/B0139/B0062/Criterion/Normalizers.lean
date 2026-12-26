module

public import B0062.Criterion.Gamma
public import HNS.Criterion

@[expose] public section

namespace B0062

open Statements GroupApproximation Matrix

noncomputable section

section

variable (K : Type) [CommRing K]

def Nmat (i : Fin 4) : GL (Fin 4) (MonoidAlgebra K V) :=
  diagUnit ![gUnit K (yhat i), gUnit K (yhat i), gUnit K (yhat i), gUnit K (yhat i) ^ (-3 : ℤ)]

def alphaHat (i : Fin 4) : GL (Fin 3) (MonoidAlgebra K U) →* GL (Fin 3) (MonoidAlgebra K U) :=
  elementaryMatrixUnitMap (MonoidAlgebra.mapDomainRingEquiv K (actU i)).toRingHom

def alphaHatInv (i : Fin 4) : GL (Fin 3) (MonoidAlgebra K U) →* GL (Fin 3) (MonoidAlgebra K U) :=
  elementaryMatrixUnitMap (MonoidAlgebra.mapDomainRingEquiv K (actU i)).symm.toRingHom

end

variable {K : Type} [CommRing K]

private theorem vec_castSuccEmb {α : Type*} (u w : α) (p : Fin 3) :
    ![u, u, u, w] (Fin.castSuccEmb p) = u := by
  fin_cases p <;> rfl

theorem Nmat_eq (i : Fin 4) : Nmat K i =
    diagUnit (Function.update (Function.update 1 0 (gUnit K (yhat i))) 3 (gUnit K (yhat i))⁻¹) *
      diagUnit (Function.update (Function.update 1 1 (gUnit K (yhat i))) 3
        (gUnit K (yhat i))⁻¹) *
      diagUnit (Function.update (Function.update 1 2 (gUnit K (yhat i))) 3
        (gUnit K (yhat i))⁻¹) := by
  rw [diagUnit_mul, diagUnit_mul, Nmat]
  congr 1
  funext k
  fin_cases k <;> simp
  group

theorem Nmat_mem (i : Fin 4) : Nmat K i ∈ EL4 K := by
  rw [Nmat_eq]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (diagUnit_mem 0 3 (by decide) _)
    (diagUnit_mem 1 3 (by decide) _)) (diagUnit_mem 2 3 (by decide) _)

theorem alphaHat_mem (i : Fin 4) {M : GL (Fin 3) (MonoidAlgebra K U)}
    (hM : M ∈ elementaryGroup (Fin 3) (MonoidAlgebra K U)) :
    alphaHat K i M ∈ elementaryGroup (Fin 3) (MonoidAlgebra K U) :=
  elementaryGroup_map_le (MonoidAlgebra.mapDomainRingEquiv K (actU i)).toRingHom
    (Subgroup.mem_map_of_mem _ hM)

theorem alphaHatInv_mem (i : Fin 4) {M : GL (Fin 3) (MonoidAlgebra K U)}
    (hM : M ∈ elementaryGroup (Fin 3) (MonoidAlgebra K U)) :
    alphaHatInv K i M ∈ elementaryGroup (Fin 3) (MonoidAlgebra K U) :=
  elementaryGroup_map_le (MonoidAlgebra.mapDomainRingEquiv K (actU i)).symm.toRingHom
    (Subgroup.mem_map_of_mem _ hM)

theorem alphaHat_alphaHatInv (i : Fin 4) (M : GL (Fin 3) (MonoidAlgebra K U)) :
    alphaHat K i (alphaHatInv K i M) = M := by
  apply Units.ext
  refine Matrix.ext fun a b => ?_
  show (MonoidAlgebra.mapDomainRingEquiv K (actU i))
      ((MonoidAlgebra.mapDomainRingEquiv K (actU i)).symm
        ((M : Matrix (Fin 3) (Fin 3) (MonoidAlgebra K U)) a b)) = _
  rw [RingEquiv.apply_symm_apply]

theorem Nmat_conj_glPad (i : Fin 4) {M : GL (Fin 3) (MonoidAlgebra K U)}
    (hM : M ∈ elementaryGroup (Fin 3) (MonoidAlgebra K U)) :
    Nmat K i * glPad K M * (Nmat K i)⁻¹ = glPad K (alphaHat K i M) := by
  have h : elementaryGroup (Fin 3) (MonoidAlgebra K U) ≤
      MonoidHom.eqLocus ((MulAut.conj (Nmat K i)).toMonoidHom.comp (glPad K))
        ((glPad K).comp (alphaHat K i)) := by
    rw [elementaryGroup, Subgroup.closure_le]
    rintro _ ⟨p, q, hpq, r, rfl⟩
    show Nmat K i * glPad K (elementaryUnit p q hpq r) * (Nmat K i)⁻¹ =
      glPad K (alphaHat K i (elementaryUnit p q hpq r))
    rw [alphaHat, elementaryMatrixUnitMap_elementaryUnit, glPad_elementaryUnit,
      glPad_elementaryUnit, Nmat, diagUnit_conj_elementaryUnit, vec_castSuccEmb,
      vec_castSuccEmb]
    congr 1
    exact incl_conj_yhat K i r
  exact h hM

section

variable (K)

def Nact (i : Fin 4) : EL4 K := ⟨Nmat K i, Nmat_mem i⟩

end

theorem conj_mem_gam (i : Fin 4) {g : EL4 K} (hg : g ∈ Gam K) :
    Nact K i * g * (Nact K i)⁻¹ ∈ Gam K := by
  obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp hg
  refine MonoidHom.mem_range.mpr ⟨⟨alphaHat K i x, alphaHat_mem i x.2⟩, ?_⟩
  apply Subtype.ext
  show glPad K (alphaHat K i x) = Nmat K i * glPad K x * (Nmat K i)⁻¹
  exact (Nmat_conj_glPad i x.2).symm

theorem conj_inv_mem_gam (i : Fin 4) {g : EL4 K} (hg : g ∈ Gam K) :
    (Nact K i)⁻¹ * g * Nact K i ∈ Gam K := by
  obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp hg
  refine MonoidHom.mem_range.mpr ⟨⟨alphaHatInv K i x, alphaHatInv_mem i x.2⟩, ?_⟩
  apply Subtype.ext
  show glPad K (alphaHatInv K i x) = (Nmat K i)⁻¹ * glPad K x * Nmat K i
  have h := Nmat_conj_glPad i (alphaHatInv_mem (K := K) i x.2)
  rw [alphaHat_alphaHatInv] at h
  rw [← h]
  group

section

variable (K)

def betaN (i : Fin 4) : MulAut (Gam K) where
  toFun g := ⟨Nact K i * g * (Nact K i)⁻¹, conj_mem_gam i g.2⟩
  invFun g := ⟨(Nact K i)⁻¹ * g * Nact K i, conj_inv_mem_gam i g.2⟩
  left_inv g := Subtype.ext (show (Nact K i)⁻¹ * (Nact K i * (g : EL4 K) * (Nact K i)⁻¹) *
    Nact K i = g by group)
  right_inv g := Subtype.ext (show Nact K i * ((Nact K i)⁻¹ * (g : EL4 K) * Nact K i) *
    (Nact K i)⁻¹ = g by group)
  map_mul' g h := Subtype.ext (show Nact K i * ((g : EL4 K) * h) * (Nact K i)⁻¹ =
    Nact K i * g * (Nact K i)⁻¹ * (Nact K i * h * (Nact K i)⁻¹) by group)

def normalizingElement : HNS.Actor → EL4 K
  | .s1 m => Nact K 0 ^ (m.val + 1)
  | .s2 m => Nact K 1 ^ (m.val + 1)
  | .d => Nact K 2
  | .x => Nact K 3

def beta : HNS.Actor → MulAut (Gam K)
  | .s1 m => betaN K 0 ^ (m.val + 1)
  | .s2 m => betaN K 1 ^ (m.val + 1)
  | .d => betaN K 2
  | .x => betaN K 3

end

theorem betaN_apply (i : Fin 4) (g : Gam K) :
    ((betaN K i g : Gam K) : EL4 K) = Nact K i * g * (Nact K i)⁻¹ := rfl

theorem betaN_pow_apply (i : Fin 4) (k : ℕ) (g : Gam K) :
    (((betaN K i ^ k) g : Gam K) : EL4 K) = Nact K i ^ k * g * (Nact K i ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (betaN K i), MulAut.mul_apply, betaN_apply, ih]
    group

theorem beta_spec (a : HNS.Actor) (g : Gam K) :
    ((beta K a g : Gam K) : EL4 K) * normalizingElement K a =
      normalizingElement K a * (g : EL4 K) := by
  cases a with
  | s1 m =>
    show (((betaN K 0 ^ (m.val + 1)) g : Gam K) : EL4 K) * Nact K 0 ^ (m.val + 1) =
      Nact K 0 ^ (m.val + 1) * g
    rw [betaN_pow_apply]
    group
  | s2 m =>
    show (((betaN K 1 ^ (m.val + 1)) g : Gam K) : EL4 K) * Nact K 1 ^ (m.val + 1) =
      Nact K 1 ^ (m.val + 1) * g
    rw [betaN_pow_apply]
    group
  | d =>
    show ((betaN K 2 g : Gam K) : EL4 K) * Nact K 2 = Nact K 2 * g
    rw [betaN_apply]
    group
  | x =>
    show ((betaN K 3 g : Gam K) : EL4 K) * Nact K 3 = Nact K 3 * g
    rw [betaN_apply]
    group

theorem alphaHat_czMat (i : Fin 4) (z : Z) :
    alphaHat K i (czMat K z) = czMat K (zmap (mA i) (mA_e₀ i) z) := by
  simp only [alphaHat, czMat]
  rw [map_diagUnit, ← actU_zU]
  congr 1
  funext _
  apply Units.ext
  rw [Units.coe_map, gUnit_val, gUnit_val]
  simp

theorem betaN_cz (i : Fin 4) (z : Z) :
    betaN K i (cz K z) = cz K (zmap (mA i) (mA_e₀ i) z) := by
  apply Subtype.ext
  apply Subtype.ext
  show Nmat K i * glPad K (czMat K z) * (Nmat K i)⁻¹ =
    glPad K (czMat K (zmap (mA i) (mA_e₀ i) z))
  rw [Nmat_conj_glPad i (czMat_mem z), alphaHat_czMat]

theorem betaN_inv_cz (i : Fin 4) (z : Z) :
    betaN K i (cz K z)⁻¹ = (cz K (zmap (mA i) (mA_e₀ i) z))⁻¹ := by
  rw [← betaN_cz]
  exact map_inv (betaN K i) (cz K z)

private theorem npow_apply_mul {Γ : Type*} [Group Γ] (f : MulAut Γ) (a c : Γ)
    (ha : f a = a * c) (hc : f c = c) (k : ℕ) : (f ^ k) a = a * c ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, MulAut.one_apply, mul_one]
  | succ k ih =>
    rw [pow_succ' f, MulAut.mul_apply, ih, map_mul, map_pow, ha, hc, mul_assoc, ← pow_succ']

theorem rel_s1 (m : Fin 3) :
    beta K (.s1 m) (cz K a₀) = cz K a₀ * (cz K b₀)⁻¹ ^ ((m : ℕ) + 1) := by
  show (betaN K 0 ^ ((m : ℕ) + 1)) (cz K a₀) = _
  apply npow_apply_mul
  · rw [betaN_cz, zmap_zero_a₀, cz_sub]
  · rw [betaN_inv_cz, zmap_zero_b₀]

theorem rel_s1b (m : Fin 3) : beta K (.s1 m) (cz K b₀) = cz K b₀ := by
  show (betaN K 0 ^ ((m : ℕ) + 1)) (cz K b₀) = _
  rw [← zpow_natCast]
  apply zpow_apply_eq_self
  rw [betaN_cz, zmap_zero_b₀]

theorem rel_s2 (m : Fin 3) :
    beta K (.s2 m) (cz K b₀) = cz K b₀ * (cz K a₀)⁻¹ ^ ((m : ℕ) + 1) := by
  show (betaN K 1 ^ ((m : ℕ) + 1)) (cz K b₀) = _
  apply npow_apply_mul
  · rw [betaN_cz, zmap_one_b₀, cz_sub]
  · rw [betaN_inv_cz, zmap_one_a₀]

theorem rel_s2a (m : Fin 3) : beta K (.s2 m) (cz K a₀) = cz K a₀ := by
  show (betaN K 1 ^ ((m : ℕ) + 1)) (cz K a₀) = _
  rw [← zpow_natCast]
  apply zpow_apply_eq_self
  rw [betaN_cz, zmap_one_a₀]

theorem rel_d : beta K .d (cz K a₀ * cz K a₀) = cz K a₀ := by
  show betaN K 2 (cz K a₀ * cz K a₀) = _
  rw [← cz_add, betaN_cz, zmap_two_a₀]

theorem rel_db : beta K .d (cz K b₀) = cz K b₀ * cz K b₀ := by
  show betaN K 2 (cz K b₀) = _
  rw [betaN_cz, zmap_two_b₀, cz_add]

theorem rel_x : beta K .x (cz K a₀) = cz K j₀ * cz K a₀ := by
  show betaN K 3 (cz K a₀) = _
  rw [betaN_cz, zmap_three_a₀, cz_add]

end

end B0062
