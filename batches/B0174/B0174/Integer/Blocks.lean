module

public import B0174.Integer.Character
public import B0174.Integer.PartialMap
public import B0174.Rational.BlockHypothesis

@[expose] public section

namespace B0174

open Matrix Finset Statements

noncomputable section

theorem pmat_equiv_mul {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [NonAssocSemiring R]
    (τ : ι ≃ ι) (M : Matrix ι κ R) :
    pmat R (fun z => some (τ z)) * M = M.submatrix τ.symm id := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ.symm x)]
  · simp [pmat_apply]
  · intro z _ hz
    have : τ z ≠ x := fun e => hz (by rw [← e, Equiv.symm_apply_apply])
    simp [pmat_apply, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

section Points

variable {p : ℕ} [Fact p.Prime]

abbrev planeCard (p : ℕ) [Fact p.Prime] : ℕ := Fintype.card (ProjPlane p)

def planeNumbering (p : ℕ) [Fact p.Prime] : Fin (planeCard p) ≃ ProjPlane p :=
  (Fintype.equivFin _).symm

def pointPerm (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) : Equiv.Perm (Fin (planeCard p)) :=
  ((planeNumbering p).trans (MulAction.toPerm g)).trans (planeNumbering p).symm

theorem planeNumbering_pointPerm (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p))
    (j : Fin (planeCard p)) : planeNumbering p (pointPerm g j) = g • planeNumbering p j := by
  simp [pointPerm]

def pointMat (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    Matrix (Fin (planeCard p)) (Fin (planeCard p)) ℂ :=
  pmat ℂ fun j => some (pointPerm g j)

theorem pointMat_eq_submatrix (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    pointMat g =
      (permMat (Ω := ProjPlane p) g).submatrix (planeNumbering p) (planeNumbering p) := by
  ext j l
  simp only [pointMat, pmat_apply, submatrix_apply, permMat, of_apply, Option.some.injEq]
  refine if_congr ?_ rfl rfl
  rw [← planeNumbering_pointPerm]
  exact ⟨fun e => by rw [e], fun e => (planeNumbering p).injective e.symm⟩

theorem pointMat_mul (g g' : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    pointMat (g * g') = pointMat g * pointMat g' := by
  rw [pointMat_eq_submatrix, pointMat_eq_submatrix, pointMat_eq_submatrix, permMat_mul,
    submatrix_mul_equiv]

theorem pointMat_one : pointMat (1 : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) = 1 := by
  rw [pointMat_eq_submatrix, permMat_one, submatrix_one_equiv]

theorem pointMat_unitary (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    pointMat g * (pointMat g)ᴴ = 1 := by
  rw [pointMat_eq_submatrix, conjTranspose_submatrix, submatrix_mul_equiv,
    permMat_mul_conjTranspose, submatrix_one_equiv]

theorem pointMat_unitary' (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    (pointMat g)ᴴ * pointMat g = 1 := by
  rw [pointMat_eq_submatrix, conjTranspose_submatrix, submatrix_mul_equiv,
    conjTranspose_mul_permMat, submatrix_one_equiv]

theorem allOnes_mul_pointMat (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    allOnes (Fin (planeCard p)) * pointMat g = allOnes _ := by
  have h : allOnes (Fin (planeCard p)) =
      (allOnes (ProjPlane p)).submatrix (planeNumbering p) (planeNumbering p) := by
    ext; rfl
  rw [h, pointMat_eq_submatrix, submatrix_mul_equiv, allOnes_mul_permMat]

theorem pointMat_mul_allOnes (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    pointMat g * allOnes (Fin (planeCard p)) = allOnes _ := by
  have h : allOnes (Fin (planeCard p)) =
      (allOnes (ProjPlane p)).submatrix (planeNumbering p) (planeNumbering p) := by
    ext; rfl
  rw [h, pointMat_eq_submatrix, submatrix_mul_equiv, permMat_mul_allOnes]

theorem eq_of_commute_pointMat (K : Matrix (Fin (planeCard p)) (Fin (planeCard p)) ℂ)
    (hK : ∀ g, K * pointMat g = pointMat g * K) :
    ∃ a b : ℂ, K = a • 1 + b • allOnes _ := by
  set K' := K.submatrix (planeNumbering p).symm (planeNumbering p).symm with hK'
  have hP : ∀ g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p),
      (pointMat g).submatrix (planeNumbering p).symm (planeNumbering p).symm = permMat g := by
    intro g
    rw [pointMat_eq_submatrix, submatrix_submatrix]
    simp
  have hcomm : ∀ g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p),
      K' * permMat (Ω := ProjPlane p) g = permMat g * K' := by
    intro g
    rw [← hP, hK', submatrix_mul_equiv, submatrix_mul_equiv, hK g]
  obtain ⟨x, y, hxy⟩ := exists_two_points (p := p)
  have h := eq_smul_one_add_smul_allOnes K' hxy (fun h h' => exists_smul_pair h h') hcomm
  obtain ⟨a, b, hab⟩ : ∃ a b : ℂ, K' = a • 1 + b • allOnes _ := ⟨_, _, h⟩
  refine ⟨a, b, ?_⟩
  have e : K = K'.submatrix (planeNumbering p) (planeNumbering p) := by
    rw [hK', submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  rw [e, hab]
  ext j l
  simp [allOnes, Matrix.one_apply]

theorem pointMat_apply_self (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p))
    (j : Fin (planeCard p)) :
    pointMat g j j = if g • planeNumbering p j = planeNumbering p j then 1 else 0 := by
  rw [pointMat, pmat_apply]
  refine if_congr ?_ rfl rfl
  rw [Option.some.injEq, ← planeNumbering_pointPerm]
  exact ⟨fun e => by rw [e], fun e => (planeNumbering p).injective e⟩

theorem pointMat_elemA_ne_cycB : pointMat (elemA p) ≠ pointMat (cycB p) := by
  intro e
  have h := congrFun (congrFun e ((planeNumbering p).symm (basePoint p)))
    ((planeNumbering p).symm (basePoint p))
  rw [pointMat_apply_self, pointMat_apply_self] at h
  simp only [Equiv.apply_symm_apply, elemA_smul_basePoint, ↓reduceIte] at h
  rw [ite_eq_right cycB_smul_basePoint_ne] at h
  exact one_ne_zero h

theorem exists_moved (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p))
    (hg : ∃ x : ProjPlane p, g • x ≠ x) :
    ∃ j : Fin (planeCard p), pointPerm g j ≠ j ∧ pointMat g (pointPerm g j) j = 1 := by
  obtain ⟨x, hx⟩ := hg
  refine ⟨(planeNumbering p).symm x, fun e => hx ?_, ?_⟩
  · have := congrArg (planeNumbering p) e
    rwa [planeNumbering_pointPerm, Equiv.apply_symm_apply] at this
  · simp [pointMat, pmat_apply]

theorem elemA_moves : ∃ x : ProjPlane p, elemA p • x ≠ x := by
  refine ⟨affinePoint (0, 0), fun e => ?_⟩
  rw [elemA_eq, smul_affinePoint] at e
  have := congrArg Prod.fst (affinePoint_injective e)
  simp at this

theorem cycB_moves : ∃ x : ProjPlane p, cycB p • x ≠ x := ⟨basePoint p, cycB_smul_basePoint_ne⟩

end Points

section Maps

variable (s h m : ℕ) [NeZero s]

def shiftPerm : Equiv.Perm (Fin s × Fin m) :=
  Equiv.prodCongr (((finCast s).toEquiv.trans (Equiv.addRight (1 : ZMod s))).trans
    (finCast s).toEquiv.symm) (Equiv.refl _)

def twistPerm : Equiv.Perm (Fin s × Fin m) where
  toFun x := ((finCast s).symm (finCast s x.1 + ((x.2 : ℕ) : ZMod s)), x.2)
  invFun x := ((finCast s).symm (finCast s x.1 - ((x.2 : ℕ) : ZMod s)), x.2)
  left_inv x := by simp
  right_inv x := by simp

def fiberPerm (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin s × Fin m) :=
  Equiv.prodCongr (Equiv.refl _) σ

def halfMap (x : Fin s × Fin m) : Option (Fin s × Fin m) :=
  if (x.1 : ℕ) < h then some x else none

def halfDiag : Matrix (Fin s) (Fin s) ℂ := diagonal fun a => if (a : ℕ) < h then 1 else 0

variable {s h m}

omit [NeZero s] in
theorem pmat_fiberPerm (σ : Equiv.Perm (Fin m)) :
    pmat ℂ (fun x => some (fiberPerm s m σ x)) = blockDiag fun _ => pmat ℂ fun j => some (σ j) := by
  ext ⟨a, j⟩ ⟨b, l⟩
  simp only [pmat_apply, fiberPerm, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Option.some.injEq, Prod.mk.injEq, blockDiag, of_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · simp [hab, Ne.symm hab]

omit [NeZero s] in
theorem pmat_halfMap : pmat ℂ (halfMap s h m) = scalarTensor (halfDiag s h) := by
  ext ⟨a, j⟩ ⟨b, l⟩
  simp only [pmat_apply, halfMap, scalarTensor, halfDiag, of_apply, diagonal_apply]
  by_cases hab : a = b
  · subst hab
    by_cases hjl : j = l
    · subst hjl
      split_ifs <;> simp_all
    · simp only [hjl, ↓reduceIte]
      split_ifs <;> simp_all [eq_comm]
  · simp only [hab,
      ↓reduceIte]
    split_ifs <;> simp_all [eq_comm]

theorem finCast_val (a : Fin s) : finCast s a = ((a : ℕ) : ZMod s) := by
  apply ZMod.val_injective
  rw [ZMod.val_cast_of_lt a.isLt]
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by have := NeZero.ne s; omega⟩
  rfl

theorem star_dft_mul_dft (a r q : Fin s) :
    (starRingEnd ℂ) (dft s h a r) * dft s h a q =
      (s : ℂ)⁻¹ * ZMod.stdAddChar (finCast s a *
        (((freq h q : ℕ) : ZMod s) - ((freq h r : ℕ) : ZMod s))) := by
  simp only [dft, of_apply, map_mul, map_inv₀, Complex.conj_ofReal]
  have e1 : ZMod.stdAddChar (finCast s a *
      (((freq h q : ℕ) : ZMod s) - ((freq h r : ℕ) : ZMod s))) =
      ZMod.stdAddChar (-(finCast s a * ((freq h r : ℕ) : ZMod s))) *
        ZMod.stdAddChar (finCast s a * ((freq h q : ℕ) : ZMod s)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [star_stdAddChar, e1, ← sqrt_inv_sq]
  ring

theorem twist_mul_fourierChange :
    pmat ℂ (fun x => some (twistPerm s m x)) * fourierChange s h m =
      fourierChange s h m * fourierDiag s h m := by
  rw [pmat_equiv_mul]
  ext ⟨a, j⟩ ⟨i, l⟩
  rw [fourierDiag, mul_blockDiag_apply, Matrix.mul_apply, Finset.sum_eq_single l]
  · simp only [submatrix_apply, id_eq, fourierChange, scalarTensor, blockOf, fourierPhase,
      of_apply, diagonal_apply_eq]
    by_cases hjl : j = l
    · subst hjl
      simp only [twistPerm, Equiv.coe_fn_symm_mk, ↓reduceIte, dft, of_apply]
      rw [mul_assoc]
      congr 2
      rw [← AddChar.map_add_eq_mul, RingEquiv.apply_symm_apply]
      congr 1
      ring
    · simp [twistPerm, hjl]
  · intro l' _ hl'
    simp [fourierPhase, diagonal_apply_ne _ hl']
  · intro hl
    exact absurd (Finset.mem_univ l) hl

omit [NeZero s] in
theorem sum_fin_lt_half {M : Type*} [AddCommMonoid M] (hs : s = 2 * h) (g : ℕ → M) :
    ∑ a : Fin s, (if (a : ℕ) < h then g a else 0) = ∑ n ∈ range h, g n := by
  rw [Fin.sum_univ_eq_sum_range (fun n => if n < h then g n else 0),
    ← Finset.sum_range_add_sum_Ico _ (show h ≤ s by omega)]
  rw [Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_range.mp hn),
    Finset.sum_eq_zero fun n hn => ite_eq_right (by rw [Finset.mem_Ico] at hn; omega), add_zero]

theorem dft_half_dft_cross (hs : s = 2 * h) {r q : Fin s}
    (hcross : ¬ ((r : ℕ) < h ↔ (q : ℕ) < h)) :
    ((dft s h)ᴴ * halfDiag s h * dft s h) r q =
      (2 * ZMod.stdAddChar ((freq h r : ℕ) : ZMod s) / s) /
        (ZMod.stdAddChar ((freq h r : ℕ) : ZMod s) -
          ZMod.stdAddChar ((freq h q : ℕ) : ZMod s)) := by
  set c : ZMod s := ((freq h q : ℕ) : ZMod s) - ((freq h r : ℕ) : ZMod s) with hc
  set w := ZMod.stdAddChar c with hw
  have hwh : w ^ h = -1 := stdAddChar_cross_pow hs hcross
  have hw1 : w - 1 ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e, one_pow] at hwh
    norm_num at hwh
  have hentry : ((dft s h)ᴴ * halfDiag s h * dft s h) r q =
      (s : ℂ)⁻¹ * ∑ n ∈ range h, w ^ n := by
    rw [Matrix.mul_apply]
    simp only [halfDiag, Matrix.mul_diagonal, conjTranspose_apply, Complex.star_def]
    have e : ∀ a : Fin s, (starRingEnd ℂ) (dft s h a r) * (if (a : ℕ) < h then 1 else 0) *
        dft s h a q = if (a : ℕ) < h then (s : ℂ)⁻¹ * w ^ (a : ℕ) else 0 := by
      intro a
      split_ifs
      · rw [mul_one, star_dft_mul_dft, finCast_val, stdAddChar_natCast_mul]
      · simp
    rw [Finset.sum_congr rfl fun a _ => e a, sum_fin_lt_half hs (fun n => (s : ℂ)⁻¹ * w ^ n),
      Finset.mul_sum]
  have hgeom := geom_sum_mul w h
  rw [hwh] at hgeom
  have hxq : ZMod.stdAddChar ((freq h q : ℕ) : ZMod s) =
      w * ZMod.stdAddChar ((freq h r : ℕ) : ZMod s) := by
    rw [hw, ← AddChar.map_add_eq_mul, hc, sub_add_cancel]
  have hxr := stdAddChar_ne_zero ((freq h r : ℕ) : ZMod s)
  have hs0 : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  rw [hentry, hxq]
  have hden : ZMod.stdAddChar ((freq h r : ℕ) : ZMod s) - w *
      ZMod.stdAddChar ((freq h r : ℕ) : ZMod s) ≠ 0 := by
    rw [← one_sub_mul]
    exact mul_ne_zero (fun e => hw1 (by rw [← neg_sub, e, neg_zero])) hxr
  rw [eq_div_iff hden]
  have : (∑ n ∈ range h, w ^ n) = -2 / (w - 1) := by
    rw [eq_div_iff hw1]
    linear_combination hgeom
  rw [this]
  field_simp
  ring

end Maps

end

end B0174
