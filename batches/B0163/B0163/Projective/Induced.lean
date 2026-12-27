module

public import B0163.Projective.PathFamily
public import B0163.Projective.StableApprox

@[expose] public section

namespace B0163

open Matrix Statements

open scoped Kronecker

variable {G : Type*} [Group G] {N : Subgroup G} {α : NormalisedCocycle G} {k : ℕ}
  {d m : Fin k → ℕ} (A : BlockAction N α d)

section Representation

variable {B : Fin k} {K : ℕ} (U : G → GL (Fin (d B) × Fin K) ℂ)

variable (α) in
noncomputable def extensionRep (w : CentralExtension α) :
    Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ :=
  ((w.scalar : ℂˣ) : ℂ) • (U w.element : Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ)

theorem extensionRep_mul (hU : ∀ g ∈ A.stabiliser B, ∀ l ∈ A.stabiliser B,
      (U g : Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ) * U l =
        ((α.α g l : ℂˣ) : ℂ) • (U (g * l) : Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ))
    {w w' : CentralExtension α} (hw : w.element ∈ A.stabiliser B)
    (hw' : w'.element ∈ A.stabiliser B) :
    extensionRep α U w * extensionRep α U w' = extensionRep α U (w * w') := by
  rw [extensionRep, extensionRep, extensionRep, Matrix.smul_mul, Matrix.mul_smul, hU _ hw _ hw',
    smul_smul, smul_smul, CentralExtension.mul_scalar, CentralExtension.mul_element,
    Units.val_mul, Units.val_mul]

theorem extensionRep_central_mul (z : ℂˣ) (w : CentralExtension α) :
    extensionRep α U (CentralExtension.central α z * w) = ((z : ℂˣ) : ℂ) • extensionRep α U w := by
  rw [extensionRep, extensionRep, CentralExtension.mul_scalar, CentralExtension.mul_element,
    CentralExtension.central_scalar, CentralExtension.central_element, α.one_left, mul_one,
    one_mul, Units.val_mul, smul_smul]

theorem units_one_of_mul (hU : ∀ g ∈ A.stabiliser B, ∀ l ∈ A.stabiliser B,
      (U g : Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ) * U l =
        ((α.α g l : ℂˣ) : ℂ) • (U (g * l) : Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ)) :
    U 1 = 1 := by
  have h := hU 1 (A.stabiliser B).one_mem 1 (A.stabiliser B).one_mem
  rw [mul_one, α.one_left, Units.val_one, one_smul] at h
  apply Units.ext
  calc (U 1 : Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ) =
        (((U 1)⁻¹ : GL (Fin (d B) × Fin K) ℂ) : Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ) *
          ((U 1 : Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ) * U 1) := by
        rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    _ = 1 := by rw [h, Units.inv_mul]

end Representation

section Induction

variable {B : Fin k} {K : ℕ} (U : G → GL (Fin (d B) × Fin K) ℂ) {F : Type*} [Fintype F]
  [DecidableEq F] (ι : F → Fin k) (act : G → F → F) (s : F → G)

variable (α) in
def inducedElement (s : F → G) (g : G) (t' t : F) : CentralExtension α :=
  ⟨1, s t'⟩ * ⟨1, g⟩ * (⟨1, s t⟩ : CentralExtension α)⁻¹

variable (α) in
noncomputable def inducedMatrix (g : G) :
    Matrix (F × (Fin (d B) × Fin K)) (F × (Fin (d B) × Fin K)) ℂ :=
  fun r c => if act g c.1 = r.1 then extensionRep α U (inducedElement α s g r.1 c.1) r.2 c.2
    else 0

omit [Fintype F] [DecidableEq F] in
theorem inducedElement_mem (hact : ∀ g t, ι (act g t) = A.perm g (ι t))
    (hs : ∀ t, A.perm (s t) (ι t) = B) (g : G) (t : F) :
    (inducedElement α s g (act g t) t).element ∈ A.stabiliser B := by
  change A.perm (s (act g t) * g * (s t)⁻¹) B = B
  have h1 : A.perm (s t)⁻¹ B = ι t := by
    rw [← hs t, ← A.perm_mul, inv_mul_cancel, A.perm_one]
  rw [A.perm_mul, A.perm_mul, h1, ← hact, hs]

omit [Fintype F] [DecidableEq F] in
theorem inducedElement_mul (g l : G) (t'' t' t : F) :
    inducedElement α s g t'' t' * inducedElement α s l t' t =
      CentralExtension.central α (α.α g l) * inducedElement α s (g * l) t'' t := by
  unfold inducedElement
  rw [show (⟨1, s t''⟩ : CentralExtension α) * ⟨1, g⟩ * (⟨1, s t'⟩ : CentralExtension α)⁻¹ *
      ((⟨1, s t'⟩ : CentralExtension α) * ⟨1, l⟩ * (⟨1, s t⟩ : CentralExtension α)⁻¹) =
      ⟨1, s t''⟩ * ((⟨1, g⟩ : CentralExtension α) * ⟨1, l⟩) * (⟨1, s t⟩ : CentralExtension α)⁻¹ by
    group, CentralExtension.mk_mul_mk, ← mul_assoc, ← CentralExtension.central_mul_comm]
  simp only [mul_assoc]

theorem inducedMatrix_mul
    (hU : ∀ g ∈ A.stabiliser B, ∀ l ∈ A.stabiliser B,
      (U g : Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ) * U l =
        ((α.α g l : ℂˣ) : ℂ) • (U (g * l) : Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ))
    (hact : ∀ g t, ι (act g t) = A.perm g (ι t)) (hι : Function.Injective ι)
    (hs : ∀ t, A.perm (s t) (ι t) = B) (g l : G) :
    inducedMatrix α U act s g * inducedMatrix α U act s l =
      ((α.α g l : ℂˣ) : ℂ) • inducedMatrix α U act s (g * l) := by
  have hmul : ∀ t, act (g * l) t = act g (act l t) := fun t => hι (by
    rw [hact, hact, hact, A.perm_mul])
  ext ⟨t'', y''⟩ ⟨t, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (act l t)]
  · simp only [inducedMatrix, Matrix.smul_apply, smul_eq_mul, ite_true]
    rw [hmul]
    split_ifs with h
    · subst h
      rw [← Matrix.mul_apply,
        extensionRep_mul A U hU (inducedElement_mem A ι act s hact hs g (act l t))
        (inducedElement_mem A ι act s hact hs l t), inducedElement_mul, extensionRep_central_mul,
        Matrix.smul_apply, smul_eq_mul]
    · simp
  · intro t' _ ht'
    refine Finset.sum_eq_zero fun y' _ => ?_
    simp only [inducedMatrix]
    rw [ite_eq_right (Ne.symm ht'), mul_zero]
  · simp

omit [Fintype F] in
theorem inducedMatrix_one
    (hU : ∀ g ∈ A.stabiliser B, ∀ l ∈ A.stabiliser B,
      (U g : Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ) * U l =
        ((α.α g l : ℂˣ) : ℂ) • (U (g * l) : Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ))
    (hact : ∀ t, act 1 t = t) : inducedMatrix α U act s 1 = 1 := by
  ext ⟨t', y'⟩ ⟨t, y⟩
  simp only [inducedMatrix, hact]
  have hw : inducedElement α s 1 t t = 1 := by
    unfold inducedElement
    rw [show (⟨1, 1⟩ : CentralExtension α) = 1 from rfl, mul_one, mul_inv_cancel]
  by_cases h : t = t'
  · subst h
    rw [ite_eq_left rfl, hw, extensionRep, CentralExtension.one_scalar,
      CentralExtension.one_element,
      units_one_of_mul A U hU, Units.val_one, one_smul, Units.val_one]
    by_cases hy : y' = y
    · subst hy
      simp
    · rw [Matrix.one_apply_ne hy, Matrix.one_apply_ne (fun h => hy (Prod.ext_iff.1 h).2)]
  · rw [ite_eq_right h, Matrix.one_apply_ne (fun h' => h (Prod.ext_iff.1 h').1.symm)]

variable (u : G → Matrix (BlockIndex d m) (BlockIndex d m) ℂ)
  (J₀ : Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin (m B)) ℂ)

noncomputable def inducedIntertwiner :
    Matrix (F × (Fin (d B) × Fin K)) (BlockIndex d m) ℂ :=
  fun r ω => if ω.1 = ι r.1 then (J₀ * (u (s r.1)).submatrix (blockEmbedding m B) id) r.2 ω
    else 0

omit [Group G] [Fintype F] [DecidableEq F] in
theorem inducedIntertwiner_support (r : F × (Fin (d B) × Fin K)) (ω : BlockIndex d m)
    (h : inducedIntertwiner ι s u J₀ r ω ≠ 0) : ω.1 = ι r.1 := by
  unfold inducedIntertwiner at h
  by_contra hne
  rw [ite_eq_right hne] at h
  exact h rfl

omit [Group G] [Fintype F] [DecidableEq F] in
theorem inducedIntertwiner_block (t : F) :
    (inducedIntertwiner ι s u J₀).submatrix (fun y => (t, y)) (blockEmbedding m (ι t)) =
      J₀ * (u (s t)).submatrix (blockEmbedding m B) (blockEmbedding m (ι t)) := by
  ext y c
  simp only [inducedIntertwiner, submatrix_apply, blockEmbedding, ite_true]
  simp only [Matrix.mul_apply, submatrix_apply, id]
  rfl

include A in
omit A in
theorem inducedMatrix_mul_intertwiner_block (hι : Function.Injective ι) (g : G) (t : F) :
    (inducedMatrix α U act s g * inducedIntertwiner ι s u J₀).submatrix (fun y => (act g t, y))
      (blockEmbedding m (ι t)) =
      extensionRep α U (inducedElement α s g (act g t) t) *
        (J₀ * (u (s t)).submatrix (blockEmbedding m B) (blockEmbedding m (ι t))) := by
  rw [← inducedIntertwiner_block ι s u J₀ t]
  ext y c
  simp only [submatrix_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
  · simp only [inducedMatrix, ite_true]
  · intro t' _ ht'
    refine Finset.sum_eq_zero fun y' _ => ?_
    have : inducedIntertwiner ι s u J₀ (t', y') (blockEmbedding m (ι t) c) = 0 := by
      by_contra h0
      exact ht' (hι (inducedIntertwiner_support ι s u J₀ _ _ h0).symm)
    rw [this, mul_zero]
  · simp

include A in
omit [Fintype F] [DecidableEq F] in
theorem intertwiner_mul_block (hact : ∀ g t, ι (act g t) = A.perm g (ι t))
    (hu1 : ∀ g b, u g * standardAction m b = standardAction m (A.ψ g b) * u g) (g : G) (t : F) :
    (inducedIntertwiner ι s u J₀ * u g).submatrix (fun y => (act g t, y))
      (blockEmbedding m (ι t)) =
      J₀ * (u (s (act g t)) * u g).submatrix (blockEmbedding m B) (blockEmbedding m (ι t)) := by
  ext y c
  simp only [submatrix_apply, Matrix.mul_apply]
  have key : ∀ ω, inducedIntertwiner ι s u J₀ (act g t, y) ω * u g ω (blockEmbedding m (ι t) c) =
      (∑ z, J₀ y z * u (s (act g t)) (blockEmbedding m B z) ω) *
        u g ω (blockEmbedding m (ι t) c) := by
    intro ω
    simp only [inducedIntertwiner]
    split_ifs with h
    · simp only [Matrix.mul_apply, submatrix_apply, id]
    · have h0 : u g ω (blockEmbedding m (ι t) c) = 0 := by
        by_contra h0
        have := extensionFamily_support A u hu1 (⟨1, g⟩ : CentralExtension α) ω
          (blockEmbedding m (ι t) c) (by rw [extensionFamily_mk]; exact h0)
        exact h (this.trans (hact g t).symm)
      rw [h0, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun ω _ => key ω]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem rank_inducedError_le
    (hact : ∀ g t, ι (act g t) = A.perm g (ι t)) (hι : Function.Injective ι)
    (hs : ∀ t, A.perm (s t) (ι t) = B)
    (hu1 : ∀ g b, u g * standardAction m b = standardAction m (A.ψ g b) * u g) (p q g : G)
    (t : F) :
    ((inducedMatrix α U act s g * inducedIntertwiner ι s u J₀ -
      inducedIntertwiner ι s u J₀ * u g).submatrix (fun y => (act g t, y))
        (blockEmbedding m (ι t))).rank ≤
      ((U (inducedElement α s g (act g t) t).element :
          Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ) * J₀ -
        J₀ * localFamily α u B p q (inducedElement α s g (act g t) t).element).rank +
      blockDefect (α := α) u ((p * q)⁻¹ * (s (act g t) * g * (s t)⁻¹)) (s t) (ι t) +
      blockDefect (α := α) u q ((p * q)⁻¹ * (s (act g t) * g * (s t)⁻¹) * s t) (ι t) +
      blockDefect (α := α) u p (p⁻¹ * (s (act g t) * g)) (ι t) +
      blockDefect (α := α) u (s (act g t)) g (ι t) := by
  set w := inducedElement α s g (act g t) t with hw
  set Y := (u (s t)).submatrix (blockEmbedding m B) (blockEmbedding m (ι t)) with hY
  set Z := (u (s (act g t)) * u g).submatrix (blockEmbedding m B) (blockEmbedding m (ι t)) with hZ
  set eR := extensionRep α U w with heR
  set eL := (pathFamily α u p q w).submatrix (blockEmbedding m B) (blockEmbedding m B) with heL
  have hsplit : ∀ X X' : Matrix (F × (Fin (d B) × Fin K)) (BlockIndex d m) ℂ,
      (X - X').submatrix (fun y => (act g t, y)) (blockEmbedding m (ι t)) =
        X.submatrix (fun y => (act g t, y)) (blockEmbedding m (ι t)) -
          X'.submatrix (fun y => (act g t, y)) (blockEmbedding m (ι t)) := fun _ _ => rfl
  rw [hsplit, inducedMatrix_mul_intertwiner_block U ι act s u J₀ hι,
    intertwiner_mul_block A ι act s u J₀ hact hu1, ← hY, ← hZ, ← heR]
  have e : eR * (J₀ * Y) - J₀ * Z = (eR * J₀ - J₀ * eL) * Y + J₀ * (eL * Y - Z) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hwe : (pathFamily α u p q w) =
      ((w.scalar : ℂˣ) : ℂ) • pathFamily α u p q ⟨1, w.element⟩ := by
    conv_lhs => rw [CentralExtension.eq_central_mul α w]
    exact pathFamily_central_mul u p q _ _
  have h1 : ((eR * J₀ - J₀ * eL) * Y).rank ≤
      ((U w.element : Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ) * J₀ -
        J₀ * localFamily α u B p q w.element).rank := by
    refine (Matrix.rank_mul_le_left _ _).trans (le_of_eq ?_)
    have : eR * J₀ - J₀ * eL = ((w.scalar : ℂˣ) : ℂ) •
        ((U w.element : Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ) * J₀ -
          J₀ * localFamily α u B p q w.element) := by
      rw [heR, heL, hwe, extensionRep, smul_sub, Matrix.smul_mul]
      congr 1
      rw [← Matrix.mul_smul]
      rfl
    rw [this, rank_smul_of_ne_zero _ (Units.ne_zero _)]
  have hsupp : ∀ ω c, u (s t) ω (blockEmbedding m (ι t) c) ≠ 0 → ω.1 = B := by
    intro ω c h
    have := extensionFamily_support A u hu1 (⟨1, s t⟩ : CentralExtension α) ω
      (blockEmbedding m (ι t) c) (by rw [extensionFamily_mk]; exact h)
    rw [this]
    exact hs t
  have heLY : eL * Y = (pathFamily α u p q w * u (s t)).submatrix (blockEmbedding m B)
      (blockEmbedding m (ι t)) :=
    (submatrix_mul_of_support _ _ _ _ B hsupp).symm
  set p' : CentralExtension α := ⟨1, p⟩
  set q' : CentralExtension α := ⟨1, q⟩
  set s' : CentralExtension α := ⟨1, s t⟩
  set s'' : CentralExtension α := ⟨1, s (act g t)⟩
  set g' : CentralExtension α := ⟨1, g⟩
  set a := (p' * q')⁻¹ * w with ha
  set E := extensionFamily α u with hE
  have hgrp : p' * (q' * (a * s')) = s'' * g' := by
    simp only [ha, hw, p', q', s', s'', g', inducedElement]
    group
  have e2 : pathFamily α u p q w * u (s t) - u (s (act g t)) * u g =
      E p' * E q' * (E a * E s' - E (a * s')) + E p' * (E q' * E (a * s') - E (q' * (a * s'))) +
        (E p' * E (q' * (a * s')) - E (p' * (q' * (a * s')))) - (E s'' * E g' - E (s'' * g')) := by
    rw [hgrp, ← extensionFamily_mk u (s t), ← extensionFamily_mk u (s (act g t)),
      ← extensionFamily_mk u g, pathFamily]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have h2 : (eL * Y - Z).rank ≤
      blockDefect (α := α) u ((p * q)⁻¹ * (s (act g t) * g * (s t)⁻¹)) (s t) (ι t) +
      blockDefect (α := α) u q ((p * q)⁻¹ * (s (act g t) * g * (s t)⁻¹) * s t) (ι t) +
      blockDefect (α := α) u p (p⁻¹ * (s (act g t) * g)) (ι t) +
      blockDefect (α := α) u (s (act g t)) g (ι t) := by
    rw [heLY, hZ, show ∀ X X' : Matrix (BlockIndex d m) (BlockIndex d m) ℂ,
        X.submatrix (blockEmbedding m B) (blockEmbedding m (ι t)) -
          X'.submatrix (blockEmbedding m B) (blockEmbedding m (ι t)) =
        ((X - X').submatrix id (blockEmbedding m (ι t))).submatrix (blockEmbedding m B) id from
      fun _ _ => rfl, e2]
    refine (Matrix.rank_submatrix_le _ _ _).trans ?_
    rw [show ∀ X1 X2 X3 X4 : Matrix (BlockIndex d m) (BlockIndex d m) ℂ,
        (X1 + X2 + X3 - X4).submatrix id (blockEmbedding m (ι t)) =
          X1.submatrix id (blockEmbedding m (ι t)) + X2.submatrix id (blockEmbedding m (ι t)) +
            X3.submatrix id (blockEmbedding m (ι t)) - X4.submatrix id (blockEmbedding m (ι t))
        from fun _ _ _ _ => rfl]
    have b1 := (rank_mul_submatrix_le (E p' * E q') _ _).trans
      (rank_extensionFamily_defect_le' u a s' (ι t))
    have b2 := (rank_mul_submatrix_le (E p') _ _).trans
      (rank_extensionFamily_defect_le' u q' (a * s') (ι t))
    have b3 := rank_extensionFamily_defect_le' u p' (q' * (a * s')) (ι t)
    have b4 := rank_extensionFamily_defect_le' u s'' g' (ι t)
    have e3 : (q' * (a * s')).element = p⁻¹ * (s (act g t) * g) := by
      rw [ha, hw]
      show q * ((p * q)⁻¹ * (s (act g t) * g * (s t)⁻¹) * s t) = p⁻¹ * (s (act g t) * g)
      group
    rw [e3] at b3
    calc _ ≤ _ := rank_sub_le _ _
      _ ≤ _ := Nat.add_le_add_right ((rank_add_le _ _).trans (Nat.add_le_add_right
          (rank_add_le _ _) _)) _
      _ ≤ _ := by
          refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add b1 b2) b3) b4
  calc _ = ((eR * J₀ - J₀ * eL) * Y + J₀ * (eL * Y - Z)).rank := by rw [e]
    _ ≤ ((eR * J₀ - J₀ * eL) * Y).rank + (J₀ * (eL * Y - Z)).rank := rank_add_le _ _
    _ ≤ _ := by
        have h3 := Matrix.rank_mul_le_right J₀ (eL * Y - Z)
        omega

end Induction

end B0163
