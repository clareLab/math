module

public import B0138.Matrix.OneParameter
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace B0138

open Matrix Polynomial Finset

variable {F : Type*} [Field F]

theorem rank_add_le {R : Type*} [Field R] {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n R) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  calc Module.finrank R (LinearMap.range (A.mulVecLin + B.mulVecLin)) ≤
        Module.finrank R (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin :
          Submodule R (m → R)) := Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

theorem rank_sub_le {R : Type*} [Field R] {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n R) : (A - B).rank ≤ A.rank + B.rank := by
  have h : A - B = A + (-1 : R) • B := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h]
  refine (rank_add_le _ _).trans ?_
  rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num))]

theorem natDegree_quadratic_C_le (a b c : F) : (C a + X * C b + X ^ 2 * C c).natDegree ≤ 2 := by
  rw [show C a + X * C b + X ^ 2 * C c = C c * X ^ 2 + C b * X + C a by ring]
  exact natDegree_quadratic_le

theorem rank_schur_mul_card_sub_le [Fintype F] {ι m' n' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n'] {A : Matrix ι ι F[X]}
    (B : Matrix ι n' F[X]) (Cm : Matrix m' ι F[X]) (D : Matrix m' n' F[X]) {α : ℕ}
    (hA : eval 0 A.det = 1) (hdeg : ∀ i j, (fromBlocks A B Cm D i j).natDegree ≤ α)
    (hrank : ∀ a : F, ((fromBlocks A B Cm D).map (eval a)).rank ≤ Fintype.card ι) :
    ((A.det • D - Cm * A.adjugate * B).map (algebraMap F[X] (RatFunc F))).rank *
      (Fintype.card F - α) ≤ α * Fintype.card ι := by
  have hdetA : A.det ≠ 0 := fun h => by simp [h] at hA
  have hschur := card_add_rank_le_rank_fromBlocks_polynomial hdetA B Cm D
  have hrk := rank_mul_card_le (fromBlocks A B Cm D) univ hdeg fun a _ => hrank a
  rw [card_univ] at hrk
  by_cases h : α ≤ Fintype.card F
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
    rw [he] at hrk
    rw [he, Nat.add_sub_cancel_left]
    have h2 := Nat.mul_le_mul_right e hschur
    nlinarith
  · rw [Nat.sub_eq_zero_of_le (by omega), mul_zero]
    exact Nat.zero_le _

theorem map_smul_evalRingHom {m n : Type*} (c : F[X]) (M : Matrix m n F[X]) (a : F) :
    (c • M).map (evalRingHom a) = eval a c • M.map (evalRingHom a) :=
  Matrix.map_smul' _ _ _ fun _ _ => map_mul _ _ _

theorem map_smul_ringHom {R S : Type*} [CommRing R] [CommRing S] {m n : Type*} (f : R →+* S)
    (c : R) (M : Matrix m n R) : (c • M).map f = f c • M.map f :=
  Matrix.map_smul' _ _ _ fun _ _ => map_mul _ _ _

theorem map_C_map_evalRingHom {m n : Type*} (M : Matrix m n F) (a : F) :
    (M.map C).map (evalRingHom a) = M := by
  ext i j
  simp

theorem rank_two_parameter_mul_le [Fintype F] {ι m' n' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']
    (A₁ A₂ A₁₂ : Matrix ι ι F) (B₁ B₂ B₁₂ : Matrix ι n' F) (C₁ C₂ C₁₂ : Matrix m' ι F)
    (D₁ D₂ D₁₂ : Matrix m' n' F)
    (hrank : ∀ u v : F, (fromBlocks (1 + u • A₁ + v • A₂ + (u * v) • A₁₂)
      (u • B₁ + v • B₂ + (u * v) • B₁₂) (u • C₁ + v • C₂ + (u * v) • C₁₂)
      (u • D₁ + v • D₂ + (u * v) • D₁₂)).rank ≤ Fintype.card ι) :
    (D₁₂ - C₁ * B₂ - C₂ * B₁).rank * (Fintype.card F - 2) ≤ 4 * Fintype.card ι := by
  classical
  set g := algebraMap F[X] (RatFunc F) with hgdef
  have hg : Function.Injective g := IsFractionRing.injective F[X] (RatFunc F)
  set A1 : Matrix ι ι F[X] := 1 + (X : F[X]) • A₁.map C with hA1
  set A2 : Matrix ι ι F[X] := 1 + (X : F[X]) • A₂.map C with hA2
  set A3 : Matrix ι ι F[X] := 1 + (X : F[X]) • (A₁ + A₂).map C + (X ^ 2 : F[X]) • A₁₂.map C
    with hA3
  set Bs : Matrix ι n' F[X] := B₁.map C + B₂.map C + (X : F[X]) • B₁₂.map C with hBs
  set Cs : Matrix m' ι F[X] := C₁.map C + C₂.map C + (X : F[X]) • C₁₂.map C with hCs
  set Ds : Matrix m' n' F[X] := D₁.map C + D₂.map C + (X : F[X]) • D₁₂.map C with hDs
  have hA0 : ∀ M : Matrix ι ι F[X], M.map (evalRingHom (0 : F)) = 1 → eval 0 M.det = 1 :=
      fun M hM => by
    have h := det_map (evalRingHom (0 : F)) M
    rw [hM, det_one] at h
    simpa using h.symm
  have hA1e : A1.map (evalRingHom (0 : F)) = 1 := by
    ext i j
    simp [A1, Matrix.one_apply, apply_ite (eval (0 : F))]
  have hA2e : A2.map (evalRingHom (0 : F)) = 1 := by
    ext i j
    simp [A2, Matrix.one_apply, apply_ite (eval (0 : F))]
  have hA3e : A3.map (evalRingHom (0 : F)) = 1 := by
    ext i j
    simp [A3, Matrix.one_apply, apply_ite (eval (0 : F))]
  have h1 := rank_schur_mul_card_sub_le (A := A1) ((X : F[X]) • B₁.map C)
    ((X : F[X]) • C₁.map C) ((X : F[X]) • D₁.map C) (α := 1) (hA0 _ hA1e)
    (by
      rintro (i | i) (j | j)
      · have h : fromBlocks A1 ((X : F[X]) • B₁.map C) ((X : F[X]) • C₁.map C)
            ((X : F[X]) • D₁.map C) (Sum.inl i) (Sum.inl j) =
            C (if i = j then 1 else 0) + X * C (A₁ i j) := by
          simp [A1, Matrix.one_apply, apply_ite C]
        rw [h]
        exact natDegree_C_add_X_mul_C_le _ _
      · have h : fromBlocks A1 ((X : F[X]) • B₁.map C) ((X : F[X]) • C₁.map C)
            ((X : F[X]) • D₁.map C) (Sum.inl i) (Sum.inr j) = C 0 + X * C (B₁ i j) := by
          simp
        rw [h]
        exact natDegree_C_add_X_mul_C_le _ _
      · have h : fromBlocks A1 ((X : F[X]) • B₁.map C) ((X : F[X]) • C₁.map C)
            ((X : F[X]) • D₁.map C) (Sum.inr i) (Sum.inl j) = C 0 + X * C (C₁ i j) := by
          simp
        rw [h]
        exact natDegree_C_add_X_mul_C_le _ _
      · have h : fromBlocks A1 ((X : F[X]) • B₁.map C) ((X : F[X]) • C₁.map C)
            ((X : F[X]) • D₁.map C) (Sum.inr i) (Sum.inr j) = C 0 + X * C (D₁ i j) := by
          simp
        rw [h]
        exact natDegree_C_add_X_mul_C_le _ _)
    (fun a => by
      have h := hrank a 0
      have he : (fromBlocks A1 ((X : F[X]) • B₁.map C) ((X : F[X]) • C₁.map C)
          ((X : F[X]) • D₁.map C)).map (eval a) =
          fromBlocks (1 + a • A₁ + (0 : F) • A₂ + (a * 0) • A₁₂)
            (a • B₁ + (0 : F) • B₂ + (a * 0) • B₁₂) (a • C₁ + (0 : F) • C₂ + (a * 0) • C₁₂)
            (a • D₁ + (0 : F) • D₂ + (a * 0) • D₁₂) := by
        ext (i | i) (j | j) <;> simp [A1, Matrix.one_apply, apply_ite (eval a)] <;> ring
      rw [he]
      exact h)
  have h2 := rank_schur_mul_card_sub_le (A := A2) ((X : F[X]) • B₂.map C)
    ((X : F[X]) • C₂.map C) ((X : F[X]) • D₂.map C) (α := 1) (hA0 _ hA2e)
    (by
      rintro (i | i) (j | j)
      · have h : fromBlocks A2 ((X : F[X]) • B₂.map C) ((X : F[X]) • C₂.map C)
            ((X : F[X]) • D₂.map C) (Sum.inl i) (Sum.inl j) =
            C (if i = j then 1 else 0) + X * C (A₂ i j) := by
          simp [A2, Matrix.one_apply, apply_ite C]
        rw [h]
        exact natDegree_C_add_X_mul_C_le _ _
      · have h : fromBlocks A2 ((X : F[X]) • B₂.map C) ((X : F[X]) • C₂.map C)
            ((X : F[X]) • D₂.map C) (Sum.inl i) (Sum.inr j) = C 0 + X * C (B₂ i j) := by
          simp
        rw [h]
        exact natDegree_C_add_X_mul_C_le _ _
      · have h : fromBlocks A2 ((X : F[X]) • B₂.map C) ((X : F[X]) • C₂.map C)
            ((X : F[X]) • D₂.map C) (Sum.inr i) (Sum.inl j) = C 0 + X * C (C₂ i j) := by
          simp
        rw [h]
        exact natDegree_C_add_X_mul_C_le _ _
      · have h : fromBlocks A2 ((X : F[X]) • B₂.map C) ((X : F[X]) • C₂.map C)
            ((X : F[X]) • D₂.map C) (Sum.inr i) (Sum.inr j) = C 0 + X * C (D₂ i j) := by
          simp
        rw [h]
        exact natDegree_C_add_X_mul_C_le _ _)
    (fun a => by
      have h := hrank 0 a
      have he : (fromBlocks A2 ((X : F[X]) • B₂.map C) ((X : F[X]) • C₂.map C)
          ((X : F[X]) • D₂.map C)).map (eval a) =
          fromBlocks (1 + (0 : F) • A₁ + a • A₂ + (0 * a) • A₁₂)
            ((0 : F) • B₁ + a • B₂ + (0 * a) • B₁₂) ((0 : F) • C₁ + a • C₂ + (0 * a) • C₁₂)
            ((0 : F) • D₁ + a • D₂ + (0 * a) • D₁₂) := by
        ext (i | i) (j | j) <;> simp [A2, Matrix.one_apply, apply_ite (eval a)] <;> ring
      rw [he]
      exact h)
  have h3 := rank_schur_mul_card_sub_le (A := A3) ((X : F[X]) • Bs) ((X : F[X]) • Cs)
    ((X : F[X]) • Ds) (α := 2) (hA0 _ hA3e)
    (by
      rintro (i | i) (j | j)
      · have h : fromBlocks A3 ((X : F[X]) • Bs) ((X : F[X]) • Cs) ((X : F[X]) • Ds)
            (Sum.inl i) (Sum.inl j) =
            C (if i = j then 1 else 0) + X * C (A₁ i j + A₂ i j) + X ^ 2 * C (A₁₂ i j) := by
          simp [A3, Matrix.one_apply, apply_ite C]
        rw [h]
        exact natDegree_quadratic_C_le _ _ _
      · have h : fromBlocks A3 ((X : F[X]) • Bs) ((X : F[X]) • Cs) ((X : F[X]) • Ds)
            (Sum.inl i) (Sum.inr j) = C 0 + X * C (B₁ i j + B₂ i j) + X ^ 2 * C (B₁₂ i j) := by
          simp [Bs]
          ring
        rw [h]
        exact natDegree_quadratic_C_le _ _ _
      · have h : fromBlocks A3 ((X : F[X]) • Bs) ((X : F[X]) • Cs) ((X : F[X]) • Ds)
            (Sum.inr i) (Sum.inl j) = C 0 + X * C (C₁ i j + C₂ i j) + X ^ 2 * C (C₁₂ i j) := by
          simp [Cs]
          ring
        rw [h]
        exact natDegree_quadratic_C_le _ _ _
      · have h : fromBlocks A3 ((X : F[X]) • Bs) ((X : F[X]) • Cs) ((X : F[X]) • Ds)
            (Sum.inr i) (Sum.inr j) = C 0 + X * C (D₁ i j + D₂ i j) + X ^ 2 * C (D₁₂ i j) := by
          simp [Ds]
          ring
        rw [h]
        exact natDegree_quadratic_C_le _ _ _)
    (fun a => by
      have h := hrank a a
      have he : (fromBlocks A3 ((X : F[X]) • Bs) ((X : F[X]) • Cs)
          ((X : F[X]) • Ds)).map (eval a) =
          fromBlocks (1 + a • A₁ + a • A₂ + (a * a) • A₁₂)
            (a • B₁ + a • B₂ + (a * a) • B₁₂) (a • C₁ + a • C₂ + (a * a) • C₁₂)
            (a • D₁ + a • D₂ + (a * a) • D₁₂) := by
        ext (i | i) (j | j) <;> simp [A3, Bs, Cs, Ds, Matrix.one_apply, apply_ite (eval a)] <;>
          ring
      rw [he]
      exact h)
  set d1 := A1.det with hd1
  set d2 := A2.det with hd2
  set d3 := A3.det with hd3
  set R1 := d1 • ((X : F[X]) • D₁.map C) - ((X : F[X]) • C₁.map C) * A1.adjugate *
    ((X : F[X]) • B₁.map C) with hR1
  set R2 := d2 • ((X : F[X]) • D₂.map C) - ((X : F[X]) • C₂.map C) * A2.adjugate *
    ((X : F[X]) • B₂.map C) with hR2
  set R3 := d3 • ((X : F[X]) • Ds) - ((X : F[X]) • Cs) * A3.adjugate * ((X : F[X]) • Bs)
    with hR3
  set Y := (d1 * d2 * d3) • D₁₂.map C - (d1 * d2) • (Cs * A3.adjugate * Bs) +
    (d2 * d3) • (C₁.map C * A1.adjugate * B₁.map C) +
    (d1 * d3) • (C₂.map C * A2.adjugate * B₂.map C) with hY
  have hZ : (X ^ 2 : F[X]) • Y = (d1 * d2) • R3 - (d2 * d3) • R1 - (d1 * d3) • R2 := by
    simp only [hY, hR1, hR2, hR3, hDs, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
  have hdet : ∀ M : Matrix ι ι F[X], M.map (evalRingHom (0 : F)) = 1 → M.det ≠ 0 := fun M hM h => by
    have := hA0 M hM
    rw [h, eval_zero] at this
    exact zero_ne_one this
  have hnz : ∀ p : F[X], p ≠ 0 → g p ∈ nonZeroDivisors (RatFunc F) := fun p hp =>
    mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff g hg).2 hp)
  have hd1z := hdet A1 hA1e
  have hd2z := hdet A2 hA2e
  have hd3z := hdet A3 hA3e
  have hYrank : (Y.map g).rank ≤ (R3.map g).rank + (R1.map g).rank + (R2.map g).rank := by
    have hX2 : (X ^ 2 : F[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    rw [← rank_smul_of_mem_nonZeroDivisors (Y.map g) (hnz _ hX2), ← map_smul_ringHom, hZ,
      Matrix.map_sub _ (map_sub g), Matrix.map_sub _ (map_sub g), map_smul_ringHom,
      map_smul_ringHom, map_smul_ringHom]
    refine (rank_sub_le _ _).trans ?_
    refine (Nat.add_le_add_right (rank_sub_le _ _) _).trans ?_
    rw [rank_smul_of_mem_nonZeroDivisors _ (hnz _ (mul_ne_zero hd1z hd2z)),
      rank_smul_of_mem_nonZeroDivisors _ (hnz _ (mul_ne_zero hd2z hd3z)),
      rank_smul_of_mem_nonZeroDivisors _ (hnz _ (mul_ne_zero hd1z hd3z))]
  have hdet0 : ∀ M : Matrix ι ι F[X], M.map (evalRingHom (0 : F)) = 1 → eval 0 M.det = 1 := hA0
  have hadj : ∀ M : Matrix ι ι F[X], M.map (evalRingHom (0 : F)) = 1 →
      M.adjugate.map (evalRingHom (0 : F)) = 1 := fun M hM => by
    have h := RingHom.map_adjugate (evalRingHom (0 : F)) M
    have h' : M.adjugate.map (evalRingHom (0 : F)) =
        (M.map (evalRingHom (0 : F))).adjugate := h
    rw [h', hM, adjugate_one]
  have hY0 : Y.map (evalRingHom (0 : F)) = D₁₂ - C₁ * B₂ - C₂ * B₁ := by
    have hBs0 : Bs.map (evalRingHom (0 : F)) = B₁ + B₂ := by
      ext i j
      simp [Bs]
    have hCs0 : Cs.map (evalRingHom (0 : F)) = C₁ + C₂ := by
      ext i j
      simp [Cs]
    have he1 : eval 0 d1 = 1 := hdet0 A1 hA1e
    have he2 : eval 0 d2 = 1 := hdet0 A2 hA2e
    have he3 : eval 0 d3 = 1 := hdet0 A3 hA3e
    rw [hY, Matrix.map_add _ (map_add (evalRingHom (0 : F))),
      Matrix.map_add _ (map_add (evalRingHom (0 : F))),
      Matrix.map_sub _ (map_sub (evalRingHom (0 : F))), map_smul_evalRingHom,
      map_smul_evalRingHom,
      map_smul_evalRingHom, map_smul_evalRingHom, Matrix.map_mul, Matrix.map_mul,
      Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_C_map_evalRingHom,
      map_C_map_evalRingHom, map_C_map_evalRingHom, map_C_map_evalRingHom,
      map_C_map_evalRingHom,
      hBs0, hCs0, hadj A1 hA1e, hadj A2 hA2e, hadj A3 hA3e]
    simp only [eval_mul, he1, he2, he3, one_mul, one_smul, Matrix.mul_one]
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  have hρ : (D₁₂ - C₁ * B₂ - C₂ * B₁).rank ≤ (Y.map g).rank := by
    rw [← hY0]
    exact rank_map_le_rank_map (evalRingHom (0 : F)) hg Y
  set ρ1 := (R1.map g).rank
  set ρ2 := (R2.map g).rank
  set ρ3 := (R3.map g).rank
  set ℓ := Fintype.card ι
  set q := Fintype.card F
  have hq : q - 2 ≤ q - 1 := by omega
  calc (D₁₂ - C₁ * B₂ - C₂ * B₁).rank * (q - 2) ≤ (ρ3 + ρ1 + ρ2) * (q - 2) :=
        Nat.mul_le_mul_right _ (hρ.trans hYrank)
    _ = ρ3 * (q - 2) + ρ1 * (q - 2) + ρ2 * (q - 2) := by ring
    _ ≤ 2 * ℓ + 1 * ℓ + 1 * ℓ := by
        refine Nat.add_le_add (Nat.add_le_add h3 ?_) ?_
        · exact (Nat.mul_le_mul_left _ hq).trans h1
        · exact (Nat.mul_le_mul_left _ hq).trans h2
    _ = 4 * ℓ := by ring

end B0138
