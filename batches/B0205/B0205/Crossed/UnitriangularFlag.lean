module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public noncomputable section

namespace B0205

open Matrix

def IsUpperUnitriangular {n : ℕ} {S : Type*} [Zero S] [One S] (M : Matrix (Fin n) (Fin n) S) :
    Prop :=
  (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0

section Field

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

def columnReplace (v : ι → F) (r : ι) : Matrix ι ι F :=
  fun i j => if j = r then v i else if i = j then 1 else 0

def columnReplaceInv (v : ι → F) (r : ι) : Matrix ι ι F :=
  fun i j => if j = r then (if i = r then (v r)⁻¹ else -(v i * (v r)⁻¹)) else
    if i = j then 1 else 0

theorem sum_columnReplace_mul (v : ι → F) (r : ι) (f : ι → F) (i : ι) :
    ∑ k, columnReplace v r i k * f k = v i * f r + if i = r then 0 else f i := by
  by_cases hi : i = r
  · subst hi
    simp only [↓reduceIte, add_zero]
    rw [Finset.sum_eq_single i]
    · simp [columnReplace]
    · intro k _ hk
      simp [columnReplace, hk, Ne.symm hk]
    · simp
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_add r i (Ne.symm hi)]
    · simp [columnReplace, hi]
    · intro k _ hk
      simp [columnReplace, hk.1, Ne.symm hk.2]
    · simp
    · simp

theorem columnReplace_mul (v : ι → F) (r : ι) (hr : v r ≠ 0) :
    columnReplace v r * columnReplaceInv v r = 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_columnReplace_mul, Matrix.one_apply]
  by_cases hj : j = r
  · subst hj
    by_cases hi : i = j
    · subst hi
      simp [columnReplaceInv, hr]
    · simp [columnReplaceInv, hi]
  · by_cases hi : i = r
    · subst hi
      simp [columnReplaceInv, hj, Ne.symm hj]
    · simp [columnReplaceInv, hj, hi, Ne.symm hj]

theorem columnReplaceInv_mul (v : ι → F) (r : ι) (hr : v r ≠ 0) :
    columnReplaceInv v r * columnReplace v r = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl ι)).mp (columnReplace_mul v r hr)

omit [Fintype ι] in
theorem columnReplace_col (v : ι → F) (r i : ι) : columnReplace v r i r = v i := by
  simp [columnReplace]

end Field

section Flag

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Group K]

abbrev matrixAction {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : K →* Matrix ι ι (ZMod p)) :
    MulAction K (ι → ZMod p) where
  smul k v := ρ k *ᵥ v
  one_smul v := by
    change ρ 1 *ᵥ v = v
    rw [map_one, one_mulVec]
  mul_smul k l v := by
    change ρ (k * l) *ᵥ v = ρ k *ᵥ (ρ l *ᵥ v)
    rw [map_mul, mulVec_mulVec]

theorem exists_fixed_vector (hK : IsPGroup p K) {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (ρ : K →* Matrix ι ι (ZMod p)) :
    ∃ v : ι → ZMod p, v ≠ 0 ∧ ∀ k, ρ k *ᵥ v = v := by
  let := matrixAction ρ
  have hd : p ∣ Nat.card (ι → ZMod p) := by
    rw [Nat.card_fun, Nat.card_zmod]
    exact dvd_pow_self p Nat.card_pos.ne'
  have h0 : (0 : ι → ZMod p) ∈ MulAction.fixedPoints K (ι → ZMod p) := fun k =>
    show ρ k *ᵥ 0 = 0 from mulVec_zero _
  obtain ⟨v, hv, hne⟩ := hK.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ hd h0
  exact ⟨v, Ne.symm hne, fun k => hv k⟩

def restrictMatrix {ι : Type*} (r : ι) (M : Matrix ι ι (ZMod p)) :
    Matrix {i // i ≠ r} {i // i ≠ r} (ZMod p) :=
  fun i j => M i j

theorem restrictMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι)
    (M N : Matrix ι ι (ZMod p)) (hM : ∀ i, i ≠ r → M i r = 0) :
    restrictMatrix r (M * N) = restrictMatrix r M * restrictMatrix r N := by
  ext i j
  simp only [restrictMatrix]
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ r, hM i i.2,
    zero_mul, zero_add]
  rfl

def conjugateRestrict {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : K →* Matrix ι ι (ZMod p))
    (Z W : Matrix ι ι (ZMod p)) (r : ι) (hWZ : W * Z = 1) (hZW : Z * W = 1)
    (hfix : ∀ k i, i ≠ r → (W * ρ k * Z) i r = 0) :
    K →* Matrix {i // i ≠ r} {i // i ≠ r} (ZMod p) where
  toFun k := restrictMatrix r (W * ρ k * Z)
  map_one' := by
    rw [map_one, Matrix.mul_one, hWZ]
    ext i j
    simp [restrictMatrix, Matrix.one_apply, Subtype.ext_iff]
  map_mul' k l := by
    rw [← restrictMatrix_mul r _ _ (hfix k)]
    congr 1
    rw [map_mul]
    calc W * (ρ k * ρ l) * Z = W * ρ k * (Z * W) * ρ l * Z := by
          rw [hZW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = W * ρ k * Z * (W * ρ l * Z) := by simp only [Matrix.mul_assoc]

theorem exists_unitriangular (hK : IsPGroup p K) : ∀ (n : ℕ) (ι : Type*) [Fintype ι]
    [DecidableEq ι] (ρ : K →* Matrix ι ι (ZMod p)), Fintype.card ι = n →
    ∃ (Z : Matrix ι (Fin n) (ZMod p)) (W : Matrix (Fin n) ι (ZMod p)),
      ∀ k, IsUpperUnitriangular (W * ρ k * Z) := by
  intro n
  induction n with
  | zero =>
    intro ι _ _ ρ _
    exact ⟨0, 0, fun k => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ n ih =>
    intro ι _ _ ρ hc
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hv, hfix⟩ := exists_fixed_vector hK ρ
    obtain ⟨r, hr⟩ : ∃ r, v r ≠ 0 := by
      by_contra h
      exact hv (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    set Z₀ := columnReplace v r
    set W₀ := columnReplaceInv v r
    have hWZ : W₀ * Z₀ = 1 := columnReplaceInv_mul v r hr
    have hZW : Z₀ * W₀ = 1 := columnReplace_mul v r hr
    have hv' : Z₀ *ᵥ Pi.single r 1 = v := by
      funext i
      rw [mulVec_single_one]
      exact columnReplace_col v r i
    have hcol : ∀ k i, (W₀ * ρ k * Z₀) i r = if i = r then 1 else 0 := by
      intro k i
      have h1 : (W₀ * ρ k * Z₀) *ᵥ Pi.single r 1 = Pi.single r 1 := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, hv', hfix, ← hv', mulVec_mulVec, hWZ,
          one_mulVec]
      have h2 := congrFun h1 i
      rw [mulVec_single_one] at h2
      rw [show (W₀ * ρ k * Z₀) i r = ((W₀ * ρ k * Z₀).col r) i from rfl, h2]
      simp [Pi.single_apply]
    have hfix' : ∀ k i, i ≠ r → (W₀ * ρ k * Z₀) i r = 0 := fun k i hi => by
      simp [hcol, hi]
    set ρ' := conjugateRestrict ρ Z₀ W₀ r hWZ hZW hfix'
    have hc' : Fintype.card {i // i ≠ r} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    obtain ⟨Z', W', hZW'⟩ := ih {i // i ≠ r} ρ' hc'
    let B : Matrix ι (Fin (n + 1)) (ZMod p) := fun i l =>
      Fin.cases (if i = r then 1 else 0) (fun l' => if h : i = r then 0 else Z' ⟨i, h⟩ l') l
    let C : Matrix (Fin (n + 1)) ι (ZMod p) := fun l i =>
      Fin.cases (if i = r then 1 else 0) (fun l' => if h : i = r then 0 else W' l' ⟨i, h⟩) l
    refine ⟨Z₀ * B, C * W₀, fun k => ?_⟩
    have he : C * W₀ * ρ k * (Z₀ * B) = C * (W₀ * ρ k * Z₀) * B := by
      simp only [Matrix.mul_assoc]
    rw [he]
    have hBr0 : B r 0 = 1 := by simp [B]
    have hBi0 : ∀ i : {i // i ≠ r}, B i 0 = 0 := fun i => by simp [B, i.2]
    have hBrs : ∀ l', B r (Fin.succ l') = 0 := fun l' => by simp [B]
    have hBis : ∀ (i : {i // i ≠ r}) l', B i (Fin.succ l') = Z' i l' := fun i l' => by
      simp [B, i.2]
    have hC0r : C 0 r = 1 := by simp [C]
    have hC0i : ∀ i : {i // i ≠ r}, C 0 i = 0 := fun i => by simp [C, i.2]
    have hCsr : ∀ l, C (Fin.succ l) r = 0 := fun l => by simp [C]
    have hCsi : ∀ l (i : {i // i ≠ r}), C (Fin.succ l) i = W' l i := fun l i => by
      simp [C, i.2]
    have hN : ∀ i : {i // i ≠ r}, (W₀ * ρ k * Z₀) i r = 0 := fun i => hfix' k i i.2
    have hCN0 : ∀ j, (C * (W₀ * ρ k * Z₀)) 0 j = (W₀ * ρ k * Z₀) r j := by
      intro j
      rw [Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ r, hC0r, one_mul]
      simp only [hC0i, zero_mul, Finset.sum_const_zero, add_zero]
    have hCNs : ∀ l j, (C * (W₀ * ρ k * Z₀)) (Fin.succ l) j =
        ∑ i : {i // i ≠ r}, W' l i * (W₀ * ρ k * Z₀) i j := by
      intro l j
      rw [Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ r, hCsr, zero_mul, zero_add]
      simp only [hCsi]
    have hB0 : ∀ a, (C * (W₀ * ρ k * Z₀) * B) a 0 = (C * (W₀ * ρ k * Z₀)) a r := by
      intro a
      rw [Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ r, hBr0, mul_one]
      simp only [hBi0, mul_zero, Finset.sum_const_zero, add_zero]
    have hBs : ∀ a l', (C * (W₀ * ρ k * Z₀) * B) a (Fin.succ l') =
        ∑ j : {i // i ≠ r}, (C * (W₀ * ρ k * Z₀)) a j * Z' j l' := by
      intro a l'
      rw [Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ r, hBrs, mul_zero, zero_add]
      simp only [hBis]
    have hss : ∀ l l', (C * (W₀ * ρ k * Z₀) * B) (Fin.succ l) (Fin.succ l') =
        (W' * ρ' k * Z') l l' := by
      intro l l'
      rw [hBs, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hCNs, Matrix.mul_apply]
      rfl
    have hs0 : ∀ l : Fin n, (C * (W₀ * ρ k * Z₀) * B) (Fin.succ l) 0 = 0 := by
      intro l
      rw [hB0, hCNs]
      exact Finset.sum_eq_zero fun i _ => by rw [hN i, mul_zero]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · induction i using Fin.cases with
      | zero => rw [hB0, hCN0, hcol]; simp
      | succ l =>
        rw [hss]
        exact (hZW' k).1 l
    · induction i using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero j)
      | succ l =>
        induction j using Fin.cases with
        | zero => exact hs0 l
        | succ l' =>
          rw [hss]
          exact (hZW' k).2 l l' (Fin.succ_lt_succ_iff.mp hij)

end Flag

end B0205
