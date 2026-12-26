module

public import B0138.Matrix.Schur

@[expose] public section

namespace B0138

open Matrix Polynomial Finset

variable {F : Type*} [Field F]

theorem natDegree_C_add_X_mul_C_le (a b : F) : (C a + X * C b).natDegree ≤ 1 := by
  rw [add_comm, mul_comm]
  exact natDegree_linear_le

theorem rank_sub_mul_mul_card_le {ι m' n' : Type*} [Fintype ι] [DecidableEq ι] [Fintype m']
    [DecidableEq m'] [Fintype n'] [DecidableEq n'] (A₁ : Matrix ι ι F) (B₁ : Matrix ι n' F)
    (C₀ C₁ : Matrix m' ι F) (D₁ : Matrix m' n' F) (Δ : Finset F) (h0 : (0 : F) ∈ Δ)
    (hrank : ∀ ξ ∈ Δ, (fromBlocks (1 + ξ • A₁) (ξ • B₁) (C₀ + ξ • C₁) (ξ • D₁)).rank ≤
      Fintype.card ι) :
    (D₁ - C₀ * B₁).rank * (Δ.card - 1) ≤ Fintype.card ι := by
  classical
  set g := algebraMap F[X] (RatFunc F)
  have hg : Function.Injective g := IsFractionRing.injective F[X] (RatFunc F)
  set A : Matrix ι ι F[X] := 1 + (X : F[X]) • A₁.map C with hAdef
  set B : Matrix ι n' F[X] := (X : F[X]) • B₁.map C with hBdef
  set Cm : Matrix m' ι F[X] := C₀.map C + (X : F[X]) • C₁.map C with hCdef
  set D : Matrix m' n' F[X] := (X : F[X]) • D₁.map C with hDdef
  set L := fromBlocks A B Cm D with hL
  have hev : ∀ ξ : F, L.map (eval ξ) =
      fromBlocks (1 + ξ • A₁) (ξ • B₁) (C₀ + ξ • C₁) (ξ • D₁) := by
    intro ξ
    ext (i | i) (j | j) <;> simp [L, A, B, Cm, D, Matrix.one_apply, apply_ite (eval ξ)] <;>
      ring
  have hdeg : ∀ i j, (L i j).natDegree ≤ 1 := by
    rintro (i | i) (j | j)
    · have h : L (Sum.inl i) (Sum.inl j) = C (if i = j then 1 else 0) + X * C (A₁ i j) := by
        simp [L, A, Matrix.one_apply, apply_ite C]
      rw [h]
      exact natDegree_C_add_X_mul_C_le _ _
    · have h : L (Sum.inl i) (Sum.inr j) = C 0 + X * C (B₁ i j) := by simp [L, B]
      rw [h]
      exact natDegree_C_add_X_mul_C_le _ _
    · have h : L (Sum.inr i) (Sum.inl j) = C (C₀ i j) + X * C (C₁ i j) := by simp [L, Cm]
      rw [h]
      exact natDegree_C_add_X_mul_C_le _ _
    · have h : L (Sum.inr i) (Sum.inr j) = C 0 + X * C (D₁ i j) := by simp [L, D]
      rw [h]
      exact natDegree_C_add_X_mul_C_le _ _
  have hrk := rank_mul_card_le L Δ hdeg fun a ha => by rw [hev a]; exact hrank a ha
  have hA0 : A.map (evalRingHom (0 : F)) = 1 := by
    ext i j
    simp [A, Matrix.one_apply, apply_ite (eval (0 : F))]
  have hdet0 : eval 0 A.det = 1 := by
    have h := det_map (evalRingHom (0 : F)) A
    rw [hA0, det_one] at h
    simpa using h.symm
  have hdetA : A.det ≠ 0 := fun h => by simp [h] at hdet0
  have hschur := card_add_rank_le_rank_fromBlocks_polynomial hdetA B Cm D
  set Y : Matrix m' n' F[X] := A.det • D₁.map C - Cm * A.adjugate * B₁.map C with hYdef
  have hXY : A.det • D - Cm * A.adjugate * B = (X : F[X]) • Y := by
    rw [hYdef, hDdef, hBdef, Matrix.mul_smul, smul_sub, smul_comm A.det (X : F[X])]
  have hXYg : ((X : F[X]) • Y).map g = g X • Y.map g := by
    ext i j
    simp
  have hXg : g X ≠ 0 := (map_ne_zero_iff g hg).2 X_ne_zero
  rw [hXY, hXYg, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hXg)]
    at hschur
  have hY0 : Y.map (evalRingHom (0 : F)) = D₁ - C₀ * B₁ := by
    have hadj : A.adjugate.map (evalRingHom (0 : F)) = 1 := by
      have h := RingHom.map_adjugate (evalRingHom (0 : F)) A
      have h' : A.adjugate.map (evalRingHom (0 : F)) =
          (A.map (evalRingHom (0 : F))).adjugate := h
      rw [h', hA0, adjugate_one]
    have hC : Cm.map (evalRingHom (0 : F)) = C₀ := by
      ext i j
      simp [Cm]
    have hB : (B₁.map C).map (evalRingHom (0 : F)) = B₁ := by
      ext i j
      simp
    have hD : (A.det • D₁.map C).map (evalRingHom (0 : F)) = D₁ := by
      ext i j
      simp [hdet0]
    rw [hYdef, Matrix.map_sub _ (map_sub (evalRingHom (0 : F))), Matrix.map_mul, Matrix.map_mul,
      hadj, hC, hB, hD, Matrix.mul_one]
  have hρ : (D₁ - C₀ * B₁).rank ≤ (Y.map g).rank := by
    rw [← hY0]
    exact rank_map_le_rank_map (evalRingHom (0 : F)) hg Y
  have hδ : 1 ≤ Δ.card := card_pos.2 ⟨0, h0⟩
  obtain ⟨e, he⟩ : ∃ e, Δ.card = e + 1 := ⟨Δ.card - 1, by omega⟩
  rw [he] at hrk
  rw [he, Nat.add_sub_cancel]
  set γ := (L.map g).rank
  set ρ := (D₁ - C₀ * B₁).rank
  set ℓ := Fintype.card ι
  have h1 : (ℓ + ρ) * e ≤ γ * e := Nat.mul_le_mul_right e (by omega)
  nlinarith

end B0138
