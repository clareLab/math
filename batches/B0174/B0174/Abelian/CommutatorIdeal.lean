module

public import B0174.Abelian.Presentation
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Congruence.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

namespace B0174

open Matrix Module B0038 Statements

noncomputable section

variable {F : Type*} [Field F] {k : ℕ}

def commutatorIdeal (F : Type*) [Field F] (k : ℕ) : TwoSidedIdeal (FreeAlgebra F (Fin k)) :=
  TwoSidedIdeal.span {x | ∃ a b : Fin k, x = FreeAlgebra.ι F a * FreeAlgebra.ι F b -
    FreeAlgebra.ι F b * FreeAlgebra.ι F a}

theorem ι_comm_sub_mem (a : Fin k) (y : FreeAlgebra F (Fin k)) :
    FreeAlgebra.ι F a * y - y * FreeAlgebra.ι F a ∈ commutatorIdeal F k := by
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.commutes, sub_self]
    exact zero_mem _
  | grade1 b => exact TwoSidedIdeal.subset_span ⟨a, b, rfl⟩
  | mul y₁ y₂ h₁ h₂ =>
    have e : FreeAlgebra.ι F a * (y₁ * y₂) - y₁ * y₂ * FreeAlgebra.ι F a =
        (FreeAlgebra.ι F a * y₁ - y₁ * FreeAlgebra.ι F a) * y₂ +
          y₁ * (FreeAlgebra.ι F a * y₂ - y₂ * FreeAlgebra.ι F a) := by noncomm_ring
    rw [e]
    exact add_mem (TwoSidedIdeal.mul_mem_right _ _ _ h₁) (TwoSidedIdeal.mul_mem_left _ _ _ h₂)
  | add y₁ y₂ h₁ h₂ =>
    rw [show FreeAlgebra.ι F a * (y₁ + y₂) - (y₁ + y₂) * FreeAlgebra.ι F a =
      (FreeAlgebra.ι F a * y₁ - y₁ * FreeAlgebra.ι F a) +
        (FreeAlgebra.ι F a * y₂ - y₂ * FreeAlgebra.ι F a) by noncomm_ring]
    exact add_mem h₁ h₂

theorem comm_sub_mem (x y : FreeAlgebra F (Fin k)) : x * y - y * x ∈ commutatorIdeal F k := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.commutes, sub_self]
    exact zero_mem _
  | grade1 a => exact ι_comm_sub_mem a y
  | mul x₁ x₂ h₁ h₂ =>
    have e : x₁ * x₂ * y - y * (x₁ * x₂) = x₁ * (x₂ * y - y * x₂) + (x₁ * y - y * x₁) * x₂ := by
      noncomm_ring
    rw [e]
    exact add_mem (TwoSidedIdeal.mul_mem_left _ _ _ h₂) (TwoSidedIdeal.mul_mem_right _ _ _ h₁)
  | add x₁ x₂ h₁ h₂ =>
    rw [show (x₁ + x₂) * y - y * (x₁ + x₂) = (x₁ * y - y * x₁) + (x₂ * y - y * x₂) by
      noncomm_ring]
    exact add_mem h₁ h₂

theorem mem_commutatorIdeal_of_eq_zero (c : Fin k → F) (x : FreeAlgebra F (Fin k))
    (hx : FreeAlgebra.lift F (fun i => (MvPolynomial.X i - MvPolynomial.C (c i) :
      MvPolynomial (Fin k) F)) x = 0) : x ∈ commutatorIdeal F k := by
  set I := commutatorIdeal F k
  have hcomm : ∀ a b : I.ringCon.Quotient, a * b = b * a := by
    intro a b
    induction a using Quotient.inductionOn' with
    | h x =>
      induction b using Quotient.inductionOn' with
      | h y =>
        show ((x * y : FreeAlgebra F (Fin k)) : I.ringCon.Quotient) = ((y * x : _) : _)
        rw [RingCon.eq]
        have h := comm_sub_mem x y
        rw [TwoSidedIdeal.mem_iff] at h
        have h' := I.ringCon.add h (I.ringCon.refl (y * x))
        simpa using h'
  let instCR : CommRing I.ringCon.Quotient :=
    { (inferInstance : Ring I.ringCon.Quotient) with mul_comm := hcomm }
  let β : MvPolynomial (Fin k) F →ₐ[F] I.ringCon.Quotient :=
    MvPolynomial.aeval fun i => ((FreeAlgebra.ι F i : FreeAlgebra F (Fin k)) :
      I.ringCon.Quotient) + algebraMap F I.ringCon.Quotient (c i)
  have key : ∀ y : FreeAlgebra F (Fin k), β (FreeAlgebra.lift F (fun i =>
      (MvPolynomial.X i - MvPolynomial.C (c i) : MvPolynomial (Fin k) F)) y) =
        (y : I.ringCon.Quotient) := by
    intro y
    induction y using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, AlgHom.commutes]
      rfl
    | grade1 i =>
      rw [FreeAlgebra.lift_ι_apply, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      exact add_sub_cancel_right _ _
    | mul y₁ y₂ h₁ h₂ =>
      rw [map_mul, map_mul, h₁, h₂]
      rfl
    | add y₁ y₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂]
      rfl
  have h0 := key x
  rw [hx, map_zero] at h0
  rw [TwoSidedIdeal.mem_iff]
  exact (RingCon.eq _).mp h0.symm

theorem rank_lift_le_of_mem {x : FreeAlgebra F (Fin k)} (hx : x ∈ commutatorIdeal F k) :
    ∃ C : ℕ, ∀ (M : ℕ) (τ : Fin k → Matrix (Fin M) (Fin M) F) (c : ℕ),
      (∀ a b, (τ a * τ b - τ b * τ a).rank ≤ c) → (FreeAlgebra.lift F τ x).rank ≤ C * c := by
  induction hx using TwoSidedIdeal.span_induction with
  | mem x h =>
    obtain ⟨a, b, rfl⟩ := h
    refine ⟨1, fun M τ c hc => ?_⟩
    simpa using hc a b
  | zero => exact ⟨0, fun M τ c _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨C₁, h₁⟩ := hx
    obtain ⟨C₂, h₂⟩ := hy
    refine ⟨C₁ + C₂, fun M τ c hc => ?_⟩
    rw [map_add]
    refine (rank_add_le_add _ _).trans ?_
    have := h₁ M τ c hc
    have := h₂ M τ c hc
    rw [Nat.add_mul]
    omega
  | neg x _ hx =>
    obtain ⟨C, h⟩ := hx
    refine ⟨C, fun M τ c hc => ?_⟩
    rw [map_neg, show -(FreeAlgebra.lift F τ x) = 0 - FreeAlgebra.lift F τ x by rw [zero_sub],
      rank_sub_comm, sub_zero]
    exact h M τ c hc
  | left_absorb a x _ hx =>
    obtain ⟨C, h⟩ := hx
    exact ⟨C, fun M τ c hc => by
      rw [map_mul]
      exact (Matrix.rank_mul_le_right _ _).trans (h M τ c hc)⟩
  | right_absorb b x _ hx =>
    obtain ⟨C, h⟩ := hx
    exact ⟨C, fun M τ c hc => by
      rw [map_mul]
      exact (Matrix.rank_mul_le_left _ _).trans (h M τ c hc)⟩

theorem rank_lift_sub_lift_le {g : ℕ} (x : FreeAlgebra F (Fin g)) :
    ∃ L : ℕ, ∀ (M : ℕ) (A B : Fin g → Matrix (Fin M) (Fin M) F) (D : ℕ),
      (∀ l, (A l - B l).rank ≤ D) →
        (FreeAlgebra.lift F A x - FreeAlgebra.lift F B x).rank ≤ L * D := by
  induction x using FreeAlgebra.induction with
  | grade0 r => exact ⟨0, fun M A B D _ => by simp⟩
  | grade1 l => exact ⟨1, fun M A B D h => by simpa using h l⟩
  | mul x y hx hy =>
    obtain ⟨L₁, h₁⟩ := hx
    obtain ⟨L₂, h₂⟩ := hy
    refine ⟨L₁ + L₂, fun M A B D h => ?_⟩
    rw [map_mul, map_mul, show FreeAlgebra.lift F A x * FreeAlgebra.lift F A y -
      FreeAlgebra.lift F B x * FreeAlgebra.lift F B y =
      (FreeAlgebra.lift F A x - FreeAlgebra.lift F B x) * FreeAlgebra.lift F A y +
        FreeAlgebra.lift F B x * (FreeAlgebra.lift F A y - FreeAlgebra.lift F B y) by noncomm_ring]
    refine (rank_add_le_add _ _).trans ?_
    have e1 := (Matrix.rank_mul_le_left (FreeAlgebra.lift F A x - FreeAlgebra.lift F B x)
      (FreeAlgebra.lift F A y)).trans (h₁ M A B D h)
    have e2 := (Matrix.rank_mul_le_right (FreeAlgebra.lift F B x)
      (FreeAlgebra.lift F A y - FreeAlgebra.lift F B y)).trans (h₂ M A B D h)
    rw [Nat.add_mul]
    exact Nat.add_le_add e1 e2
  | add x y hx hy =>
    obtain ⟨L₁, h₁⟩ := hx
    obtain ⟨L₂, h₂⟩ := hy
    refine ⟨L₁ + L₂, fun M A B D h => ?_⟩
    rw [map_add, map_add, add_sub_add_comm]
    refine (rank_add_le_add _ _).trans ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add (h₁ M A B D h) (h₂ M A B D h)

theorem pad_add {n M : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    pad M (A + B) = pad M A + pad M B := by
  ext i j
  simp only [pad, Matrix.add_apply]
  split_ifs <;> simp

def constantTerm (F : Type*) [Field F] (g : ℕ) : FreeAlgebra F (Fin g) →ₐ[F] F :=
  FreeAlgebra.lift F fun _ => 0

theorem lift_pad {g n M : ℕ} (hnM : n ≤ M) (A : Fin g → Matrix (Fin n) (Fin n) F)
    (x : FreeAlgebra F (Fin g)) :
    FreeAlgebra.lift F (fun l => pad M (A l)) x =
      pad M (FreeAlgebra.lift F A x) +
        constantTerm F g x • (1 - pad M (1 : Matrix (Fin n) (Fin n) F)) := by
  have hE : ∀ X : Matrix (Fin n) (Fin n) F,
      pad M X * (1 - pad M (1 : Matrix (Fin n) (Fin n) F)) = 0 := by
    intro X
    rw [Matrix.mul_sub, Matrix.mul_one, ← pad_mul hnM, Matrix.mul_one, sub_self]
  have hE' : ∀ X : Matrix (Fin n) (Fin n) F,
      (1 - pad M (1 : Matrix (Fin n) (Fin n) F)) * pad M X = 0 := by
    intro X
    rw [Matrix.sub_mul, Matrix.one_mul, ← pad_mul hnM, Matrix.one_mul, sub_self]
  have hEE : (1 - pad M (1 : Matrix (Fin n) (Fin n) F)) *
      (1 - pad M (1 : Matrix (Fin n) (Fin n) F)) =
      1 - pad M (1 : Matrix (Fin n) (Fin n) F) := by
    rw [Matrix.sub_mul, Matrix.one_mul, hE, sub_zero]
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have hp : pad M (r • (1 : Matrix (Fin n) (Fin n) F)) =
        r • pad M (1 : Matrix (Fin n) (Fin n) F) := by
      ext i j
      simp only [pad, Matrix.smul_apply]
      split_ifs <;> simp
    rw [hp, smul_eq_mul, mul_one, smul_sub]
    abel
  | grade1 l => simp [constantTerm]
  | mul x y hx hy =>
    rw [map_mul, map_mul, map_mul, hx, hy, pad_mul hnM]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hE, hE', hEE,
      smul_zero, add_zero, zero_add, smul_smul]
    rw [mul_comm (constantTerm F g y)]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy, pad_add, add_smul]
    abel

end

end B0174
