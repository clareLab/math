module

public import B0090.Statements.Main
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

namespace B0090

open Module

variable {K : Type*} [Field K]

theorem tensorMap_apply {M : Type*} [Fintype M] {p₁ p₂ p₃ : ℕ} (A : Matrix (Fin p₁) M K)
    (B : Matrix (Fin p₂) M K) (C : Matrix (Fin p₃) M K) (x : M → M → M → K) (i : Fin p₁)
    (j : Fin p₂) (k : Fin p₃) :
    tensorMap A B C x i j k = ∑ u, ∑ v, ∑ w, A i u * B j v * C k w * x u v w :=
  rfl

theorem sum_comm_three {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (G : α → β → γ → δ → K) :
    ∑ a, ∑ b, ∑ c, ∑ d, G a b c d = ∑ b, ∑ c, ∑ d, ∑ a, G a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finset.sum_comm

theorem sum_comm_reverse {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (G : α → β → γ → K) : ∑ a, ∑ b, ∑ c, G a b c = ∑ c, ∑ b, ∑ a, G a b c :=
  calc ∑ a, ∑ b, ∑ c, G a b c = ∑ b, ∑ a, ∑ c, G a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, G a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem sum_comm_six {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fintype κ₁] [Fintype κ₂] [Fintype κ₃] (F : ι₁ → ι₂ → ι₃ → κ₁ → κ₂ → κ₃ → K) :
    ∑ i, ∑ j, ∑ k, ∑ u, ∑ v, ∑ w, F i j k u v w =
      ∑ u, ∑ v, ∑ w, ∑ i, ∑ j, ∑ k, F i j k u v w := by
  calc _ = ∑ i, ∑ j, ∑ u, ∑ v, ∑ w, ∑ k, F i j k u v w :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sum_comm_three (F i j)
    _ = ∑ i, ∑ u, ∑ v, ∑ w, ∑ j, ∑ k, F i j k u v w :=
        Finset.sum_congr rfl fun i _ => sum_comm_three fun j u v w => ∑ k, F i j k u v w
    _ = _ := sum_comm_three fun i u v w => ∑ j, ∑ k, F i j k u v w

theorem sum_mul_tensorMap {M : Type*} [Fintype M] {p₁ p₂ p₃ : ℕ} (A : Matrix (Fin p₁) M K)
    (B : Matrix (Fin p₂) M K) (C : Matrix (Fin p₃) M K) (l : Fin p₁ → K) (m : Fin p₂ → K)
    (n : Fin p₃ → K) (x : M → M → M → K) :
    ∑ i, ∑ j, ∑ k, l i * m j * n k * tensorMap A B C x i j k =
      ∑ u, ∑ v, ∑ w, (∑ i, l i * A i u) * (∑ j, m j * B j v) * (∑ k, n k * C k w) *
        x u v w := by
  have key : ∀ i j k, l i * m j * n k * tensorMap A B C x i j k =
      ∑ u, ∑ v, ∑ w, l i * A i u * (m j * B j v) * (n k * C k w) * x u v w := by
    intro i j k
    rw [tensorMap_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  simp only [key]
  refine (sum_comm_six _).trans ?_
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact sum_comm_reverse _

theorem exists_ne_zero_sum_mul_eq_zero_of_le_succ {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q + 1)
    (A : Matrix (Fin p) (Fin q) K) :
    ∃ c : Fin p → K, c ≠ 0 ∧ ∀ u : Fin q, (u : ℕ) < p - 1 → ∑ i, c i * A i u = 0 := by
  classical
  obtain ⟨c, hc0, hc⟩ := (Matrix.exists_vecMul_eq_zero_iff (M := Matrix.of fun (i l : Fin p) =>
      if h : (l : ℕ) < p - 1 then A i ⟨l, by omega⟩ else 0)).2
    (Matrix.det_eq_zero_of_column_eq_zero ⟨p - 1, by omega⟩ fun i => by simp)
  refine ⟨c, hc0, fun u hu => ?_⟩
  have h := congrFun hc ⟨u, by omega⟩
  simpa [Matrix.vecMul, dotProduct, hu] using h

theorem tensorMap_comp_not_surjective {p₁ p₂ p₃ q : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (hp₃ : 1 ≤ p₃) (hpq₁ : p₁ ≤ q + 1) (hpq₂ : p₂ ≤ q + 1) (hpq₃ : p₃ ≤ q + 1)
    (U : Submodule K (Fin q → Fin q → Fin q → K))
    (hU : ∀ x ∈ U, ∀ u v w : Fin q, p₁ - 1 ≤ (u : ℕ) → p₂ - 1 ≤ (v : ℕ) → p₃ - 1 ≤ (w : ℕ) →
      x u v w = 0)
    (A : Matrix (Fin p₁) (Fin q) K) (B : Matrix (Fin p₂) (Fin q) K)
    (C : Matrix (Fin p₃) (Fin q) K) :
    ¬ Function.Surjective ((tensorMap A B C).comp U.subtype) := by
  classical
  intro hsurj
  obtain ⟨l, hl0, hl⟩ := exists_ne_zero_sum_mul_eq_zero_of_le_succ hp₁ hpq₁ A
  obtain ⟨m, hm0, hm⟩ := exists_ne_zero_sum_mul_eq_zero_of_le_succ hp₂ hpq₂ B
  obtain ⟨n, hn0, hn⟩ := exists_ne_zero_sum_mul_eq_zero_of_le_succ hp₃ hpq₃ C
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hl0
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hm0
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hn0
  obtain ⟨⟨x, hx⟩, hxy⟩ := hsurj fun i j k =>
    if i = i₀ then if j = j₀ then if k = k₀ then (1 : K) else 0 else 0 else 0
  have h1 : ∑ i, ∑ j, ∑ k, l i * m j * n k * tensorMap A B C x i j k = 0 := by
    rw [sum_mul_tensorMap]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ =>
      Finset.sum_eq_zero fun w _ => ?_
    by_cases hu : (u : ℕ) < p₁ - 1
    · rw [hl u hu]
      ring
    by_cases hv : (v : ℕ) < p₂ - 1
    · rw [hm v hv]
      ring
    by_cases hw : (w : ℕ) < p₃ - 1
    · rw [hn w hw]
      ring
    rw [hU x hx u v w (by omega) (by omega) (by omega), mul_zero]
  rw [show tensorMap A B C x = _ from hxy] at h1
  simp only [Pi.zero_apply] at hi₀ hj₀ hk₀
  simp [hi₀, hj₀, hk₀] at h1

def restrictBlock (s₁ s₂ s₃ q : ℕ) :
    (Fin q → Fin q → Fin q → K) →ₗ[K] (Fin (q - s₁) → Fin (q - s₂) → Fin (q - s₃) → K) where
  toFun x a b c := x ⟨a + s₁, by omega⟩ ⟨b + s₂, by omega⟩ ⟨c + s₃, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictBlock_apply {s₁ s₂ s₃ q : ℕ} (x : Fin q → Fin q → Fin q → K) (a : Fin (q - s₁))
    (b : Fin (q - s₂)) (c : Fin (q - s₃)) :
    restrictBlock (K := K) s₁ s₂ s₃ q x a b c =
      x ⟨a + s₁, by omega⟩ ⟨b + s₂, by omega⟩ ⟨c + s₃, by omega⟩ :=
  rfl

theorem restrictBlock_surjective (s₁ s₂ s₃ q : ℕ) :
    Function.Surjective (restrictBlock (K := K) s₁ s₂ s₃ q) := by
  intro z
  refine ⟨fun u v w => if h : s₁ ≤ (u : ℕ) ∧ s₂ ≤ (v : ℕ) ∧ s₃ ≤ (w : ℕ) then
    z ⟨u - s₁, by have := u.isLt; omega⟩ ⟨v - s₂, by have := v.isLt; omega⟩
      ⟨w - s₃, by have := w.isLt; omega⟩ else 0, ?_⟩
  funext a b c
  simp [restrictBlock_apply]

theorem finrank_arrays (a b c : ℕ) : finrank K (Fin a → Fin b → Fin c → K) = a * b * c := by
  simp [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card, mul_assoc]

theorem mem_ker_restrictBlock {s₁ s₂ s₃ q : ℕ} (x : Fin q → Fin q → Fin q → K) :
    x ∈ LinearMap.ker (restrictBlock (K := K) s₁ s₂ s₃ q) ↔
      ∀ u v w : Fin q, s₁ ≤ (u : ℕ) → s₂ ≤ (v : ℕ) → s₃ ≤ (w : ℕ) → x u v w = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hx u v w hu hv hw
    have h := congrFun (congrFun (congrFun hx ⟨u - s₁, by have := u.isLt; omega⟩)
      ⟨v - s₂, by have := v.isLt; omega⟩) ⟨w - s₃, by have := w.isLt; omega⟩
    simpa [restrictBlock_apply, Nat.sub_add_cancel hu, Nat.sub_add_cancel hv,
      Nat.sub_add_cancel hw] using h
  · intro hx
    funext a b c
    exact hx _ _ _ (Nat.le_add_left s₁ a) (Nat.le_add_left s₂ b) (Nat.le_add_left s₃ c)

theorem arrayCompressionLowerBound : Statements.ArrayCompressionLowerBound := by
  intro K _ p₁ p₂ p₃ q hp₁ hp₂ hp₃ hpq₁ hpq₂ hpq₃
  let ρ := restrictBlock (K := K) (p₁ - 1) (p₂ - 1) (p₃ - 1) q
  have hU : ∀ x ∈ LinearMap.ker ρ, ∀ u v w : Fin q, p₁ - 1 ≤ (u : ℕ) → p₂ - 1 ≤ (v : ℕ) →
      p₃ - 1 ≤ (w : ℕ) → x u v w = 0 := fun x hx => (mem_ker_restrictBlock x).1 hx
  refine ⟨LinearMap.ker ρ, ?_, ?_,
    tensorMap_comp_not_surjective hp₁ hp₂ hp₃ hpq₁ hpq₂ hpq₃ _ hU⟩
  · ext x
    exact mem_ker_restrictBlock x
  · have h := LinearMap.finrank_range_add_finrank_ker ρ
    rw [LinearMap.range_eq_top.2 (restrictBlock_surjective _ _ _ q), finrank_top,
      finrank_arrays, finrank_arrays] at h
    rw [show q + 1 - p₁ = q - (p₁ - 1) by omega, show q + 1 - p₂ = q - (p₂ - 1) by omega,
      show q + 1 - p₃ = q - (p₃ - 1) by omega, show q ^ 3 = q * q * q by ring, ← h,
      Nat.add_sub_cancel_left]

end B0090
