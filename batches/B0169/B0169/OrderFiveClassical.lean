module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import B0169.OrderFiveDecomposition

@[expose] public section

namespace B0169

open Module Finset

theorem comp_pairComplement_eq {α : Type*} (h : Fin 5 → α) (j : Fin 10) :
    h ∘ pairComplement j =
      ![h (pairComplement j 0), h (pairComplement j 1), h (pairComplement j 2)] := by
  funext c
  fin_cases c <;> rfl

theorem vec_three_eta {α : Type*} (y : Fin 3 → α) : ![y 0, y 1, y 2] = y := by
  funext c
  fin_cases c <;> rfl

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {b : ℕ}

def diagonalContraction (C : (Fin 3 → W) →ₘₗ[F] F) (x : W) : Dual F W :=
  C.toLinearMap ![x, x, 0] 2

theorem diagonalContraction_apply (C : (Fin 3 → W) →ₘₗ[F] F) (x y : W) :
    diagonalContraction C x y = C ![x, x, y] := by
  rw [diagonalContraction, MultilinearMap.toLinearMap_apply]
  congr 1
  funext c
  fin_cases c <;> rfl

theorem pairExpansion_diagonal (h2 : (2 : F) = 0) (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (C : Fin b → (Fin 3 → W) →ₘₗ[F] F) (x y₀ y₁ y₂ : W) :
    pairExpansion β (fun _ => C) ![x, x, y₀, y₁, y₂] =
      ∑ i, β i x x * C i ![y₀, y₁, y₂] +
        pairSum β (fun _ i => diagonalContraction (C i) x) ![y₀, y₁, y₂] := by
  have key : ∀ i, ∑ j, β i (![x, x, y₀, y₁, y₂] (pairFirst j))
      (![x, x, y₀, y₁, y₂] (pairSecond j)) * C i (![x, x, y₀, y₁, y₂] ∘ pairComplement j) =
        β i x x * C i ![y₀, y₁, y₂] +
        ∑ k, β i (![y₀, y₁, y₂] (pairFst k)) (![y₀, y₁, y₂] (pairSnd k)) *
          diagonalContraction (C i) x (![y₀, y₁, y₂] k) := by
    intro i
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, comp_pairComplement_eq,
      diagonalContraction_apply]
    simp [pairFirst, pairSecond, pairComplement, pairFst, pairSnd]
    linear_combination (β i x y₀ * C i ![x, y₁, y₂] + β i x y₁ * C i ![x, y₀, y₂] +
      β i x y₂ * C i ![x, y₀, y₁]) * h2
  simp only [pairExpansion]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib,
    pairSum_apply]
  congr 1
  exact Finset.sum_comm

theorem sum_sum_mul_eq_sum_mul (ν : Fin b → Fin b → Dual F W) (f g : Fin b → F) (z : W) :
    ∑ k, ∑ l, f k * g l * ν k l z = ∑ l, g l * (∑ k, f k • ν k l) z := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, smul_eq_mul]
  ring

theorem sum_sum_mul_swap (ν : Fin b → Fin b → Dual F W) (hν : ∀ a c, ν a c = ν c a)
    (f g : Fin b → F) (z : W) :
    ∑ k, ∑ l, f k * g l * ν k l z = ∑ k, ∑ l, g k * f l * ν k l z := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hν]
  ring

theorem pairSum_diagonal_expansion (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (ν : Fin b → Fin b → Dual F W) (f : Fin b → F) (y₀ y₁ y₂ : W) :
    pairSum β (fun _ l => ∑ k, f k • ν k l) ![y₀, y₁, y₂] =
      ∑ k, ∑ l, f k * β l y₁ y₂ * ν k l y₀ + ∑ k, ∑ l, f k * β l y₀ y₂ * ν k l y₁ +
        ∑ k, ∑ l, f k * β l y₀ y₁ * ν k l y₂ := by
  rw [pairSum_apply, Fin.sum_univ_three, sum_sum_mul_eq_sum_mul ν f (fun l => β l y₁ y₂),
    sum_sum_mul_eq_sum_mul ν f (fun l => β l y₀ y₂),
    sum_sum_mul_eq_sum_mul ν f (fun l => β l y₀ y₁)]
  rfl

theorem matchingExpansion_diagonal (h2 : (2 : F) = 0) (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (ν : Fin b → Fin b → Dual F W) (hν : ∀ a c, ν a c = ν c a) (x y₀ y₁ y₂ : W) :
    matchingExpansion β (fun _ => ν) ![x, x, y₀, y₁, y₂] =
      pairSum β (fun _ l => ∑ k, β k x x • ν k l) ![y₀, y₁, y₂] := by
  rw [pairSum_diagonal_expansion]
  simp only [matchingExpansion, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [matchingFirst, matchingSecond, matchingPoint, pairFirst, pairSecond]
  rw [sum_sum_mul_swap ν hν (fun k => β k x y₁) (fun l => β l x y₀) y₂,
    sum_sum_mul_swap ν hν (fun k => β k x y₂) (fun l => β l x y₀) y₁,
    sum_sum_mul_swap ν hν (fun k => β k x y₂) (fun l => β l x y₁) y₀]
  linear_combination
    (∑ k, ∑ l, β k x y₀ * β l x y₁ * ν k l y₂ + ∑ k, ∑ l, β k x y₀ * β l x y₂ * ν k l y₁ +
      ∑ k, ∑ l, β k x y₁ * β l x y₂ * ν k l y₀ + ∑ k, ∑ l, β k x y₀ * β l y₁ y₂ * ν k l x +
      ∑ k, ∑ l, β k x y₁ * β l y₀ y₂ * ν k l x + ∑ k, ∑ l, β k x y₂ * β l y₀ y₁ * ν k l x) * h2

theorem pairSum_const_diagonal (h2 : (2 : F) = 0) (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (u : Fin b → Dual F W) (x y : W) (hx : ∀ l, u l ≠ 0 → β l x x = 0) :
    pairSum β (fun _ => u) ![x, x, y] = 0 := by
  rw [pairSum_apply, Fin.sum_univ_three, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ => ?_
  show β l x y * u l x + β l x y * u l x + β l x x * u l y = 0
  by_cases hu : u l = 0
  · simp [hu]
  · rw [hx l hu]
    linear_combination (β l x y * u l x) * h2

variable [FiniteDimensional F W] {B : Submodule F (W →ₗ[F] W →ₗ[F] F)} {L : ℕ}
  {β : Fin b → W →ₗ[F] W →ₗ[F] F}

omit [FiniteDimensional F W] in
theorem lift_mem_of_classical (h2 : (2 : F) = 0) (hβ : LinearIndependent F β) {s a : ℕ}
    (hβs : ∀ i : Fin b, i.val < s → (β i).flip = β i)
    (halt : ∀ c : Fin b → F, (∑ i, c i • β i).flip = ∑ i, c i • β i →
      (∀ x, (∑ i, c i • β i) x x = 0) →
      ∃ c' : Fin b → F, (∀ j : Fin b, a ≤ j.val → c' j = 0) ∧
        ∑ i, c i • β i = ∑ i, c' i • β i)
    (C : Fin b → (Fin 3 → W) →ₘₗ[F] F) (hCs : ∀ i : Fin b, s ≤ i.val → C i = 0)
    (ν : Fin b → Fin b → Dual F W) (hν : ∀ a c, ν a c = ν c a)
    (hT : ∀ x y₀ y₁ y₂ : W, pairExpansion β (fun _ => C) ![x, x, y₀, y₁, y₂] +
      matchingExpansion β (fun _ => ν) ![x, x, y₀, y₁, y₂] = 0)
    (i : Fin b) (hi : a ≤ i.val) : C i ∈ LinearMap.range (pairSum β) := by
  set R := LinearMap.range (pairSum β)
  have hmem : ∀ x, ∑ i, β i x x • C i ∈ R := by
    intro x
    have e : ∑ i, β i x x • C i = -(pairSum β (fun _ i => diagonalContraction (C i) x) +
        pairSum β (fun _ l => ∑ k, β k x x • ν k l)) := by
      refine MultilinearMap.ext fun y => ?_
      have hy := hT x (y 0) (y 1) (y 2)
      rw [pairExpansion_diagonal h2, matchingExpansion_diagonal h2 β ν hν, vec_three_eta] at hy
      simp only [_root_.sum_apply, _root_.smul_apply, _root_.neg_apply, _root_.add_apply,
        smul_eq_mul]
      linear_combination hy
    rw [e]
    exact neg_mem (add_mem (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _))
  have hq : ∀ x, ∑ i, β i x x • R.mkQ (C i) = 0 := fun x => by
    simp only [← map_smul, ← map_sum]
    exact (Submodule.Quotient.mk_eq_zero R).2 (hmem x)
  suffices hφ : ∀ φ : Dual F (((Fin 3 → W) →ₘₗ[F] F) ⧸ R), φ (R.mkQ (C i)) = 0 by
    exact (Submodule.Quotient.mk_eq_zero R).1
      ((Module.forall_dual_apply_eq_zero_iff F (R.mkQ (C i))).1 hφ)
  intro φ
  set c : Fin b → F := fun i => φ (R.mkQ (C i)) with hc
  have hc0 : ∀ i : Fin b, s ≤ i.val → c i = 0 := fun i hi => by
    simp [c, hCs i hi]
  have hsymm : (∑ i, c i • β i).flip = ∑ i, c i • β i := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp only [LinearMap.flip_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < s
    · have e := LinearMap.congr_fun₂ (hβs i hi) x y
      rw [LinearMap.flip_apply] at e
      rw [e]
    · rw [hc0 i (not_lt.1 hi), zero_mul, zero_mul]
  have hdiag : ∀ x, (∑ i, c i • β i) x x = 0 := by
    intro x
    have e := congrArg φ (hq x)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at e
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [← e]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨c', hc', heq⟩ := halt c hsymm hdiag
  have hcc : c = c' := linearIndependent_iff_injective_fintypeLinearCombination.1 hβ (by
    simp only [Fintype.linearCombination_apply]
    exact heq)
  have := hc' i hi
  rw [← hcc] at this
  exact this

theorem diagonal_eq_zero_of_classical (h2 : (2 : F) = 0) (hB : HasSlopeGT B L) (hL : 2 ≤ L)
    (hβB : ∀ i, β i ∈ B) (hβ : LinearIndependent F β) {s a : ℕ}
    (hβa : ∀ i : Fin b, i.val < a → ∀ x, β i x x = 0)
    (C : Fin b → (Fin 3 → W) →ₘₗ[F] F) (hCa : ∀ i : Fin b, a ≤ i.val → C i = 0)
    (ν : Fin b → Fin b → Dual F W) (hν : ∀ a c, ν a c = ν c a)
    (hνs : ∀ k l : Fin b, s ≤ k.val → ν k l = 0)
    (hT : ∀ x y₀ y₁ y₂ : W, pairExpansion β (fun _ => C) ![x, x, y₀, y₁, y₂] +
      matchingExpansion β (fun _ => ν) ![x, x, y₀, y₁, y₂] = 0)
    (i : Fin b) (x : W) (hx : ∀ k : Fin b, k.val < s → β k x x = 0) (y : W) :
    C i ![x, x, y] = 0 := by
  have hsum : pairSum β ((fun _ i => diagonalContraction (C i) x) +
      (fun _ l => ∑ k, β k x x • ν k l)) = 0 := by
    rw [map_add]
    refine MultilinearMap.ext fun y' => ?_
    have hy := hT x (y' 0) (y' 1) (y' 2)
    rw [pairExpansion_diagonal h2, matchingExpansion_diagonal h2 β ν hν, vec_three_eta] at hy
    have hz : ∑ i, β i x x * C i y' = 0 := Finset.sum_eq_zero fun i _ => by
      by_cases hi : i.val < a
      · rw [hβa i hi x, zero_mul]
      · rw [hCa i (not_lt.1 hi), _root_.zero_apply, mul_zero]
    simp only [_root_.add_apply, _root_.zero_apply]
    linear_combination hy - hz
  have h0 := pairSum_injective hB hL hβB hβ (hsum.trans (map_zero _).symm)
  have e := LinearMap.congr_fun (congrFun (congrFun h0 0) i) y
  simp only [Pi.add_apply, Pi.zero_apply, LinearMap.add_apply, LinearMap.zero_apply,
    diagonalContraction_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at e
  have hz : ∑ k, β k x x * ν k i y = 0 := Finset.sum_eq_zero fun k _ => by
    by_cases hk : k.val < s
    · rw [hx k hk, zero_mul]
    · rw [hνs k i (not_lt.1 hk), LinearMap.zero_apply, mul_zero]
  linear_combination e - hz

end B0169
