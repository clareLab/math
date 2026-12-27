module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

noncomputable section

namespace B0166

open MvPolynomial Finset Module

variable {F : Type*} [Field F] {N : ℕ}

def zeroSet (E : Finset (MvPolynomial (Fin N) F)) : Set (Fin N → F) :=
  {x | ∀ e ∈ E, eval x e = 0}

def restrictPoly (Z : Set (Fin N → F)) : MvPolynomial (Fin N) F →ₗ[F] (Z → F) where
  toFun p x := eval x.val p
  map_add' p q := by funext x; simp
  map_smul' c p := by funext x; simp

theorem restrictPoly_apply (Z : Set (Fin N → F)) (p : MvPolynomial (Fin N) F) (x : Z) :
    restrictPoly Z p x = eval x.val p := rfl

theorem restrictPoly_mul (Z : Set (Fin N → F)) (p q : MvPolynomial (Fin N) F) :
    restrictPoly Z (p * q) = restrictPoly Z p * restrictPoly Z q := by
  funext x
  simp [restrictPoly_apply]

theorem homogeneousComponent_mul_homogeneous (a e : MvPolynomial (Fin N) F) {k : ℕ}
    (he : e.IsHomogeneous k) (M : ℕ) :
    homogeneousComponent M (a * e) =
      (if k ≤ M then homogeneousComponent (M - k) a else 0) * e := by
  conv_lhs => rw [← sum_homogeneousComponent a]
  rw [Finset.sum_mul, map_sum]
  have hterm : ∀ l, homogeneousComponent M (homogeneousComponent l a * e) =
      if M = l + k then homogeneousComponent l a * e else 0 := fun l =>
    homogeneousComponent_of_mem
      ((mem_homogeneousSubmodule _ _).mpr ((homogeneousComponent_isHomogeneous l a).mul he))
  simp only [hterm]
  by_cases hk : k ≤ M
  · rw [ite_eq_left hk]
    have e1 : ∀ l ∈ range (a.totalDegree + 1),
        (if M = l + k then homogeneousComponent l a * e else 0) =
          if M - k = l then homogeneousComponent l a * e else 0 := by
      intro l _
      by_cases h1 : M = l + k
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
    rw [sum_congr rfl e1, sum_ite_eq]
    split_ifs with hmem
    · rfl
    · rw [homogeneousComponent_eq_zero, zero_mul]
      simp only [mem_range, not_lt] at hmem
      omega
  · rw [ite_eq_right hk, zero_mul]
    exact sum_eq_zero fun l _ => ite_eq_right (by omega)

theorem exists_power_decomposition [IsAlgClosed F] (E : Finset (MvPolynomial (Fin N) F))
    (hE : ∀ e ∈ E, ∃ k, e.IsHomogeneous k) {r : ℕ} (f : Fin r → MvPolynomial (Fin N) F)
    (deg : Fin r → ℕ) (hf : ∀ j, (f j).IsHomogeneous (deg j))
    (H : ∀ x ∈ zeroSet E, (∀ j, eval x (f j) = 0) → x = 0) :
    ∃ M : ℕ, 1 ≤ M ∧ (∀ j, deg j ≤ M) ∧ ∀ i : Fin N, ∃ g : Fin r → MvPolynomial (Fin N) F,
      (∀ j, (g j).totalDegree ≤ M - deg j) ∧
        restrictPoly (zeroSet E) (X i ^ M) = restrictPoly (zeroSet E) (∑ j, g j * f j) := by
  classical
  let v : E ⊕ Fin r → MvPolynomial (Fin N) F := Sum.elim (fun e => e.val) f
  let I : Ideal (MvPolynomial (Fin N) F) := Ideal.span (Set.range v)
  have hzero : ∀ x ∈ zeroLocus F I, x = 0 := by
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    refine H x (fun e he => ?_) (fun j => ?_)
    · have := hx e (Ideal.subset_span ⟨Sum.inl ⟨e, he⟩, rfl⟩)
      simpa [aeval_eq_eval] using this
    · have := hx (f j) (Ideal.subset_span ⟨Sum.inr j, rfl⟩)
      simpa [aeval_eq_eval] using this
  have hrad : ∀ i : Fin N, ∃ m, X i ^ m ∈ I := by
    intro i
    have : X i ∈ vanishingIdeal F (zeroLocus F I) := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [hzero x hx]
      simp
    rw [vanishingIdeal_zeroLocus_eq_radical] at this
    exact this
  choose m hm using hrad
  refine ⟨∑ i, m i + ∑ j, deg j + 1, by omega, fun j => ?_, fun i => ?_⟩
  · have := single_le_sum (f := deg) (fun _ _ => Nat.zero_le _) (mem_univ j)
    omega
  have hmi : m i ≤ ∑ i, m i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  set M := ∑ i, m i + ∑ j, deg j + 1 with hMdef
  have hdegM : ∀ j, deg j ≤ M := by
    intro j
    have := single_le_sum (f := deg) (fun _ _ => Nat.zero_le _) (mem_univ j)
    omega
  have hmem : X i ^ M ∈ I := by
    rw [show M = (M - m i) + m i by omega, pow_add]
    exact Ideal.mul_mem_left _ _ (hm i)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
  simp only [smul_eq_mul] at hc
  rw [Fintype.sum_sum_type] at hc
  have hc' := congrArg (homogeneousComponent M) hc
  rw [homogeneousComponent_eq_self (isHomogeneous_X_pow i M), map_add, map_sum, map_sum] at hc'
  refine ⟨fun j => homogeneousComponent (M - deg j) (c (Sum.inr j)), fun j =>
    (homogeneousComponent_isHomogeneous _ _).totalDegree_le, ?_⟩
  rw [← hc', map_add]
  have h1 : restrictPoly (zeroSet E)
      (∑ e : E, homogeneousComponent M (c (Sum.inl e) * v (Sum.inl e)))
      = 0 := by
    rw [map_sum]
    refine sum_eq_zero fun e _ => ?_
    obtain ⟨k, hk⟩ := hE e.val e.2
    rw [show v (Sum.inl e) = e.val from rfl, homogeneousComponent_mul_homogeneous _ _ hk,
      restrictPoly_mul]
    have : restrictPoly (zeroSet E) e.val = 0 := by
      funext x
      exact x.2 e.val e.2
    rw [this, mul_zero]
  rw [h1, zero_add]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [show v (Sum.inr j) = f j from rfl, homogeneousComponent_mul_homogeneous _ _ (hf j),
    ite_eq_left (hdegM j)]

end B0166
