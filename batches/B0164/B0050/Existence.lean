module

public import B0050.Decomposition

@[expose] public section

namespace B0050

open Polynomial Module

universe u v

variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]

theorem exists_primary_generators [FiniteDimensional F V] (A : Module.End F V) :
    ∃ (ι : Type u) (_ : Fintype ι) (g : ι → V) (p : ι → F[X]) (e : ι → ℕ),
      (∀ i, Irreducible (p i)) ∧ (∀ v, ∃ a : ι → F[X], ∑ i, aeval A (a i) (g i) = v) ∧
      ∀ a : ι → F[X], ∑ i, aeval A (a i) (g i) = 0 ↔ ∀ i, p i ^ e i ∣ a i := by
  classical
  have htors : Module.IsTorsion F[X] (Module.AEval' A) := by
    intro m
    refine ⟨⟨minpoly F A, mem_nonZeroDivisors_of_ne_zero
      (minpoly.ne_zero (Algebra.IsIntegral.isIntegral A))⟩, ?_⟩
    obtain ⟨x, rfl⟩ := (AEval'.of A).surjective m
    show minpoly F A • AEval'.of A x = 0
    rw [← AEval.of_aeval_smul, minpoly.aeval, zero_smul, map_zero]
  obtain ⟨ι, hι, p, hp, e, ⟨φ⟩⟩ := Module.equiv_directSum_of_isTorsion htors
  let Q : ι → Type u := fun i => F[X] ⧸ F[X] ∙ p i ^ e i
  let g : ι → V := fun i =>
    (AEval'.of A).symm (φ.symm (DirectSum.lof F[X] ι Q i (Submodule.Quotient.mk 1)))
  have key : ∀ a : ι → F[X], ∑ i, aeval A (a i) (g i) =
      (AEval'.of A).symm
        (φ.symm (∑ i, DirectSum.lof F[X] ι Q i (Submodule.Quotient.mk (a i)))) := by
    intro a
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (Submodule.Quotient.mk (a i) : Q i) = a i • (Submodule.Quotient.mk 1 : Q i) := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul]
    exact (AEval.of_symm_smul A (a i) _).symm
  have hcomp : ∀ (y : ∀ j, Q j) (i : ι), (∑ j, DirectSum.lof F[X] ι Q j (y j)) i = y i := by
    intro y i
    rw [DirectSum.sum_apply]
    simp only [DirectSum.lof_eq_of]
    rw [Finset.sum_eq_single i
      (fun j _ hj => DirectSum.of_eq_of_ne j i (y j) (Ne.symm hj)) (by simp)]
    exact DirectSum.of_eq_same i (y i)
  have hmk : ∀ (i : ι) (b : F[X]), (Submodule.Quotient.mk b : Q i) = 0 ↔ p i ^ e i ∣ b := by
    intro i b
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, by rw [← hc, smul_eq_mul, mul_comm]⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, by rw [hc, smul_eq_mul, mul_comm]⟩
  refine ⟨ι, hι, g, p, e, hp, fun v => ?_, fun a => ?_⟩
  · set z := φ (AEval'.of A v)
    choose a ha using fun i => Submodule.Quotient.mk_surjective (F[X] ∙ p i ^ e i) (z i)
    refine ⟨a, ?_⟩
    rw [key]
    have hz : ∑ i, DirectSum.lof F[X] ι Q i (Submodule.Quotient.mk (a i)) = z := by
      conv_rhs => rw [← DirectSum.sum_univ_of z]
      exact Finset.sum_congr rfl fun i _ => by rw [ha]; rfl
    rw [hz]
    simp [z]
  · rw [key]
    constructor
    · intro h i
      have h' : ∑ j, DirectSum.lof F[X] ι Q j (Submodule.Quotient.mk (a j)) = 0 := by
        have := congrArg (fun x => φ (AEval'.of A x)) h
        simpa using this
      have hi := hcomp (fun j => Submodule.Quotient.mk (a j)) i
      rw [h'] at hi
      exact (hmk i (a i)).mp (by rw [← hi]; rfl)
    · intro h
      have h0 : ∀ j, (Submodule.Quotient.mk (a j) : Q j) = 0 := fun j => (hmk j (a j)).mpr (h j)
      rw [Finset.sum_eq_zero fun j _ => by rw [h0 j, map_zero], map_zero, map_zero]

theorem exists_cyclicDecomposition [FiniteDimensional F V] (A : Module.End F V) :
    ∃ (ι : Type u) (_ : Fintype ι), Nonempty (CyclicDecomposition A ι) := by
  classical
  obtain ⟨ι, hι, g, p, e, hp, hspan, hker⟩ := exists_primary_generators A
  let q : ι → F[X] := fun i => p i * C (p i).leadingCoeff⁻¹
  have hq : ∀ i, Associated (p i) (q i) := fun i =>
    associated_mul_unit_right _ _
      (isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr (hp i).ne_zero)).isUnit)
  have hdvd : ∀ i b, q i ^ e i ∣ b ↔ p i ^ e i ∣ b := fun i b =>
    ((hq i).pow_pow).symm.dvd_iff_dvd_left
  have hg0 : ∀ i, e i = 0 → g i = 0 := by
    intro i hi
    have h := (hker (Pi.single i 1)).mpr (fun j => by
      by_cases hj : j = i
      · subst hj
        simp [hi]
      · simp [Pi.single_eq_of_ne hj])
    rwa [sum_aeval_single, map_one, one_apply_eq_self] at h
  have hsplit : ∀ a : ι → F[X],
      ∑ i : {i // e i ≠ 0}, aeval A (a i) (g i) = ∑ i, aeval A (a i) (g i) := by
    intro a
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => e i ≠ 0) (fun i => aeval A (a i) (g i))]
    have h0 : ∑ i : {i // ¬e i ≠ 0}, aeval A (a i) (g i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hg0 i (not_not.mp i.2), map_zero]
    rw [h0, add_zero]
  refine ⟨{i // e i ≠ 0}, inferInstance, ⟨
    { gen := fun i => g i
      prime := fun i => q i
      exponent := fun i => e i
      monic := fun i => monic_mul_leadingCoeff_inv (hp i).ne_zero
      irreducible := fun i => (hq i).irreducible (hp i)
      exponent_pos := fun i => Nat.pos_of_ne_zero i.2
      exists_sum := fun v => by
        obtain ⟨a, ha⟩ := hspan v
        exact ⟨fun i => a i, by rw [hsplit a]; exact ha⟩
      sum_eq_zero_iff := fun a' => by
        let a : ι → F[X] := fun i => if h : e i ≠ 0 then a' ⟨i, h⟩ else 0
        have ha : ∀ i : {i // e i ≠ 0}, a i = a' i := fun i => by simp [a, i.2]
        have hs : ∑ i : {i // e i ≠ 0}, aeval A (a' i) (g i) =
            ∑ i : {i // e i ≠ 0}, aeval A (a i) (g i) :=
          Finset.sum_congr rfl fun i _ => by rw [ha]
        rw [hs, hsplit a, hker a]
        constructor
        · intro h i
          rw [hdvd, ← ha]
          exact h i
        · intro h i
          by_cases hi : e i ≠ 0
          · have := (hdvd _ _).mp (h ⟨i, hi⟩)
            rwa [← ha ⟨i, hi⟩] at this
          · rw [not_not.mp hi, pow_zero]
            exact one_dvd _ }⟩⟩

end B0050
