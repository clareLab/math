module

public import B0192.SkewLaurent.RowReduction
public import B0192.Sylvester.SplitFactorization

@[expose] public section

namespace B0192

open Matrix

variable {E D R : Type*} [DivisionRing E] [DivisionRing D] [Ring R]
  {σ : RingAut E} {κ μ : Type*} [Fintype κ] [DecidableEq κ]

theorem exists_zero_row_of_relation (f : R →+* D) (hf : Function.Injective f)
    (Z : Matrix κ μ D) (c : Matrix Unit κ R) (hz : c.map f * Z = 0)
    (hr : ∃ (U : (Matrix κ κ R)ˣ) (i : κ), (c * U.val) () i ≠ 0 ∧
      ∀ j, j ≠ i → (c * U.val) () j = 0) :
    ∃ (U V : Matrix κ κ R) (i : κ), U * V = 1 ∧ V * U = 1 ∧
      ∀ j, (V.map f * Z) i j = 0 := by
  obtain ⟨U, i, hi, h⟩ := hr
  refine ⟨U.val, (U⁻¹).val, i, Units.mul_inv U, Units.inv_mul U, fun j => ?_⟩
  have he : (c * U.val).map f * ((U⁻¹).val.map f * Z) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_assoc, Units.mul_inv,
      Matrix.mul_one, hz]
  have hh := congrArg (fun M => M () j) he
  change ((c * U.val).map f * ((U⁻¹).val.map f * Z)) () j = 0 at hh
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at hh
  · exact (mul_eq_zero.mp hh).resolve_left ((map_ne_zero_iff f hf).mpr hi)
  · intro k _ hk
    rw [Matrix.map_apply, h k hk, map_zero, zero_mul]

theorem SkewLaurentPolynomial.exists_zero_row
    (f : SkewLaurentPolynomial E σ →+* D) (hf : Function.Injective f)
    (Z : Matrix κ μ D) (v : κ → D) (hv : ∀ i, v i ∈ Subfield.closure (Set.range f))
    (hne : ∃ i, v i ≠ 0) (hz : ∀ j, ∑ i, v i * Z i j = 0) :
    ∃ (U V : Matrix κ κ (SkewLaurentPolynomial E σ)) (i : κ), U * V = 1 ∧ V * U = 1 ∧
      ∀ j, (V.map f * Z) i j = 0 := by
  obtain ⟨a, ha, hh⟩ := exists_common_left_denominator f hf Finset.univ v hv
  choose b hb using fun i => hh i (Finset.mem_univ _)
  let c : Matrix Unit κ (SkewLaurentPolynomial E σ) := Matrix.of fun _ i => b i
  have hc : c ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    intro he
    have hh : b i = 0 := congrArg (fun M => M () i) he
    exact mul_ne_zero ha hi ((hb i).trans (by rw [hh, map_zero]))
  have he : c.map f * Z = 0 := by
    ext x j
    simp only [c, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, ← hb,
      mul_assoc, ← Finset.mul_sum, hz, mul_zero, Matrix.zero_apply]
  exact exists_zero_row_of_relation f hf Z c he (exists_row_reduction c hc)

theorem exists_zero_row_of_map (f : R →+* D) {S : Type*} [Ring S] (g : S →+* D)
    (hg : Set.range g ⊆ Set.range f) (hf : Function.Injective f)
    (Z : Matrix κ μ D) (h : ∃ (U V : Matrix κ κ S) (i : κ), U * V = 1 ∧ V * U = 1 ∧
      ∀ j, (V.map g * Z) i j = 0) :
    ∃ (U V : Matrix κ κ R) (i : κ), U * V = 1 ∧ V * U = 1 ∧
      ∀ j, (V.map f * Z) i j = 0 := by
  choose l hl using fun x => hg (Set.mem_range_self x)
  obtain ⟨U, V, i, hu, hv, he⟩ := h
  have hm (A : Matrix κ κ S) : (A.map l).map f = A.map g := Matrix.ext fun _ _ => hl _
  have hh (A B : Matrix κ κ S) (hab : A * B = 1) : A.map l * B.map l = 1 := by
    have ha : (A.map l * B.map l).map f = (1 : Matrix κ κ R).map f := by
      rw [Matrix.map_mul, hm, hm, ← Matrix.map_mul, hab,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _)]
    exact Matrix.ext fun a b => hf (congrArg (fun M => M a b) ha)
  exact ⟨_, _, i, hh U V hu, hh V U hv, by rw [hm]; exact he⟩

end B0192
