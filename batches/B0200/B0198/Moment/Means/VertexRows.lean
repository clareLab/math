module

public import B0198.Moment.Means.RestrictionRectangle
public import B0198.Moment.Means.ColourCounts
public import B0198.Moment.Means.RowModulus
public import B0198.Moment.Means.AxisPoints

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums NumberField
open scoped BigOperators

section Norms

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem one_le_primeNorm (p : PrimeIdeal F) : 1 ≤ primeNorm p := by
  unfold primeNorm
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)

theorem prod_primeNorm_le_pow (M : Finset (PrimeIdeal F)) {A : ℝ} (hM : ∀ p ∈ M, primeNorm p ≤ A) :
    ∏ p ∈ M, primeNorm p ≤ A ^ M.card := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun p _ => zero_le_one.trans (one_le_primeNorm p)) hM

open scoped Classical in
theorem rayModulus_le_pow (S M : Finset (PrimeIdeal F)) (Z : Finset (PrimeIdeal E))
    (hZ : ∀ P ∈ Z, ∃ p₀ ∈ S ∪ M, P.asIdeal.LiesOver p₀.asIdeal) {A : ℝ} (hA : 1 ≤ A)
    (hS : (Ideal.absNorm (Ideal.span {(2 : 𝓞 F)}) : ℝ) ^ 2 * ∏ p ∈ S, primeNorm p ≤ A)
    (hM : ∀ p ∈ M, primeNorm p ≤ A) {m n : ℕ} (hm : M.card ≤ m) (hn : Module.finrank F E ≤ n) :
    (Ideal.absNorm (rayModulus Z) : ℝ) ≤ A ^ (((m + 1) * (n + 1) : ℕ) : ℝ) := by
  refine (rayModulus_norm_le_primesAbove (S ∪ M) Z hZ).trans ?_
  have h1 : ∀ p : PrimeIdeal F, 1 ≤ primeNorm p := one_le_primeNorm
  have hprod : ∏ p ∈ S ∪ M, primeNorm p ≤ (∏ p ∈ S, primeNorm p) * ∏ p ∈ M, primeNorm p := by
    rw [← Finset.prod_union_inter]
    exact le_mul_of_one_le_right (Finset.prod_nonneg fun p _ => zero_le_one.trans (h1 p))
      (Finset.one_le_prod₀ fun p _ => h1 p)
  have h2 : (0 : ℝ) ≤ (Ideal.absNorm (Ideal.span {(2 : 𝓞 F)}) : ℝ) ^ 2 := by positivity
  have hbase : (Ideal.absNorm (Ideal.span {(2 : 𝓞 F)}) : ℝ) ^ 2 * ∏ p ∈ S ∪ M, primeNorm p ≤
      A ^ (m + 1) := by
    calc (Ideal.absNorm (Ideal.span {(2 : 𝓞 F)}) : ℝ) ^ 2 * ∏ p ∈ S ∪ M, primeNorm p
        ≤ (Ideal.absNorm (Ideal.span {(2 : 𝓞 F)}) : ℝ) ^ 2 *
            ((∏ p ∈ S, primeNorm p) * ∏ p ∈ M, primeNorm p) :=
          mul_le_mul_of_nonneg_left hprod h2
      _ = ((Ideal.absNorm (Ideal.span {(2 : 𝓞 F)}) : ℝ) ^ 2 * ∏ p ∈ S, primeNorm p) *
            ∏ p ∈ M, primeNorm p := by ring
      _ ≤ A * A ^ m := by
          refine mul_le_mul hS ((prod_primeNorm_le_pow M hM).trans (pow_le_pow_right₀ hA hm))
            (Finset.prod_nonneg fun p _ => zero_le_one.trans (h1 p)) (zero_le_one.trans hA)
      _ = A ^ (m + 1) := by ring
  have hb0 : 0 ≤ (Ideal.absNorm (Ideal.span {(2 : 𝓞 F)}) : ℝ) ^ 2 * ∏ p ∈ S ∪ M, primeNorm p :=
    mul_nonneg h2 (Finset.prod_nonneg fun p _ => zero_le_one.trans (h1 p))
  rw [Real.rpow_natCast]
  calc ((Ideal.absNorm (Ideal.span {(2 : 𝓞 F)}) : ℝ) ^ 2 * ∏ p ∈ S ∪ M, primeNorm p) ^
        Module.finrank F E
      ≤ (A ^ (m + 1)) ^ Module.finrank F E := pow_le_pow_left₀ hb0 hbase _
    _ ≤ (A ^ (m + 1)) ^ (n + 1) := pow_le_pow_right₀ (one_le_pow₀ hA) (by omega)
    _ = A ^ ((m + 1) * (n + 1)) := by rw [← pow_mul]

end Norms

variable {D : Datum}

theorem ne_of_cell {k X : ℕ} {e e' : GridRecord D k} {p q : PrimeIdeal D.F}
    (hp : p ∈ candidates D k X e) (hq : q ∈ candidates D k X e') (h : e.1 ≠ e'.1) : p ≠ q := by
  rintro rfl
  obtain ⟨-, -, h1, -⟩ := hp
  obtain ⟨-, -, h2, -⟩ := hq
  exact h (h1.symm.trans h2)

theorem not_mem_of_candidate {k X : ℕ} {e : GridRecord D k} {p : PrimeIdeal D.F}
    (hp : p ∈ candidates D k X e) : p ∉ enlargedSet D := by
  obtain ⟨h, -⟩ := hp
  exact h

theorem mem_candidates_of_padding {k X : ℕ} {e : GridRecord D k}
    {m : Fin (paddedLength D X e.1)} {p : PrimeIdeal D.F} (h : padding D k X e m = some p) :
    p ∈ candidates D k X e :=
  (padding_spec (exists_padding k X e)).1 m p h

def castVertex (fr : CubeFrame D) : (Fin fr.k → Bool) ≃ (Fin fr.prefixAxes.length → Bool) where
  toFun ν j := ν (Fin.cast (length_axisList _ _) j)
  invFun ε i := ε (Fin.cast (length_axisList _ _).symm i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem prefixEntry_castVertex (fr : CubeFrame D) (ν : Fin fr.k → Bool)
    (x z : Points fr.prefixAxes) (i : Fin fr.k) :
    fr.prefixEntry (vertex fr.prefixAxes (castVertex fr ν) x z) i =
      if ν i then fr.prefixEntry z i else fr.prefixEntry x i :=
  prefixEntry_vertex fr (castVertex fr ν) x z i

theorem rowSign_castVertex (fr : CubeFrame D)
    (Y : (Fin fr.prefixAxes.length → Bool) → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (q : Residue D fr.d.lattice 1) (g : Gal(D.L/D.F)) :
    rowSign fr Y q g = rowSign fr (fun ν => Y (castVertex fr ν)) q g := by
  have h : ∑ ε, fr.endpointPairing (Y ε g) q =
      ∑ ν, fr.endpointPairing (Y (castVertex fr ν) g) q :=
    (Fintype.sum_equiv (castVertex fr) (fun ν => fr.endpointPairing (Y (castVertex fr ν) g) q)
      (fun ε => fr.endpointPairing (Y ε g) q) fun _ => rfl).symm
  unfold rowSign
  rw [h]

end B0198.Moment.Means
