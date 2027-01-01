module

public import B0199.Moment.Means.MajorantCharacter
public import B0199.Moment.Means.ColourCount

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset
open B0198.Moment.Means (vertex flips)

theorem finrank_iSup_le {F L ι : Type*} [Field F] [Field L] [Algebra F L] [Fintype ι]
    (K : ι → IntermediateField F L) :
    Module.finrank F ↥(⨆ i, K i) ≤ ∏ i, Module.finrank F ↥(K i) := by
  classical
  rw [← Finset.sup_univ_eq_iSup]
  suffices h : ∀ s : Finset ι, Module.finrank F ↥(s.sup K) ≤ ∏ i ∈ s, Module.finrank F ↥(K i) from
    h univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, IntermediateField.finrank_bot, Finset.prod_empty]
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.prod_insert ha]
    exact (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ih)

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem vertex_le_prefixCompositum (fr : Shape D d m) (x z y : Points fr.prefixAxes)
    (ε : Fin fr.prefixAxes.length → Bool) :
    vertexField fr (vertex fr.prefixAxes ε x z) y ≤ prefixCompositum fr x z y :=
  le_iSup (fun ε => vertexField fr (vertex fr.prefixAxes ε x z) y) ε

theorem exists_root_prefixCompositum {fr : Shape D d m} {x z y : Points fr.prefixAxes}
    (hV : IsVertexFamily fr x z y) :
    ∃ ζ : prefixCompositum fr x z y, IsPrimitiveRoot ζ D.p := by
  obtain ⟨P₀, P₁, hx, hy, hc⟩ := hV fun _ => false
  have hmem : (zetaL D : D.L) ∈ prefixCompositum fr x z y := by
    refine vertex_le_prefixCompositum fr x z y (fun _ => false) ?_
    rw [vertexField_eq hx hy]
    exact hc.roots
  exact ⟨⟨_, hmem⟩, IsPrimitiveRoot.of_map_of_injective (f := (prefixCompositum fr x z y).val)
    hc.primitive (prefixCompositum fr x z y).val.injective⟩

theorem card_prefixPoints_le (fr : Shape D d m) (x z y : Points fr.prefixAxes) :
    (by classical exact pointPrimes fr x ∪ pointPrimes fr z ∪ pointPrimes fr y :
      Finset (PrimeIdeal D.F)).card ≤ 3 * (m - 2) := by
  classical
  have h1 := card_pointPrimes_le (fr := fr) x
  have h2 := card_pointPrimes_le (fr := fr) z
  have h3 := card_pointPrimes_le (fr := fr) y
  refine (card_union_le _ _).trans ?_
  have := card_union_le (pointPrimes fr x) (pointPrimes fr z)
  omega

open scoped Classical in
theorem compositum_bounds (hbd : Arith.PrefixFieldBoundsP) (d : LowDatum D) (m : ℕ) :
    ∃ (n : ℕ) (C : ℝ), ∀ (fr : Shape D d m) (x z y : Points fr.prefixAxes),
      IsVertexFamily fr x z y → ∀ [NumberField (prefixCompositum fr x z y)],
        Module.finrank ℚ (prefixCompositum fr x z y) ≤ n ∧
        Real.log (absoluteDiscriminant (prefixCompositum fr x z y)) ≤
          C * (1 + ∑ q ∈ pointPrimes fr x ∪ pointPrimes fr z ∪ pointPrimes fr y,
            Real.log (primeNorm q)) := by
  obtain ⟨J, C, h1, h2⟩ := hbd D d (m - 2)
  refine ⟨Module.finrank ℚ D.F * (D.p ^ (m - 2 + 2 ^ (m - 2) * D.n) *
    Module.finrank D.F (residualField D d.lattice)) ^ (2 ^ (m - 2)), C,
    fun fr x z y hV _ => ?_⟩
  have hV' := hV
  choose P₀ P₁ hx hy hc using hV'
  have hT : prefixCompositum fr x z y = ⨆ ε, prefixFieldP d (fr.prefixDifference (P₀ ε) (P₁ ε))
      (prefixSolution fr (P₀ ε) (P₁ ε)) :=
    iSup_congr fun ε => vertexField_eq (hx ε) (hy ε)
  have hadm : ∀ ε : Fin fr.prefixAxes.length → Bool,
      ((∀ i, (prefixPairs (P₀ ε) (P₁ ε) i).1 ∉ enlargedSet D ∧
        (prefixPairs (P₀ ε) (P₁ ε) i).2 ∉ enlargedSet D) ∧
      (∀ i, IsLocallyConstant (fr.prefixDifference (P₀ ε) (P₁ ε) i) ∧
        ∀ g h, fr.prefixDifference (P₀ ε) (P₁ ε) i (g * h) =
          fr.prefixDifference (P₀ ε) (P₁ ε) i g + fr.prefixDifference (P₀ ε) (P₁ ε) i h) ∧
      (∀ i (q : PrimeIdeal D.F), q ∉ enlargedSet D →
        (∀ j, q ≠ (prefixPairs (P₀ ε) (P₁ ε) j).1 ∧ q ≠ (prefixPairs (P₀ ε) (P₁ ε) j).2) →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F),
          fr.prefixDifference (P₀ ε) (P₁ ε) i g = 0) ∧
      PrefixProblemP d ↑fr.separators (prefixPairs (P₀ ε) (P₁ ε))
        (fr.prefixDifference (P₀ ε) (P₁ ε)) (prefixSolution fr (P₀ ε) (P₁ ε))) :=
    fun ε => ⟨(hc ε).outside, fun i => ⟨(hc ε).locallyConstant i, (hc ε).additive i⟩,
      (hc ε).etaUnramified, (hc ε).solution⟩
  have hR : ∀ ε i, (prefixPairs (P₀ ε) (P₁ ε) i).1 ∈
      pointPrimes fr x ∪ pointPrimes fr z ∪ pointPrimes fr y ∧
      (prefixPairs (P₀ ε) (P₁ ε) i).2 ∈ pointPrimes fr x ∪ pointPrimes fr z ∪ pointPrimes fr y :=
    fun ε i => ⟨mem_union_left _ (vertex_prime_mem hV ε (hx ε) i).1,
      mem_union_right _ (mem_pointPrimes (hy ε) i)⟩
  have hcard : Fintype.card (Fin fr.prefixAxes.length → Bool) ≤ 2 ^ (m - 2) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, length_prefixAxes]
  obtain ⟨-, -, hdisc⟩ := h2 (Fin fr.prefixAxes.length → Bool) (fun _ => ↑fr.separators)
    (fun ε => prefixPairs (P₀ ε) (P₁ ε)) (fun ε => fr.prefixDifference (P₀ ε) (P₁ ε))
    (fun ε => prefixSolution fr (P₀ ε) (P₁ ε))
    (pointPrimes fr x ∪ pointPrimes fr z ∪ pointPrimes fr y) hcard hadm hR
    (card_prefixPoints_le fr x z y)
  refine ⟨?_, ?_⟩
  · have hfd : ∀ ε, Module.finrank D.F ↥(prefixFieldP d (fr.prefixDifference (P₀ ε) (P₁ ε))
        (prefixSolution fr (P₀ ε) (P₁ ε))) ≤ D.p ^ (m - 2 + 2 ^ (m - 2) * D.n) *
          Module.finrank D.F (residualField D d.lattice) := by
      intro ε
      obtain ⟨-, -, -, ⟨a, ha, hdeg⟩, -⟩ := h1 _ _ _ _ (hadm ε)
      rw [hdeg]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right D.prime.out.pos ha)
    have hF : Module.finrank D.F (prefixCompositum fr x z y) ≤
        (D.p ^ (m - 2 + 2 ^ (m - 2) * D.n) * Module.finrank D.F (residualField D d.lattice)) ^
          (2 ^ (m - 2)) := by
      have key : ∀ T T' : IntermediateField D.F D.L, T = T' →
          Module.finrank D.F T' ≤ (D.p ^ (m - 2 + 2 ^ (m - 2) * D.n) *
            Module.finrank D.F (residualField D d.lattice)) ^ (2 ^ (m - 2)) →
          Module.finrank D.F T ≤ (D.p ^ (m - 2 + 2 ^ (m - 2) * D.n) *
            Module.finrank D.F (residualField D d.lattice)) ^ (2 ^ (m - 2)) := by
        rintro T T' rfl h
        exact h
      refine key _ _ hT ((finrank_iSup_le _).trans ?_)
      refine (Finset.prod_le_prod fun ε _ => hfd ε).trans ?_
      rw [Finset.prod_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        length_prefixAxes]
    rw [← Module.finrank_mul_finrank ℚ D.F (prefixCompositum fr x z y)]
    exact Nat.mul_le_mul_left _ hF
  · have key : ∀ T T' : IntermediateField D.F D.L, T = T' →
        (∀ [NumberField T'], Real.log (absoluteDiscriminant T') ≤
          C * (1 + ∑ q ∈ pointPrimes fr x ∪ pointPrimes fr z ∪ pointPrimes fr y,
            Real.log (primeNorm q))) →
        ∀ [NumberField T], Real.log (absoluteDiscriminant T) ≤
          C * (1 + ∑ q ∈ pointPrimes fr x ∪ pointPrimes fr z ∪ pointPrimes fr y,
            Real.log (primeNorm q)) := by
      rintro T T' rfl h _
      exact h
    exact key _ _ hT hdisc

end B0199.Moment.Means
