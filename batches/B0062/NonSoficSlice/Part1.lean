-- Modified for clarelab/math batch B0062: compatibility with Lean v4.36.0 and Mathlib fc4f59e (see NOTICE).
-- Cut from NonSoficGroup.lean of openai/ten-proofs (Apache-2.0), commit
-- 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6.  Changed for this package: a slice of its
-- declarations, five patches, module system, two files; see provenance/README.md.
module

public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Data.Finset.CastCard
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Set.FiniteExhaustion
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Tactic

/-!
Part 1 of the slice of `NonSoficGroup.lean` (openai/ten-proofs, Apache-2.0); see
`provenance/`.  The slice was one file of 10,509 lines; it is cut here, between two
top-level namespace blocks, only to respect the 10,000-line limit per file.
-/

@[expose] public section

noncomputable section

namespace SoficGroups

section

open Filter Topology

universe u v w

abbrev UnitaryRepresentation (G : Type u) (H : Type v) [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  G →* (H ≃ₗᵢ[ℂ] H)

open scoped Pointwise commutatorElement symmDiff

structure KazhdanPair (G : Type u) [Group G] where
  generators : Finset G
  kazhdanConstant : ℝ
  positive : 0 < kazhdanConstant
  invariant :
    ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (π : UnitaryRepresentation G H) (ξ : H),
      ‖ξ‖ = 1 →
      (∀ g ∈ generators, ‖π g ξ - ξ‖ < kazhdanConstant) →
      ∃ η : H, η ≠ 0 ∧ ∀ g : G, π g η = η

def normalizedHamming {Y : Type*} [Fintype Y] [DecidableEq Y]
    (p q : Equiv.Perm Y) : ℝ :=
  (hammingDist (fun y => p y) (fun y => q y) : ℝ) / Fintype.card Y

@[simp]
theorem normalizedHamming_self {Y : Type*} [Fintype Y] [DecidableEq Y]
    (p : Equiv.Perm Y) : normalizedHamming p p = 0 := by
  simp [normalizedHamming]

theorem normalizedHamming_comm {Y : Type*} [Fintype Y] [DecidableEq Y]
    (p q : Equiv.Perm Y) : normalizedHamming p q = normalizedHamming q p := by
  simp only [normalizedHamming, hammingDist_comm]

theorem normalizedHamming_nonneg {Y : Type*} [Fintype Y] [DecidableEq Y]
    (p q : Equiv.Perm Y) : 0 ≤ normalizedHamming p q := by
  unfold normalizedHamming
  positivity

theorem normalizedHamming_triangle {Y : Type*} [Fintype Y] [DecidableEq Y]
    (p q r : Equiv.Perm Y) :
    normalizedHamming p r ≤ normalizedHamming p q + normalizedHamming q r := by
  have h := hammingDist_triangle (fun y => p y) (fun y => q y) (fun y => r y)
  unfold normalizedHamming
  rw [← add_div]
  apply div_le_div_of_nonneg_right
  · exact_mod_cast h
  · positivity

theorem normalizedHamming_le_one {Y : Type*} [Fintype Y] [DecidableEq Y]
    (p q : Equiv.Perm Y) : normalizedHamming p q ≤ 1 := by
  have hcard :
      hammingDist (fun y => p y) (fun y => q y) ≤ Fintype.card Y :=
    hammingDist_le_card_fintype
  unfold normalizedHamming
  calc
    (hammingDist (fun y => p y) (fun y => q y) : ℝ) / Fintype.card Y ≤
        (Fintype.card Y : ℝ) / Fintype.card Y := by
      apply div_le_div_of_nonneg_right
      · exact_mod_cast hcard
      · positivity
    _ ≤ 1 := by
      by_cases h : Fintype.card Y = 0 <;> simp [h]

theorem normalizedHamming_mul_left {Y : Type*} [Fintype Y] [DecidableEq Y]
    (s p q : Equiv.Perm Y) :
    normalizedHamming (s * p) (s * q) = normalizedHamming p q := by
  have hdist :
      hammingDist (fun y => s (p y)) (fun y => s (q y)) =
        hammingDist (fun y => p y) (fun y => q y) :=
    hammingDist_comp (fun (_ : Y) (z : Y) => s z) (fun _ => s.injective)
  simp [normalizedHamming, Equiv.Perm.mul_apply, hdist]

theorem normalizedHamming_mul_right {Y : Type*} [Fintype Y] [DecidableEq Y]
    (s p q : Equiv.Perm Y) :
    normalizedHamming (p * s) (q * s) = normalizedHamming p q := by
  have hdist :
      hammingDist (fun y => (p * s) y) (fun y => (q * s) y) =
        hammingDist (fun y => p y) (fun y => q y) := by
    unfold hammingDist
    apply Finset.card_bij (fun y _ => s y)
    · intro y hy
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [Equiv.Perm.mul_apply] using (Finset.mem_filter.mp hy).2
    · intro y hy z hz h
      exact s.injective h
    · intro y hy
      refine ⟨s.symm y, ?_, by simp⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] using
        (Finset.mem_filter.mp hy).2
  unfold normalizedHamming
  exact congrArg
    (fun k : ℕ => (k : ℝ) / (Fintype.card Y : ℝ)) hdist

structure PermutationModel (G : Type*) [Group G] where
  size : ℕ
  size_pos : 0 < size
  action : G → Equiv.Perm (Fin size)
  map_one : action 1 = 1

structure GoodOn {G : Type*} [Group G]
    (M : PermutationModel G) (F : Finset G) (ε : ℝ) : Prop where
  multiplicative : ∀ g ∈ F, ∀ h ∈ F,
    normalizedHamming (M.action (g * h)) (M.action g * M.action h) < ε
  separated : ∀ g ∈ F, g ≠ 1 →
    1 - ε < normalizedHamming (M.action g) 1

theorem GoodOn.mono {G : Type*} [Group G] {M : PermutationModel G}
    {F F' : Finset G} {ε : ℝ} (h : GoodOn M F' ε) (hF : F ⊆ F') :
    GoodOn M F ε where
  multiplicative g hg k hk := h.multiplicative g (hF hg) k (hF hk)
  separated g hg hne := h.separated g (hF hg) hne

class Sofic (G : Type*) [Group G] : Prop where
  approximation : ∀ (F : Finset G) (ε : ℝ), 0 < ε → ε < 1 →
    ∃ M : PermutationModel G, GoodOn M F ε

structure SoficApproximation (G : Type*) [Group G] where
  model : ℕ → PermutationModel G
  multiplicative : ∀ g h : G,
    Tendsto
      (fun n => normalizedHamming
        ((model n).action (g * h)) ((model n).action g * (model n).action h))
      atTop (𝓝 0)
  separated : ∀ g : G, g ≠ 1 →
    Tendsto
      (fun n => normalizedHamming ((model n).action g) 1)
      atTop (𝓝 1)

def pullbackPermutationModel {G H : Type*} [Group G] [Group H]
    (f : H →* G) (M : PermutationModel G) : PermutationModel H where
  size := M.size
  size_pos := M.size_pos
  action h := M.action (f h)
  map_one := by simpa using M.map_one

def pullbackSoficApproximation {G H : Type*} [Group G] [Group H]
    (f : H →* G) (hf : Function.Injective f)
    (A : SoficApproximation G) : SoficApproximation H where
  model n := pullbackPermutationModel f (A.model n)
  multiplicative g h := by
    convert A.multiplicative (f g) (f h) using 1
    funext n
    change
      normalizedHamming ((A.model n).action (f (g * h)))
        ((A.model n).action (f g) * (A.model n).action (f h)) =
      normalizedHamming ((A.model n).action (f g * f h))
        ((A.model n).action (f g) * (A.model n).action (f h))
    rw [map_mul]
  separated g hg := by
    have hfg : f g ≠ 1 := by
      intro he
      apply hg
      apply hf
      simpa using he
    convert A.separated (f g) hfg using 1
    funext n
    rfl

theorem nonempty_soficApproximation_of_sofic
    (G : Type*) [Group G] [Countable G] [Sofic G] :
    Nonempty (SoficApproximation G) := by
  classical
  let K : Set.FiniteExhaustion (Set.univ : Set G) :=
    Set.countable_univ.finiteExhaustion
  let F : ℕ → Finset G := fun n => (K.finite n).toFinset
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hε_pos (n : ℕ) : 0 < ε n := by
    dsimp [ε]
    positivity
  have hε_lt (n : ℕ) : ε n < 1 := by
    dsimp [ε]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [div_lt_one (by linarith : (0 : ℝ) < n + 2)]
    linarith
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
      one_add_one_eq_two] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
  have hmem (g : G) : ∀ᶠ n in atTop, g ∈ F n := by
    have hg : g ∈ ⋃ n, K n := by
      rw [K.iUnion_eq]
      exact Set.mem_univ g
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (K.finite n).mem_toFinset.mpr (K.mono hn hi)
  have hchoose (n : ℕ) : ∃ M : PermutationModel G, GoodOn M (F n) (ε n) :=
    Sofic.approximation (F n) (ε n) (hε_pos n) (hε_lt n)
  let M : ℕ → PermutationModel G := fun n => (hchoose n).choose
  have hgood (n : ℕ) : GoodOn (M n) (F n) (ε n) :=
    (hchoose n).choose_spec
  refine ⟨{
    model := M
    multiplicative := ?_
    separated := ?_
  }⟩
  · intro g h
    refine squeeze_zero' (Eventually.of_forall fun n =>
      normalizedHamming_nonneg _ _) ?_ hε_lim
    filter_upwards [hmem g, hmem h] with n hg hh
    exact (hgood n).multiplicative g hg h hh |>.le
  · intro g hg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds.sub hε_lim))
      tendsto_const_nhds
    · filter_upwards [hmem g] with n hn
      exact ((hgood n).separated g hn hg).le
    · exact Eventually.of_forall fun n =>
        normalizedHamming_le_one _ _

structure LocalMultiplicativeOn {G : Type u} {H : Type v}
    [Group G] [Group H] (s : Finset G) (f : G → H) : Prop where
  map_one : f 1 = 1
  map_mul : ∀ x ∈ s, ∀ y ∈ s, f (x * y) = f x * f y

namespace LocalMultiplicativeOn

variable {G : Type u} {H : Type v} [Group G] [Group H]

theorem mono {s t : Finset G} {f : G → H}
    (h : LocalMultiplicativeOn t f) (hst : s ⊆ t) : LocalMultiplicativeOn s f where
  map_one := h.map_one
  map_mul x hx y hy := h.map_mul x (hst hx) y (hst hy)

end LocalMultiplicativeOn

def boundary {V ι : Type*} [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (A : Finset V) : ℕ :=
  ∑ i : ι, (A.filter fun x => σ i x ∉ A).card

def agreementSet {V : Type*} [Fintype V] [DecidableEq V]
    (c c' : Equiv.Perm V) : Finset V :=
  Finset.univ.filter (fun x => c x = c' x)

def permutationCommutationDefect {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (c : Equiv.Perm V) : ℕ :=
  ∑ i : ι, (Finset.univ.filter fun x => c (σ i x) ≠ σ i (c x)).card

theorem agreementSet_card_add_hammingDist {V : Type*}
    [Fintype V] [DecidableEq V] (c c' : Equiv.Perm V) :
    (agreementSet c c').card +
      hammingDist (fun x => c x) (fun x => c' x) = Fintype.card V := by
  simpa [agreementSet, hammingDist] using
    (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V)) (fun x => c x = c' x))

theorem boundary_agreementSet_le_commutationDefect {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (c c' : Equiv.Perm V) :
    boundary σ (agreementSet c c') ≤
      permutationCommutationDefect σ c +
        permutationCommutationDefect σ c' := by
  classical
  unfold boundary permutationCommutationDefect
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let B : Finset V :=
    Finset.univ.filter fun x => c (σ i x) ≠ σ i (c x)
  let B' : Finset V :=
    Finset.univ.filter fun x => c' (σ i x) ≠ σ i (c' x)
  have hsub :
      (agreementSet c c').filter (fun x => σ i x ∉ agreementSet c c') ⊆
        B ∪ B' := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hagree : c x = c' x :=
      (Finset.mem_filter.mp hx'.1).2
    have hdisagree : c (σ i x) ≠ c' (σ i x) := by
      intro heq
      exact hx'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
    by_cases hc : c (σ i x) = σ i (c x)
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hc'
      apply hdisagree
      calc
        c (σ i x) = σ i (c x) := hc
        _ = σ i (c' x) := congrArg (σ i) hagree
        _ = c' (σ i x) := hc'.symm
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le B B')

theorem hamming_dichotomy_of_expansion {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (h : ℝ)
    (hexp : ∀ A : Finset V,
      h * min (A.card : ℝ)
          ((Fintype.card V : ℝ) - A.card) ≤
        (boundary σ A : ℝ))
    (c c' : Equiv.Perm V) :
    h * (hammingDist (fun x => c x) (fun x => c' x) : ℝ) ≤
        (permutationCommutationDefect σ c +
          permutationCommutationDefect σ c' : ℕ) ∨
      h * ((Fintype.card V : ℝ) -
          hammingDist (fun x => c x) (fun x => c' x)) ≤
        (permutationCommutationDefect σ c +
          permutationCommutationDefect σ c' : ℕ) := by
  have hcard := agreementSet_card_add_hammingDist c c'
  have hcard' :
      ((agreementSet c c').card : ℝ) +
        (hammingDist (fun x => c x) (fun x => c' x) : ℝ) =
          Fintype.card V := by
    exact_mod_cast hcard
  have hboundary := boundary_agreementSet_le_commutationDefect σ c c'
  have hboundary' :
      (boundary σ (agreementSet c c') : ℝ) ≤
        (permutationCommutationDefect σ c +
          permutationCommutationDefect σ c' : ℕ) := by
    exact_mod_cast hboundary
  have hcut := (hexp (agreementSet c c')).trans hboundary'
  by_cases hhalf :
      ((agreementSet c c').card : ℝ) ≤
        (Fintype.card V : ℝ) - (agreementSet c c').card
  · right
    rw [min_eq_left hhalf] at hcut
    have hident :
        (Fintype.card V : ℝ) -
          hammingDist (fun x => c x) (fun x => c' x) =
            (agreementSet c c').card := by
      linarith [hcard']
    simpa [hident] using hcut
  · left
    rw [min_eq_right (le_of_not_ge hhalf)] at hcut
    have hident :
        (Fintype.card V : ℝ) - (agreementSet c c').card =
          hammingDist (fun x => c x) (fun x => c' x) := by
      linarith [hcard']
    simpa [hident] using hcut

def diagonalRadius (e : ℕ → ℕ → ℝ) (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun k => e n k < 1 / ((k : ℝ) + 1)) n

theorem diagonalRadius_tendsto_atTop (e : ℕ → ℕ → ℝ)
    (he : ∀ k, Tendsto (fun n => e n k) atTop (𝓝 0)) :
    Tendsto (diagonalRadius e) atTop atTop := by
  classical
  apply Filter.tendsto_atTop.2
  intro k
  have htol : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by
    positivity
  have herr : ∀ᶠ n in atTop, e n k < 1 / ((k : ℝ) + 1) :=
    (he k).eventually (gt_mem_nhds htol)
  filter_upwards [eventually_ge_atTop k, herr] with n hn hn'
  exact Nat.le_findGreatest hn hn'

theorem diagonalRadius_eventually_error_lt (e : ℕ → ℕ → ℝ)
    (he : ∀ k, Tendsto (fun n => e n k) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      e n (diagonalRadius e n) <
        1 / ((diagonalRadius e n : ℝ) + 1) := by
  classical
  have htol : (0 : ℝ) < 1 / ((0 : ℝ) + 1) := by
    norm_num
  have herr : ∀ᶠ n in atTop,
      e n 0 < 1 / ((0 : ℝ) + 1) :=
    (he 0).eventually (gt_mem_nhds htol)
  filter_upwards [herr] with n hn
  change
    (fun k : ℕ => e n k < 1 / ((k : ℝ) + 1))
      (Nat.findGreatest (fun k => e n k < 1 / ((k : ℝ) + 1)) n)
  exact Nat.findGreatest_spec
    (P := fun k => e n k < 1 / ((k : ℝ) + 1))
    (Nat.zero_le n) (by simpa using hn)

theorem diagonalRadius_error_tendsto_zero (e : ℕ → ℕ → ℝ)
    (hnonneg : ∀ n k, 0 ≤ e n k)
    (he : ∀ k, Tendsto (fun n => e n k) atTop (𝓝 0)) :
    Tendsto (fun n => e n (diagonalRadius e n)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ n in atTop,
      e n (diagonalRadius e n) ≤
        1 / ((diagonalRadius e n : ℝ) + 1) :=
    (diagonalRadius_eventually_error_lt e he).mono fun _ h => h.le
  have hlimit : Tendsto
      (fun n => 1 / ((diagonalRadius e n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (diagonalRadius_tendsto_atTop e he)
  exact squeeze_zero'
    (Eventually.of_forall fun n => hnonneg n (diagonalRadius e n))
    hbound hlimit

theorem exists_diverging_radius_with_vanishing_diagonal_error
    (e : ℕ → ℕ → ℝ) (hnonneg : ∀ n k, 0 ≤ e n k)
    (he : ∀ k, Tendsto (fun n => e n k) atTop (𝓝 0)) :
    ∃ r : ℕ → ℕ,
      Tendsto r atTop atTop ∧
        Tendsto (fun n => e n (r n)) atTop (𝓝 0) :=
  ⟨diagonalRadius e, diagonalRadius_tendsto_atTop e he,
    diagonalRadius_error_tendsto_zero e hnonneg he⟩

theorem finite_union_bad_density_tendsto_zero
    {α : ℕ → Type*} [∀ n, DecidableEq (α n)]
    {ι : Type*} (I : Finset ι)
    (V : ∀ n, Finset (α n)) (B : ∀ n, ι → Finset (α n))
    (hbad : ∀ i ∈ I, Tendsto
      (fun n => (((V n ∩ B n i).card : ℝ) / (V n).card))
      atTop (𝓝 0)) :
    Tendsto
      (fun n =>
        (((V n ∩ I.biUnion (B n)).card : ℝ) / (V n).card))
      atTop (𝓝 0) := by
  classical
  have hsum : Tendsto
      (fun n =>
        ∑ i ∈ I, (((V n ∩ B n i).card : ℝ) / (V n).card))
      atTop (𝓝 0) := by
    induction I using Finset.induction_on with
    | empty =>
        simp
    | @insert i I hi ih =>
        have hfirst := hbad i (Finset.mem_insert_self i I)
        have hrest := ih (fun j hj =>
          hbad j (Finset.mem_insert_of_mem hj))
        simpa [Finset.sum_insert, hi] using hfirst.add hrest
  refine squeeze_zero (fun n => by positivity) ?_ hsum
  intro n
  have hcard :
      ((V n ∩ I.biUnion (B n)).card : ℝ) ≤
        ∑ i ∈ I, ((V n ∩ B n i).card : ℝ) := by
    rw [Finset.inter_biUnion]
    exact_mod_cast
      (Finset.card_biUnion_le
        (s := I) (t := fun i => V n ∩ B n i))
  calc
    ((V n ∩ I.biUnion (B n)).card : ℝ) / (V n).card ≤
        (∑ i ∈ I, ((V n ∩ B n i).card : ℝ)) / (V n).card :=
      div_le_div_of_nonneg_right hcard (by positivity)
    _ = ∑ i ∈ I, (((V n ∩ B n i).card : ℝ) / (V n).card) :=
      Finset.sum_div _ _ _

namespace MatrixCorner

variable {ι A : Type*} [Fintype ι] [Ring A]

end MatrixCorner

section NoncommutativeElementaryGroup

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]

end NoncommutativeElementaryGroup

section FiniteGeneration

variable {R : Type*} [Ring R]

variable [Algebra (ZMod 2) R]

end FiniteGeneration

namespace SourceGeneration

open scoped commutatorElement

end SourceGeneration

namespace PrefixCompressionU

open scoped BigOperators

end PrefixCompressionU

namespace PrefixCompression

open scoped BigOperators

end PrefixCompression

namespace CheegerPoincare

open scoped BigOperators

noncomputable def upperLevel {V : Type*} [Fintype V]
    (f : V → ℝ) (a : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter fun x => a < f x

@[simp] theorem mem_upperLevel {V : Type*} [Fintype V]
    (f : V → ℝ) (a : ℝ) (x : V) :
    x ∈ upperLevel f a ↔ a < f x := by
  classical
  simp [upperLevel]

end CheegerPoincare

namespace ThompsonPrefixLocal

open scoped BigOperators

end ThompsonPrefixLocal

namespace ComponentMidrankVariance

open scoped BigOperators

end ComponentMidrankVariance

namespace ThompsonPrefixInsertion

open scoped BigOperators

end ThompsonPrefixInsertion

namespace MidrankPermutationEnergy

end MidrankPermutationEnergy

namespace RankArcCharging

open scoped BigOperators

end RankArcCharging

def permutationDistance {V : Type*} [Fintype V] [DecidableEq V]
    (p q : Equiv.Perm V) : ℕ :=
  hammingDist (fun x => p x) (fun x => q x)

@[simp]
theorem permutationDistance_self {V : Type*} [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) : permutationDistance p p = 0 := by
  simp [permutationDistance]

theorem permutationDistance_comm {V : Type*} [Fintype V] [DecidableEq V]
    (p q : Equiv.Perm V) : permutationDistance p q = permutationDistance q p := by
  exact hammingDist_comm _ _

theorem permutationDistance_triangle {V : Type*}
    [Fintype V] [DecidableEq V] (p q r : Equiv.Perm V) :
    permutationDistance p r ≤ permutationDistance p q + permutationDistance q r :=
  hammingDist_triangle _ _ _

theorem permutationDistance_mul_left {V : Type*}
    [Fintype V] [DecidableEq V] (s p q : Equiv.Perm V) :
    permutationDistance (s * p) (s * q) = permutationDistance p q := by
  have h := hammingDist_comp (fun (_ : V) (x : V) => s x)
    (x := fun x => p x) (y := fun x => q x) (fun _ => s.injective)
  simpa [permutationDistance, Equiv.Perm.mul_apply] using h

theorem permutationDistance_mul_right {V : Type*}
    [Fintype V] [DecidableEq V] (s p q : Equiv.Perm V) :
    permutationDistance (p * s) (q * s) = permutationDistance p q := by
  unfold permutationDistance hammingDist
  apply Finset.card_bij (fun x _ => s x)
  · intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [Equiv.Perm.mul_apply] using (Finset.mem_filter.mp hx).2
  · intro x hx y hy h
    exact s.injective h
  · intro y hy
    refine ⟨s.symm y, ?_, by simp⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] using
      (Finset.mem_filter.mp hy).2

theorem permutationDistance_mul_le {V : Type*}
    [Fintype V] [DecidableEq V] (p p' q q' : Equiv.Perm V) :
    permutationDistance (p * q) (p' * q') ≤
      permutationDistance p p' + permutationDistance q q' := by
  calc
    permutationDistance (p * q) (p' * q') ≤
        permutationDistance (p * q) (p' * q) +
          permutationDistance (p' * q) (p' * q') :=
      permutationDistance_triangle _ _ _
    _ = permutationDistance p p' + permutationDistance q q' := by
      rw [permutationDistance_mul_right, permutationDistance_mul_left]

theorem permutationDistance_inv {V : Type*}
    [Fintype V] [DecidableEq V] (p q : Equiv.Perm V) :
    permutationDistance p⁻¹ q⁻¹ = permutationDistance p q := by
  calc
    permutationDistance p⁻¹ q⁻¹ =
        permutationDistance (q * p⁻¹) (q * q⁻¹) :=
      (permutationDistance_mul_left q p⁻¹ q⁻¹).symm
    _ = permutationDistance (q * p⁻¹) 1 := by simp
    _ = permutationDistance ((q * p⁻¹) * p) (1 * p) :=
      (permutationDistance_mul_right p (q * p⁻¹) 1).symm
    _ = permutationDistance q p := by simp
    _ = permutationDistance p q := permutationDistance_comm q p

@[simp]
theorem permutationCommutationDefect_one {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) :
    permutationCommutationDefect σ 1 = 0 := by
  simp [permutationCommutationDefect]

theorem permutationCommutationDefect_inv {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (c : Equiv.Perm V) :
    permutationCommutationDefect σ c⁻¹ = permutationCommutationDefect σ c := by
  classical
  unfold permutationCommutationDefect
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.card_bij (fun x _ => c⁻¹ x)
  · intro x hx
    have hbad := (Finset.mem_filter.mp hx).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro heq
    apply hbad
    apply c.injective
    simpa using heq.symm
  · intro x hx y hy heq
    exact (c⁻¹).injective heq
  · intro y hy
    have hbad := (Finset.mem_filter.mp hy).2
    refine ⟨c y, ?_, by simp⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro heq
    apply hbad
    have heq' := congrArg c heq
    simpa using heq'.symm

theorem permutationCommutationDefect_mul_le {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (p q : Equiv.Perm V) :
    permutationCommutationDefect σ (p * q) ≤
      permutationCommutationDefect σ p + permutationCommutationDefect σ q := by
  classical
  unfold permutationCommutationDefect
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let Bp : Finset V :=
    Finset.univ.filter fun x => p (σ i x) ≠ σ i (p x)
  let Bq : Finset V :=
    Finset.univ.filter fun x => q (σ i x) ≠ σ i (q x)
  let C : Finset V :=
    Finset.univ.filter fun x => q x ∈ Bp
  have hC : C.card = Bp.card := by
    apply Finset.card_bij (fun x _ => q x)
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy hxy
      exact q.injective hxy
    · intro y hy
      refine ⟨q.symm y, ?_, by simp⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using hy⟩
  have hsub :
      (Finset.univ.filter fun x =>
        (p * q) (σ i x) ≠ σ i ((p * q) x)) ⊆ Bq ∪ C := by
    intro x hx
    have hbad := (Finset.mem_filter.mp hx).2
    by_cases hq : q (σ i x) = σ i (q x)
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hp
      apply hbad
      simpa [Equiv.Perm.mul_apply, hq] using hp
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
  calc
    (Finset.univ.filter fun x =>
      (p * q) (σ i x) ≠ σ i ((p * q) x)).card ≤
        (Bq ∪ C).card := Finset.card_le_card hsub
    _ ≤ Bq.card + C.card := Finset.card_union_le Bq C
    _ = Bp.card + Bq.card := by rw [hC, Nat.add_comm]

structure AlmostCentralizerElement {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (tolerance : ℕ) where
  permutation : Equiv.Perm V
  defect_le : permutationCommutationDefect σ permutation ≤ tolerance

@[ext (iff := false)]
theorem AlmostCentralizerElement.ext {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    {σ : ι → Equiv.Perm V} {tolerance : ℕ}
    (p q : AlmostCentralizerElement σ tolerance)
    (h : p.permutation = q.permutation) : p = q := by
  cases p with
  | mk p hp =>
    cases q with
    | mk q hq =>
      cases h
      rfl

instance almostCentralizerElementFinite {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (tolerance : ℕ) :
    Finite (AlmostCentralizerElement σ tolerance) :=
  Finite.of_injective (fun p => p.permutation)
    (fun p q hpq => AlmostCentralizerElement.ext p q hpq)

structure AlmostCentralizerGap {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (tolerance : ℕ) : Prop where
  dichotomy : ∀ p q : AlmostCentralizerElement σ tolerance,
    5 * permutationDistance p.permutation q.permutation ≤ Fintype.card V ∨
      4 * Fintype.card V <
        5 * permutationDistance p.permutation q.permutation

theorem almostCentralizerGap_of_expansion {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (tolerance : ℕ) (h : ℝ)
    (hpositive : 0 < h)
    (hexp : ∀ A : Finset V,
      h * min (A.card : ℝ)
          ((Fintype.card V : ℝ) - A.card) ≤ (boundary σ A : ℝ))
    (hsmall : (10 : ℝ) * tolerance < h * Fintype.card V) :
    AlmostCentralizerGap σ tolerance := by
  constructor
  intro p q
  have hdef :
      ((permutationCommutationDefect σ p.permutation +
        permutationCommutationDefect σ q.permutation : ℕ) : ℝ) ≤
          2 * (tolerance : ℝ) := by
    have hnat : permutationCommutationDefect σ p.permutation +
        permutationCommutationDefect σ q.permutation ≤ 2 * tolerance := by
      have hp := p.defect_le
      have hq := q.defect_le
      omega
    exact_mod_cast hnat
  rcases hamming_dichotomy_of_expansion σ h hexp p.permutation q.permutation with
    hnear | hfar
  · left
    by_contra hnot
    have hlarge : Fintype.card V <
        5 * permutationDistance p.permutation q.permutation :=
      Nat.lt_of_not_ge hnot
    have hlarge' : (Fintype.card V : ℝ) <
        5 * (permutationDistance p.permutation q.permutation : ℝ) := by
      exact_mod_cast hlarge
    have hpos : 0 < h *
        (5 * (permutationDistance p.permutation q.permutation : ℝ) -
          Fintype.card V) :=
      mul_pos hpositive (sub_pos.mpr hlarge')
    change h * (permutationDistance p.permutation q.permutation : ℝ) ≤ _
      at hnear
    nlinarith
  · right
    by_contra hnot
    have hlarge :
        5 * permutationDistance p.permutation q.permutation ≤
          4 * Fintype.card V := Nat.le_of_not_gt hnot
    have hlarge' :
        5 * (permutationDistance p.permutation q.permutation : ℝ) ≤
          4 * (Fintype.card V : ℝ) := by
      exact_mod_cast hlarge
    have hpos : 0 ≤ h *
        (4 * (Fintype.card V : ℝ) -
          5 * (permutationDistance p.permutation q.permutation : ℝ)) :=
      mul_nonneg hpositive.le (sub_nonneg.mpr hlarge')
    change h * ((Fintype.card V : ℝ) -
      permutationDistance p.permutation q.permutation) ≤ _ at hfar
    nlinarith

def almostCentralizerSetoid {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (tolerance : ℕ)
    (hgap : AlmostCentralizerGap σ tolerance) :
    Setoid (AlmostCentralizerElement σ tolerance) where
  r p q := 5 * permutationDistance p.permutation q.permutation ≤ Fintype.card V
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      simp
    · intro p q hpq
      simpa [permutationDistance_comm q.permutation p.permutation] using hpq
    · intro p q r hpq hqr
      rcases hgap.dichotomy p r with hclose | hfar
      · exact hclose
      · have htri := permutationDistance_triangle
          p.permutation q.permutation r.permutation
        omega

abbrev AlmostCentralizerClusters {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (tolerance : ℕ)
    (hgap : AlmostCentralizerGap σ tolerance) :=
  Quotient (almostCentralizerSetoid σ tolerance hgap)

def almostCentralizerCluster {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    {σ : ι → Equiv.Perm V} {tolerance : ℕ}
    (hgap : AlmostCentralizerGap σ tolerance)
    (p : AlmostCentralizerElement σ tolerance) :
    AlmostCentralizerClusters σ tolerance hgap :=
  Quotient.mk (almostCentralizerSetoid σ tolerance hgap) p

structure AlmostCentralizerRepair {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (tolerance : ℕ) where
  correct : Equiv.Perm V → Equiv.Perm V
  corrected_defect : ∀ p q : AlmostCentralizerElement σ tolerance,
    permutationCommutationDefect σ
      (correct (p.permutation * q.permutation)) ≤ tolerance
  corrected_distance : ∀ p q : AlmostCentralizerElement σ tolerance,
    5 * permutationDistance
      (correct (p.permutation * q.permutation))
      (p.permutation * q.permutation) ≤ Fintype.card V

structure HasAlmostCentralizerImprovement {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (tolerance : ℕ) : Prop where
  improve : ∀ p : Equiv.Perm V,
    permutationCommutationDefect σ p ≤ 2 * tolerance →
      ∃ q : Equiv.Perm V,
        permutationCommutationDefect σ q ≤ tolerance ∧
          5 * permutationDistance q p ≤ Fintype.card V

def almostCentralizerRepairOfImprovement {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    {σ : ι → Equiv.Perm V} {tolerance : ℕ}
    (h : HasAlmostCentralizerImprovement σ tolerance) :
    AlmostCentralizerRepair σ tolerance := by
  classical
  let correction : Equiv.Perm V → Equiv.Perm V := fun p =>
    if hp : permutationCommutationDefect σ p ≤ 2 * tolerance then
      (h.improve p hp).choose
    else p
  refine ⟨correction, ?_, ?_⟩
  · intro p q
    have hprod := permutationCommutationDefect_mul_le σ
      p.permutation q.permutation
    have hp := p.defect_le
    have hq := q.defect_le
    have hgood : permutationCommutationDefect σ
        (p.permutation * q.permutation) ≤ 2 * tolerance := by
      omega
    change permutationCommutationDefect σ
      (correction (p.permutation * q.permutation)) ≤ tolerance
    simpa [correction, hgood] using
      (h.improve (p.permutation * q.permutation) hgood).choose_spec.1
  · intro p q
    have hprod := permutationCommutationDefect_mul_le σ
      p.permutation q.permutation
    have hp := p.defect_le
    have hq := q.defect_le
    have hgood : permutationCommutationDefect σ
        (p.permutation * q.permutation) ≤ 2 * tolerance := by
      omega
    change 5 * permutationDistance
      (correction (p.permutation * q.permutation))
      (p.permutation * q.permutation) ≤ Fintype.card V
    simpa [correction, hgood] using
      (h.improve (p.permutation * q.permutation) hgood).choose_spec.2

def correctedAlmostCentralizerProduct {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    {σ : ι → Equiv.Perm V} {tolerance : ℕ}
    (R : AlmostCentralizerRepair σ tolerance)
    (p q : AlmostCentralizerElement σ tolerance) :
    AlmostCentralizerElement σ tolerance :=
  ⟨R.correct (p.permutation * q.permutation), R.corrected_defect p q⟩

theorem correctedAlmostCentralizerProduct_congr {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    {σ : ι → Equiv.Perm V} {tolerance : ℕ}
    (hgap : AlmostCentralizerGap σ tolerance)
    (R : AlmostCentralizerRepair σ tolerance)
    {p p' q q' : AlmostCentralizerElement σ tolerance}
    (hp : 5 * permutationDistance p.permutation p'.permutation ≤
      Fintype.card V)
    (hq : 5 * permutationDistance q.permutation q'.permutation ≤
      Fintype.card V) :
    5 * permutationDistance
      (correctedAlmostCentralizerProduct R p q).permutation
      (correctedAlmostCentralizerProduct R p' q').permutation ≤
        Fintype.card V := by
  let a := correctedAlmostCentralizerProduct R p q
  let b := correctedAlmostCentralizerProduct R p' q'
  have ha := R.corrected_distance p q
  have hb := R.corrected_distance p' q'
  have hmul := permutationDistance_mul_le
    p.permutation p'.permutation q.permutation q'.permutation
  have htri₁ := permutationDistance_triangle a.permutation
    (p.permutation * q.permutation) b.permutation
  have htri₂ := permutationDistance_triangle
    (p.permutation * q.permutation)
    (p'.permutation * q'.permutation) b.permutation
  have hsym :
      permutationDistance (p'.permutation * q'.permutation) b.permutation =
        permutationDistance b.permutation
          (p'.permutation * q'.permutation) :=
    permutationDistance_comm _ _
  change 5 * permutationDistance a.permutation b.permutation ≤
    Fintype.card V
  rcases hgap.dichotomy a b with hclose | hfar
  · exact hclose
  · change 4 * Fintype.card V <
      5 * permutationDistance a.permutation b.permutation at hfar
    change 5 * permutationDistance a.permutation
      (p.permutation * q.permutation) ≤ Fintype.card V at ha
    change 5 * permutationDistance b.permutation
      (p'.permutation * q'.permutation) ≤ Fintype.card V at hb
    omega

def almostCentralizerClusterMul {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    {σ : ι → Equiv.Perm V} {tolerance : ℕ}
    (hgap : AlmostCentralizerGap σ tolerance)
    (R : AlmostCentralizerRepair σ tolerance) :
    AlmostCentralizerClusters σ tolerance hgap →
      AlmostCentralizerClusters σ tolerance hgap →
        AlmostCentralizerClusters σ tolerance hgap :=
  Quotient.map₂ (correctedAlmostCentralizerProduct R)
    (fun _ _ hp _ _ hq =>
      correctedAlmostCentralizerProduct_congr hgap R hp hq)

def almostCentralizerOne {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (tolerance : ℕ) :
    AlmostCentralizerElement σ tolerance :=
  ⟨1, by simp⟩

def almostCentralizerInverse {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    {σ : ι → Equiv.Perm V} {tolerance : ℕ}
    (p : AlmostCentralizerElement σ tolerance) :
    AlmostCentralizerElement σ tolerance :=
  ⟨p.permutation⁻¹, by
    rw [permutationCommutationDefect_inv]
    exact p.defect_le⟩

def almostCentralizerClusterInv {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    {σ : ι → Equiv.Perm V} {tolerance : ℕ}
    (hgap : AlmostCentralizerGap σ tolerance) :
    AlmostCentralizerClusters σ tolerance hgap →
      AlmostCentralizerClusters σ tolerance hgap :=
  Quotient.map almostCentralizerInverse (by
    intro p q hpq
    change 5 * permutationDistance p.permutation⁻¹ q.permutation⁻¹ ≤
      Fintype.card V
    rwa [permutationDistance_inv])

theorem correctedAlmostCentralizerProduct_assoc {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    {σ : ι → Equiv.Perm V} {tolerance : ℕ}
    (hgap : AlmostCentralizerGap σ tolerance)
    (R : AlmostCentralizerRepair σ tolerance)
    (p q r : AlmostCentralizerElement σ tolerance) :
    5 * permutationDistance
      (correctedAlmostCentralizerProduct R
        (correctedAlmostCentralizerProduct R p q) r).permutation
      (correctedAlmostCentralizerProduct R p
        (correctedAlmostCentralizerProduct R q r)).permutation ≤
        Fintype.card V := by
  let a := correctedAlmostCentralizerProduct R p q
  let b := correctedAlmostCentralizerProduct R q r
  let l := correctedAlmostCentralizerProduct R a r
  let t := correctedAlmostCentralizerProduct R p b
  have hl := R.corrected_distance a r
  have ht := R.corrected_distance p b
  have ha := R.corrected_distance p q
  have hb := R.corrected_distance q r
  have ha' :
      5 * permutationDistance
        (a.permutation * r.permutation)
        ((p.permutation * q.permutation) * r.permutation) ≤
          Fintype.card V := by
    rw [permutationDistance_mul_right]
    exact ha
  have hb' :
      5 * permutationDistance
        ((p.permutation * q.permutation) * r.permutation)
        (p.permutation * b.permutation) ≤ Fintype.card V := by
    rw [mul_assoc, permutationDistance_mul_left,
      permutationDistance_comm]
    exact hb
  have ht' :
      5 * permutationDistance
        (p.permutation * b.permutation) t.permutation ≤
          Fintype.card V := by
    rw [permutationDistance_comm]
    exact ht
  have htri₁ := permutationDistance_triangle l.permutation
    (a.permutation * r.permutation) t.permutation
  have htri₂ := permutationDistance_triangle
    (a.permutation * r.permutation)
    ((p.permutation * q.permutation) * r.permutation) t.permutation
  have htri₃ := permutationDistance_triangle
    ((p.permutation * q.permutation) * r.permutation)
    (p.permutation * b.permutation) t.permutation
  change 5 * permutationDistance l.permutation t.permutation ≤
    Fintype.card V
  rcases hgap.dichotomy l t with hclose | hfar
  · exact hclose
  · change 4 * Fintype.card V <
      5 * permutationDistance l.permutation t.permutation at hfar
    change 5 * permutationDistance l.permutation
      (a.permutation * r.permutation) ≤ Fintype.card V at hl
    omega

@[instance_reducible]
def almostCentralizerClusterGroup {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    {σ : ι → Equiv.Perm V} {tolerance : ℕ}
    (hgap : AlmostCentralizerGap σ tolerance)
    (R : AlmostCentralizerRepair σ tolerance) :
    Group (AlmostCentralizerClusters σ tolerance hgap) := by
  letI : One (AlmostCentralizerClusters σ tolerance hgap) :=
    ⟨almostCentralizerCluster hgap (almostCentralizerOne σ tolerance)⟩
  letI : Mul (AlmostCentralizerClusters σ tolerance hgap) :=
    ⟨almostCentralizerClusterMul hgap R⟩
  letI : Inv (AlmostCentralizerClusters σ tolerance hgap) :=
    ⟨almostCentralizerClusterInv hgap⟩
  apply Group.ofLeftAxioms
  · intro x y z
    induction x, y, z using Quotient.inductionOn₃ with
    | _ p q r =>
      apply Quotient.sound
      exact correctedAlmostCentralizerProduct_assoc hgap R p q r
  · intro x
    induction x using Quotient.inductionOn with
    | _ p =>
      apply Quotient.sound
      change 5 * permutationDistance
        (R.correct (1 * p.permutation)) p.permutation ≤ Fintype.card V
      simpa [almostCentralizerOne] using
        R.corrected_distance (almostCentralizerOne σ tolerance) p
  · intro x
    induction x using Quotient.inductionOn with
    | _ p =>
      apply Quotient.sound
      change 5 * permutationDistance
        (R.correct (p.permutation⁻¹ * p.permutation)) 1 ≤ Fintype.card V
      simpa [almostCentralizerInverse] using
        R.corrected_distance (almostCentralizerInverse p) p

structure ExpandingCentralizerFiniteModel (G : Type*) [Group G]
    (F : Finset G) where
  vertices : Type
  [verticesFintype : Fintype vertices]
  [verticesDecidableEq : DecidableEq vertices]
  generatorIndex : Type
  [generatorFintype : Fintype generatorIndex]
  generators : generatorIndex → Equiv.Perm vertices
  tolerance : ℕ
  cheeger : ℝ
  cheeger_positive : 0 < cheeger
  expansion : ∀ A : Finset vertices,
    cheeger * min (A.card : ℝ)
        ((Fintype.card vertices : ℝ) - A.card) ≤
      (boundary generators A : ℝ)
  small : (10 : ℝ) * tolerance < cheeger * Fintype.card vertices
  repair : AlmostCentralizerRepair generators tolerance
  approximation : G → AlmostCentralizerElement generators tolerance
  map_one : (approximation 1).permutation = 1
  multiplicative : ∀ x ∈ F, ∀ y ∈ F,
    5 * permutationDistance (approximation (x * y)).permutation
      ((approximation x).permutation * (approximation y).permutation) ≤
        Fintype.card vertices
  separated : ∀ x ∈ F, ∀ y ∈ F, x ≠ y →
    Fintype.card vertices <
      5 * permutationDistance
        (approximation x).permutation (approximation y).permutation

instance expandingCentralizerFiniteModelVerticesFintype
    {G : Type*} [Group G] {F : Finset G}
    (M : ExpandingCentralizerFiniteModel G F) : Fintype M.vertices :=
  M.verticesFintype

instance expandingCentralizerFiniteModelVerticesDecidableEq
    {G : Type*} [Group G] {F : Finset G}
    (M : ExpandingCentralizerFiniteModel G F) : DecidableEq M.vertices :=
  M.verticesDecidableEq

instance expandingCentralizerFiniteModelGeneratorFintype
    {G : Type*} [Group G] {F : Finset G}
    (M : ExpandingCentralizerFiniteModel G F) : Fintype M.generatorIndex :=
  M.generatorFintype

def expandingCentralizerFiniteModelOfImprovement
    {G : Type*} [Group G] (F : Finset G)
    {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
    (σ : ι → Equiv.Perm V) (tolerance : ℕ) (h : ℝ)
    (hpositive : 0 < h)
    (hexp : ∀ A : Finset V,
      h * min (A.card : ℝ)
        ((Fintype.card V : ℝ) - A.card) ≤ (boundary σ A : ℝ))
    (hsmall : (10 : ℝ) * tolerance < h * Fintype.card V)
    (himprove : HasAlmostCentralizerImprovement σ tolerance)
    (f : G → AlmostCentralizerElement σ tolerance)
    (hone : (f 1).permutation = 1)
    (hmul : ∀ x ∈ F, ∀ y ∈ F,
      5 * permutationDistance (f (x * y)).permutation
        ((f x).permutation * (f y).permutation) ≤ Fintype.card V)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y →
      Fintype.card V < 5 * permutationDistance
        (f x).permutation (f y).permutation) :
    ExpandingCentralizerFiniteModel G F where
  vertices := V
  verticesFintype := inferInstance
  verticesDecidableEq := inferInstance
  generatorIndex := ι
  generatorFintype := inferInstance
  generators := σ
  tolerance := tolerance
  cheeger := h
  cheeger_positive := hpositive
  expansion := hexp
  small := hsmall
  repair := almostCentralizerRepairOfImprovement himprove
  approximation := f
  map_one := hone
  multiplicative := hmul
  separated := hsep

namespace ExceptionalRankOffset

open Filter Topology
open scoped BigOperators

end ExceptionalRankOffset

namespace ThompsonPrefixInsertion

end ThompsonPrefixInsertion

universe u₁ u₂ u₃

section ElementaryRingQuotient

variable {ι : Type u₁} {R : Type u₂} {S : Type u₃}
  [Fintype ι] [DecidableEq ι]
  [Ring R] [Ring S]

end ElementaryRingQuotient

namespace CompressionCriterion

open Filter Topology

theorem normalizedHamming_distinct_tendsto
    {G : Type*} [Group G]
    (A : SoficGroups.SoficApproximation G)
    {g h : G} (hne : g ≠ h) :
    Tendsto
      (fun n => SoficGroups.normalizedHamming
        ((A.model n).action g) ((A.model n).action h))
      atTop (𝓝 1) := by
  have hdifference : g * h⁻¹ ≠ 1 := by
    intro he
    apply hne
    have := congrArg (fun x : G => x * h) he
    simpa using this
  have hseparation := A.separated (g * h⁻¹) hdifference
  have hmultiplication := A.multiplicative (g * h⁻¹) h
  have hlower (n : ℕ) :
      SoficGroups.normalizedHamming
        ((A.model n).action (g * h⁻¹)) 1 -
          SoficGroups.normalizedHamming
            ((A.model n).action ((g * h⁻¹) * h))
            ((A.model n).action (g * h⁻¹) *
              (A.model n).action h) ≤
        SoficGroups.normalizedHamming
          ((A.model n).action g) ((A.model n).action h) := by
    have htriangle := SoficGroups.normalizedHamming_triangle
      ((A.model n).action (g * h⁻¹) * (A.model n).action h)
      ((A.model n).action g)
      ((A.model n).action h)
    have hright := SoficGroups.normalizedHamming_mul_right
      ((A.model n).action h) ((A.model n).action (g * h⁻¹)) 1
    have hsym := SoficGroups.normalizedHamming_comm
      ((A.model n).action g)
      ((A.model n).action (g * h⁻¹) * (A.model n).action h)
    have hword : (g * h⁻¹) * h = g := by simp
    rw [hword] at *
    simp only [one_mul] at hright
    linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto
      (fun n => SoficGroups.normalizedHamming
        ((A.model n).action (g * h⁻¹)) 1 -
          SoficGroups.normalizedHamming
            ((A.model n).action ((g * h⁻¹) * h))
            ((A.model n).action (g * h⁻¹) * (A.model n).action h))
      atTop (𝓝 1) by
        simpa using hseparation.sub hmultiplication)
    tendsto_const_nhds
  · exact hlower
  · intro n
    exact SoficGroups.normalizedHamming_le_one _ _

end CompressionCriterion

def permutationGraph {V : Type*} [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) : Finset (V × V) :=
  Finset.univ.image fun x => (x, p x)

theorem mem_permutationGraph {V : Type*}
    [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (x y : V) :
    (x, y) ∈ permutationGraph p ↔ y = p x := by
  simp [permutationGraph, eq_comm]

theorem boundary_permutationGraph_eq_commutationDefect
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (p : Equiv.Perm V) :
    boundary (fun i => (σ i).prodCongr (σ i)) (permutationGraph p) =
      permutationCommutationDefect σ p := by
  classical
  unfold boundary permutationCommutationDefect
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.card_bij (fun z _ => z.1)
  · intro z hz
    obtain ⟨hzgraph, hzbad⟩ := Finset.mem_filter.mp hz
    have hzsecond : z.2 = p z.1 :=
      (mem_permutationGraph p z.1 z.2).mp hzgraph
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hcommute
    apply hzbad
    apply (mem_permutationGraph p (σ i z.1) (σ i z.2)).mpr
    simpa [hzsecond] using hcommute.symm
  · intro z hz w hw hfirst
    obtain ⟨hzgraph, _⟩ := Finset.mem_filter.mp hz
    obtain ⟨hwgraph, _⟩ := Finset.mem_filter.mp hw
    have hzsecond := (mem_permutationGraph p z.1 z.2).mp hzgraph
    have hwsecond := (mem_permutationGraph p w.1 w.2).mp hwgraph
    apply Prod.ext hfirst
    simpa [hzsecond, hwsecond] using congrArg p hfirst
  · intro x hx
    obtain ⟨_, hbad⟩ := Finset.mem_filter.mp hx
    refine ⟨(x, p x), ?_, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨(mem_permutationGraph p x (p x)).mpr rfl, ?_⟩
    intro hgraph
    have hcommute :=
      (mem_permutationGraph p (σ i x) (σ i (p x))).mp hgraph
    exact hbad hcommute.symm

theorem kazhdan_generator_displacement
    {G : Type u} {H : Type v} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : KazhdanPair.{u, v} G)
    (π : UnitaryRepresentation G H)
    (hfixed : ∀ η : H, (∀ g : G, π g η = η) → η = 0)
    (ξ : H) (hξ : ξ ≠ 0) :
    ∃ g ∈ P.generators,
      P.kazhdanConstant * ‖ξ‖ ≤ ‖π g ξ - ξ‖ := by
  classical
  by_contra h
  push Not at h
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let z : ℂ := (‖ξ‖ : ℂ)⁻¹
  let ζ : H := z • ξ
  have hζ : ‖ζ‖ = 1 := by
    dsimp [ζ, z]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hnorm]
    exact inv_mul_cancel₀ (ne_of_gt hnorm)
  have hζsmall : ∀ g ∈ P.generators,
      ‖π g ζ - ζ‖ < P.kazhdanConstant := by
    intro g hg
    have hscale :
        ‖π g ζ - ζ‖ = ‖ξ‖⁻¹ * ‖π g ξ - ξ‖ := by
      dsimp [ζ, z]
      rw [map_smul, ← smul_sub, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hnorm]
    rw [hscale]
    calc
      ‖ξ‖⁻¹ * ‖π g ξ - ξ‖ <
          ‖ξ‖⁻¹ * (P.kazhdanConstant * ‖ξ‖) :=
        mul_lt_mul_of_pos_left (h g hg) (inv_pos.mpr hnorm)
      _ = P.kazhdanConstant := by
        field_simp
  obtain ⟨η, hη, hηfixed⟩ := P.invariant H π ζ hζ hζsmall
  exact hη (hfixed η hηfixed)

namespace ThompsonPrefixInsertion

open scoped commutatorElement

end ThompsonPrefixInsertion

namespace LeavittElementaryMorita

open scoped BigOperators commutatorElement

section ElementaryBlockFlattening

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Ring R]

end ElementaryBlockFlattening

section ElementaryReindexing

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Ring R]

end ElementaryReindexing

section ElementaryCoefficientEquivalence

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι]
  [Ring R] [Ring S]

end ElementaryCoefficientEquivalence

end LeavittElementaryMorita

namespace ThompsonFiniteGeneration

open ThompsonPrefixInsertion

end ThompsonFiniteGeneration

end

section

open Filter Topology

section ThreeProjectionSumOfSquares

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

end ThreeProjectionSumOfSquares

section TwoOrthogonalSectors

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

end TwoOrthogonalSectors

section ThreeOrthogonalProjections

variable {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

variable (V : Fin 3 → Submodule ℂ H)
  [∀ i, (V i).HasOrthogonalProjection]

end ThreeOrthogonalProjections

section ThreeFiniteUnitaryFixedSpaces

universe u₂ v₂

end ThreeFiniteUnitaryFixedSpaces

end

namespace ErshovJaikinFiniteSpectral

open Filter Topology

universe u v

section FiniteUnitaryAveraging

variable {G : Type u} {H : Type v} [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

end FiniteUnitaryAveraging

end ErshovJaikinFiniteSpectral

section

open scoped BigOperators commutatorElement

section ActualBlockRoots

variable {R : Type*} [Ring R] [Algebra (ZMod 2) R]

end ActualBlockRoots

universe u₁ v₁

section FiniteSubgroupAveraging

variable {G : Type*} {H : Type*} [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

end FiniteSubgroupAveraging

end

section

open scoped BigOperators commutatorElement

universe u

section BinaryCoefficientSpan

variable {R : Type u} [Ring R] [Algebra (ZMod 2) R]

end BinaryCoefficientSpan

section FiniteBlockRoots

variable {R : Type u} [Ring R] [Algebra (ZMod 2) R]

end FiniteBlockRoots

end

section

open scoped BigOperators

universe vSharp

end

section

open scoped BigOperators

end

namespace KunThomFiberCoarea

def firstFiber {V : Type*} [DecidableEq V]
    (U : Finset (V × V)) (x : V) : Finset (V × V) :=
  U.filter (fun z => z.1 = x)

def secondFiber {V : Type*} [DecidableEq V]
    (U : Finset (V × V)) (x : V) : Finset (V × V) :=
  U.filter (fun z => z.2 = x)

def firstMultiplicity {V : Type*} [DecidableEq V]
    (U : Finset (V × V)) (x : V) : ℕ :=
  (firstFiber U x).card

def secondMultiplicity {V : Type*} [DecidableEq V]
    (U : Finset (V × V)) (x : V) : ℕ :=
  (secondFiber U x).card

theorem sum_firstFiber_card {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset (V × V)) :
    (∑ x : V, (firstFiber U x).card) = U.card := by
  classical
  simpa [firstFiber] using
    (Finset.card_eq_sum_card_fiberwise
      (f := Prod.fst) (s := U) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm

theorem sum_secondFiber_card {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset (V × V)) :
    (∑ x : V, (secondFiber U x).card) = U.card := by
  classical
  simpa [secondFiber] using
    (Finset.card_eq_sum_card_fiberwise
      (f := Prod.snd) (s := U) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm

theorem natDist_card_le_sdiff {α : Type*} [DecidableEq α]
    (A B : Finset α) :
    Nat.dist A.card B.card ≤ (A \ B).card + (B \ A).card := by
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A
  have hinter : (A ∩ B).card = (B ∩ A).card := by
    rw [Finset.inter_comm]
  by_cases h : A.card ≤ B.card
  · rw [Nat.dist_eq_sub_of_le h]
    omega
  · rw [Nat.dist_eq_sub_of_le_right (Nat.le_of_not_ge h)]
    omega

theorem firstFiber_sdiff {V : Type*} [DecidableEq V]
    (U W : Finset (V × V)) (x : V) :
    firstFiber (U \ W) x = firstFiber U x \ firstFiber W x := by
  classical
  ext z
  simp only [firstFiber, Finset.mem_filter, Finset.mem_sdiff]
  aesop

theorem secondFiber_sdiff {V : Type*} [DecidableEq V]
    (U W : Finset (V × V)) (x : V) :
    secondFiber (U \ W) x = secondFiber U x \ secondFiber W x := by
  classical
  ext z
  simp only [secondFiber, Finset.mem_filter, Finset.mem_sdiff]
  aesop

theorem firstMultiplicity_variation_le_relation_difference
    {V : Type*} [Fintype V] [DecidableEq V]
    (U W : Finset (V × V)) :
    (∑ x : V, Nat.dist (firstMultiplicity U x)
      (firstMultiplicity W x)) ≤
        (U \ W).card + (W \ U).card := by
  classical
  calc
    (∑ x : V, Nat.dist (firstMultiplicity U x)
      (firstMultiplicity W x)) ≤
        ∑ x : V,
          ((firstFiber U x \ firstFiber W x).card +
            (firstFiber W x \ firstFiber U x).card) := by
          apply Finset.sum_le_sum
          intro x _
          exact natDist_card_le_sdiff (firstFiber U x) (firstFiber W x)
    _ = (∑ x : V, (firstFiber (U \ W) x).card) +
          (∑ x : V, (firstFiber (W \ U) x).card) := by
          simp_rw [firstFiber_sdiff]
          rw [Finset.sum_add_distrib]
    _ = (U \ W).card + (W \ U).card := by
          rw [sum_firstFiber_card, sum_firstFiber_card]

theorem secondMultiplicity_variation_le_relation_difference
    {V : Type*} [Fintype V] [DecidableEq V]
    (U W : Finset (V × V)) :
    (∑ x : V, Nat.dist (secondMultiplicity U x)
      (secondMultiplicity W x)) ≤
        (U \ W).card + (W \ U).card := by
  classical
  calc
    (∑ x : V, Nat.dist (secondMultiplicity U x)
      (secondMultiplicity W x)) ≤
        ∑ x : V,
          ((secondFiber U x \ secondFiber W x).card +
            (secondFiber W x \ secondFiber U x).card) := by
          apply Finset.sum_le_sum
          intro x _
          exact natDist_card_le_sdiff (secondFiber U x) (secondFiber W x)
    _ = (∑ x : V, (secondFiber (U \ W) x).card) +
          (∑ x : V, (secondFiber (W \ U) x).card) := by
          simp_rw [secondFiber_sdiff]
          rw [Finset.sum_add_distrib]
    _ = (U \ W).card + (W \ U).card := by
          rw [sum_secondFiber_card, sum_secondFiber_card]

def diagonalImage {V : Type*} [DecidableEq V]
    (p : Equiv.Perm V) (U : Finset (V × V)) : Finset (V × V) :=
  U.image (p.prodCongr p)

def diagonalExit {V : Type*} [DecidableEq V]
    (p : Equiv.Perm V) (U : Finset (V × V)) : ℕ :=
  (U.filter fun z => (p.prodCongr p) z ∉ U).card

theorem diagonalImage_card {V : Type*} [DecidableEq V]
    (p : Equiv.Perm V) (U : Finset (V × V)) :
    (diagonalImage p U).card = U.card := by
  exact Finset.card_image_of_injective U (p.prodCongr p).injective

theorem firstFiber_diagonalImage {V : Type*} [DecidableEq V]
    (p : Equiv.Perm V) (U : Finset (V × V)) (x : V) :
    firstFiber (diagonalImage p U) (p x) =
      (firstFiber U x).image (p.prodCongr p) := by
  classical
  ext z
  simp only [firstFiber, diagonalImage, Finset.mem_filter,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨w, hw, hzw⟩, hzfirst⟩
    refine ⟨w, ⟨hw, ?_⟩, hzw⟩
    apply p.injective
    simpa [← hzw] using hzfirst
  · rintro ⟨w, ⟨hw, hwfirst⟩, hzw⟩
    refine ⟨⟨w, hw, hzw⟩, ?_⟩
    simpa [← hzw] using congrArg p hwfirst

theorem secondFiber_diagonalImage {V : Type*} [DecidableEq V]
    (p : Equiv.Perm V) (U : Finset (V × V)) (x : V) :
    secondFiber (diagonalImage p U) (p x) =
      (secondFiber U x).image (p.prodCongr p) := by
  classical
  ext z
  simp only [secondFiber, diagonalImage, Finset.mem_filter,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨w, hw, hzw⟩, hzsecond⟩
    refine ⟨w, ⟨hw, ?_⟩, hzw⟩
    apply p.injective
    simpa [← hzw] using hzsecond
  · rintro ⟨w, ⟨hw, hwsecond⟩, hzw⟩
    refine ⟨⟨w, hw, hzw⟩, ?_⟩
    simpa [← hzw] using congrArg p hwsecond

theorem firstMultiplicity_diagonalImage {V : Type*} [DecidableEq V]
    (p : Equiv.Perm V) (U : Finset (V × V)) (x : V) :
    firstMultiplicity (diagonalImage p U) (p x) =
      firstMultiplicity U x := by
  unfold firstMultiplicity
  rw [firstFiber_diagonalImage]
  exact Finset.card_image_of_injective _ (p.prodCongr p).injective

theorem secondMultiplicity_diagonalImage {V : Type*} [DecidableEq V]
    (p : Equiv.Perm V) (U : Finset (V × V)) (x : V) :
    secondMultiplicity (diagonalImage p U) (p x) =
      secondMultiplicity U x := by
  unfold secondMultiplicity
  rw [secondFiber_diagonalImage]
  exact Finset.card_image_of_injective _ (p.prodCongr p).injective

theorem diagonalImage_sdiff_eq_image_exit {V : Type*} [DecidableEq V]
    (p : Equiv.Perm V) (U : Finset (V × V)) :
    diagonalImage p U \ U =
      (U.filter fun z => (p.prodCongr p) z ∉ U).image
        (p.prodCongr p) := by
  classical
  ext z
  simp only [diagonalImage, Finset.mem_sdiff, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro ⟨⟨w, hw, hzw⟩, hzout⟩
    exact ⟨w, ⟨hw, by simpa [hzw] using hzout⟩, hzw⟩
  · rintro ⟨w, ⟨hw, hwout⟩, hzw⟩
    exact ⟨⟨w, hw, hzw⟩, by simpa [← hzw] using hwout⟩

theorem diagonalImage_sdiff_cards {V : Type*} [DecidableEq V]
    (p : Equiv.Perm V) (U : Finset (V × V)) :
    (diagonalImage p U \ U).card = diagonalExit p U ∧
      (U \ diagonalImage p U).card = diagonalExit p U := by
  have hforward : (diagonalImage p U \ U).card = diagonalExit p U := by
    rw [diagonalImage_sdiff_eq_image_exit]
    exact Finset.card_image_of_injective _ (p.prodCongr p).injective
  have hU := Finset.card_sdiff_add_card_inter U (diagonalImage p U)
  have hI := Finset.card_sdiff_add_card_inter (diagonalImage p U) U
  have hinter : (U ∩ diagonalImage p U).card =
      (diagonalImage p U ∩ U).card := by
    rw [Finset.inter_comm]
  have hcard := diagonalImage_card p U
  exact ⟨hforward, by omega⟩

theorem firstMultiplicity_diagonal_variation_le_twice_exit
    {V : Type*} [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (U : Finset (V × V)) :
    (∑ x : V, Nat.dist (firstMultiplicity U (p x))
      (firstMultiplicity U x)) ≤ 2 * diagonalExit p U := by
  classical
  calc
    (∑ x : V, Nat.dist (firstMultiplicity U (p x))
      (firstMultiplicity U x)) =
        ∑ x : V, Nat.dist (firstMultiplicity U (p x))
          (firstMultiplicity (diagonalImage p U) (p x)) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [firstMultiplicity_diagonalImage]
    _ = ∑ x : V, Nat.dist (firstMultiplicity U x)
          (firstMultiplicity (diagonalImage p U) x) :=
          Equiv.sum_comp p (fun x =>
            Nat.dist (firstMultiplicity U x)
              (firstMultiplicity (diagonalImage p U) x))
    _ ≤ (U \ diagonalImage p U).card +
          (diagonalImage p U \ U).card :=
          firstMultiplicity_variation_le_relation_difference
            U (diagonalImage p U)
    _ = 2 * diagonalExit p U := by
          obtain ⟨hforward, hbackward⟩ := diagonalImage_sdiff_cards p U
          rw [hforward, hbackward]
          omega

theorem secondMultiplicity_diagonal_variation_le_twice_exit
    {V : Type*} [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (U : Finset (V × V)) :
    (∑ x : V, Nat.dist (secondMultiplicity U (p x))
      (secondMultiplicity U x)) ≤ 2 * diagonalExit p U := by
  classical
  calc
    (∑ x : V, Nat.dist (secondMultiplicity U (p x))
      (secondMultiplicity U x)) =
        ∑ x : V, Nat.dist (secondMultiplicity U (p x))
          (secondMultiplicity (diagonalImage p U) (p x)) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [secondMultiplicity_diagonalImage]
    _ = ∑ x : V, Nat.dist (secondMultiplicity U x)
          (secondMultiplicity (diagonalImage p U) x) :=
          Equiv.sum_comp p (fun x =>
            Nat.dist (secondMultiplicity U x)
              (secondMultiplicity (diagonalImage p U) x))
    _ ≤ (U \ diagonalImage p U).card +
          (diagonalImage p U \ U).card :=
          secondMultiplicity_variation_le_relation_difference
            U (diagonalImage p U)
    _ = 2 * diagonalExit p U := by
          obtain ⟨hforward, hbackward⟩ := diagonalImage_sdiff_cards p U
          rw [hforward, hbackward]
          omega

theorem firstMultiplicity_totalVariation_le_twice_diagonalBoundary
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (U : Finset (V × V)) :
    (∑ i : ι, ∑ x : V,
      Nat.dist (firstMultiplicity U (σ i x))
        (firstMultiplicity U x)) ≤
          2 * SoficGroups.boundary
            (fun i => (σ i).prodCongr (σ i)) U := by
  classical
  calc
    (∑ i : ι, ∑ x : V,
      Nat.dist (firstMultiplicity U (σ i x))
        (firstMultiplicity U x)) ≤
        ∑ i : ι, 2 * diagonalExit (σ i) U := by
          apply Finset.sum_le_sum
          intro i _
          exact firstMultiplicity_diagonal_variation_le_twice_exit
            (σ i) U
    _ = 2 * SoficGroups.boundary
          (fun i => (σ i).prodCongr (σ i)) U := by
          simp [diagonalExit, SoficGroups.boundary, Finset.mul_sum]

theorem secondMultiplicity_totalVariation_le_twice_diagonalBoundary
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (U : Finset (V × V)) :
    (∑ i : ι, ∑ x : V,
      Nat.dist (secondMultiplicity U (σ i x))
        (secondMultiplicity U x)) ≤
          2 * SoficGroups.boundary
            (fun i => (σ i).prodCongr (σ i)) U := by
  classical
  calc
    (∑ i : ι, ∑ x : V,
      Nat.dist (secondMultiplicity U (σ i x))
        (secondMultiplicity U x)) ≤
        ∑ i : ι, 2 * diagonalExit (σ i) U := by
          apply Finset.sum_le_sum
          intro i _
          exact secondMultiplicity_diagonal_variation_le_twice_exit
            (σ i) U
    _ = 2 * SoficGroups.boundary
          (fun i => (σ i).prodCongr (σ i)) U := by
          simp [diagonalExit, SoficGroups.boundary, Finset.mul_sum]

def permutationVariation {V ι : Type*} [Fintype V] [Fintype ι]
    (σ : ι → Equiv.Perm V) (f : V → ℕ) : ℕ :=
  ∑ i : ι, ∑ x : V, Nat.dist (f (σ i x)) (f x)

def positiveNatSupport {V : Type*} [Fintype V]
    (f : V → ℕ) : Finset V :=
  Finset.univ.filter (fun x => 0 < f x)

@[simp]
theorem mem_positiveNatSupport {V : Type*} [Fintype V]
    (f : V → ℕ) (x : V) :
    x ∈ positiveNatSupport f ↔ 0 < f x := by
  simp [positiveNatSupport]

theorem card_entering_eq_card_exiting
    {V : Type*} [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (A : Finset V) :
    (Finset.univ.filter fun x => x ∉ A ∧ p x ∈ A).card =
      (A.filter fun x => p x ∉ A).card := by
  classical
  let P : Finset V := Finset.univ.filter fun x => p x ∈ A
  have hP : P.card = A.card := by
    apply Finset.card_bij (fun x _ => p x)
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ hxy
      exact p.injective hxy
    · intro y hy
      refine ⟨p.symm y, ?_, by simp⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using hy⟩
  have hsplitA :=
    Finset.card_filter_add_card_filter_not (s := A)
      (fun x => p x ∈ A)
  have hsplitP :=
    Finset.card_filter_add_card_filter_not (s := P)
      (fun x => x ∈ A)
  have hinternal :
      (P.filter fun x => x ∈ A).card =
        (A.filter fun x => p x ∈ A).card := by
    congr 1
    ext x
    simp [P, and_comm]
  have henter :
      (P.filter fun x => x ∉ A).card =
        (Finset.univ.filter fun x => x ∉ A ∧ p x ∈ A).card := by
    congr 1
    ext x
    simp [P, and_comm]
  omega

theorem sum_indicator_nat_eq_mul_card
    {V : Type*}
    (A : Finset V) (q : V → Prop) [DecidablePred q] (m : ℕ) :
    (∑ x ∈ A, if q x then m else 0) =
      m * (A.filter q).card := by
  calc
    (∑ x ∈ A, if q x then m else 0) =
        m * (∑ x ∈ A, if q x then 1 else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          split <;> simp
    _ = m * (A.filter q).card := by
          congr 1
          exact Finset.sum_boole (R := ℕ) q A

theorem permutationVariation_subtract_layer
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (f : V → ℕ)
    (A : Finset V) (m : ℕ)
    (hinside : ∀ x ∈ A, m ≤ f x)
    (houtside : ∀ x, x ∉ A → f x = 0) :
    permutationVariation σ f =
      permutationVariation σ
          (fun x => if x ∈ A then f x - m else 0) +
        2 * m * SoficGroups.boundary σ A := by
  classical
  let g : V → ℕ := fun x => if x ∈ A then f x - m else 0
  have hpair (i : ι) (x : V) :
      Nat.dist (f (σ i x)) (f x) =
        Nat.dist (g (σ i x)) (g x) +
          (if x ∈ A ∧ σ i x ∉ A then m else 0) +
          (if x ∉ A ∧ σ i x ∈ A then m else 0) := by
    by_cases hx : x ∈ A
    · by_cases hy : σ i x ∈ A
      · have hxlow := hinside x hx
        have hylow := hinside (σ i x) hy
        simp [g, hx, hy, Nat.dist]
        omega
      · have hyzero := houtside (σ i x) hy
        have hxlow := hinside x hx
        simp [g, hx, hy, hyzero, Nat.dist]
        omega
    · by_cases hy : σ i x ∈ A
      · have hxzero := houtside x hx
        have hylow := hinside (σ i x) hy
        simp [g, hx, hy, hxzero, Nat.dist]
        omega
      · simp [g, hx, hy, houtside x hx,
          houtside (σ i x) hy]
  have hone (i : ι) :
      (∑ x : V, Nat.dist (f (σ i x)) (f x)) =
        (∑ x : V, Nat.dist (g (σ i x)) (g x)) +
          2 * m * (A.filter fun x => σ i x ∉ A).card := by
    have hexit :
        (∑ x : V, if x ∈ A ∧ σ i x ∉ A then m else 0) =
          m * (A.filter fun x => σ i x ∉ A).card := by
      have hset :
          Finset.univ.filter
              (fun x : V => x ∈ A ∧ σ i x ∉ A) =
            A.filter fun x => σ i x ∉ A := by
        ext x
        simp
      simpa only [hset] using
        sum_indicator_nat_eq_mul_card Finset.univ
          (fun x : V => x ∈ A ∧ σ i x ∉ A) m
    have henter :
        (∑ x : V, if x ∉ A ∧ σ i x ∈ A then m else 0) =
          m * (Finset.univ.filter fun x =>
            x ∉ A ∧ σ i x ∈ A).card :=
      sum_indicator_nat_eq_mul_card
        Finset.univ (fun x => x ∉ A ∧ σ i x ∈ A) m
    calc
      (∑ x : V, Nat.dist (f (σ i x)) (f x)) =
          ∑ x : V,
            (Nat.dist (g (σ i x)) (g x) +
              (if x ∈ A ∧ σ i x ∉ A then m else 0) +
              (if x ∉ A ∧ σ i x ∈ A then m else 0)) := by
            apply Finset.sum_congr rfl
            intro x _
            exact hpair i x
      _ = (∑ x : V, Nat.dist (g (σ i x)) (g x)) +
            (∑ x : V, if x ∈ A ∧ σ i x ∉ A then m else 0) +
            (∑ x : V, if x ∉ A ∧ σ i x ∈ A then m else 0) := by
            simp_rw [Finset.sum_add_distrib]
      _ = (∑ x : V, Nat.dist (g (σ i x)) (g x)) +
            m * (A.filter fun x => σ i x ∉ A).card +
            m * (Finset.univ.filter fun x =>
              x ∉ A ∧ σ i x ∈ A).card := by
            rw [hexit, henter]
      _ = (∑ x : V, Nat.dist (g (σ i x)) (g x)) +
            2 * m * (A.filter fun x => σ i x ∉ A).card := by
            rw [card_entering_eq_card_exiting]
            ring
  unfold permutationVariation SoficGroups.boundary
  calc
    (∑ i : ι, ∑ x : V, Nat.dist (f (σ i x)) (f x)) =
        ∑ i : ι,
          ((∑ x : V, Nat.dist (g (σ i x)) (g x)) +
            2 * m * (A.filter fun x => σ i x ∉ A).card) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hone i
    _ = (∑ i : ι, ∑ x : V,
          Nat.dist (g (σ i x)) (g x)) +
          2 * m *
            ∑ i : ι, (A.filter fun x => σ i x ∉ A).card := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]

theorem permutation_small_support_coarea
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (h : ℝ)
    (hexp : ∀ A : Finset V,
      h * min (A.card : ℝ)
        ((Fintype.card V : ℝ) - A.card) ≤
          (SoficGroups.boundary σ A : ℝ))
    (f : V → ℕ)
    (hhalf : 2 * (positiveNatSupport f).card ≤ Fintype.card V) :
    2 * h * (∑ x : V, f x) ≤
      (permutationVariation σ f : ℝ) := by
  classical
  generalize hn : (positiveNatSupport f).card = n
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hnonempty : (positiveNatSupport f).Nonempty
    · let A : Finset V := positiveNatSupport f
      have hA : A.Nonempty := hnonempty
      have himage : (A.image f).Nonempty := Finset.image_nonempty.mpr hA
      let m : ℕ := (A.image f).min' himage
      have hm_mem : m ∈ A.image f := Finset.min'_mem _ _
      obtain ⟨z, hzA, hzm⟩ := Finset.mem_image.mp hm_mem
      have hmpos : 0 < m := by
        rw [← hzm]
        exact (mem_positiveNatSupport f z).mp hzA
      have hm_le : ∀ x ∈ A, m ≤ f x := by
        intro x hx
        exact Finset.min'_le (A.image f) (f x)
          (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      let g : V → ℕ := fun x => if x ∈ A then f x - m else 0
      have hg_sub : positiveNatSupport g ⊆ A := by
        intro x hx
        have hxpos := (mem_positiveNatSupport g x).mp hx
        by_contra hxA
        simp [g, hxA] at hxpos
      have hz_not : z ∉ positiveNatSupport g := by
        intro hz
        have hzpos := (mem_positiveNatSupport g z).mp hz
        have hzero : g z = 0 := by
          simp [g, hzA, hzm]
        simp [hzero] at hzpos
      have hstrict : positiveNatSupport g ⊂ A := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨hg_sub, ?_⟩
        intro heq
        exact hz_not (heq.symm ▸ hzA)
      have hg_card : (positiveNatSupport g).card < n := by
        rw [← hn]
        exact Finset.card_lt_card hstrict
      have hg_half :
          2 * (positiveNatSupport g).card ≤ Fintype.card V :=
        (Nat.mul_le_mul_left 2 (Finset.card_le_card hg_sub)).trans hhalf
      have hg_bound :
          2 * h * (∑ x : V, g x) ≤
            (permutationVariation σ g : ℝ) :=
        ih (positiveNatSupport g).card hg_card g hg_half rfl
      have hg_bound' :
          2 * h * (∑ x : V, (g x : ℝ)) ≤
            (permutationVariation σ g : ℝ) := by
        simpa only [Nat.cast_sum] using hg_bound
      have hhalf_real :
          (2 : ℝ) * A.card ≤ Fintype.card V := by
        exact_mod_cast hhalf
      have hmin :
          (A.card : ℝ) ≤ (Fintype.card V : ℝ) - A.card := by
        linarith
      have hcut :
          h * (A.card : ℝ) ≤
            (SoficGroups.boundary σ A : ℝ) := by
        simpa [min_eq_left hmin] using hexp A
      have houtside : ∀ x, x ∉ A → f x = 0 := by
        intro x hx
        have hxnot : ¬ 0 < f x := by
          intro hpos
          exact hx ((mem_positiveNatSupport f x).mpr hpos)
        omega
      have hsum :
          (∑ x : V, f x) =
            (∑ x : V, g x) + m * A.card := by
        calc
          (∑ x : V, f x) =
              ∑ x : V, (g x + if x ∈ A then m else 0) := by
                apply Finset.sum_congr rfl
                intro x _
                by_cases hx : x ∈ A
                · have hxlow := hm_le x hx
                  simp [g, hx]
                  omega
                · simp [g, hx, houtside x hx]
          _ = (∑ x : V, g x) +
                (∑ x : V, if x ∈ A then m else 0) := by
                rw [Finset.sum_add_distrib]
          _ = (∑ x : V, g x) + m * A.card := by
                rw [sum_indicator_nat_eq_mul_card]
                simp
      have hvar :
          permutationVariation σ f =
            permutationVariation σ g +
              2 * m * SoficGroups.boundary σ A :=
        permutationVariation_subtract_layer
          σ f A m hm_le houtside
      calc
        2 * h * (∑ x : V, f x) =
            2 * h *
              ((∑ x : V, (g x : ℝ)) +
                (m : ℝ) * (A.card : ℝ)) := by
              rw [hsum]
              simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
        _ = 2 * h * (∑ x : V, (g x : ℝ)) +
              (2 * (m : ℝ)) * (h * (A.card : ℝ)) := by
              ring
        _ ≤ (permutationVariation σ g : ℝ) +
              (2 * (m : ℝ)) *
                (SoficGroups.boundary σ A : ℝ) := by
              apply add_le_add hg_bound'
              exact mul_le_mul_of_nonneg_left hcut (by positivity)
        _ = (permutationVariation σ f : ℝ) := by
              exact_mod_cast hvar.symm
    · have hzero : ∀ x, f x = 0 := by
        intro x
        by_contra hx
        apply hnonempty
        refine ⟨x, (mem_positiveNatSupport f x).mpr ?_⟩
        exact Nat.pos_of_ne_zero hx
      simp [permutationVariation, hzero]

theorem natDist_sub_one_le (a b : ℕ) :
    Nat.dist (a - 1) (b - 1) ≤ Nat.dist a b := by
  simp only [Nat.dist]
  omega

theorem natDist_zero_indicator_le (a b : ℕ) :
    Nat.dist (if a = 0 then 1 else 0)
      (if b = 0 then 1 else 0) ≤ Nat.dist a b := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · simp [ha, hb]
    · simp [ha, hb, Nat.dist]
      omega
  · by_cases hb : b = 0
    · simp [ha, hb, Nat.dist]
      omega
    · simp [ha, hb]

theorem permutationVariation_sub_one_le
    {V ι : Type*} [Fintype V] [Fintype ι]
    (σ : ι → Equiv.Perm V) (f : V → ℕ) :
    permutationVariation σ (fun x => f x - 1) ≤
      permutationVariation σ f := by
  unfold permutationVariation
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro x _
  exact natDist_sub_one_le (f (σ i x)) (f x)

theorem permutationVariation_zero_indicator_le
    {V ι : Type*} [Fintype V] [Fintype ι]
    (σ : ι → Equiv.Perm V) (f : V → ℕ) :
    permutationVariation σ (fun x => if f x = 0 then 1 else 0) ≤
      permutationVariation σ f := by
  unfold permutationVariation
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro x _
  exact natDist_zero_indicator_le (f (σ i x)) (f x)

def singletonSupport {V : Type*} [Fintype V]
    (f : V → ℕ) : Finset V :=
  Finset.univ.filter (fun x => f x = 1)

@[simp]
theorem mem_singletonSupport {V : Type*} [Fintype V]
    (f : V → ℕ) (x : V) :
    x ∈ singletonSupport f ↔ f x = 1 := by
  simp [singletonSupport]

theorem excess_support_card_le_half_of_singletons
    {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → ℕ)
    (hsingle : Fintype.card V ≤ 2 * (singletonSupport f).card) :
    2 * (positiveNatSupport (fun x => f x - 1)).card ≤
      Fintype.card V := by
  classical
  have hsub :
      positiveNatSupport (fun x => f x - 1) ⊆
        Finset.univ \ singletonSupport f := by
    intro x hx
    have hxpos :=
      (mem_positiveNatSupport (fun x => f x - 1) x).mp hx
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hxone
    have hone := (mem_singletonSupport f x).mp hxone
    simp [hone] at hxpos
  have hcard := Finset.card_le_card hsub
  have hpartition := Finset.card_sdiff_add_card_inter
    (Finset.univ : Finset V) (singletonSupport f)
  have hinter :
      ((Finset.univ : Finset V) ∩ singletonSupport f).card =
        (singletonSupport f).card := by
    simp
  have huniv : (Finset.univ : Finset V).card = Fintype.card V := by
    rfl
  omega

theorem zero_support_card_le_half_of_singletons
    {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → ℕ)
    (hsingle : Fintype.card V ≤ 2 * (singletonSupport f).card) :
    2 * (positiveNatSupport
      (fun x => if f x = 0 then 1 else 0)).card ≤
        Fintype.card V := by
  classical
  have hsub :
      positiveNatSupport (fun x => if f x = 0 then 1 else 0) ⊆
        Finset.univ \ singletonSupport f := by
    intro x hx
    have hxpos :=
      (mem_positiveNatSupport
        (fun x => if f x = 0 then 1 else 0) x).mp hx
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hxone
    have hone := (mem_singletonSupport f x).mp hxone
    simp [hone] at hxpos
  have hcard := Finset.card_le_card hsub
  have hpartition := Finset.card_sdiff_add_card_inter
    (Finset.univ : Finset V) (singletonSupport f)
  have hinter :
      ((Finset.univ : Finset V) ∩ singletonSupport f).card =
        (singletonSupport f).card := by
    simp
  have huniv : (Finset.univ : Finset V).card = Fintype.card V := by
    rfl
  omega

theorem excess_mass_le_of_diagonal_variation
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (h : ℝ)
    (hexp : ∀ A : Finset V,
      h * min (A.card : ℝ)
        ((Fintype.card V : ℝ) - A.card) ≤
          (SoficGroups.boundary σ A : ℝ))
    (f : V → ℕ) (B : ℕ)
    (hsingle : Fintype.card V ≤ 2 * (singletonSupport f).card)
    (hvariation : permutationVariation σ f ≤ 2 * B) :
    h * (∑ x : V, (f x - 1 : ℕ)) ≤ (B : ℝ) := by
  have hhalf := excess_support_card_le_half_of_singletons f hsingle
  have hcoarea := permutation_small_support_coarea
    σ h hexp (fun x => f x - 1) hhalf
  have hcontract := permutationVariation_sub_one_le σ f
  have htotal :
      permutationVariation σ (fun x => f x - 1) ≤ 2 * B :=
    hcontract.trans hvariation
  have htotal_real :
      (permutationVariation σ (fun x => f x - 1) : ℝ) ≤
        2 * (B : ℝ) := by
    exact_mod_cast htotal
  linarith

theorem zero_mass_le_of_diagonal_variation
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (h : ℝ)
    (hexp : ∀ A : Finset V,
      h * min (A.card : ℝ)
        ((Fintype.card V : ℝ) - A.card) ≤
          (SoficGroups.boundary σ A : ℝ))
    (f : V → ℕ) (B : ℕ)
    (hsingle : Fintype.card V ≤ 2 * (singletonSupport f).card)
    (hvariation : permutationVariation σ f ≤ 2 * B) :
    h * (Finset.univ.filter fun x : V => f x = 0).card ≤
      (B : ℝ) := by
  have hhalf := zero_support_card_le_half_of_singletons f hsingle
  have hcoarea := permutation_small_support_coarea
    σ h hexp (fun x => if f x = 0 then 1 else 0) hhalf
  have hcontract := permutationVariation_zero_indicator_le σ f
  have htotal :
      permutationVariation σ (fun x => if f x = 0 then 1 else 0) ≤
        2 * B := hcontract.trans hvariation
  have htotal_real :
      (permutationVariation σ
        (fun x => if f x = 0 then 1 else 0) : ℝ) ≤
          2 * (B : ℝ) := by
    exact_mod_cast htotal
  have hsum :
      (∑ x : V, if f x = 0 then 1 else 0) =
        (Finset.univ.filter fun x : V => f x = 0).card := by
    simp
  rw [hsum] at hcoarea
  linarith

theorem first_excess_mass_le_diagonalBoundary
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (U : Finset (V × V)) (h : ℝ)
    (hexp : ∀ A : Finset V,
      h * min (A.card : ℝ)
        ((Fintype.card V : ℝ) - A.card) ≤
          (SoficGroups.boundary σ A : ℝ))
    (hsingle : Fintype.card V ≤
      2 * (singletonSupport (firstMultiplicity U)).card) :
    h * (∑ x : V, (firstMultiplicity U x - 1 : ℕ)) ≤
      (SoficGroups.boundary
        (fun i => (σ i).prodCongr (σ i)) U : ℝ) := by
  apply excess_mass_le_of_diagonal_variation
    σ h hexp (firstMultiplicity U)
      (SoficGroups.boundary
        (fun i => (σ i).prodCongr (σ i)) U) hsingle
  exact firstMultiplicity_totalVariation_le_twice_diagonalBoundary
    σ U

theorem second_excess_mass_le_diagonalBoundary
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (U : Finset (V × V)) (h : ℝ)
    (hexp : ∀ A : Finset V,
      h * min (A.card : ℝ)
        ((Fintype.card V : ℝ) - A.card) ≤
          (SoficGroups.boundary σ A : ℝ))
    (hsingle : Fintype.card V ≤
      2 * (singletonSupport (secondMultiplicity U)).card) :
    h * (∑ x : V, (secondMultiplicity U x - 1 : ℕ)) ≤
      (SoficGroups.boundary
        (fun i => (σ i).prodCongr (σ i)) U : ℝ) := by
  apply excess_mass_le_of_diagonal_variation
    σ h hexp (secondMultiplicity U)
      (SoficGroups.boundary
        (fun i => (σ i).prodCongr (σ i)) U) hsingle
  exact secondMultiplicity_totalVariation_le_twice_diagonalBoundary
    σ U

theorem first_zero_mass_le_diagonalBoundary
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (U : Finset (V × V)) (h : ℝ)
    (hexp : ∀ A : Finset V,
      h * min (A.card : ℝ)
        ((Fintype.card V : ℝ) - A.card) ≤
          (SoficGroups.boundary σ A : ℝ))
    (hsingle : Fintype.card V ≤
      2 * (singletonSupport (firstMultiplicity U)).card) :
    h * (Finset.univ.filter fun x : V =>
      firstMultiplicity U x = 0).card ≤
        (SoficGroups.boundary
          (fun i => (σ i).prodCongr (σ i)) U : ℝ) := by
  apply zero_mass_le_of_diagonal_variation
    σ h hexp (firstMultiplicity U)
      (SoficGroups.boundary
        (fun i => (σ i).prodCongr (σ i)) U) hsingle
  exact firstMultiplicity_totalVariation_le_twice_diagonalBoundary
    σ U

def nonSingletonFirstEdges {V : Type*} [DecidableEq V]
    (U : Finset (V × V)) : Finset (V × V) :=
  U.filter (fun z => firstMultiplicity U z.1 ≠ 1)

def nonSingletonSecondEdges {V : Type*} [DecidableEq V]
    (U : Finset (V × V)) : Finset (V × V) :=
  U.filter (fun z => secondMultiplicity U z.2 ≠ 1)

def matchedFiberEdges {V : Type*} [DecidableEq V]
    (U : Finset (V × V)) : Finset (V × V) :=
  U.filter (fun z =>
    firstMultiplicity U z.1 = 1 ∧ secondMultiplicity U z.2 = 1)

theorem firstFiber_nonSingletonFirstEdges
    {V : Type*} [DecidableEq V]
    (U : Finset (V × V)) (x : V) :
    firstFiber (nonSingletonFirstEdges U) x =
      if firstMultiplicity U x ≠ 1 then firstFiber U x else ∅ := by
  classical
  ext z
  by_cases hz : z.1 = x
  · by_cases hx : firstMultiplicity U x = 1
    · simp [firstFiber, nonSingletonFirstEdges, hz, hx]
    · simp [firstFiber, nonSingletonFirstEdges, hz, hx]
  · by_cases hx : firstMultiplicity U x = 1
    · simp [firstFiber, nonSingletonFirstEdges, hz, hx]
    · simp [firstFiber, nonSingletonFirstEdges, hz, hx]

theorem secondFiber_nonSingletonSecondEdges
    {V : Type*} [DecidableEq V]
    (U : Finset (V × V)) (x : V) :
    secondFiber (nonSingletonSecondEdges U) x =
      if secondMultiplicity U x ≠ 1 then secondFiber U x else ∅ := by
  classical
  ext z
  by_cases hz : z.2 = x
  · by_cases hx : secondMultiplicity U x = 1
    · simp [secondFiber, nonSingletonSecondEdges, hz, hx]
    · simp [secondFiber, nonSingletonSecondEdges, hz, hx]
  · by_cases hx : secondMultiplicity U x = 1
    · simp [secondFiber, nonSingletonSecondEdges, hz, hx]
    · simp [secondFiber, nonSingletonSecondEdges, hz, hx]

theorem card_nonSingletonFirstEdges_le_twice_excess
    {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset (V × V)) :
    (nonSingletonFirstEdges U).card ≤
      2 * ∑ x : V, (firstMultiplicity U x - 1 : ℕ) := by
  classical
  calc
    (nonSingletonFirstEdges U).card =
        ∑ x : V, (firstFiber (nonSingletonFirstEdges U) x).card :=
          (sum_firstFiber_card (nonSingletonFirstEdges U)).symm
    _ = ∑ x : V,
          if firstMultiplicity U x ≠ 1
            then firstMultiplicity U x else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          rw [firstFiber_nonSingletonFirstEdges]
          split <;> simp [firstMultiplicity]
    _ ≤ ∑ x : V, 2 * (firstMultiplicity U x - 1) := by
          apply Finset.sum_le_sum
          intro x _
          split <;> rename_i hx
          · omega
          · omega
    _ = 2 * ∑ x : V, (firstMultiplicity U x - 1) := by
          rw [Finset.mul_sum]

theorem card_nonSingletonSecondEdges_le_twice_excess
    {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset (V × V)) :
    (nonSingletonSecondEdges U).card ≤
      2 * ∑ x : V, (secondMultiplicity U x - 1 : ℕ) := by
  classical
  calc
    (nonSingletonSecondEdges U).card =
        ∑ x : V, (secondFiber (nonSingletonSecondEdges U) x).card :=
          (sum_secondFiber_card (nonSingletonSecondEdges U)).symm
    _ = ∑ x : V,
          if secondMultiplicity U x ≠ 1
            then secondMultiplicity U x else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          rw [secondFiber_nonSingletonSecondEdges]
          split <;> simp [secondMultiplicity]
    _ ≤ ∑ x : V, 2 * (secondMultiplicity U x - 1) := by
          apply Finset.sum_le_sum
          intro x _
          split <;> rename_i hx
          · omega
          · omega
    _ = 2 * ∑ x : V, (secondMultiplicity U x - 1) := by
          rw [Finset.mul_sum]

theorem nonmatchedFiberEdges_subset
    {V : Type*} [DecidableEq V]
    (U : Finset (V × V)) :
    U \ matchedFiberEdges U ⊆
      nonSingletonFirstEdges U ∪ nonSingletonSecondEdges U := by
  classical
  intro z hz
  obtain ⟨hzU, hznot⟩ := Finset.mem_sdiff.mp hz
  have hnot : ¬ (firstMultiplicity U z.1 = 1 ∧
      secondMultiplicity U z.2 = 1) := by
    intro h
    apply hznot
    exact Finset.mem_filter.mpr ⟨hzU, h⟩
  by_cases hfirst : firstMultiplicity U z.1 = 1
  · apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    exact ⟨hzU, fun hsecond => hnot ⟨hfirst, hsecond⟩⟩
  · apply Finset.mem_union_left
    exact Finset.mem_filter.mpr ⟨hzU, hfirst⟩

theorem card_nonmatchedFiberEdges_le_twice_excess
    {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset (V × V)) :
    (U \ matchedFiberEdges U).card ≤
      2 * (∑ x : V, (firstMultiplicity U x - 1 : ℕ)) +
        2 * (∑ x : V, (secondMultiplicity U x - 1 : ℕ)) := by
  calc
    (U \ matchedFiberEdges U).card ≤
        (nonSingletonFirstEdges U ∪ nonSingletonSecondEdges U).card :=
      Finset.card_le_card (nonmatchedFiberEdges_subset U)
    _ ≤ (nonSingletonFirstEdges U).card +
          (nonSingletonSecondEdges U).card :=
      Finset.card_union_le _ _
    _ ≤ 2 * (∑ x : V, (firstMultiplicity U x - 1 : ℕ)) +
          2 * (∑ x : V, (secondMultiplicity U x - 1 : ℕ)) :=
      Nat.add_le_add
        (card_nonSingletonFirstEdges_le_twice_excess U)
        (card_nonSingletonSecondEdges_le_twice_excess U)

def singletonFirstEdges {V : Type*} [DecidableEq V]
    (U : Finset (V × V)) : Finset (V × V) :=
  U.filter (fun z => firstMultiplicity U z.1 = 1)

theorem firstFiber_singletonFirstEdges
    {V : Type*} [DecidableEq V]
    (U : Finset (V × V)) (x : V) :
    firstFiber (singletonFirstEdges U) x =
      if firstMultiplicity U x = 1 then firstFiber U x else ∅ := by
  classical
  ext z
  by_cases hz : z.1 = x
  · by_cases hx : firstMultiplicity U x = 1
    · simp [firstFiber, singletonFirstEdges, hz, hx]
    · simp [firstFiber, singletonFirstEdges, hz, hx]
  · by_cases hx : firstMultiplicity U x = 1
    · simp [firstFiber, singletonFirstEdges, hz, hx]
    · simp [firstFiber, singletonFirstEdges, hz, hx]

theorem card_singletonFirstEdges
    {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset (V × V)) :
    (singletonFirstEdges U).card =
      (singletonSupport (firstMultiplicity U)).card := by
  classical
  calc
    (singletonFirstEdges U).card =
        ∑ x : V, (firstFiber (singletonFirstEdges U) x).card :=
          (sum_firstFiber_card (singletonFirstEdges U)).symm
    _ = ∑ x : V, if firstMultiplicity U x = 1 then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          rw [firstFiber_singletonFirstEdges]
          split <;> rename_i hx
          · simpa [firstMultiplicity] using hx
          · simp
    _ = (singletonSupport (firstMultiplicity U)).card := by
          simp [singletonSupport]

theorem singletonFirstEdges_subset_matching_union
    {V : Type*} [DecidableEq V]
    (U : Finset (V × V)) :
    singletonFirstEdges U ⊆
      matchedFiberEdges U ∪ nonSingletonSecondEdges U := by
  classical
  intro z hz
  obtain ⟨hzU, hrow⟩ := Finset.mem_filter.mp hz
  by_cases hcol : secondMultiplicity U z.2 = 1
  · apply Finset.mem_union_left
    exact Finset.mem_filter.mpr ⟨hzU, hrow, hcol⟩
  · apply Finset.mem_union_right
    exact Finset.mem_filter.mpr ⟨hzU, hcol⟩

theorem card_singletonSupport_le_matching_add_column_excess
    {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset (V × V)) :
    (singletonSupport (firstMultiplicity U)).card ≤
      (matchedFiberEdges U).card +
        2 * (∑ x : V, (secondMultiplicity U x - 1 : ℕ)) := by
  rw [← card_singletonFirstEdges U]
  calc
    (singletonFirstEdges U).card ≤
        (matchedFiberEdges U ∪ nonSingletonSecondEdges U).card :=
      Finset.card_le_card (singletonFirstEdges_subset_matching_union U)
    _ ≤ (matchedFiberEdges U).card +
          (nonSingletonSecondEdges U).card :=
      Finset.card_union_le _ _
    _ ≤ (matchedFiberEdges U).card +
          2 * (∑ x : V, (secondMultiplicity U x - 1 : ℕ)) :=
      Nat.add_le_add_left
        (card_nonSingletonSecondEdges_le_twice_excess U) _

theorem card_le_zero_singleton_excess
    {V : Type*} [Fintype V]
    (f : V → ℕ) :
    Fintype.card V ≤
      (Finset.univ.filter fun x : V => f x = 0).card +
        (singletonSupport f).card +
        ∑ x : V, (f x - 1 : ℕ) := by
  classical
  calc
    Fintype.card V = ∑ _ : V, (1 : ℕ) := by
      simp
    _ ≤ ∑ x : V,
          ((if f x = 0 then 1 else 0) +
            (if f x = 1 then 1 else 0) + (f x - 1)) := by
          apply Finset.sum_le_sum
          intro x _
          by_cases hzero : f x = 0
          · simp [hzero]
          · by_cases hone : f x = 1
            · simp [hone]
            · simp [hzero, hone]
              omega
    _ = (Finset.univ.filter fun x : V => f x = 0).card +
          (singletonSupport f).card +
          ∑ x : V, (f x - 1 : ℕ) := by
          simp [Finset.sum_add_distrib, singletonSupport]

theorem unmatched_vertices_le_zero_and_excess
    {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset (V × V)) :
    Fintype.card V - (matchedFiberEdges U).card ≤
      (Finset.univ.filter fun x : V => firstMultiplicity U x = 0).card +
        (∑ x : V, (firstMultiplicity U x - 1 : ℕ)) +
        2 * (∑ x : V, (secondMultiplicity U x - 1 : ℕ)) := by
  have hpopulation := card_le_zero_singleton_excess
    (firstMultiplicity U)
  have hsingle := card_singletonSupport_le_matching_add_column_excess U
  omega

theorem matchedFiberEdges_relation_loss_bound
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (U : Finset (V × V))
    (h : ℝ) (hpositive : 0 < h)
    (hexp : ∀ A : Finset V,
      h * min (A.card : ℝ)
        ((Fintype.card V : ℝ) - A.card) ≤
          (SoficGroups.boundary σ A : ℝ))
    (hfirst : Fintype.card V ≤
      2 * (singletonSupport (firstMultiplicity U)).card)
    (hsecond : Fintype.card V ≤
      2 * (singletonSupport (secondMultiplicity U)).card) :
    h * ((U \ matchedFiberEdges U).card : ℝ) ≤
      4 * (SoficGroups.boundary
        (fun i => (σ i).prodCongr (σ i)) U : ℝ) := by
  have hcount := card_nonmatchedFiberEdges_le_twice_excess U
  have hcount_real :
      ((U \ matchedFiberEdges U).card : ℝ) ≤
        2 * ((∑ x : V, (firstMultiplicity U x - 1 : ℕ)) : ℝ) +
          2 * ((∑ x : V, (secondMultiplicity U x - 1 : ℕ)) : ℝ) := by
    exact_mod_cast hcount
  have hrow := first_excess_mass_le_diagonalBoundary
    σ U h hexp hfirst
  have hcol := second_excess_mass_le_diagonalBoundary
    σ U h hexp hsecond
  have hrow' :
      h * (∑ x : V, ((firstMultiplicity U x - 1 : ℕ) : ℝ)) ≤
        (SoficGroups.boundary
          (fun i => (σ i).prodCongr (σ i)) U : ℝ) := by
    simpa only [Nat.cast_sum] using hrow
  have hcol' :
      h * (∑ x : V, ((secondMultiplicity U x - 1 : ℕ) : ℝ)) ≤
        (SoficGroups.boundary
          (fun i => (σ i).prodCongr (σ i)) U : ℝ) := by
    simpa only [Nat.cast_sum] using hcol
  calc
    h * ((U \ matchedFiberEdges U).card : ℝ) ≤
        h *
          (2 * ((∑ x : V, (firstMultiplicity U x - 1 : ℕ)) : ℝ) +
            2 * ((∑ x : V, (secondMultiplicity U x - 1 : ℕ)) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcount_real hpositive.le
    _ = 2 *
          (h * (∑ x : V, ((firstMultiplicity U x - 1 : ℕ) : ℝ))) +
          2 *
          (h * (∑ x : V, ((secondMultiplicity U x - 1 : ℕ) : ℝ))) := by
      ring
    _ ≤ 4 * (SoficGroups.boundary
          (fun i => (σ i).prodCongr (σ i)) U : ℝ) := by
      linarith

theorem matchedFiberEdges_vertex_loss_bound
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (U : Finset (V × V))
    (h : ℝ) (hpositive : 0 < h)
    (hexp : ∀ A : Finset V,
      h * min (A.card : ℝ)
        ((Fintype.card V : ℝ) - A.card) ≤
          (SoficGroups.boundary σ A : ℝ))
    (hfirst : Fintype.card V ≤
      2 * (singletonSupport (firstMultiplicity U)).card)
    (hsecond : Fintype.card V ≤
      2 * (singletonSupport (secondMultiplicity U)).card) :
    h * ((Fintype.card V - (matchedFiberEdges U).card : ℕ) : ℝ) ≤
      4 * (SoficGroups.boundary
        (fun i => (σ i).prodCongr (σ i)) U : ℝ) := by
  have hcount := unmatched_vertices_le_zero_and_excess U
  have hcount_real :
      ((Fintype.card V - (matchedFiberEdges U).card : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun x : V =>
          firstMultiplicity U x = 0).card : ℝ) +
          ((∑ x : V, (firstMultiplicity U x - 1 : ℕ)) : ℝ) +
          2 * ((∑ x : V, (secondMultiplicity U x - 1 : ℕ)) : ℝ) := by
    exact_mod_cast hcount
  have hzero := first_zero_mass_le_diagonalBoundary
    σ U h hexp hfirst
  have hrow := first_excess_mass_le_diagonalBoundary
    σ U h hexp hfirst
  have hcol := second_excess_mass_le_diagonalBoundary
    σ U h hexp hsecond
  have hrow' :
      h * (∑ x : V, ((firstMultiplicity U x - 1 : ℕ) : ℝ)) ≤
        (SoficGroups.boundary
          (fun i => (σ i).prodCongr (σ i)) U : ℝ) := by
    simpa only [Nat.cast_sum] using hrow
  have hcol' :
      h * (∑ x : V, ((secondMultiplicity U x - 1 : ℕ) : ℝ)) ≤
        (SoficGroups.boundary
          (fun i => (σ i).prodCongr (σ i)) U : ℝ) := by
    simpa only [Nat.cast_sum] using hcol
  calc
    h * ((Fintype.card V - (matchedFiberEdges U).card : ℕ) : ℝ) ≤
        h *
          (((Finset.univ.filter fun x : V =>
            firstMultiplicity U x = 0).card : ℝ) +
            ((∑ x : V, (firstMultiplicity U x - 1 : ℕ)) : ℝ) +
            2 * ((∑ x : V, (secondMultiplicity U x - 1 : ℕ)) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcount_real hpositive.le
    _ = h * ((Finset.univ.filter fun x : V =>
          firstMultiplicity U x = 0).card : ℝ) +
          h * (∑ x : V, ((firstMultiplicity U x - 1 : ℕ) : ℝ)) +
          2 *
            (h * (∑ x : V, ((secondMultiplicity U x - 1 : ℕ) : ℝ))) := by
      ring
    _ ≤ 4 * (SoficGroups.boundary
          (fun i => (σ i).prodCongr (σ i)) U : ℝ) := by
      linarith

theorem exists_permutation_extending_matchedFiberEdges
    {V : Type*} [DecidableEq V] (U : Finset (V × V)) :
    ∃ p : Equiv.Perm V,
      ∀ z ∈ matchedFiberEdges U, p z.1 = z.2 := by
  classical
  let A := {z : V × V // z ∈ matchedFiberEdges U}
  let f : A → V := fun z => z.1.1
  let g : A → V := fun z => z.1.2
  have hf : Function.Injective f := by
    intro z w h
    have hz := Finset.mem_filter.mp z.property
    have hw := Finset.mem_filter.mp w.property
    have hcard :
        (U.filter fun t => t.1 = z.1.1).card ≤ 1 := by
      have heq : firstMultiplicity U z.1.1 = 1 := hz.2.1
      simpa [firstMultiplicity, firstFiber] using Nat.le_of_eq heq
    have hzmem : z.1 ∈ U.filter fun t => t.1 = z.1.1 :=
      Finset.mem_filter.mpr ⟨hz.1, rfl⟩
    have hwmem : w.1 ∈ U.filter fun t => t.1 = z.1.1 := by
      apply Finset.mem_filter.mpr
      refine ⟨hw.1, ?_⟩
      exact h.symm
    exact Subtype.ext
      ((Finset.card_le_one_iff.mp hcard) hzmem hwmem)
  have hg : Function.Injective g := by
    intro z w h
    have hz := Finset.mem_filter.mp z.property
    have hw := Finset.mem_filter.mp w.property
    have hcard :
        (U.filter fun t => t.2 = z.1.2).card ≤ 1 := by
      have heq : secondMultiplicity U z.1.2 = 1 := hz.2.2
      simpa [secondMultiplicity, secondFiber] using Nat.le_of_eq heq
    have hzmem : z.1 ∈ U.filter fun t => t.2 = z.1.2 :=
      Finset.mem_filter.mpr ⟨hz.1, rfl⟩
    have hwmem : w.1 ∈ U.filter fun t => t.2 = z.1.2 := by
      apply Finset.mem_filter.mpr
      refine ⟨hw.1, ?_⟩
      exact h.symm
    exact Subtype.ext
      ((Finset.card_le_one_iff.mp hcard) hzmem hwmem)
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨p, ?_⟩
  intro z hz
  exact hp ⟨z, hz⟩

theorem exists_permutationGraph_containing_matchedFiberEdges
    {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset (V × V)) :
    ∃ p : Equiv.Perm V,
      matchedFiberEdges U ⊆ SoficGroups.permutationGraph p := by
  obtain ⟨p, hp⟩ := exists_permutation_extending_matchedFiberEdges U
  refine ⟨p, ?_⟩
  intro z hz
  have h :=
    (SoficGroups.mem_permutationGraph p z.1 z.2).mpr (hp z hz).symm
  simpa only [Prod.mk.eta] using h

theorem permutationGraph_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) :
    (SoficGroups.permutationGraph p).card = Fintype.card V := by
  classical
  have hinj : Function.Injective (fun x : V => (x, p x)) := by
    intro x y h
    exact congrArg Prod.fst h
  simpa [SoficGroups.permutationGraph] using
    (Finset.card_image_of_injective Finset.univ hinj)

theorem permutationGraph_sdiff_bounds_of_matchedFiberEdges
    {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset (V × V)) (p : Equiv.Perm V)
    (hp : matchedFiberEdges U ⊆ SoficGroups.permutationGraph p) :
    (SoficGroups.permutationGraph p \ U).card ≤
        Fintype.card V - (matchedFiberEdges U).card ∧
      (U \ SoficGroups.permutationGraph p).card ≤
        (U \ matchedFiberEdges U).card := by
  classical
  have hGU : matchedFiberEdges U ⊆ U := by
    intro z hz
    exact (Finset.mem_filter.mp hz).1
  have hleftsub :
      matchedFiberEdges U ⊆ U ∩ SoficGroups.permutationGraph p := by
    intro z hz
    exact Finset.mem_inter.mpr ⟨hGU hz, hp hz⟩
  have hrightsub :
      matchedFiberEdges U ⊆ SoficGroups.permutationGraph p ∩ U := by
    intro z hz
    exact Finset.mem_inter.mpr ⟨hp hz, hGU hz⟩
  have hleftcard := Finset.card_le_card hleftsub
  have hrightcard := Finset.card_le_card hrightsub
  have hgraph := permutationGraph_card p
  have hleft := Finset.card_sdiff_add_card_inter
    (SoficGroups.permutationGraph p) U
  have hright := Finset.card_sdiff_add_card_inter
    U (SoficGroups.permutationGraph p)
  have hmatched := Finset.card_sdiff_add_card_inter U (matchedFiberEdges U)
  have hinter :
      (U ∩ matchedFiberEdges U).card =
        (matchedFiberEdges U).card := by
    have hset : U ∩ matchedFiberEdges U = matchedFiberEdges U := by
      exact Finset.inter_eq_right.mpr hGU
    rw [hset]
  have hswap :
      (U ∩ SoficGroups.permutationGraph p).card =
        (SoficGroups.permutationGraph p ∩ U).card := by
    rw [Finset.inter_comm]
  constructor <;> omega

theorem boundary_le_boundary_add_sdiff
    {V ι : Type*} [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (U W : Finset V) :
    SoficGroups.boundary σ U ≤ SoficGroups.boundary σ W +
      Fintype.card ι * ((U \ W).card + (W \ U).card) := by
  classical
  have hpoint (i : ι) :
      (U.filter fun x => σ i x ∉ U).card ≤
        (W.filter fun x => σ i x ∉ W).card +
          (U \ W).card + (W \ U).card := by
    let BU := U.filter fun x => σ i x ∉ U
    let BW := W.filter fun x => σ i x ∉ W
    let E := U \ W
    let C := (W \ U).image (σ i).symm
    have hC : C.card = (W \ U).card := by
      dsimp [C]
      exact Finset.card_image_of_injective _ (σ i).symm.injective
    have hsub : BU ⊆ (BW ∪ E) ∪ C := by
      intro x hx
      obtain ⟨hxU, hxout⟩ := Finset.mem_filter.mp hx
      by_cases hxW : x ∈ W
      · by_cases himage : σ i x ∈ W
        · apply Finset.mem_union_right
          apply Finset.mem_image.mpr
          refine ⟨σ i x, Finset.mem_sdiff.mpr ⟨himage, hxout⟩, ?_⟩
          simp
        · apply Finset.mem_union_left
          apply Finset.mem_union_left
          exact Finset.mem_filter.mpr ⟨hxW, himage⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_sdiff.mpr ⟨hxU, hxW⟩
    change BU.card ≤ BW.card + (U \ W).card + (W \ U).card
    calc
      BU.card ≤ ((BW ∪ E) ∪ C).card := Finset.card_le_card hsub
      _ ≤ (BW ∪ E).card + C.card := Finset.card_union_le _ _
      _ ≤ (BW.card + E.card) + C.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = BW.card + (U \ W).card + (W \ U).card := by
        rw [hC]
  unfold SoficGroups.boundary
  calc
    (∑ i : ι, (U.filter fun x => σ i x ∉ U).card) ≤
        ∑ i : ι,
          ((W.filter fun x => σ i x ∉ W).card +
            (U \ W).card + (W \ U).card) := by
          apply Finset.sum_le_sum
          intro i _
          exact hpoint i
    _ = (∑ i : ι, (W.filter fun x => σ i x ∉ W).card) +
          Fintype.card ι * ((U \ W).card + (W \ U).card) := by
          simp [Finset.sum_add_distrib, mul_add, add_assoc]

theorem exists_boundary_controlled_permutation_repair
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (U : Finset (V × V))
    (h : ℝ) (hpositive : 0 < h)
    (hexp : ∀ A : Finset V,
      h * min (A.card : ℝ)
        ((Fintype.card V : ℝ) - A.card) ≤
          (SoficGroups.boundary σ A : ℝ))
    (hfirst : Fintype.card V ≤
      2 * (singletonSupport (firstMultiplicity U)).card)
    (hsecond : Fintype.card V ≤
      2 * (singletonSupport (secondMultiplicity U)).card) :
    ∃ q : Equiv.Perm V,
      matchedFiberEdges U ⊆ SoficGroups.permutationGraph q ∧
        h * (SoficGroups.permutationCommutationDefect σ q : ℝ) ≤
          (h + 8 * (Fintype.card ι : ℝ)) *
            (SoficGroups.boundary
              (fun i => (σ i).prodCongr (σ i)) U : ℝ) := by
  classical
  obtain ⟨q, hq⟩ :=
    exists_permutationGraph_containing_matchedFiberEdges U
  obtain ⟨hgraphleft, hgraphright⟩ :=
    permutationGraph_sdiff_bounds_of_matchedFiberEdges U q hq
  have hboundary := boundary_le_boundary_add_sdiff
    (fun i => (σ i).prodCongr (σ i))
      (SoficGroups.permutationGraph q) U
  have hdefect :
      SoficGroups.permutationCommutationDefect σ q ≤
        SoficGroups.boundary
            (fun i => (σ i).prodCongr (σ i)) U +
          Fintype.card ι *
            ((Fintype.card V - (matchedFiberEdges U).card) +
              (U \ matchedFiberEdges U).card) := by
    rw [← SoficGroups.boundary_permutationGraph_eq_commutationDefect]
    apply hboundary.trans
    exact Nat.add_le_add_left
      (Nat.mul_le_mul_left (Fintype.card ι)
        (Nat.add_le_add hgraphleft hgraphright)) _
  have hdefect_real :
      (SoficGroups.permutationCommutationDefect σ q : ℝ) ≤
        (SoficGroups.boundary
          (fun i => (σ i).prodCongr (σ i)) U : ℝ) +
          (Fintype.card ι : ℝ) *
            (((Fintype.card V - (matchedFiberEdges U).card : ℕ) : ℝ) +
              ((U \ matchedFiberEdges U).card : ℝ)) := by
    exact_mod_cast hdefect
  have hvertex := matchedFiberEdges_vertex_loss_bound
    σ U h hpositive hexp hfirst hsecond
  have hrelation := matchedFiberEdges_relation_loss_bound
    σ U h hpositive hexp hfirst hsecond
  have hsum :
      h *
          (((Fintype.card V - (matchedFiberEdges U).card : ℕ) : ℝ) +
            ((U \ matchedFiberEdges U).card : ℝ)) ≤
        8 * (SoficGroups.boundary
          (fun i => (σ i).prodCongr (σ i)) U : ℝ) := by
    nlinarith
  have hdnonneg : (0 : ℝ) ≤ Fintype.card ι := by
    positivity
  have hscaled := mul_le_mul_of_nonneg_left hsum hdnonneg
  refine ⟨q, hq, ?_⟩
  calc
    h * (SoficGroups.permutationCommutationDefect σ q : ℝ) ≤
        h *
          ((SoficGroups.boundary
            (fun i => (σ i).prodCongr (σ i)) U : ℝ) +
            (Fintype.card ι : ℝ) *
              (((Fintype.card V - (matchedFiberEdges U).card : ℕ) : ℝ) +
                ((U \ matchedFiberEdges U).card : ℝ))) :=
      mul_le_mul_of_nonneg_left hdefect_real hpositive.le
    _ ≤ (h + 8 * (Fintype.card ι : ℝ)) *
          (SoficGroups.boundary
            (fun i => (σ i).prodCongr (σ i)) U : ℝ) := by
      nlinarith

theorem permutationDistance_eq_card_permutationGraph_sdiff
    {V : Type*} [Fintype V] [DecidableEq V]
    (p q : Equiv.Perm V) :
    SoficGroups.permutationDistance p q =
      (SoficGroups.permutationGraph p \
        SoficGroups.permutationGraph q).card := by
  classical
  unfold SoficGroups.permutationDistance hammingDist
  apply Finset.card_bij (fun x _ => (x, p x))
  · intro x hx
    obtain ⟨_, hne⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_sdiff.mpr
    refine ⟨(SoficGroups.mem_permutationGraph p x (p x)).mpr rfl, ?_⟩
    intro hxq
    exact hne ((SoficGroups.mem_permutationGraph q x (p x)).mp hxq)
  · intro x _ y _ h
    exact congrArg Prod.fst h
  · intro z hz
    obtain ⟨hzp, hzq⟩ := Finset.mem_sdiff.mp hz
    have hzsecond :=
      (SoficGroups.mem_permutationGraph p z.1 z.2).mp hzp
    refine ⟨z.1, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro heq
      apply hzq
      exact (SoficGroups.mem_permutationGraph q z.1 z.2).mpr
        (hzsecond.trans heq)
    · exact Prod.ext rfl hzsecond.symm

theorem permutationDistance_le_matching_loss_add_reference
    {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset (V × V)) (q p : Equiv.Perm V)
    (hq : matchedFiberEdges U ⊆ SoficGroups.permutationGraph q) :
    SoficGroups.permutationDistance q p ≤
      Fintype.card V - (matchedFiberEdges U).card +
        (U \ SoficGroups.permutationGraph p).card := by
  classical
  obtain ⟨hleft, _⟩ :=
    permutationGraph_sdiff_bounds_of_matchedFiberEdges U q hq
  have hsub :
      SoficGroups.permutationGraph q \
          SoficGroups.permutationGraph p ⊆
        (SoficGroups.permutationGraph q \ U) ∪
          (U \ SoficGroups.permutationGraph p) := by
    intro z hz
    obtain ⟨hzq, hznot⟩ := Finset.mem_sdiff.mp hz
    by_cases hzU : z ∈ U
    · apply Finset.mem_union_right
      exact Finset.mem_sdiff.mpr ⟨hzU, hznot⟩
    · apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr ⟨hzq, hzU⟩
  rw [permutationDistance_eq_card_permutationGraph_sdiff]
  calc
    (SoficGroups.permutationGraph q \
      SoficGroups.permutationGraph p).card ≤
        ((SoficGroups.permutationGraph q \ U) ∪
          (U \ SoficGroups.permutationGraph p)).card :=
      Finset.card_le_card hsub
    _ ≤ (SoficGroups.permutationGraph q \ U).card +
          (U \ SoficGroups.permutationGraph p).card :=
      Finset.card_union_le _ _
    _ ≤ Fintype.card V - (matchedFiberEdges U).card +
          (U \ SoficGroups.permutationGraph p).card :=
      Nat.add_le_add_right hleft _

theorem exists_boundary_controlled_permutation_repair_close_to_reference
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (U : Finset (V × V))
    (p : Equiv.Perm V) (h : ℝ) (hpositive : 0 < h)
    (hexp : ∀ A : Finset V,
      h * min (A.card : ℝ)
        ((Fintype.card V : ℝ) - A.card) ≤
          (SoficGroups.boundary σ A : ℝ))
    (hfirst : Fintype.card V ≤
      2 * (singletonSupport (firstMultiplicity U)).card)
    (hsecond : Fintype.card V ≤
      2 * (singletonSupport (secondMultiplicity U)).card) :
    ∃ q : Equiv.Perm V,
      h * (SoficGroups.permutationDistance q p : ℝ) ≤
          4 * (SoficGroups.boundary
            (fun i => (σ i).prodCongr (σ i)) U : ℝ) +
            h * ((U \ SoficGroups.permutationGraph p).card : ℝ) ∧
        h * (SoficGroups.permutationCommutationDefect σ q : ℝ) ≤
          (h + 8 * (Fintype.card ι : ℝ)) *
            (SoficGroups.boundary
              (fun i => (σ i).prodCongr (σ i)) U : ℝ) := by
  obtain ⟨q, hq, hdefect⟩ :=
    exists_boundary_controlled_permutation_repair
      σ U h hpositive hexp hfirst hsecond
  have hdistance :=
    permutationDistance_le_matching_loss_add_reference U q p hq
  have hdistance_real :
      (SoficGroups.permutationDistance q p : ℝ) ≤
        ((Fintype.card V - (matchedFiberEdges U).card : ℕ) : ℝ) +
          ((U \ SoficGroups.permutationGraph p).card : ℝ) := by
    exact_mod_cast hdistance
  have hvertex := matchedFiberEdges_vertex_loss_bound
    σ U h hpositive hexp hfirst hsecond
  refine ⟨q, ?_, hdefect⟩
  have hscaled := mul_le_mul_of_nonneg_left hdistance_real hpositive.le
  nlinarith

theorem hasAlmostCentralizerImprovement_of_expanding_diagonal_cuts
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (tolerance : ℕ)
    (h : ℝ) (hpositive : 0 < h)
    (hexp : ∀ A : Finset V,
      h * min (A.card : ℝ)
        ((Fintype.card V : ℝ) - A.card) ≤
          (SoficGroups.boundary σ A : ℝ))
    (hcut : ∀ p : Equiv.Perm V,
      SoficGroups.permutationCommutationDefect σ p ≤ 2 * tolerance →
        ∃ U : Finset (V × V),
          Fintype.card V ≤
            2 * (singletonSupport (firstMultiplicity U)).card ∧
          Fintype.card V ≤
            2 * (singletonSupport (secondMultiplicity U)).card ∧
          (h + 8 * (Fintype.card ι : ℝ)) *
              (SoficGroups.boundary
                (fun i => (σ i).prodCongr (σ i)) U : ℝ) ≤
            h * (tolerance : ℝ) ∧
          (5 : ℝ) *
              (4 * (SoficGroups.boundary
                (fun i => (σ i).prodCongr (σ i)) U : ℝ) +
                h * ((U \ SoficGroups.permutationGraph p).card : ℝ)) ≤
            h * (Fintype.card V : ℝ)) :
    SoficGroups.HasAlmostCentralizerImprovement σ tolerance := by
  refine ⟨?_⟩
  intro p hp
  obtain ⟨U, hfirst, hsecond, hcutdefect, hcutdistance⟩ := hcut p hp
  obtain ⟨q, hqdistance, hqdefect⟩ :=
    exists_boundary_controlled_permutation_repair_close_to_reference
      σ U p h hpositive hexp hfirst hsecond
  have hdefect_real :
      (SoficGroups.permutationCommutationDefect σ q : ℝ) ≤
        (tolerance : ℝ) := by
    nlinarith
  have hdefect :
      SoficGroups.permutationCommutationDefect σ q ≤ tolerance := by
    exact_mod_cast hdefect_real
  have hscaled := mul_le_mul_of_nonneg_left hqdistance
    (show (0 : ℝ) ≤ 5 by norm_num)
  have hdistance_real :
      (5 : ℝ) * (SoficGroups.permutationDistance q p : ℝ) ≤
        (Fintype.card V : ℝ) := by
    nlinarith
  have hdistance :
      5 * SoficGroups.permutationDistance q p ≤ Fintype.card V := by
    exact_mod_cast hdistance_real
  exact ⟨q, hdefect, hdistance⟩

theorem firstMultiplicity_permutationGraph
    {V : Type*} [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (x : V) :
    firstMultiplicity (SoficGroups.permutationGraph p) x = 1 := by
  classical
  have hset :
      firstFiber (SoficGroups.permutationGraph p) x =
        {(x, p x)} := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzgraph, hzfirst⟩ := Finset.mem_filter.mp hz
      have hzsecond :=
        (SoficGroups.mem_permutationGraph p z.1 z.2).mp hzgraph
      apply Finset.mem_singleton.mpr
      apply Prod.ext hzfirst
      exact hzsecond.trans (congrArg p hzfirst)
    · intro hz
      have heq := Finset.mem_singleton.mp hz
      subst z
      apply Finset.mem_filter.mpr
      exact ⟨(SoficGroups.mem_permutationGraph p x (p x)).mpr rfl,
        rfl⟩
  unfold firstMultiplicity
  rw [hset]
  simp

theorem secondMultiplicity_permutationGraph
    {V : Type*} [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (x : V) :
    secondMultiplicity (SoficGroups.permutationGraph p) x = 1 := by
  classical
  have hset :
      secondFiber (SoficGroups.permutationGraph p) x =
        {(p.symm x, x)} := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzgraph, hzsecond⟩ := Finset.mem_filter.mp hz
      have hgraph :=
        (SoficGroups.mem_permutationGraph p z.1 z.2).mp hzgraph
      apply Finset.mem_singleton.mpr
      apply Prod.ext
      · apply p.injective
        simpa using hgraph.symm.trans hzsecond
      · exact hzsecond
    · intro hz
      have heq := Finset.mem_singleton.mp hz
      subst z
      apply Finset.mem_filter.mpr
      refine ⟨?_, rfl⟩
      exact (SoficGroups.mem_permutationGraph p (p.symm x) x).mpr
        (p.apply_symm_apply x).symm
  unfold secondMultiplicity
  rw [hset]
  simp

theorem card_nonSingletonMultiplicity_le_total_distance
    {V : Type*} [Fintype V]
    (f : V → ℕ) :
    (Finset.univ.filter fun x : V => f x ≠ 1).card ≤
      ∑ x : V, Nat.dist (f x) 1 := by
  classical
  calc
    (Finset.univ.filter fun x : V => f x ≠ 1).card =
        ∑ x : V, if f x ≠ 1 then 1 else 0 := by
          exact
            (Finset.sum_boole (R := ℕ)
              (fun x : V => f x ≠ 1) Finset.univ).symm
    _ ≤ ∑ x : V, Nat.dist (f x) 1 := by
          apply Finset.sum_le_sum
          intro x _
          by_cases hx : f x = 1
          · simp [hx]
          · simp [hx, Nat.dist]
            omega

theorem card_nonSingletonFirstMultiplicity_le_reference_difference
    {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset (V × V)) (p : Equiv.Perm V) :
    (Finset.univ.filter fun x : V =>
      firstMultiplicity U x ≠ 1).card ≤
        (U \ SoficGroups.permutationGraph p).card +
          (SoficGroups.permutationGraph p \ U).card := by
  have hcount := card_nonSingletonMultiplicity_le_total_distance
    (firstMultiplicity U)
  have hvariation := firstMultiplicity_variation_le_relation_difference
    U (SoficGroups.permutationGraph p)
  simp_rw [firstMultiplicity_permutationGraph] at hvariation
  exact hcount.trans hvariation

theorem card_nonSingletonSecondMultiplicity_le_reference_difference
    {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset (V × V)) (p : Equiv.Perm V) :
    (Finset.univ.filter fun x : V =>
      secondMultiplicity U x ≠ 1).card ≤
        (U \ SoficGroups.permutationGraph p).card +
          (SoficGroups.permutationGraph p \ U).card := by
  have hcount := card_nonSingletonMultiplicity_le_total_distance
    (secondMultiplicity U)
  have hvariation := secondMultiplicity_variation_le_relation_difference
    U (SoficGroups.permutationGraph p)
  simp_rw [secondMultiplicity_permutationGraph] at hvariation
  exact hcount.trans hvariation

theorem first_singleton_half_of_reference_difference
    {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset (V × V)) (p : Equiv.Perm V)
    (hnear :
      2 * ((U \ SoficGroups.permutationGraph p).card +
        (SoficGroups.permutationGraph p \ U).card) ≤
          Fintype.card V) :
    Fintype.card V ≤
      2 * (singletonSupport (firstMultiplicity U)).card := by
  have hbad := card_nonSingletonFirstMultiplicity_le_reference_difference
    U p
  have hpartition :
      (singletonSupport (firstMultiplicity U)).card +
          (Finset.univ.filter fun x : V =>
            firstMultiplicity U x ≠ 1).card = Fintype.card V := by
    simpa [singletonSupport] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset V))
        (fun x => firstMultiplicity U x = 1))
  omega

theorem second_singleton_half_of_reference_difference
    {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset (V × V)) (p : Equiv.Perm V)
    (hnear :
      2 * ((U \ SoficGroups.permutationGraph p).card +
        (SoficGroups.permutationGraph p \ U).card) ≤
          Fintype.card V) :
    Fintype.card V ≤
      2 * (singletonSupport (secondMultiplicity U)).card := by
  have hbad := card_nonSingletonSecondMultiplicity_le_reference_difference
    U p
  have hpartition :
      (singletonSupport (secondMultiplicity U)).card +
          (Finset.univ.filter fun x : V =>
            secondMultiplicity U x ≠ 1).card = Fintype.card V := by
    simpa [singletonSupport] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset V))
        (fun x => secondMultiplicity U x = 1))
  omega

theorem hasAlmostCentralizerImprovement_of_rooted_reference_cuts
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (tolerance : ℕ)
    (h : ℝ) (hpositive : 0 < h)
    (hexp : ∀ A : Finset V,
      h * min (A.card : ℝ)
        ((Fintype.card V : ℝ) - A.card) ≤
          (SoficGroups.boundary σ A : ℝ))
    (hcut : ∀ p : Equiv.Perm V,
      SoficGroups.permutationCommutationDefect σ p ≤ 2 * tolerance →
        ∃ U : Finset (V × V),
          2 * ((U \ SoficGroups.permutationGraph p).card +
            (SoficGroups.permutationGraph p \ U).card) ≤
              Fintype.card V ∧
          (h + 8 * (Fintype.card ι : ℝ)) *
              (SoficGroups.boundary
                (fun i => (σ i).prodCongr (σ i)) U : ℝ) ≤
            h * (tolerance : ℝ) ∧
          (5 : ℝ) *
              (4 * (SoficGroups.boundary
                (fun i => (σ i).prodCongr (σ i)) U : ℝ) +
                h * ((U \ SoficGroups.permutationGraph p).card : ℝ)) ≤
            h * (Fintype.card V : ℝ)) :
    SoficGroups.HasAlmostCentralizerImprovement σ tolerance := by
  apply hasAlmostCentralizerImprovement_of_expanding_diagonal_cuts
    σ tolerance h hpositive hexp
  intro p hp
  obtain ⟨U, hnear, hdefect, hdistance⟩ := hcut p hp
  exact ⟨U,
    first_singleton_half_of_reference_difference U p hnear,
    second_singleton_half_of_reference_difference U p hnear,
    hdefect, hdistance⟩

end KunThomFiberCoarea

namespace KunRootedIndicatorCrossing

universe u

open Filter
open scoped BigOperators ComplexOrder InnerProductSpace Topology

theorem sum_sq_le_sq_sum_of_same_sign
    {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (h : (∀ i, 0 ≤ a i) ∨ (∀ i, a i ≤ 0)) :
    (∑ i, a i ^ 2) ≤ (∑ i, a i) ^ 2 := by
  rcases h with h | h
  · exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => h i)
  · have hn := Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun i : ι => -a i)
      (fun i _ => neg_nonneg.mpr (h i))
    simpa [sq] using hn

theorem indicator_displacements_same_sign
    {ι V : Type*} (p : ι → V → V) (f : V → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (x : V) :
    (∀ i, 0 ≤ f (p i x) - f x) ∨
      (∀ i, f (p i x) - f x ≤ 0) := by
  rcases hf x with hx | hx
  · left
    intro i
    rcases hf (p i x) with hi | hi <;> simp [hx, hi]
  · right
    intro i
    rcases hf (p i x) with hi | hi <;> simp [hx, hi]

theorem sum_indicator_displacement_sq_le
    {ι V : Type*} [Fintype ι] (p : ι → V → V) (f : V → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (x : V) :
    (∑ i, (f (p i x) - f x) ^ 2) ≤
      (∑ i, (f (p i x) - f x)) ^ 2 :=
  sum_sq_le_sq_sum_of_same_sign _
    (indicator_displacements_same_sign p f hf x)

theorem sum_sum_indicator_displacement_sq_le
    {ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → V → V) (f : V → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) :
    (∑ i, ∑ x, (f (p i x) - f x) ^ 2) ≤
      ∑ x, (∑ i, (f (p i x) - f x)) ^ 2 := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun x _ =>
    sum_indicator_displacement_sq_le p f hf x

theorem sum_sum_indicator_displacement_sq_le_card_sq_mul_markov_defect
    {ι V : Type*} [Fintype ι] [Nonempty ι] [Fintype V]
    (p : ι → V → V) (f : V → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) :
    (∑ i, ∑ x, (f (p i x) - f x) ^ 2) ≤
      (Fintype.card ι : ℝ) ^ 2 *
        ∑ x, ((∑ i, f (p i x)) / (Fintype.card ι : ℝ) - f x) ^ 2 := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hpoint (x : V) :
      (Fintype.card ι : ℝ) ^ 2 *
          ((∑ i, f (p i x)) / (Fintype.card ι : ℝ) - f x) ^ 2 =
        (∑ i, (f (p i x) - f x)) ^ 2 := by
    rw [← mul_pow]
    congr 1
    rw [mul_sub, mul_div_cancel₀ _ hd, Finset.sum_sub_distrib]
    simp [mul_comm]
  calc
    (∑ i, ∑ x, (f (p i x) - f x) ^ 2) ≤
        ∑ x, (∑ i, (f (p i x) - f x)) ^ 2 :=
      sum_sum_indicator_displacement_sq_le p f hf
    _ = (Fintype.card ι : ℝ) ^ 2 *
        ∑ x, ((∑ i, f (p i x)) / (Fintype.card ι : ℝ) - f x) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => (hpoint x).symm

def permutationUnitary {V : Type*} [Fintype V] (p : Equiv.Perm V) :
    EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ p

theorem permutationUnitary_mul {V : Type*} [Fintype V]
    (p q : Equiv.Perm V) (ξ : EuclideanSpace ℂ V) :
    permutationUnitary (p * q) ξ =
      permutationUnitary p (permutationUnitary q ξ) := by
  ext x
  change ξ ((p * q).symm x) = ξ (q.symm (p.symm x))
  rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply]

@[simp]
theorem permutationUnitary_one {V : Type*} [Fintype V]
    (ξ : EuclideanSpace ℂ V) :
    permutationUnitary (1 : Equiv.Perm V) ξ = ξ := by
  ext x
  change ξ x = ξ x
  rfl

theorem permutationUnitary_eq_of_agree_on_support
    {V : Type*} [Fintype V] (p q : Equiv.Perm V)
    (ξ : EuclideanSpace ℂ V)
    (h : ∀ x : V, ξ x ≠ 0 → p x = q x) :
    permutationUnitary p ξ = permutationUnitary q ξ := by
  ext y
  change ξ (p.symm y) = ξ (q.symm y)
  by_cases hp : ξ (p.symm y) = 0
  · rw [hp]
    have hzero : ξ (q.symm y) = 0 := by
      by_contra hq
      have hsame : q.symm y = p.symm y := by
        apply p.injective
        simpa using h (q.symm y) hq
      apply hq
      rw [hsame]
      exact hp
    exact hzero.symm
  · have hsame : p.symm y = q.symm y := by
      apply q.injective
      simpa using (h (p.symm y) hp).symm
    rw [hsame]

theorem permutationUnitary_model_mul_of_agree_on_support
    {G V : Type*} [Group G] [Fintype V]
    (σ : G → Equiv.Perm V) (a g : G) (ξ : EuclideanSpace ℂ V)
    (hroot : ∀ x : V, ξ x ≠ 0 →
      σ (a * g) x = (σ a * σ g) x) :
    permutationUnitary (σ (a * g)) ξ =
      permutationUnitary (σ a) (permutationUnitary (σ g) ξ) := by
  rw [permutationUnitary_eq_of_agree_on_support
    (σ (a * g)) (σ a * σ g) ξ hroot,
    permutationUnitary_mul]

def indicatorVector {V : Type*}
    (f : V → ℝ) : EuclideanSpace ℂ V :=
  WithLp.toLp 2 fun x => (f x : ℂ)

def permutationMarkov {ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (ξ : EuclideanSpace ℂ V) :
    EuclideanSpace ℂ V :=
  (Fintype.card ι : ℂ)⁻¹ • ∑ i, permutationUnitary (p i) ξ

@[simp]
theorem permutationMarkov_apply {ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (ξ : EuclideanSpace ℂ V) (x : V) :
    permutationMarkov p ξ x =
      (∑ i, ξ ((p i).symm x)) / (Fintype.card ι : ℂ) := by
  simp [permutationMarkov, permutationUnitary, div_eq_mul_inv, mul_comm]

theorem permutation_indicator_displacement_norm_sq
    {V : Type*} [Fintype V] (p : Equiv.Perm V) (f : V → ℝ) :
    ‖permutationUnitary p (indicatorVector f) - indicatorVector f‖ ^ 2 =
      ∑ x, (f (p.symm x) - f x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro x _
  change ‖(f (p.symm x) : ℂ) - (f x : ℂ)‖ ^ 2 =
    (f (p.symm x) - f x) ^ 2
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

theorem permutation_indicator_markov_defect_norm_sq
    {ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ) :
    ‖permutationMarkov p (indicatorVector f) - indicatorVector f‖ ^ 2 =
      ∑ x, ((∑ i, f ((p i).symm x)) /
        (Fintype.card ι : ℝ) - f x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro x _
  change ‖permutationMarkov p (indicatorVector f) x -
      indicatorVector f x‖ ^ 2 = _
  rw [permutationMarkov_apply]
  change ‖(∑ i, (f ((p i).symm x) : ℂ)) /
    (Fintype.card ι : ℂ) - (f x : ℂ)‖ ^ 2 = _
  have hcast :
      (∑ i, (f ((p i).symm x) : ℂ)) /
          (Fintype.card ι : ℂ) - (f x : ℂ) =
        (((∑ i, f ((p i).symm x)) /
          (Fintype.card ι : ℝ) - f x : ℝ) : ℂ) := by
    norm_cast
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem sum_permutation_indicator_displacement_norm_sq_le
    {ι V : Type*} [Fintype ι] [Nonempty ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) :
    (∑ i, ‖permutationUnitary (p i) (indicatorVector f) -
      indicatorVector f‖ ^ 2) ≤
        (Fintype.card ι : ℝ) ^ 2 *
          ‖permutationMarkov p (indicatorVector f) -
            indicatorVector f‖ ^ 2 := by
  simp_rw [permutation_indicator_displacement_norm_sq,
    permutation_indicator_markov_defect_norm_sq]
  exact sum_sum_indicator_displacement_sq_le_card_sq_mul_markov_defect
    (fun i x => (p i).symm x) f hf

theorem permutation_indicator_displacement_norm_le_card_mul_markov_defect
    {ι V : Type*} [Fintype ι] [Nonempty ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (i : ι) :
    ‖permutationUnitary (p i) (indicatorVector f) - indicatorVector f‖ ≤
      (Fintype.card ι : ℝ) *
        ‖permutationMarkov p (indicatorVector f) - indicatorVector f‖ := by
  have hsingle :
      ‖permutationUnitary (p i) (indicatorVector f) -
        indicatorVector f‖ ^ 2 ≤
        ∑ j, ‖permutationUnitary (p j) (indicatorVector f) -
          indicatorVector f‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun j : ι =>
        ‖permutationUnitary (p j) (indicatorVector f) -
          indicatorVector f‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have htotal :=
    sum_permutation_indicator_displacement_norm_sq_le p f hf
  have hsq :
      ‖permutationUnitary (p i) (indicatorVector f) -
        indicatorVector f‖ ^ 2 ≤
        ((Fintype.card ι : ℝ) *
          ‖permutationMarkov p (indicatorVector f) -
            indicatorVector f‖) ^ 2 := by
    rw [mul_pow]
    exact hsingle.trans htotal
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity)
    (norm_nonneg _))).mp hsq

def normalizedIndicatorDisplacement
    {ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ) (q : Equiv.Perm V) :
    EuclideanSpace ℂ V :=
  ((‖permutationMarkov p (indicatorVector f) -
      indicatorVector f‖ : ℝ) : ℂ)⁻¹ •
    (permutationUnitary q (indicatorVector f) - indicatorVector f)

theorem norm_normalizedIndicatorDisplacement_generator_le
    {ι V : Type*} [Fintype ι] [Nonempty ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1)
    (hdefect : permutationMarkov p (indicatorVector f) ≠
      indicatorVector f) (i : ι) :
    ‖normalizedIndicatorDisplacement p f (p i)‖ ≤
      (Fintype.card ι : ℝ) := by
  have hpos : 0 < ‖permutationMarkov p (indicatorVector f) -
      indicatorVector f‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hdefect)
  rw [normalizedIndicatorDisplacement, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  apply (inv_mul_le_iff₀ hpos).mpr
  simpa [mul_comm] using
    permutation_indicator_displacement_norm_le_card_mul_markov_defect
      p f hf i

theorem normalizedIndicatorDisplacement_mul
    {ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ)
    (q r : Equiv.Perm V) :
    normalizedIndicatorDisplacement p f (q * r) =
      normalizedIndicatorDisplacement p f q +
        permutationUnitary q (normalizedIndicatorDisplacement p f r) := by
  unfold normalizedIndicatorDisplacement
  rw [permutationUnitary_mul]
  simp only [map_smul, map_sub, smul_sub]
  abel

theorem norm_normalizedIndicatorDisplacement_list_prod_le
    {ι V : Type*} [Fintype ι] [Nonempty ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1)
    (hdefect : permutationMarkov p (indicatorVector f) ≠
      indicatorVector f) (w : List ι) :
    ‖normalizedIndicatorDisplacement p f (w.map p).prod‖ ≤
      (Fintype.card ι : ℝ) * w.length := by
  induction w with
  | nil =>
      simp [normalizedIndicatorDisplacement]
  | cons i w ih =>
      rw [List.map_cons, List.prod_cons,
        normalizedIndicatorDisplacement_mul]
      calc
        ‖normalizedIndicatorDisplacement p f (p i) +
          permutationUnitary (p i)
            (normalizedIndicatorDisplacement p f (w.map p).prod)‖ ≤
            ‖normalizedIndicatorDisplacement p f (p i)‖ +
              ‖permutationUnitary (p i)
                (normalizedIndicatorDisplacement p f (w.map p).prod)‖ :=
          norm_add_le _ _
        _ = ‖normalizedIndicatorDisplacement p f (p i)‖ +
              ‖normalizedIndicatorDisplacement p f (w.map p).prod‖ := by
          rw [(permutationUnitary (p i)).norm_map]
        _ ≤ (Fintype.card ι : ℝ) +
              (Fintype.card ι : ℝ) * w.length :=
          add_le_add
            (norm_normalizedIndicatorDisplacement_generator_le
              p f hf hdefect i) ih
        _ = (Fintype.card ι : ℝ) * (i :: w).length := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring

def normalizedIndicatorDefect
    {ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ) :
    EuclideanSpace ℂ V :=
  ((‖permutationMarkov p (indicatorVector f) -
      indicatorVector f‖ : ℝ) : ℂ)⁻¹ •
    (permutationMarkov p (indicatorVector f) - indicatorVector f)

theorem norm_normalizedIndicatorDefect
    {ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ)
    (hdefect : permutationMarkov p (indicatorVector f) ≠
      indicatorVector f) :
    ‖normalizedIndicatorDefect p f‖ = 1 := by
  have hne : ‖permutationMarkov p (indicatorVector f) -
      indicatorVector f‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr hdefect)
  simp [normalizedIndicatorDefect, norm_smul, norm_inv,
    Complex.norm_real, hne]

theorem average_permutation_indicator_displacement
    {ι V : Type*} [Fintype ι] [Nonempty ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ) :
    (Fintype.card ι : ℂ)⁻¹ •
        (∑ i, (permutationUnitary (p i) (indicatorVector f) -
          indicatorVector f)) =
      permutationMarkov p (indicatorVector f) - indicatorVector f := by
  have hd : (Fintype.card ι : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ]
  simp [permutationMarkov, smul_sub, smul_smul, hd]

theorem average_normalizedIndicatorDisplacement
    {ι V : Type*} [Fintype ι] [Nonempty ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ) :
    (Fintype.card ι : ℂ)⁻¹ •
        (∑ i, normalizedIndicatorDisplacement p f (p i)) =
      normalizedIndicatorDefect p f := by
  simp_rw [normalizedIndicatorDisplacement]
  rw [← Finset.smul_sum, smul_comm,
    average_permutation_indicator_displacement]
  rfl

theorem normalizedIndicatorDisplacement_cocycle_of_agree_on_support
    {G ι V : Type*} [Group G] [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ)
    (σ : G → Equiv.Perm V) (a g : G)
    (hroot : ∀ x : V, indicatorVector f x ≠ 0 →
      σ (a * g) x = (σ a * σ g) x) :
    normalizedIndicatorDisplacement p f (σ (a * g)) =
      normalizedIndicatorDisplacement p f (σ a) +
        permutationUnitary (σ a)
          (normalizedIndicatorDisplacement p f (σ g)) := by
  unfold normalizedIndicatorDisplacement
  rw [permutationUnitary_model_mul_of_agree_on_support
    σ a g (indicatorVector f) hroot]
  simp only [map_smul, map_sub, smul_sub]
  abel

def normalizedPairDisplacement
    {G ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ)
    (σ : G → Equiv.Perm V) (q : G × G) :
    EuclideanSpace ℂ V :=
  normalizedIndicatorDisplacement p f (σ q.1) -
    normalizedIndicatorDisplacement p f (σ q.2)

theorem normalizedPairDisplacement_diagonal
    {G ι V : Type*} [Group G] [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ)
    (σ : G → Equiv.Perm V) (a g h : G)
    (hg : ∀ x : V, indicatorVector f x ≠ 0 →
      σ (a * g) x = (σ a * σ g) x)
    (hh : ∀ x : V, indicatorVector f x ≠ 0 →
      σ (a * h) x = (σ a * σ h) x) :
    normalizedPairDisplacement p f σ (a * g, a * h) =
      permutationUnitary (σ a)
        (normalizedPairDisplacement p f σ (g, h)) := by
  unfold normalizedPairDisplacement
  rw [normalizedIndicatorDisplacement_cocycle_of_agree_on_support
    p f σ a g hg,
    normalizedIndicatorDisplacement_cocycle_of_agree_on_support
      p f σ a h hh, map_sub]
  abel

theorem normalizedPairDisplacement_inner_diagonal
    {G ι V : Type*} [Group G] [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ)
    (σ : G → Equiv.Perm V) (a g h j k : G)
    (hg : ∀ x : V, indicatorVector f x ≠ 0 →
      σ (a * g) x = (σ a * σ g) x)
    (hh : ∀ x : V, indicatorVector f x ≠ 0 →
      σ (a * h) x = (σ a * σ h) x)
    (hj : ∀ x : V, indicatorVector f x ≠ 0 →
      σ (a * j) x = (σ a * σ j) x)
    (hk : ∀ x : V, indicatorVector f x ≠ 0 →
      σ (a * k) x = (σ a * σ k) x) :
    @inner ℂ (EuclideanSpace ℂ V) _
      (normalizedPairDisplacement p f σ (a * g, a * h))
      (normalizedPairDisplacement p f σ (a * j, a * k)) =
    @inner ℂ (EuclideanSpace ℂ V) _
      (normalizedPairDisplacement p f σ (g, h))
      (normalizedPairDisplacement p f σ (j, k)) := by
  rw [normalizedPairDisplacement_diagonal p f σ a g h hg hh,
    normalizedPairDisplacement_diagonal p f σ a j k hj hk]
  exact (permutationUnitary (σ a)).inner_map_map _ _

theorem normalizedPairDisplacement_add
    {G ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ)
    (σ : G → Equiv.Perm V) (g h j : G) :
    normalizedPairDisplacement p f σ (g, h) +
      normalizedPairDisplacement p f σ (h, j) =
        normalizedPairDisplacement p f σ (g, j) := by
  unfold normalizedPairDisplacement
  abel

theorem norm_normalizedPairDisplacement_le_of_words
    {G ι V : Type*} [Fintype ι] [Nonempty ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1)
    (hdefect : permutationMarkov p (indicatorVector f) ≠
      indicatorVector f)
    (σ : G → Equiv.Perm V) (w : G → List ι)
    (hw : ∀ g, σ g = ((w g).map p).prod) (g h : G) :
    ‖normalizedPairDisplacement p f σ (g, h)‖ ≤
      (Fintype.card ι : ℝ) *
        ((w g).length + (w h).length) := by
  unfold normalizedPairDisplacement
  calc
    ‖normalizedIndicatorDisplacement p f (σ g) -
      normalizedIndicatorDisplacement p f (σ h)‖ ≤
        ‖normalizedIndicatorDisplacement p f (σ g)‖ +
          ‖normalizedIndicatorDisplacement p f (σ h)‖ :=
      norm_sub_le _ _
    _ ≤ (Fintype.card ι : ℝ) * (w g).length +
          (Fintype.card ι : ℝ) * (w h).length := by
      rw [hw g, hw h]
      exact add_le_add
        (norm_normalizedIndicatorDisplacement_list_prod_le
          p f hf hdefect (w g))
        (norm_normalizedIndicatorDisplacement_list_prod_le
          p f hf hdefect (w h))
    _ = (Fintype.card ι : ℝ) *
          ((w g).length + (w h).length) := by
      ring

theorem exists_hyperfilter_gram_limit_of_pointwise_bound
    {I : Type*} {H : ℕ → Type*}
    [∀ n, SeminormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℂ (H n)]
    (v : ∀ n, I → H n) (B : I → ℝ)
    (hbound : ∀ n i, ‖v n i‖ ≤ B i) :
    ∃ K : Matrix I I ℂ,
      ∀ i j, Tendsto (fun n => ⟪v n i, v n j⟫_ℂ)
        (Filter.hyperfilter ℕ) (𝓝 (K i j)) := by
  have hinnerbound (n : ℕ) (i j : I) :
      ‖⟪v n i, v n j⟫_ℂ‖ ≤ B i * B j := by
    calc
      ‖⟪v n i, v n j⟫_ℂ‖ ≤ ‖v n i‖ * ‖v n j‖ :=
        norm_inner_le_norm _ _
      _ ≤ B i * B j :=
        mul_le_mul (hbound n i) (hbound n j)
          (norm_nonneg _) ((norm_nonneg _).trans (hbound n i))
  let b : ℕ → (q : I × I) →
      Metric.closedBall (0 : ℂ) (B q.1 * B q.2) :=
    fun n q =>
      ⟨⟪v n q.1, v n q.2⟫_ℂ,
        by simpa [Metric.mem_closedBall, dist_zero_right]
          using hinnerbound n q.1 q.2⟩
  let u := Ultrafilter.map b (Filter.hyperfilter ℕ)
  let L : (q : I × I) →
      Metric.closedBall (0 : ℂ) (B q.1 * B q.2) := u.lim
  let K : Matrix I I ℂ := fun i j => (L (i, j) : ℂ)
  refine ⟨K, ?_⟩
  have hu : Tendsto b (Filter.hyperfilter ℕ) (𝓝 L) := by
    change Filter.map b (↑(Filter.hyperfilter ℕ) : Filter ℕ) ≤
      𝓝 u.lim
    simpa only [u, Ultrafilter.coe_map] using u.le_nhds_lim
  intro i j
  have heval :
      Tendsto
        (fun f : (q : I × I) →
          Metric.closedBall (0 : ℂ) (B q.1 * B q.2) => f (i, j))
        (𝓝 L) (𝓝 (L (i, j))) :=
    (continuous_apply (i, j)).tendsto L
  have hval :
      Tendsto
        (fun z : Metric.closedBall (0 : ℂ) (B i * B j) => (z : ℂ))
        (𝓝 (L (i, j))) (𝓝 (L (i, j) : ℂ)) :=
    continuous_subtype_val.tendsto (L (i, j))
  have hcomp := hval.comp (heval.comp hu)
  change Tendsto (fun n => ⟪v n i, v n j⟫_ℂ)
    (Filter.hyperfilter ℕ) (𝓝 (L (i, j) : ℂ)) at hcomp
  exact hcomp

theorem gram_posSemidef_infinite
    {I H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : I → H) :
    (Matrix.gram ℂ v).PosSemidef := by
  refine ⟨Matrix.isHermitian_gram ℂ v, ?_⟩
  intro c
  calc
    (0 : ℂ) ≤
        ⟪c.sum (fun i z => z • v i),
          c.sum (fun i z => z • v i)⟫_ℂ :=
      RCLike.nonneg_iff.mpr ⟨inner_self_nonneg, inner_self_im _⟩
    _ = c.sum (fun i z =>
          c.sum (fun j w => star z * (Matrix.gram ℂ v) i j * w)) := by
      rw [Finsupp.sum_inner]
      apply Finsupp.sum_congr
      intro i hi
      rw [Finsupp.inner_sum]
      apply Finsupp.sum_congr
      intro j hj
      simp only [inner_smul_left, inner_smul_right,
        Matrix.gram_apply, RCLike.star_def]
      ring

theorem exists_hyperfilter_positive_gram_kernel_of_pointwise_bound
    {I : Type*} {H : ℕ → Type*}
    [∀ n, SeminormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℂ (H n)]
    (v : ∀ n, I → H n) (B : I → ℝ)
    (hbound : ∀ n i, ‖v n i‖ ≤ B i) :
    ∃ K : Matrix I I ℂ,
      K.PosSemidef ∧
      ∀ i j, Tendsto (fun n => ⟪v n i, v n j⟫_ℂ)
        (Filter.hyperfilter ℕ) (𝓝 (K i j)) := by
  obtain ⟨K, hconv⟩ :=
    exists_hyperfilter_gram_limit_of_pointwise_bound v B hbound
  have hhermitian : K.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    apply tendsto_nhds_unique (hconv j i).star
    have hsymm :
        (fun n => star ⟪v n j, v n i⟫_ℂ) =
          (fun n => ⟪v n i, v n j⟫_ℂ) := by
      funext n
      exact inner_conj_symm _ _
    rw [hsymm]
    exact hconv i j
  refine ⟨K, ⟨hhermitian, ?_⟩, hconv⟩
  intro c
  have hquadratic :
      Tendsto
        (fun n => c.sum fun i z =>
          c.sum fun j w => star z * ⟪v n i, v n j⟫_ℂ * w)
        (Filter.hyperfilter ℕ)
        (𝓝 (c.sum fun i z =>
          c.sum fun j w => star z * K i j * w)) := by
    simpa only [Finsupp.sum] using
      tendsto_finsetSum c.support (fun i _ =>
        tendsto_finsetSum c.support (fun j _ =>
          (tendsto_const_nhds.mul (hconv i j)).mul
            tendsto_const_nhds))
  apply ge_of_tendsto hquadratic
  exact Eventually.of_forall fun n =>
    (gram_posSemidef_infinite (v n)).2 c

theorem exists_hyperfilter_diagonal_positive_pair_kernel
    {G : Type*} [Group G] {H : ℕ → Type*}
    [∀ n, SeminormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℂ (H n)]
    (v : ∀ n, G × G → H n) (B : G × G → ℝ)
    (hbound : ∀ n q, ‖v n q‖ ≤ B q)
    (hdiagonal : ∀ a g h j k : G,
      ∀ᶠ n in Filter.atTop,
        ⟪v n (a * g, a * h), v n (a * j, a * k)⟫_ℂ =
          ⟪v n (g, h), v n (j, k)⟫_ℂ)
    (hadd : ∀ n (g h j : G),
      v n (g, h) + v n (h, j) = v n (g, j)) :
    ∃ K : Matrix (G × G) (G × G) ℂ,
      K.PosSemidef ∧
      (∀ a g h j k : G,
        K (a * g, a * h) (a * j, a * k) = K (g, h) (j, k)) ∧
      (∀ g h j : G, ∀ q : G × G,
        K (g, h) q + K (h, j) q = K (g, j) q) ∧
      ∀ q r, Tendsto (fun n => ⟪v n q, v n r⟫_ℂ)
        (Filter.hyperfilter ℕ) (𝓝 (K q r)) := by
  obtain ⟨K, hpositive, hconv⟩ :=
    exists_hyperfilter_positive_gram_kernel_of_pointwise_bound
      v B hbound
  refine ⟨K, hpositive, ?_, ?_, hconv⟩
  · intro a g h j k
    have hevent :
        (fun n =>
          ⟪v n (a * g, a * h), v n (a * j, a * k)⟫_ℂ) =ᶠ[
          (Filter.hyperfilter ℕ : Filter ℕ)]
            (fun n => ⟪v n (g, h), v n (j, k)⟫_ℂ) :=
      (hdiagonal a g h j k).filter_mono Nat.hyperfilter_le_atTop
    exact tendsto_nhds_unique
      (hconv (a * g, a * h) (a * j, a * k))
      (Tendsto.congr' hevent.symm (hconv (g, h) (j, k)))
  · intro g h j q
    have haddconv :=
      (hconv (g, h) q).add (hconv (h, j) q)
    have hfunctions :
        (fun n =>
          ⟪v n (g, h), v n q⟫_ℂ +
            ⟪v n (h, j), v n q⟫_ℂ) =
          (fun n => ⟪v n (g, j), v n q⟫_ℂ) := by
      funext n
      rw [← inner_add_left, hadd]
    exact tendsto_nhds_unique haddconv
      (by rw [hfunctions]; exact hconv (g, j) q)

theorem exists_hyperfilter_diagonal_positive_pair_kernel_of_rooted_indicators
    {G ι : Type*} [Group G] [Fintype ι] [Nonempty ι]
    {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (p : ∀ n, ι → Equiv.Perm (V n))
    (f : ∀ n, V n → ℝ)
    (σ : ∀ n, G → Equiv.Perm (V n))
    (w : G → List ι)
    (hf : ∀ n x, f n x = 0 ∨ f n x = 1)
    (hdefect : ∀ n, permutationMarkov (p n) (indicatorVector (f n)) ≠
      indicatorVector (f n))
    (hw : ∀ n g, σ n g = ((w g).map (p n)).prod)
    (hroot : ∀ a g : G, ∀ᶠ n in Filter.atTop,
      ∀ x : V n, indicatorVector (f n) x ≠ 0 →
        σ n (a * g) x = (σ n a * σ n g) x) :
    ∃ K : Matrix (G × G) (G × G) ℂ,
      K.PosSemidef ∧
      (∀ a g h j k : G,
        K (a * g, a * h) (a * j, a * k) = K (g, h) (j, k)) ∧
      (∀ g h j : G, ∀ q : G × G,
        K (g, h) q + K (h, j) q = K (g, j) q) ∧
      ∀ q r,
        Tendsto
          (fun n =>
            ⟪normalizedPairDisplacement (p n) (f n) (σ n) q,
              normalizedPairDisplacement (p n) (f n) (σ n) r⟫_ℂ)
          (Filter.hyperfilter ℕ) (𝓝 (K q r)) := by
  let v : ∀ n, G × G → EuclideanSpace ℂ (V n) :=
    fun n q => normalizedPairDisplacement (p n) (f n) (σ n) q
  let B : G × G → ℝ := fun q =>
    (Fintype.card ι : ℝ) * ((w q.1).length + (w q.2).length)
  apply exists_hyperfilter_diagonal_positive_pair_kernel v B
  · intro n q
    exact norm_normalizedPairDisplacement_le_of_words
      (p n) (f n) (hf n) (hdefect n) (σ n) w (hw n) q.1 q.2
  · intro a g h j k
    filter_upwards [hroot a g, hroot a h, hroot a j, hroot a k]
      with n hg hh hj hk
    exact normalizedPairDisplacement_inner_diagonal
      (p n) (f n) (σ n) a g h j k hg hh hj hk
  · intro n g h j
    exact normalizedPairDisplacement_add (p n) (f n) (σ n) g h j

def scalarOperatorKernel {I : Type u} (K : Matrix I I ℂ) :
    Matrix I I (ℂ →L[ℂ] ℂ) :=
  fun g h => ContinuousLinearMap.toSpanSingleton ℂ (K g h)

theorem scalarOperatorKernel_posSemidef {I : Type u}
    (K : Matrix I I ℂ) (hK : K.PosSemidef) :
    (scalarOperatorKernel K).PosSemidef := by
  apply ((RKHS.posSemidef_tfae
    (K := scalarOperatorKernel K)).out 3 1).mp
  constructor
  · apply Matrix.IsHermitian.ext
    intro g h
    change star (ContinuousLinearMap.toSpanSingleton ℂ (K h g)) =
      ContinuousLinearMap.toSpanSingleton ℂ (K g h)
    rw [ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_toSpanSingleton]
    apply ContinuousLinearMap.ext
    intro z
    calc
      (innerSL ℂ (K h g)) z = star (K h g) * z := by
        simp only [innerSL_apply_apply, RCLike.inner_apply',
          RCLike.star_def]
      _ = K g h * z := by rw [hK.isHermitian.apply g h]
      _ = z * K g h := mul_comm _ _
      _ = (ContinuousLinearMap.toSpanSingleton ℂ (K g h)) z := by
        simp only [ContinuousLinearMap.toSpanSingleton_apply,
          smul_eq_mul]
  · intro c
    have hc := hK.2 c
    have hreal :
        0 ≤ RCLike.re (c.sum fun g z =>
          c.sum fun h w => star z * K g h * w) :=
      (RCLike.nonneg_iff.mp hc).1
    simp only [scalarOperatorKernel,
      ContinuousLinearMap.toSpanSingleton_apply,
      RCLike.inner_apply', smul_eq_mul, map_mul]
    simpa only [← RCLike.star_def, hK.isHermitian.apply,
      mul_assoc, mul_left_comm, mul_comm] using hreal

theorem preKernel_inner_single {I : Type u}
    (K : Matrix I I ℂ)
    [Fact (scalarOperatorKernel K).PosSemidef]
    (i j : I × ℂ) (z w : ℂ) :
    ⟪(Finsupp.single i z : RKHS.H₀ (scalarOperatorKernel K)),
      (Finsupp.single j w : RKHS.H₀ (scalarOperatorKernel K))⟫_ℂ =
      star z * w *
        ⟪scalarOperatorKernel K j.1 i.1 i.2, j.2⟫_ℂ := by
  change
    (Finsupp.single i z).sum (fun yu c =>
      (Finsupp.single j w).sum (fun xv d =>
        star c * d *
          ⟪scalarOperatorKernel K xv.1 yu.1 yu.2, xv.2⟫_ℂ)) = _
  simp

def actionPreKernelTranslation {G I : Type u} [Group G]
    (K : Matrix I I ℂ) (ρ : G →* Equiv.Perm I) (a : G) :
    RKHS.H₀ (scalarOperatorKernel K) ≃ₗ[ℂ]
      RKHS.H₀ (scalarOperatorKernel K) :=
  Finsupp.domLCongr ((ρ a).prodCongr (Equiv.refl ℂ))

theorem actionPreKernelTranslation_inner {G I : Type u} [Group G]
    (K : Matrix I I ℂ)
    [Fact (scalarOperatorKernel K).PosSemidef]
    (ρ : G →* Equiv.Perm I)
    (hinv : ∀ a i j, K (ρ a i) (ρ a j) = K i j)
    (a : G) (f g : RKHS.H₀ (scalarOperatorKernel K)) :
    ⟪actionPreKernelTranslation K ρ a f,
      actionPreKernelTranslation K ρ a g⟫_ℂ = ⟪f, g⟫_ℂ := by
  induction f using Finsupp.induction_linear generalizing g with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    simp [map_add, inner_add_left, ih₁ g, ih₂ g]
  | single i z =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ =>
      simp [map_add, inner_add_right, ih₁, ih₂]
    | single j w =>
      simp only [actionPreKernelTranslation,
        Finsupp.domLCongr_single, preKernel_inner_single,
        scalarOperatorKernel,
        ContinuousLinearMap.toSpanSingleton_apply]
      change
        star z * w * ⟪i.2 • K (ρ a j.1) (ρ a i.1), j.2⟫_ℂ =
          star z * w * ⟪i.2 • K j.1 i.1, j.2⟫_ℂ
      rw [hinv]

def actionPreKernelTranslationIsometry {G I : Type u} [Group G]
    (K : Matrix I I ℂ)
    [Fact (scalarOperatorKernel K).PosSemidef]
    (ρ : G →* Equiv.Perm I)
    (hinv : ∀ a i j, K (ρ a i) (ρ a j) = K i j)
    (a : G) :
    RKHS.H₀ (scalarOperatorKernel K) ≃ₗᵢ[ℂ]
      RKHS.H₀ (scalarOperatorKernel K) :=
  (actionPreKernelTranslation K ρ a).isometryOfInner
    (actionPreKernelTranslation_inner K ρ hinv a)

def actionKernelTranslationMap {G I : Type u} [Group G]
    (K : Matrix I I ℂ)
    [Fact (scalarOperatorKernel K).PosSemidef]
    (ρ : G →* Equiv.Perm I)
    (hinv : ∀ a i j, K (ρ a i) (ρ a j) = K i j)
    (a : G) :
    RKHS.OfKernel (scalarOperatorKernel K) →L[ℂ]
      RKHS.OfKernel (scalarOperatorKernel K) :=
  ContinuousLinearMap.completion
    ((actionPreKernelTranslationIsometry K ρ hinv a).toLinearIsometry.toContinuousLinearMap)

@[simp]
theorem actionKernelTranslationMap_coe {G I : Type u} [Group G]
    (K : Matrix I I ℂ)
    [Fact (scalarOperatorKernel K).PosSemidef]
    (ρ : G →* Equiv.Perm I)
    (hinv : ∀ a i j, K (ρ a i) (ρ a j) = K i j)
    (a : G) (f : RKHS.H₀ (scalarOperatorKernel K)) :
    actionKernelTranslationMap K ρ hinv a
      (f : RKHS.OfKernel (scalarOperatorKernel K)) =
        (actionPreKernelTranslation K ρ a f :
          RKHS.OfKernel (scalarOperatorKernel K)) := by
  exact ContinuousLinearMap.completion_apply_coe
    ((actionPreKernelTranslationIsometry K ρ hinv a).toLinearIsometry.toContinuousLinearMap) f

theorem actionKernelTranslationMap_isometry {G I : Type u} [Group G]
    (K : Matrix I I ℂ)
    [Fact (scalarOperatorKernel K).PosSemidef]
    (ρ : G →* Equiv.Perm I)
    (hinv : ∀ a i j, K (ρ a i) (ρ a j) = K i j)
    (a : G) : Isometry (actionKernelTranslationMap K ρ hinv a) := by
  change Isometry (UniformSpace.Completion.map
    (actionPreKernelTranslationIsometry K ρ hinv a))
  exact (actionPreKernelTranslationIsometry K ρ hinv a).isometry.completion_map

theorem actionPreKernelTranslation_mul_apply {G I : Type u} [Group G]
    (K : Matrix I I ℂ) (ρ : G →* Equiv.Perm I)
    (a b : G) (f : RKHS.H₀ (scalarOperatorKernel K)) :
    actionPreKernelTranslation K ρ (a * b) f =
      actionPreKernelTranslation K ρ a
        (actionPreKernelTranslation K ρ b f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single i z =>
    simp only [actionPreKernelTranslation,
      Finsupp.domLCongr_single]
    change Finsupp.single (ρ (a * b) i.1, i.2) z =
      Finsupp.single (ρ a (ρ b i.1), i.2) z
    rw [map_mul]
    rfl

@[simp]
theorem actionPreKernelTranslation_one_apply {G I : Type u} [Group G]
    (K : Matrix I I ℂ) (ρ : G →* Equiv.Perm I)
    (f : RKHS.H₀ (scalarOperatorKernel K)) :
    actionPreKernelTranslation K ρ 1 f = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single i z =>
    simp only [actionPreKernelTranslation,
      Finsupp.domLCongr_single]
    change Finsupp.single (ρ 1 i.1, i.2) z =
      Finsupp.single (i.1, i.2) z
    simp

theorem actionKernelTranslationMap_mul_apply {G I : Type u} [Group G]
    (K : Matrix I I ℂ)
    [Fact (scalarOperatorKernel K).PosSemidef]
    (ρ : G →* Equiv.Perm I)
    (hinv : ∀ a i j, K (ρ a i) (ρ a j) = K i j)
    (a b : G) (x : RKHS.OfKernel (scalarOperatorKernel K)) :
    actionKernelTranslationMap K ρ hinv (a * b) x =
      actionKernelTranslationMap K ρ hinv a
        (actionKernelTranslationMap K ρ hinv b x) := by
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      (actionKernelTranslationMap K ρ hinv (a * b)).continuous
      ((actionKernelTranslationMap K ρ hinv a).continuous.comp
        (actionKernelTranslationMap K ρ hinv b).continuous)
  | ih f =>
    simp only [actionKernelTranslationMap_coe,
      actionPreKernelTranslation_mul_apply]

@[simp]
theorem actionKernelTranslationMap_one_apply {G I : Type u} [Group G]
    (K : Matrix I I ℂ)
    [Fact (scalarOperatorKernel K).PosSemidef]
    (ρ : G →* Equiv.Perm I)
    (hinv : ∀ a i j, K (ρ a i) (ρ a j) = K i j)
    (x : RKHS.OfKernel (scalarOperatorKernel K)) :
    actionKernelTranslationMap K ρ hinv 1 x = x := by
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      (actionKernelTranslationMap K ρ hinv 1).continuous
      continuous_id
  | ih f =>
    simp only [actionKernelTranslationMap_coe,
      actionPreKernelTranslation_one_apply]

def actionKernelTranslationLinearEquiv {G I : Type u} [Group G]
    (K : Matrix I I ℂ)
    [Fact (scalarOperatorKernel K).PosSemidef]
    (ρ : G →* Equiv.Perm I)
    (hinv : ∀ a i j, K (ρ a i) (ρ a j) = K i j)
    (a : G) :
    RKHS.OfKernel (scalarOperatorKernel K) ≃ₗ[ℂ]
      RKHS.OfKernel (scalarOperatorKernel K) where
  toLinearMap := (actionKernelTranslationMap K ρ hinv a).toLinearMap
  invFun := actionKernelTranslationMap K ρ hinv a⁻¹
  left_inv x := by
    calc
      actionKernelTranslationMap K ρ hinv a⁻¹
        (actionKernelTranslationMap K ρ hinv a x) =
          actionKernelTranslationMap K ρ hinv (a⁻¹ * a) x :=
            (actionKernelTranslationMap_mul_apply
              K ρ hinv a⁻¹ a x).symm
      _ = x := by simp
  right_inv x := by
    calc
      actionKernelTranslationMap K ρ hinv a
        (actionKernelTranslationMap K ρ hinv a⁻¹ x) =
          actionKernelTranslationMap K ρ hinv (a * a⁻¹) x :=
            (actionKernelTranslationMap_mul_apply
              K ρ hinv a a⁻¹ x).symm
      _ = x := by simp

def actionKernelTranslationUnitary {G I : Type u} [Group G]
    (K : Matrix I I ℂ)
    [Fact (scalarOperatorKernel K).PosSemidef]
    (ρ : G →* Equiv.Perm I)
    (hinv : ∀ a i j, K (ρ a i) (ρ a j) = K i j)
    (a : G) :
    RKHS.OfKernel (scalarOperatorKernel K) ≃ₗᵢ[ℂ]
      RKHS.OfKernel (scalarOperatorKernel K) where
  toLinearEquiv := actionKernelTranslationLinearEquiv K ρ hinv a
  norm_map' :=
    (actionKernelTranslationMap_isometry K ρ hinv a).norm_map_of_map_zero
      (map_zero (actionKernelTranslationMap K ρ hinv a))

def actionKernelUnitaryRepresentation {G I : Type u} [Group G]
    (K : Matrix I I ℂ)
    [Fact (scalarOperatorKernel K).PosSemidef]
    (ρ : G →* Equiv.Perm I)
    (hinv : ∀ a i j, K (ρ a i) (ρ a j) = K i j) :
    G →* (RKHS.OfKernel (scalarOperatorKernel K) ≃ₗᵢ[ℂ]
      RKHS.OfKernel (scalarOperatorKernel K)) where
  toFun := actionKernelTranslationUnitary K ρ hinv
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    change actionKernelTranslationMap K ρ hinv 1 x = x
    exact actionKernelTranslationMap_one_apply K ρ hinv x
  map_mul' a b := by
    apply LinearIsometryEquiv.ext
    intro x
    change actionKernelTranslationMap K ρ hinv (a * b) x =
      actionKernelTranslationMap K ρ hinv a
        (actionKernelTranslationMap K ρ hinv b x)
    exact actionKernelTranslationMap_mul_apply K ρ hinv a b x

def diagonalPairAction (G : Type u) [Group G] :
    G →* Equiv.Perm (G × G) where
  toFun a := (Equiv.mulLeft a).prodCongr (Equiv.mulLeft a)
  map_one' := by
    apply Equiv.ext
    intro x
    exact Prod.ext (one_mul x.1) (one_mul x.2)
  map_mul' a b := by
    apply Equiv.ext
    intro x
    apply Prod.ext
    · exact mul_assoc a b x.1
    · exact mul_assoc a b x.2

def diagonalPairKernelUnitaryRepresentation {G : Type u} [Group G]
    (K : Matrix (G × G) (G × G) ℂ)
    [Fact (scalarOperatorKernel K).PosSemidef]
    (hinv : ∀ a g h j k : G,
      K (a * g, a * h) (a * j, a * k) = K (g, h) (j, k)) :
    G →* (RKHS.OfKernel (scalarOperatorKernel K) ≃ₗᵢ[ℂ]
      RKHS.OfKernel (scalarOperatorKernel K)) :=
  actionKernelUnitaryRepresentation K (diagonalPairAction G)
    (fun a x y => hinv a x.1 x.2 y.1 y.2)

/-- The canonical vector of `OfKernel L` attached to `i`: the class of the
finitely supported function `single (i, 1) 1`.  (Port note: upstream used
`RKHS.kerFun (RKHS.OfKernel L) i 1`, which is this vector; Mathlib has since made
that identification private.) -/
def ofKernelVector
    {I : Type u} (L : Matrix I I (ℂ →L[ℂ] ℂ))
    [Fact L.PosSemidef] (i : I) : RKHS.OfKernel L :=
  ((Finsupp.single (i, (1 : ℂ)) (1 : ℂ) : RKHS.H₀ L) :
    RKHS.OfKernel L)

theorem actionKernelUnitaryRepresentation_kerFun_one
    {G I : Type u} [Group G]
    (K : Matrix I I ℂ)
    [Fact (scalarOperatorKernel K).PosSemidef]
    (ρ : G →* Equiv.Perm I)
    (hinv : ∀ a i j, K (ρ a i) (ρ a j) = K i j)
    (a : G) (i : I) :
    actionKernelUnitaryRepresentation K ρ hinv a
      (ofKernelVector (scalarOperatorKernel K) i) =
      ofKernelVector (scalarOperatorKernel K) (ρ a i) := by
  unfold ofKernelVector
  change
    actionKernelTranslationMap K ρ hinv a
      ((Finsupp.single (i, (1 : ℂ)) (1 : ℂ) :
        RKHS.H₀ (scalarOperatorKernel K)) :
          RKHS.OfKernel (scalarOperatorKernel K)) = _
  rw [actionKernelTranslationMap_coe]
  simp [actionPreKernelTranslation]

theorem diagonalPairKernelUnitaryRepresentation_kerFun_one
    {G : Type u} [Group G]
    (K : Matrix (G × G) (G × G) ℂ)
    [Fact (scalarOperatorKernel K).PosSemidef]
    (hinv : ∀ a g h j k : G,
      K (a * g, a * h) (a * j, a * k) = K (g, h) (j, k))
    (a g h : G) :
    diagonalPairKernelUnitaryRepresentation K hinv a
      (ofKernelVector (scalarOperatorKernel K) (g, h)) =
      ofKernelVector (scalarOperatorKernel K) (a * g, a * h) := by
  exact actionKernelUnitaryRepresentation_kerFun_one K
    (diagonalPairAction G)
    (fun a x y => hinv a x.1 x.2 y.1 y.2) a (g, h)

structure HilbertKernelRealization {I : Type u}
    (K : Matrix I I ℂ) where
  carrier : Type u
  [normed : NormedAddCommGroup carrier]
  [inner : InnerProductSpace ℂ carrier]
  [complete : CompleteSpace carrier]
  vector : I → carrier
  gram : ∀ g h, ⟪vector g, vector h⟫_ℂ = K g h

instance hilbertKernelRealizationNormedAddCommGroup
    {I : Type u} {K : Matrix I I ℂ}
    (R : HilbertKernelRealization K) : NormedAddCommGroup R.carrier :=
  R.normed

instance hilbertKernelRealizationInnerProductSpace
    {I : Type u} {K : Matrix I I ℂ}
    (R : HilbertKernelRealization K) : InnerProductSpace ℂ R.carrier :=
  R.inner

instance hilbertKernelRealizationCompleteSpace
    {I : Type u} {K : Matrix I I ℂ}
    (R : HilbertKernelRealization K) : CompleteSpace R.carrier :=
  R.complete

theorem hilbertKernelRealization_pair_vector_add
    {G : Type u} (K : Matrix (G × G) (G × G) ℂ)
    (R : HilbertKernelRealization K)
    (hadd : ∀ g h j : G, ∀ q : G × G,
      K (g, h) q + K (h, j) q = K (g, j) q)
    (g h j : G) :
    R.vector (g, h) + R.vector (h, j) = R.vector (g, j) := by
  have horth (q : G × G) :
      ⟪R.vector (g, h) + R.vector (h, j) - R.vector (g, j),
        R.vector q⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_add_left,
      R.gram, R.gram, R.gram, hadd]
    exact sub_self _
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right, inner_add_right,
    horth (g, h), horth (h, j), horth (g, j)]
  simp

structure EquivariantHilbertKernelRealization
    {G : Type u} [Group G]
    (K : Matrix (G × G) (G × G) ℂ) where
  realization : HilbertKernelRealization K
  representation : G →*
    (realization.carrier ≃ₗᵢ[ℂ] realization.carrier)
  equivariant : ∀ a g h : G,
    representation a (realization.vector (g, h)) =
      realization.vector (a * g, a * h)

theorem exists_equivariantHilbertKernelRealization
    {G : Type u} [Group G]
    (K : Matrix (G × G) (G × G) ℂ)
    (hpositive : K.PosSemidef)
    (hdiagonal : ∀ a g h j k : G,
      K (a * g, a * h) (a * j, a * k) = K (g, h) (j, k)) :
    Nonempty (EquivariantHilbertKernelRealization K) := by
  letI : Fact (scalarOperatorKernel K).PosSemidef :=
    ⟨scalarOperatorKernel_posSemidef K hpositive⟩
  let H := RKHS.OfKernel (scalarOperatorKernel K)
  let R : HilbertKernelRealization K := {
    carrier := H
    vector := fun q => ofKernelVector (scalarOperatorKernel K) q
    gram := by
      intro q r
      unfold ofKernelVector
      rw [UniformSpace.Completion.inner_coe, preKernel_inner_single]
      have hherm := hpositive.isHermitian.apply q r
      simp [scalarOperatorKernel,
        ContinuousLinearMap.toSpanSingleton_apply] at hherm ⊢
      exact hherm
  }
  refine ⟨{
    realization := R
    representation := diagonalPairKernelUnitaryRepresentation K hdiagonal
    equivariant := ?_
  }⟩
  intro a g h
  exact diagonalPairKernelUnitaryRepresentation_kerFun_one
    K hdiagonal a g h

def equivariantPairCocycle {G : Type u} [Group G]
    {K : Matrix (G × G) (G × G) ℂ}
    (R : EquivariantHilbertKernelRealization K) (g : G) :
    R.realization.carrier :=
  R.realization.vector (g, 1)

theorem equivariantPairCocycle_mul {G : Type u} [Group G]
    (K : Matrix (G × G) (G × G) ℂ)
    (R : EquivariantHilbertKernelRealization K)
    (hadd : ∀ g h j : G, ∀ q : G × G,
      K (g, h) q + K (h, j) q = K (g, j) q)
    (a g : G) :
    equivariantPairCocycle R (a * g) =
      equivariantPairCocycle R a +
        R.representation a (equivariantPairCocycle R g) := by
  unfold equivariantPairCocycle
  rw [R.equivariant]
  simp only [mul_one]
  rw [add_comm]
  exact (hilbertKernelRealization_pair_vector_add K R.realization
    hadd (a * g) a 1).symm

theorem normalizedPairDisplacement_generator_of_model
    {G ι V : Type*} [Group G] [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ)
    (σ : G → Equiv.Perm V) (s : ι → G)
    (hone : σ 1 = 1) (hgenerator : ∀ i, σ (s i) = p i)
    (i : ι) :
    normalizedPairDisplacement p f σ (s i, 1) =
      normalizedIndicatorDisplacement p f (p i) := by
  simp [normalizedPairDisplacement, normalizedIndicatorDisplacement,
    hone, hgenerator]

theorem norm_average_normalizedPairDisplacement_of_model
    {G ι V : Type*} [Group G] [Fintype ι] [Nonempty ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ)
    (σ : G → Equiv.Perm V) (s : ι → G)
    (hone : σ 1 = 1) (hgenerator : ∀ i, σ (s i) = p i)
    (hdefect : permutationMarkov p (indicatorVector f) ≠
      indicatorVector f) :
    ‖(Fintype.card ι : ℂ)⁻¹ •
      ∑ i, normalizedPairDisplacement p f σ (s i, 1)‖ = 1 := by
  simp_rw [normalizedPairDisplacement_generator_of_model
    p f σ s hone hgenerator]
  rw [average_normalizedIndicatorDisplacement,
    norm_normalizedIndicatorDefect p f hdefect]

theorem inner_smul_finset_sum_self
    {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (z : I → E) (F : Finset I) (c : ℂ) :
    ⟪c • ∑ i ∈ F, z i, c • ∑ i ∈ F, z i⟫_ℂ =
      star c * (∑ i ∈ F, ∑ j ∈ F, ⟪z i, z j⟫_ℂ) * c := by
  rw [inner_smul_left, inner_smul_right, sum_inner]
  simp_rw [inner_sum]
  simp only [RCLike.star_def]
  ring

theorem tendsto_norm_sq_smul_finset_sum_of_gram
    {N I H : Type*} {E : N → Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℂ (E n)]
    (l : Filter N) (z : ∀ n, I → E n) (v : I → H)
    (hgram : ∀ i j,
      Tendsto (fun n => ⟪z n i, z n j⟫_ℂ) l
        (𝓝 ⟪v i, v j⟫_ℂ))
    (F : Finset I) (c : ℂ) :
    Tendsto (fun n => ‖c • ∑ i ∈ F, z n i‖ ^ 2) l
      (𝓝 (‖c • ∑ i ∈ F, v i‖ ^ 2)) := by
  have hsum :
      Tendsto
        (fun n => ∑ i ∈ F, ∑ j ∈ F, ⟪z n i, z n j⟫_ℂ) l
        (𝓝 (∑ i ∈ F, ∑ j ∈ F, ⟪v i, v j⟫_ℂ)) :=
    tendsto_finsetSum F fun i _ =>
      tendsto_finsetSum F fun j _ => hgram i j
  have hinner :
      Tendsto
        (fun n => ⟪c • ∑ i ∈ F, z n i,
          c • ∑ i ∈ F, z n i⟫_ℂ) l
        (𝓝 ⟪c • ∑ i ∈ F, v i,
          c • ∑ i ∈ F, v i⟫_ℂ) := by
    simpa only [inner_smul_finset_sum_self] using
      (tendsto_const_nhds.mul hsum).mul tendsto_const_nhds
  have hreal := (Complex.continuous_re.tendsto _).comp hinner
  change Tendsto
    (fun n => (⟪c • ∑ i ∈ F, z n i,
      c • ∑ i ∈ F, z n i⟫_ℂ).re) l
    (𝓝 (⟪c • ∑ i ∈ F, v i,
      c • ∑ i ∈ F, v i⟫_ℂ).re) at hreal
  convert hreal using 1
  · funext n
    exact norm_sq_eq_re_inner (𝕜 := ℂ) (c • ∑ i ∈ F, z n i)
  · congr 1
    exact norm_sq_eq_re_inner (𝕜 := ℂ) (c • ∑ i ∈ F, v i)

theorem norm_smul_finset_sum_eq_one_of_gram
    {N I H : Type*} {E : N → Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℂ (E n)]
    (l : Filter N) [NeBot l]
    (z : ∀ n, I → E n) (v : I → H)
    (hgram : ∀ i j,
      Tendsto (fun n => ⟪z n i, z n j⟫_ℂ) l
        (𝓝 ⟪v i, v j⟫_ℂ))
    (F : Finset I) (c : ℂ)
    (hnorm : ∀ n, ‖c • ∑ i ∈ F, z n i‖ = 1) :
    ‖c • ∑ i ∈ F, v i‖ = 1 := by
  have hlimit :=
    tendsto_norm_sq_smul_finset_sum_of_gram l z v hgram F c
  have hone :
      Tendsto (fun n => ‖c • ∑ i ∈ F, z n i‖ ^ 2) l
        (𝓝 (1 : ℝ)) := by
    simpa only [hnorm, one_pow] using
      (tendsto_const_nhds :
        Tendsto (fun _ : N => (1 : ℝ)) l (𝓝 1))
  have hsq : ‖c • ∑ i ∈ F, v i‖ ^ 2 = 1 :=
    tendsto_nhds_unique hlimit hone
  nlinarith [norm_nonneg (c • ∑ i ∈ F, v i)]

theorem exists_equivariant_hilbert_normalized_rooted_pair_realization
    {G ι : Type u} [Group G] [Fintype ι] [Nonempty ι]
    {V : ℕ → Type u} [∀ n, Fintype (V n)]
    (p : ∀ n, ι → Equiv.Perm (V n))
    (f : ∀ n, V n → ℝ)
    (σ : ∀ n, G → Equiv.Perm (V n))
    (s : ι → G) (w : G → List ι)
    (hf : ∀ n x, f n x = 0 ∨ f n x = 1)
    (hdefect : ∀ n, permutationMarkov (p n) (indicatorVector (f n)) ≠
      indicatorVector (f n))
    (hw : ∀ n g, σ n g = ((w g).map (p n)).prod)
    (hone : ∀ n, σ n 1 = 1)
    (hgenerator : ∀ n i, σ n (s i) = p n i)
    (hroot : ∀ a g : G, ∀ᶠ n in Filter.atTop,
      ∀ x : V n, indicatorVector (f n) x ≠ 0 →
        σ n (a * g) x = (σ n a * σ n g) x) :
    ∃ (K : Matrix (G × G) (G × G) ℂ)
      (R : EquivariantHilbertKernelRealization K),
      K.PosSemidef ∧
      (∀ a g h j k : G,
        K (a * g, a * h) (a * j, a * k) = K (g, h) (j, k)) ∧
      (∀ a g h : G,
        R.representation a (R.realization.vector (g, h)) =
          R.realization.vector (a * g, a * h)) ∧
      (∀ g h j : G,
        R.realization.vector (g, h) +
          R.realization.vector (h, j) =
            R.realization.vector (g, j)) ∧
      (∀ a g : G,
        equivariantPairCocycle R (a * g) =
          equivariantPairCocycle R a +
            R.representation a (equivariantPairCocycle R g)) ∧
      ‖(Fintype.card ι : ℂ)⁻¹ •
        ∑ i, equivariantPairCocycle R (s i)‖ = 1 ∧
      ∀ q r,
        Tendsto
          (fun n =>
            ⟪normalizedPairDisplacement (p n) (f n) (σ n) q,
              normalizedPairDisplacement (p n) (f n) (σ n) r⟫_ℂ)
          (Filter.hyperfilter ℕ)
          (𝓝 ⟪R.realization.vector q,
            R.realization.vector r⟫_ℂ) := by
  obtain ⟨K, hpositive, hdiagonal, hadd, hconv⟩ :=
    exists_hyperfilter_diagonal_positive_pair_kernel_of_rooted_indicators
      p f σ w hf hdefect hw hroot
  obtain ⟨R⟩ :=
    exists_equivariantHilbertKernelRealization K hpositive hdiagonal
  refine ⟨K, R, hpositive, hdiagonal, R.equivariant, ?_, ?_, ?_, ?_⟩
  · exact hilbertKernelRealization_pair_vector_add
      K R.realization hadd
  · exact equivariantPairCocycle_mul K R hadd
  · apply norm_smul_finset_sum_eq_one_of_gram
      (Filter.hyperfilter ℕ)
      (fun n i => normalizedPairDisplacement (p n) (f n) (σ n)
        (s i, 1))
      (fun i => equivariantPairCocycle R (s i))
      (F := Finset.univ) (c := (Fintype.card ι : ℂ)⁻¹)
    · intro i j
      simpa only [equivariantPairCocycle, R.realization.gram] using
        hconv (s i, 1) (s j, 1)
    · intro n
      simpa using norm_average_normalizedPairDisplacement_of_model
        (p n) (f n) (σ n) s (hone n) (hgenerator n) (hdefect n)
  · intro q r
    simpa only [R.realization.gram] using hconv q r

end KunRootedIndicatorCrossing

namespace KunThomInvariantOrthogonal

section

open Filter Topology
open scoped ComplexConjugate Pointwise

universe u v

variable {G : Type u} {H : Type v} [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def invariantSubmodule (π : SoficGroups.UnitaryRepresentation G H) :
    Submodule ℂ H where
  carrier := {x | ∀ g : G, π g x = x}
  zero_mem' := by
    intro g
    exact map_zero (π g)
  add_mem' := by
    intro x y hx hy g
    rw [map_add, hx g, hy g]
  smul_mem' := by
    intro c x hx g
    rw [map_smul, hx g]

theorem map_mem_invariantSubmodule_orthogonal
    (π : SoficGroups.UnitaryRepresentation G H) (g : G) {x : H}
    (hx : x ∈ (invariantSubmodule π)ᗮ) :
    π g x ∈ (invariantSubmodule π)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro y hy
  have hysymm : (π g).symm y = y := by
    have hyinv : π g⁻¹ y = y := hy g⁻¹
    simpa [map_inv, LinearIsometryEquiv.inv_def] using hyinv
  calc
    @inner ℂ H _ y (π g x) =
        @inner ℂ H _ ((π g).symm y) x := by
          simpa using ((π g).symm.inner_map_map y (π g x)).symm
    _ = @inner ℂ H _ y x := by rw [hysymm]
    _ = 0 := (Submodule.mem_orthogonal _ _).mp hx y hy

def orthogonalLinearIsometryEquiv
    (π : SoficGroups.UnitaryRepresentation G H) (g : G) :
    (invariantSubmodule π)ᗮ ≃ₗᵢ[ℂ] (invariantSubmodule π)ᗮ where
  toFun x := ⟨π g x, map_mem_invariantSubmodule_orthogonal π g x.property⟩
  invFun x :=
    ⟨π g⁻¹ x, map_mem_invariantSubmodule_orthogonal π g⁻¹ x.property⟩
  left_inv x := by
    apply Subtype.ext
    change π g⁻¹ (π g (x : H)) = x
    simp [map_inv, LinearIsometryEquiv.inv_def]
  right_inv x := by
    apply Subtype.ext
    change π g (π g⁻¹ (x : H)) = x
    simp [map_inv, LinearIsometryEquiv.inv_def]
  map_add' x y := by
    apply Subtype.ext
    exact map_add (π g) (x : H) (y : H)
  map_smul' c x := by
    apply Subtype.ext
    exact map_smul (π g) c (x : H)
  norm_map' x := (π g).norm_map (x : H)

def orthogonalRepresentation (π : SoficGroups.UnitaryRepresentation G H) :
    SoficGroups.UnitaryRepresentation G ((invariantSubmodule π)ᗮ) where
  toFun := orthogonalLinearIsometryEquiv π
  map_one' := by
    ext x
    change π 1 (x : H) = x
    simp
  map_mul' g h := by
    ext x
    change π (g * h) (x : H) = π g (π h (x : H))
    rw [map_mul]
    rfl

theorem orthogonalRepresentation_no_fixed
    (π : SoficGroups.UnitaryRepresentation G H)
    (x : (invariantSubmodule π)ᗮ)
    (hx : ∀ g : G, orthogonalRepresentation π g x = x) :
    x = 0 := by
  have hxinv : (x : H) ∈ invariantSubmodule π := by
    intro g
    exact congrArg Subtype.val (hx g)
  have hinner : @inner ℂ H _ (x : H) (x : H) = 0 :=
    Submodule.inner_right_of_mem_orthogonal hxinv x.property
  apply Subtype.ext
  change (x : H) = 0
  exact inner_self_eq_zero.mp hinner

theorem cocycle_one
    (π : SoficGroups.UnitaryRepresentation G H) (b : G → H)
    (hb : ∀ g h : G, b (g * h) = b g + π g (b h)) :
    b 1 = 0 := by
  have hcancel : b 1 + b 1 = b 1 + 0 := by
    simpa using (hb 1 1).symm
  exact add_left_cancel hcancel

theorem inner_cocycle_inv_of_invariant
    (π : SoficGroups.UnitaryRepresentation G H) (b : G → H)
    (hb : ∀ g h : G, b (g * h) = b g + π g (b h))
    (y : H) (hy : ∀ g : G, π g y = y) (g : G) :
    @inner ℂ H _ y (b g⁻¹) = -@inner ℂ H _ y (b g) := by
  have hysymm : (π g).symm y = y := by
    have hyinv := hy g⁻¹
    simpa [map_inv, LinearIsometryEquiv.inv_def] using hyinv
  have htransport :
      @inner ℂ H _ y (π g (b g⁻¹)) = @inner ℂ H _ y (b g⁻¹) := by
    calc
      @inner ℂ H _ y (π g (b g⁻¹)) =
          @inner ℂ H _ ((π g).symm y) (b g⁻¹) := by
            simpa using
              ((π g).symm.inner_map_map y (π g (b g⁻¹))).symm
      _ = @inner ℂ H _ y (b g⁻¹) := by rw [hysymm]
  have hsum : b g + π g (b g⁻¹) = 0 := by
    calc
      b g + π g (b g⁻¹) = b (g * g⁻¹) := (hb g g⁻¹).symm
      _ = b 1 := by rw [mul_inv_cancel]
      _ = 0 := cocycle_one π b hb
  have hinner :
      @inner ℂ H _ y (b g) + @inner ℂ H _ y (b g⁻¹) = 0 := by
    have h := congrArg (fun x : H => @inner ℂ H _ y x) hsum
    simpa [inner_add_right, htransport] using h
  apply (add_eq_zero_iff_eq_neg).mp
  simpa [add_comm] using hinner

theorem inner_cocycle_sum_eq_zero_of_invariant
    (π : SoficGroups.UnitaryRepresentation G H) (b : G → H)
    (hb : ∀ g h : G, b (g * h) = b g + π g (b h))
    (S : Finset G) (hS : ∀ g ∈ S, g⁻¹ ∈ S)
    (y : H) (hy : ∀ g : G, π g y = y) :
    @inner ℂ H _ y (∑ g ∈ S, b g) = 0 := by
  classical
  rw [inner_sum]
  have hsymmetric : S⁻¹ = S := by
    ext g
    constructor
    · intro hg
      obtain ⟨a, ha, rfl⟩ := Finset.mem_inv.mp hg
      exact hS a ha
    · intro hg
      apply Finset.mem_inv.mpr
      exact ⟨g⁻¹, hS g hg, inv_inv g⟩
  have hneg :
      (∑ g ∈ S, @inner ℂ H _ y (b g)) =
        -(∑ g ∈ S, @inner ℂ H _ y (b g)) := by
    calc
      (∑ g ∈ S, @inner ℂ H _ y (b g)) =
          ∑ g ∈ S⁻¹, @inner ℂ H _ y (b g) := by rw [hsymmetric]
      _ = ∑ g ∈ S, @inner ℂ H _ y (b g⁻¹) :=
        Finset.sum_inv_index S (fun g => @inner ℂ H _ y (b g))
      _ = ∑ g ∈ S, -@inner ℂ H _ y (b g) := by
        apply Finset.sum_congr rfl
        intro g hg
        exact inner_cocycle_inv_of_invariant π b hb y hy g
      _ = -(∑ g ∈ S, @inner ℂ H _ y (b g)) := by
        rw [Finset.sum_neg_distrib]
  have hdouble :
      (2 : ℂ) * (∑ g ∈ S, @inner ℂ H _ y (b g)) = 0 := by
    calc
      (2 : ℂ) * (∑ g ∈ S, @inner ℂ H _ y (b g)) =
          (∑ g ∈ S, @inner ℂ H _ y (b g)) +
            (∑ g ∈ S, @inner ℂ H _ y (b g)) := two_mul _
      _ = (∑ g ∈ S, @inner ℂ H _ y (b g)) +
          -(∑ g ∈ S, @inner ℂ H _ y (b g)) :=
        congrArg (fun z : ℂ => (∑ g ∈ S, @inner ℂ H _ y (b g)) + z) hneg
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp hdouble).resolve_left (by norm_num)

theorem inner_smul_cocycle_sum_eq_zero_of_invariant
    (π : SoficGroups.UnitaryRepresentation G H) (b : G → H)
    (hb : ∀ g h : G, b (g * h) = b g + π g (b h))
    (S : Finset G) (hS : ∀ g ∈ S, g⁻¹ ∈ S) (c : ℂ)
    (y : H) (hy : ∀ g : G, π g y = y) :
    @inner ℂ H _ y (c • ∑ g ∈ S, b g) = 0 := by
  rw [inner_smul_right, inner_cocycle_sum_eq_zero_of_invariant π b hb S hS y hy,
    mul_zero]

theorem norm_add_le_two_sub_sq_div_four
    (x y : H) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδtwo : δ ≤ 2)
    (hnorm : ‖y‖ = ‖x‖)
    (hseparated : δ * ‖x‖ ≤ ‖x - y‖) :
    ‖x + y‖ ≤ (2 - δ ^ 2 / 4) * ‖x‖ := by
  have hpar := parallelogram_law_with_norm ℂ x y
  have hsq : (δ * ‖x‖) ^ 2 ≤ ‖x - y‖ ^ 2 :=
    (sq_le_sq₀ (mul_nonneg hδ (norm_nonneg x))
      (norm_nonneg (x - y))).mpr hseparated
  have hδsq : δ ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (2 - δ), sq_nonneg δ]
  have htarget : 0 ≤ (2 - δ ^ 2 / 4) * ‖x‖ :=
    mul_nonneg (by nlinarith) (norm_nonneg x)
  have hadd :
      ‖x + y‖ ^ 2 ≤ ((2 - δ ^ 2 / 4) * ‖x‖) ^ 2 := by
    rw [hnorm] at hpar
    nlinarith [sq_nonneg (δ ^ 2 * ‖x‖)]
  exact (sq_le_sq₀ (norm_nonneg (x + y)) htarget).mp hadd

omit [InnerProductSpace ℂ H] in

theorem norm_finset_sum_le_pair_add
    {X : Type*} (S : Finset X) (f : X → H)
    (a b : X) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (r : ℝ) (hnorm : ∀ s ∈ S, ‖f s‖ = r) :
    ‖∑ s ∈ S, f s‖ ≤
      ‖f a + f b‖ + ((S.card : ℝ) - 2) * r := by
  classical
  let T : Finset X := (S.erase a).erase b
  have hb' : b ∈ S.erase a :=
    Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
  have hsum :
      (∑ s ∈ S, f s) = f a + f b + ∑ s ∈ T, f s := by
    calc
      (∑ s ∈ S, f s) = f a + ∑ s ∈ S.erase a, f s :=
        (Finset.add_sum_erase S f ha).symm
      _ = f a + (f b + ∑ s ∈ T, f s) := by
        congr 1
        exact (Finset.add_sum_erase (S.erase a) f hb').symm
      _ = f a + f b + ∑ s ∈ T, f s := by abel
  have hcard : (T.card : ℝ) = (S.card : ℝ) - 2 := by
    dsimp [T]
    rw [Finset.cast_card_erase_of_mem hb',
      Finset.cast_card_erase_of_mem ha]
    ring
  have htail : (∑ s ∈ T, ‖f s‖) = (T.card : ℝ) * r := by
    calc
      (∑ s ∈ T, ‖f s‖) = ∑ _s ∈ T, r := by
        apply Finset.sum_congr rfl
        intro s hs
        exact hnorm s
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs))
      _ = (T.card : ℝ) * r := by simp
  calc
    ‖∑ s ∈ S, f s‖ = ‖(f a + f b) + ∑ s ∈ T, f s‖ := by
      rw [hsum]
    _ ≤ ‖f a + f b‖ + ‖∑ s ∈ T, f s‖ :=
      norm_add_le _ _
    _ ≤ ‖f a + f b‖ + ∑ s ∈ T, ‖f s‖ := by
      exact add_le_add (le_refl _) (norm_sum_le T f)
    _ = ‖f a + f b‖ + (T.card : ℝ) * r := by rw [htail]
    _ = ‖f a + f b‖ + ((S.card : ℝ) - 2) * r := by
      rw [hcard]

end

section

open Filter Topology
open scoped ComplexConjugate Pointwise

universe u v

variable {G : Type u} {H : Type v} [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem kazhdan_generator_displacement_of_orthogonal_invariants
    [CompleteSpace H] (P : SoficGroups.KazhdanPair.{u, v} G)
    (π : SoficGroups.UnitaryRepresentation G H) (x : H)
    (hx : x ≠ 0)
    (horth : ∀ y : H,
      (∀ g : G, π g y = y) → @inner ℂ H _ y x = 0) :
    ∃ g ∈ P.generators,
      P.kazhdanConstant * ‖x‖ ≤ ‖π g x - x‖ := by
  let z : (invariantSubmodule π)ᗮ :=
    ⟨x, (Submodule.mem_orthogonal _ _).mpr
      (fun y hy => horth y hy)⟩
  have hz : z ≠ 0 := by
    intro h
    apply hx
    exact congrArg Subtype.val h
  obtain ⟨g, hg, hgap⟩ :=
    SoficGroups.kazhdan_generator_displacement P
      (orthogonalRepresentation π)
      (orthogonalRepresentation_no_fixed π) z hz
  refine ⟨g, hg, ?_⟩
  simpa [z, orthogonalRepresentation, orthogonalLinearIsometryEquiv] using hgap

theorem kazhdan_generator_sum_contraction
    [CompleteSpace H] (P : SoficGroups.KazhdanPair.{u, v} G)
    (π : SoficGroups.UnitaryRepresentation G H)
    (S : Finset G) (hone : 1 ∈ S)
    (hsub : P.generators ⊆ S) (x : H)
    (horth : ∀ y : H,
      (∀ g : G, π g y = y) → @inner ℂ H _ y x = 0) :
    ‖∑ g ∈ S, π g x‖ ≤
      ((S.card : ℝ) - P.kazhdanConstant ^ 2 / 4) * ‖x‖ := by
  classical
  by_cases hx : x = 0
  · subst x
    simp
  obtain ⟨g, hg, hgap⟩ :=
    kazhdan_generator_displacement_of_orthogonal_invariants
      P π x hx horth
  have hnormpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hupper : ‖π g x - x‖ ≤ 2 * ‖x‖ := by
    calc
      ‖π g x - x‖ ≤ ‖π g x‖ + ‖x‖ := norm_sub_le _ _
      _ = 2 * ‖x‖ := by rw [(π g).norm_map]; ring
  have hκtwo : P.kazhdanConstant ≤ 2 :=
    le_of_mul_le_mul_right (hgap.trans hupper) hnormpos
  have hgone : g ≠ 1 := by
    intro h
    subst g
    have hpos : 0 < P.kazhdanConstant * ‖x‖ :=
      mul_pos P.positive hnormpos
    have hbad : P.kazhdanConstant * ‖x‖ ≤ 0 := by
      simpa using hgap
    exact not_le_of_gt hpos hbad
  have hpair :
      ‖x + π g x‖ ≤
        (2 - P.kazhdanConstant ^ 2 / 4) * ‖x‖ := by
    apply norm_add_le_two_sub_sq_div_four x (π g x)
      P.kazhdanConstant P.positive.le hκtwo
      ((π g).norm_map x)
    rw [norm_sub_rev]
    exact hgap
  have hsum := norm_finset_sum_le_pair_add
    S (fun a : G => π a x) 1 g hone (hsub hg) (Ne.symm hgone)
    ‖x‖ (fun a _ => (π a).norm_map x)
  calc
    ‖∑ a ∈ S, π a x‖ ≤
        ‖π 1 x + π g x‖ + ((S.card : ℝ) - 2) * ‖x‖ := hsum
    _ = ‖x + π g x‖ + ((S.card : ℝ) - 2) * ‖x‖ := by
      simp
    _ ≤ (2 - P.kazhdanConstant ^ 2 / 4) * ‖x‖ +
        ((S.card : ℝ) - 2) * ‖x‖ :=
      add_le_add hpair (le_refl _)
    _ = ((S.card : ℝ) - P.kazhdanConstant ^ 2 / 4) * ‖x‖ := by
      ring

def unitaryFinsetMarkov
    (π : SoficGroups.UnitaryRepresentation G H)
    (S : Finset G) (x : H) : H :=
  ((S.card : ℂ)⁻¹) • S.sum (fun g => π g x)

def kazhdanMarkovContractionFactor
    (P : SoficGroups.KazhdanPair.{u, v} G) (S : Finset G) : ℝ :=
  max 0 (1 - P.kazhdanConstant ^ 2 / (4 * (S.card : ℝ)))

theorem kazhdanMarkovContractionFactor_lt_one
    (P : SoficGroups.KazhdanPair.{u, v} G)
    (S : Finset G) (hS : S.Nonempty) :
    kazhdanMarkovContractionFactor P S < 1 := by
  have hcard : 0 < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hS
  have hpositive :
      0 < P.kazhdanConstant ^ 2 / (4 * (S.card : ℝ)) := by
    exact div_pos (sq_pos_of_pos P.positive)
      (mul_pos (by norm_num) hcard)
  unfold kazhdanMarkovContractionFactor
  exact max_lt (by norm_num) (by linarith)

theorem kazhdanMarkovContractionFactor_nonneg
    (P : SoficGroups.KazhdanPair.{u, v} G) (S : Finset G) :
    0 ≤ kazhdanMarkovContractionFactor P S :=
  le_max_left _ _

theorem unitaryFinsetMarkov_norm_le
    [CompleteSpace H] (P : SoficGroups.KazhdanPair.{u, v} G)
    (π : SoficGroups.UnitaryRepresentation G H)
    (S : Finset G) (hone : 1 ∈ S)
    (hsub : P.generators ⊆ S) (x : H)
    (horth : ∀ y : H,
      (∀ g : G, π g y = y) → @inner ℂ H _ y x = 0) :
    ‖unitaryFinsetMarkov π S x‖ ≤
      kazhdanMarkovContractionFactor P S * ‖x‖ := by
  have hcard : 0 < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, hone⟩
  have hsum := kazhdan_generator_sum_contraction
    P π S hone hsub x horth
  calc
    ‖unitaryFinsetMarkov π S x‖ =
        (S.card : ℝ)⁻¹ * ‖∑ g ∈ S, π g x‖ := by
      simp [unitaryFinsetMarkov, norm_smul, norm_inv]
    _ ≤ (S.card : ℝ)⁻¹ *
        (((S.card : ℝ) - P.kazhdanConstant ^ 2 / 4) * ‖x‖) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)
    _ = (1 - P.kazhdanConstant ^ 2 /
        (4 * (S.card : ℝ))) * ‖x‖ := by
      field_simp
    _ ≤ kazhdanMarkovContractionFactor P S * ‖x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
      exact le_max_right 0 _

theorem unitaryFinsetMarkov_orthogonal_invariants
    (π : SoficGroups.UnitaryRepresentation G H)
    (S : Finset G) (x : H)
    (horth : ∀ y : H,
      (∀ g : G, π g y = y) → @inner ℂ H _ y x = 0) :
    ∀ y : H, (∀ g : G, π g y = y) →
      @inner ℂ H _ y (unitaryFinsetMarkov π S x) = 0 := by
  have hx : x ∈ (invariantSubmodule π)ᗮ :=
    (Submodule.mem_orthogonal _ _).mpr (fun y hy => horth y hy)
  have hsum : (∑ g ∈ S, π g x) ∈ (invariantSubmodule π)ᗮ := by
    apply Submodule.sum_mem
    intro g hg
    exact map_mem_invariantSubmodule_orthogonal π g hx
  have hmarkov :
      unitaryFinsetMarkov π S x ∈ (invariantSubmodule π)ᗮ := by
    exact (invariantSubmodule π)ᗮ.smul_mem _ hsum
  intro y hy
  exact (Submodule.mem_orthogonal _ _).mp hmarkov y hy

theorem unitaryFinsetMarkov_iterate_norm_le
    [CompleteSpace H] (P : SoficGroups.KazhdanPair.{u, v} G)
    (π : SoficGroups.UnitaryRepresentation G H)
    (S : Finset G) (hone : 1 ∈ S)
    (hsub : P.generators ⊆ S) (x : H)
    (horth : ∀ y : H,
      (∀ g : G, π g y = y) → @inner ℂ H _ y x = 0)
    (n : ℕ) :
    ‖((unitaryFinsetMarkov π S)^[n]) x‖ ≤
      kazhdanMarkovContractionFactor P S ^ n * ‖x‖ := by
  have horthn (k : ℕ) :
      ∀ y : H, (∀ g : G, π g y = y) →
        @inner ℂ H _ y (((unitaryFinsetMarkov π S)^[k]) x) = 0 := by
    induction k with
    | zero => simpa using horth
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact unitaryFinsetMarkov_orthogonal_invariants
        π S (((unitaryFinsetMarkov π S)^[k]) x) ih
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc
      ‖unitaryFinsetMarkov π S
          (((unitaryFinsetMarkov π S)^[n]) x)‖ ≤
        kazhdanMarkovContractionFactor P S *
          ‖((unitaryFinsetMarkov π S)^[n]) x‖ :=
        unitaryFinsetMarkov_norm_le P π S hone hsub _ (horthn n)
      _ ≤ kazhdanMarkovContractionFactor P S *
          (kazhdanMarkovContractionFactor P S ^ n * ‖x‖) :=
        mul_le_mul_of_nonneg_left ih
          (kazhdanMarkovContractionFactor_nonneg P S)
      _ = kazhdanMarkovContractionFactor P S ^ n.succ * ‖x‖ := by
        rw [pow_succ]
        ring

end

end KunThomInvariantOrthogonal

namespace KunRootedWordPower

open Filter Topology
open SoficGroups.KunRootedIndicatorCrossing
open SoficGroups.KunThomInvariantOrthogonal
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Pointwise

universe u v w

def pairedWordAverage
    {G ι E : Type*} [Group G] [Fintype ι]
    [AddCommMonoid E] [Module ℂ E]
    (s : ι → G) (z : G × G → E) :
    ℕ → G × G → E
  | 0, q => z q
  | k + 1, q =>
      (Fintype.card ι : ℂ)⁻¹ •
        ∑ i, pairedWordAverage s z k (s i * q.1, s i * q.2)

def pairedDefectWordAverage
    {G ι E : Type*} [Group G] [Fintype ι]
    [AddCommMonoid E] [Module ℂ E]
    (s : ι → G) (z : G × G → E) (k : ℕ) : E :=
  (Fintype.card ι : ℂ)⁻¹ •
    ∑ i, pairedWordAverage s z k (s i, 1)

theorem inner_smul_fintype_sum
    {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : ι → E) (c : ℂ) :
    ⟪c • ∑ i, x i, c • ∑ j, y j⟫_ℂ =
      star c * (∑ i, ∑ j, ⟪x i, y j⟫_ℂ) * c := by
  rw [inner_smul_left, inner_smul_right, sum_inner]
  simp_rw [inner_sum]
  simp only [RCLike.star_def]
  ring

theorem tendsto_inner_pairedWordAverage_of_gram
    {G ι N H : Type*} [Group G] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {E : N → Type*}
    [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℂ (E n)]
    (l : Filter N) (s : ι → G)
    (z : ∀ n, G × G → E n) (v : G × G → H)
    (hgram : ∀ q r,
      Tendsto (fun n => ⟪z n q, z n r⟫_ℂ) l
        (𝓝 ⟪v q, v r⟫_ℂ))
    (k : ℕ) (q r : G × G) :
    Tendsto
      (fun n =>
        ⟪pairedWordAverage s (z n) k q,
          pairedWordAverage s (z n) k r⟫_ℂ)
      l
      (𝓝 ⟪pairedWordAverage s v k q,
        pairedWordAverage s v k r⟫_ℂ) := by
  induction k generalizing q r with
  | zero =>
      simpa [pairedWordAverage] using hgram q r
  | succ k ih =>
      have hsum :
          Tendsto
            (fun n =>
              ∑ i : ι, ∑ j : ι,
                ⟪pairedWordAverage s (z n) k
                    (s i * q.1, s i * q.2),
                  pairedWordAverage s (z n) k
                    (s j * r.1, s j * r.2)⟫_ℂ)
            l
            (𝓝 (∑ i : ι, ∑ j : ι,
              ⟪pairedWordAverage s v k
                  (s i * q.1, s i * q.2),
                pairedWordAverage s v k
                  (s j * r.1, s j * r.2)⟫_ℂ)) :=
        tendsto_finsetSum Finset.univ fun i _ =>
          tendsto_finsetSum Finset.univ fun j _ =>
            ih (s i * q.1, s i * q.2)
              (s j * r.1, s j * r.2)
      simpa only [pairedWordAverage, inner_smul_fintype_sum] using
        (tendsto_const_nhds.mul hsum).mul tendsto_const_nhds

theorem tendsto_norm_pairedDefectWordAverage_of_gram
    {G ι N H : Type*} [Group G] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {E : N → Type*}
    [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℂ (E n)]
    (l : Filter N) (s : ι → G)
    (z : ∀ n, G × G → E n) (v : G × G → H)
    (hgram : ∀ q r,
      Tendsto (fun n => ⟪z n q, z n r⟫_ℂ) l
        (𝓝 ⟪v q, v r⟫_ℂ))
    (k : ℕ) :
    Tendsto
      (fun n => ‖pairedDefectWordAverage s (z n) k‖)
      l
      (𝓝 ‖pairedDefectWordAverage s v k‖) := by
  have hsq :
      Tendsto
        (fun n => ‖pairedDefectWordAverage s (z n) k‖ ^ 2)
        l
        (𝓝 (‖pairedDefectWordAverage s v k‖ ^ 2)) := by
    simpa only [pairedDefectWordAverage] using
      SoficGroups.KunRootedIndicatorCrossing.tendsto_norm_sq_smul_finset_sum_of_gram
        l
        (fun n (i : ι) =>
          pairedWordAverage s (z n) k (s i, 1))
        (fun i : ι => pairedWordAverage s v k (s i, 1))
        (fun i j =>
          tendsto_inner_pairedWordAverage_of_gram l s z v hgram k
            (s i, 1) (s j, 1))
        Finset.univ (Fintype.card ι : ℂ)⁻¹
  have hroot :=
    (Real.continuous_sqrt.tendsto
      (‖pairedDefectWordAverage s v k‖ ^ 2)).comp hsq
  convert hroot using 1
  · funext n
    change ‖pairedDefectWordAverage s (z n) k‖ =
      Real.sqrt (‖pairedDefectWordAverage s (z n) k‖ ^ 2)
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  · congr 1
    rw [Real.sqrt_sq (norm_nonneg _)]

def permutationMarkovLinear
    {ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) :
    EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V :=
  (Fintype.card ι : ℂ)⁻¹ •
    ∑ i, (permutationUnitary (p i)).toLinearEquiv.toLinearMap

@[simp]
theorem permutationMarkovLinear_apply
    {ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (x : EuclideanSpace ℂ V) :
    permutationMarkovLinear p x = permutationMarkov p x := by
  simp [permutationMarkovLinear, permutationMarkov]

theorem permutationMarkovLinear_pow_apply
    {ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (k : ℕ)
    (x : EuclideanSpace ℂ V) :
    ((permutationMarkovLinear p) ^ k) x =
      ((permutationMarkov p)^[k]) x := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', Module.End.mul_apply,
        Function.iterate_succ_apply']
      rw [ih, permutationMarkovLinear_apply]

theorem permutationMarkov_pair_of_rooted
    {G ι V : Type*} [Group G] [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ)
    (σ : G → Equiv.Perm V) (s : ι → G)
    (hgenerator : ∀ i, σ (s i) = p i)
    (q : G × G)
    (hroot : ∀ i,
      (∀ x : V, indicatorVector f x ≠ 0 →
        σ (s i * q.1) x = (σ (s i) * σ q.1) x) ∧
      (∀ x : V, indicatorVector f x ≠ 0 →
        σ (s i * q.2) x = (σ (s i) * σ q.2) x)) :
    permutationMarkov p (normalizedPairDisplacement p f σ q) =
      pairedWordAverage s (normalizedPairDisplacement p f σ) 1 q := by
  simp only [permutationMarkov, pairedWordAverage]
  apply congrArg (fun x => (Fintype.card ι : ℂ)⁻¹ • x)
  apply Finset.sum_congr rfl
  intro i _
  rw [← hgenerator i]
  exact (normalizedPairDisplacement_diagonal p f σ
    (s i) q.1 q.2 (hroot i).1 (hroot i).2).symm

theorem eventually_permutationMarkov_pair_of_rooted
    {G ι : Type*} [Group G] [Fintype ι]
    {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (p : ∀ n, ι → Equiv.Perm (V n))
    (f : ∀ n, V n → ℝ)
    (σ : ∀ n, G → Equiv.Perm (V n))
    (s : ι → G)
    (hgenerator : ∀ n i, σ n (s i) = p n i)
    (hroot : ∀ a g : G, ∀ᶠ n in Filter.atTop,
      ∀ x : V n, indicatorVector (f n) x ≠ 0 →
        σ n (a * g) x = (σ n a * σ n g) x)
    (q : G × G) :
    ∀ᶠ n in Filter.atTop,
      permutationMarkov (p n)
        (normalizedPairDisplacement (p n) (f n) (σ n) q) =
        pairedWordAverage s
          (normalizedPairDisplacement (p n) (f n) (σ n)) 1 q := by
  have hnodes :
      ∀ᶠ n in Filter.atTop, ∀ i : ι,
        (∀ x : V n, indicatorVector (f n) x ≠ 0 →
          σ n (s i * q.1) x =
            (σ n (s i) * σ n q.1) x) ∧
        (∀ x : V n, indicatorVector (f n) x ≠ 0 →
          σ n (s i * q.2) x =
            (σ n (s i) * σ n q.2) x) :=
    (Filter.eventually_all).2 fun i =>
      (hroot (s i) q.1).and (hroot (s i) q.2)
  filter_upwards [hnodes] with n hn
  exact permutationMarkov_pair_of_rooted
    (p n) (f n) (σ n) s (hgenerator n) q hn

theorem eventually_linear_pairedWordAverage_pow
    {G ι N : Type*} [Group G] [Fintype ι]
    {E : N → Type*}
    [∀ n, AddCommMonoid (E n)]
    [∀ n, Module ℂ (E n)]
    (l : Filter N) (s : ι → G)
    (L : ∀ n, E n →ₗ[ℂ] E n)
    (z : ∀ n, G × G → E n)
    (hbase : ∀ q, ∀ᶠ n in l,
      L n (z n q) = pairedWordAverage s (z n) 1 q)
    (k : ℕ) (q : G × G) :
    ∀ᶠ n in l,
      ((L n) ^ k) (z n q) = pairedWordAverage s (z n) k q := by
  induction k generalizing q with
  | zero =>
      exact Filter.Eventually.of_forall fun n => by
        simp [pairedWordAverage]
  | succ k ih =>
      have hnodes :
          ∀ᶠ n in l, ∀ i : ι,
            ((L n) ^ k) (z n (s i * q.1, s i * q.2)) =
              pairedWordAverage s (z n) k
                (s i * q.1, s i * q.2) :=
        (Filter.eventually_all).2 fun i =>
          ih (s i * q.1, s i * q.2)
      filter_upwards [hbase q, hnodes] with n hn hnode
      rw [pow_succ, Module.End.mul_apply, hn,
        pairedWordAverage, pairedWordAverage, map_smul, map_sum]
      apply congrArg (fun x => (Fintype.card ι : ℂ)⁻¹ • x)
      exact Finset.sum_congr rfl fun i _ => hnode i

theorem eventually_linear_pairedDefectWordAverage_pow
    {G ι N : Type*} [Group G] [Fintype ι]
    {E : N → Type*}
    [∀ n, AddCommMonoid (E n)]
    [∀ n, Module ℂ (E n)]
    (l : Filter N) (s : ι → G)
    (L : ∀ n, E n →ₗ[ℂ] E n)
    (z : ∀ n, G × G → E n)
    (hbase : ∀ q, ∀ᶠ n in l,
      L n (z n q) = pairedWordAverage s (z n) 1 q)
    (k : ℕ) :
    ∀ᶠ n in l,
      ((L n) ^ k) (pairedDefectWordAverage s (z n) 0) =
        pairedDefectWordAverage s (z n) k := by
  have hnodes :
      ∀ᶠ n in l, ∀ i : ι,
        ((L n) ^ k) (z n (s i, 1)) =
          pairedWordAverage s (z n) k (s i, 1) :=
    (Filter.eventually_all).2 fun i =>
      eventually_linear_pairedWordAverage_pow l s L z hbase k
        (s i, 1)
  filter_upwards [hnodes] with n hn
  simp only [pairedDefectWordAverage, pairedWordAverage,
    map_smul, map_sum]
  exact congrArg (fun x => (Fintype.card ι : ℂ)⁻¹ • x)
    (Finset.sum_congr rfl fun i _ => hn i)

theorem pairedDefectWordAverage_zero_eq_normalizedIndicatorDefect
    {G ι V : Type*} [Group G] [Fintype ι] [Nonempty ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ)
    (σ : G → Equiv.Perm V) (s : ι → G)
    (hone : σ 1 = 1) (hgenerator : ∀ i, σ (s i) = p i) :
    pairedDefectWordAverage s
      (normalizedPairDisplacement p f σ) 0 =
        normalizedIndicatorDefect p f := by
  simp only [pairedDefectWordAverage, pairedWordAverage]
  simp_rw [normalizedPairDisplacement_generator_of_model
    p f σ s hone hgenerator]
  exact average_normalizedIndicatorDisplacement p f

theorem tendsto_norm_normalizedIndicatorDefect_markov_pow
    {G ι H : Type*} [Group G] [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (p : ∀ n, ι → Equiv.Perm (V n))
    (f : ∀ n, V n → ℝ)
    (σ : ∀ n, G → Equiv.Perm (V n))
    (s : ι → G)
    (v : G × G → H)
    (hone : ∀ n, σ n 1 = 1)
    (hgenerator : ∀ n i, σ n (s i) = p n i)
    (hroot : ∀ a g : G, ∀ᶠ n in Filter.atTop,
      ∀ x : V n, indicatorVector (f n) x ≠ 0 →
        σ n (a * g) x = (σ n a * σ n g) x)
    (hgram : ∀ q r,
      Tendsto
        (fun n =>
          ⟪normalizedPairDisplacement (p n) (f n) (σ n) q,
            normalizedPairDisplacement (p n) (f n) (σ n) r⟫_ℂ)
        (Filter.hyperfilter ℕ)
        (𝓝 ⟪v q, v r⟫_ℂ))
    (k : ℕ) :
    Tendsto
      (fun n =>
        ‖((permutationMarkov (p n))^[k])
          (normalizedIndicatorDefect (p n) (f n))‖)
      (Filter.hyperfilter ℕ)
      (𝓝 ‖pairedDefectWordAverage s v k‖) := by
  let z : ∀ n, G × G → EuclideanSpace ℂ (V n) :=
    fun n => normalizedPairDisplacement (p n) (f n) (σ n)
  let L : ∀ n, EuclideanSpace ℂ (V n) →ₗ[ℂ]
      EuclideanSpace ℂ (V n) :=
    fun n => permutationMarkovLinear (p n)
  have hbase : ∀ q, ∀ᶠ n in Filter.atTop,
      L n (z n q) = pairedWordAverage s (z n) 1 q := by
    intro q
    simpa only [L, permutationMarkovLinear_apply, z] using
      eventually_permutationMarkov_pair_of_rooted
        p f σ s hgenerator hroot q
  have hp := eventually_linear_pairedDefectWordAverage_pow
    Filter.atTop s L z hbase k
  have hpow :
      ∀ᶠ n in Filter.atTop,
        ((permutationMarkov (p n))^[k])
          (normalizedIndicatorDefect (p n) (f n)) =
            pairedDefectWordAverage s (z n) k := by
    filter_upwards [hp] with n hn
    rw [← permutationMarkovLinear_pow_apply]
    change ((L n) ^ k) (normalizedIndicatorDefect (p n) (f n)) =
      pairedDefectWordAverage s (z n) k
    rw [← pairedDefectWordAverage_zero_eq_normalizedIndicatorDefect
      (p n) (f n) (σ n) s (hone n) (hgenerator n)]
    exact hn
  have hlimit :=
    tendsto_norm_pairedDefectWordAverage_of_gram
      (Filter.hyperfilter ℕ) s z v hgram k
  have heq :
      (fun n =>
        ‖((permutationMarkov (p n))^[k])
          (normalizedIndicatorDefect (p n) (f n))‖) =ᶠ[
            (Filter.hyperfilter ℕ : Filter ℕ)]
        (fun n => ‖pairedDefectWordAverage s (z n) k‖) :=
    (hpow.filter_mono Nat.hyperfilter_le_atTop).mono
      fun n hn => congrArg norm hn
  exact hlimit.congr' heq.symm

def representationFamilyMarkovLinear
    {G ι H : Type*} [Group G] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : SoficGroups.UnitaryRepresentation G H) (s : ι → G) :
    H →ₗ[ℂ] H :=
  (Fintype.card ι : ℂ)⁻¹ •
    ∑ i, (π (s i)).toLinearEquiv.toLinearMap

theorem representationFamilyMarkovLinear_subtype_apply
    {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : SoficGroups.UnitaryRepresentation G H)
    (S : Finset G) (x : H) :
    representationFamilyMarkovLinear π (fun i : ↥S => (i : G)) x =
      unitaryFinsetMarkov π S x := by
  simp [representationFamilyMarkovLinear, unitaryFinsetMarkov,
    ← Finset.sum_coe_sort S]

theorem representationFamilyMarkovLinear_subtype_pow_apply
    {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : SoficGroups.UnitaryRepresentation G H)
    (S : Finset G) (k : ℕ) (x : H) :
    (representationFamilyMarkovLinear π
        (fun i : ↥S => (i : G)) ^ k) x =
      ((unitaryFinsetMarkov π S)^[k]) x := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', Module.End.mul_apply,
        Function.iterate_succ_apply', ih,
        representationFamilyMarkovLinear_subtype_apply]

theorem representationFamilyMarkovLinear_pair_of_equivariant
    {G ι H : Type*} [Group G] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : SoficGroups.UnitaryRepresentation G H)
    (s : ι → G) (v : G × G → H)
    (hequivariant : ∀ a g h : G,
      π a (v (g, h)) = v (a * g, a * h))
    (q : G × G) :
    representationFamilyMarkovLinear π s (v q) =
      pairedWordAverage s v 1 q := by
  rcases q with ⟨g, h⟩
  simp [representationFamilyMarkovLinear, pairedWordAverage,
    hequivariant]

theorem linear_pairedWordAverage_pow
    {G ι E : Type*} [Group G] [Fintype ι]
    [AddCommMonoid E] [Module ℂ E]
    (s : ι → G) (L : E →ₗ[ℂ] E)
    (z : G × G → E)
    (hbase : ∀ q, L (z q) = pairedWordAverage s z 1 q)
    (k : ℕ) (q : G × G) :
    (L ^ k) (z q) = pairedWordAverage s z k q := by
  induction k generalizing q with
  | zero => simp [pairedWordAverage]
  | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, hbase q,
        pairedWordAverage, pairedWordAverage,
        map_smul, map_sum]
      apply congrArg (fun x => (Fintype.card ι : ℂ)⁻¹ • x)
      exact Finset.sum_congr rfl fun i _ =>
        ih (s i * q.1, s i * q.2)

theorem pairedDefectWordAverage_eq_unitaryFinsetMarkov_iterate
    {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : SoficGroups.UnitaryRepresentation G H)
    (S : Finset G) (v : G × G → H)
    (hequivariant : ∀ a g h : G,
      π a (v (g, h)) = v (a * g, a * h))
    (k : ℕ) :
    pairedDefectWordAverage (fun i : ↥S => (i : G)) v k =
      ((unitaryFinsetMarkov π S)^[k])
        (pairedDefectWordAverage (fun i : ↥S => (i : G)) v 0) := by
  let s : ↥S → G := fun i => (i : G)
  let L : H →ₗ[ℂ] H := representationFamilyMarkovLinear π s
  have hbase : ∀ q, L (v q) = pairedWordAverage s v 1 q :=
    fun q => representationFamilyMarkovLinear_pair_of_equivariant
      π s v hequivariant q
  have hpow :
      (L ^ k) (pairedDefectWordAverage s v 0) =
        pairedDefectWordAverage s v k := by
    simp only [pairedDefectWordAverage, pairedWordAverage,
      map_smul, map_sum]
    apply congrArg (fun x => (Fintype.card (↥S) : ℂ)⁻¹ • x)
    exact Finset.sum_congr rfl fun i _ =>
      linear_pairedWordAverage_pow s L v hbase k (s i, 1)
  have hrewrite :=
    representationFamilyMarkovLinear_subtype_pow_apply
      π S k (pairedDefectWordAverage s v 0)
  exact hpow.symm.trans hrewrite

theorem eventually_normalizedIndicatorDefect_markov_pow_lt_of_rooted
    {G : Type u} [Group G]
    (P : SoficGroups.KazhdanPair.{u, u} G)
    (S : Finset G) (honeS : 1 ∈ S)
    (hcover : P.generators ⊆ S)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    {V : ℕ → Type u} [∀ n, Fintype (V n)]
    (p : ∀ n, ↥S → Equiv.Perm (V n))
    (f : ∀ n, V n → ℝ)
    (σ : ∀ n, G → Equiv.Perm (V n))
    (w : G → List ↥S)
    (hf : ∀ n x, f n x = 0 ∨ f n x = 1)
    (hdefect : ∀ n,
      permutationMarkov (p n) (indicatorVector (f n)) ≠
        indicatorVector (f n))
    (hw : ∀ n g, σ n g = ((w g).map (p n)).prod)
    (hone : ∀ n, σ n 1 = 1)
    (hgenerator : ∀ n (i : ↥S), σ n (i : G) = p n i)
    (hroot : ∀ a g : G, ∀ᶠ n in Filter.atTop,
      ∀ x : V n, indicatorVector (f n) x ≠ 0 →
        σ n (a * g) x = (σ n a * σ n g) x)
    (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
      ‖((permutationMarkov (p n))^[k])
          (normalizedIndicatorDefect (p n) (f n))‖ <
        kazhdanMarkovContractionFactor P S ^ k + ε := by
  letI : Nonempty (↥S) := ⟨⟨1, honeS⟩⟩
  let s : ↥S → G := fun i => (i : G)
  obtain ⟨K, R, _hpositive, _hdiagonal, hequivariant,
      _hadd, hcocycle, hunit, hgram⟩ :=
    exists_equivariant_hilbert_normalized_rooted_pair_realization
      p f σ s w hf hdefect hw hone hgenerator hroot
  let z : R.realization.carrier :=
    pairedDefectWordAverage s R.realization.vector 0
  have hzone : ‖z‖ = 1 := by
    simpa only [z, pairedDefectWordAverage, pairedWordAverage,
      equivariantPairCocycle] using hunit
  have hzform :
      z = (S.card : ℂ)⁻¹ •
        ∑ g ∈ S, equivariantPairCocycle R g := by
    change
      (Fintype.card (↥S) : ℂ)⁻¹ •
        (∑ i : ↥S, R.realization.vector ((i : G), 1)) =
          (S.card : ℂ)⁻¹ •
            ∑ g ∈ S, equivariantPairCocycle R g
    rw [Fintype.card_coe, ← Finset.sum_coe_sort S]
    rfl
  have horth : ∀ y : R.realization.carrier,
      (∀ g : G, R.representation g y = y) →
        @inner ℂ R.realization.carrier _ y z = 0 := by
    intro y hy
    rw [hzform]
    exact inner_smul_cocycle_sum_eq_zero_of_invariant
      R.representation (equivariantPairCocycle R) hcocycle
      S hsymmetric (S.card : ℂ)⁻¹ y hy
  have hbound :
      ‖pairedDefectWordAverage s R.realization.vector k‖ ≤
        kazhdanMarkovContractionFactor P S ^ k := by
    rw [pairedDefectWordAverage_eq_unitaryFinsetMarkov_iterate
      R.representation S R.realization.vector hequivariant k]
    change ‖((unitaryFinsetMarkov R.representation S)^[k]) z‖ ≤ _
    calc
      ‖((unitaryFinsetMarkov R.representation S)^[k]) z‖ ≤
          kazhdanMarkovContractionFactor P S ^ k * ‖z‖ :=
        unitaryFinsetMarkov_iterate_norm_le
          P R.representation S honeS hcover z horth k
      _ = kazhdanMarkovContractionFactor P S ^ k := by
        rw [hzone, mul_one]
  have hstrict :
      ‖pairedDefectWordAverage s R.realization.vector k‖ <
        kazhdanMarkovContractionFactor P S ^ k + ε :=
    hbound.trans_lt (lt_add_of_pos_right _ hε)
  have hlimit := tendsto_norm_normalizedIndicatorDefect_markov_pow
    p f σ s R.realization.vector hone hgenerator hroot hgram k
  exact hlimit.eventually (Iio_mem_nhds hstrict)

structure RootedIndicatorMarkovModel (G ι : Type u) where
  carrier : Type u
  [fintype : Fintype carrier]
  generator : ι → Equiv.Perm carrier
  indicator : carrier → ℝ
  evaluation : G → Equiv.Perm carrier

instance rootedIndicatorMarkovModelFintype
    {G ι : Type u} (X : RootedIndicatorMarkovModel G ι) : Fintype X.carrier :=
  X.fintype

structure RootedIndicatorMarkovModel.IsGenerated
    {G ι : Type u} [Group G] [Fintype ι]
    (X : RootedIndicatorMarkovModel G ι)
    (s : ι → G) (w : G → List ι) : Prop where
  indicator_mem : ∀ x, X.indicator x = 0 ∨ X.indicator x = 1
  word_evaluation : ∀ g,
    X.evaluation g = ((w g).map X.generator).prod
  identity_evaluation : X.evaluation 1 = 1
  generator_evaluation : ∀ i, X.evaluation (s i) = X.generator i

structure RootedIndicatorMarkovModel.IsRootedAtRadius
    {G ι : Type u} [Group G]
    (X : RootedIndicatorMarkovModel G ι)
    (w : G → List ι) (r : ℕ) : Prop where
  out : ∀ a g : G,
    (w a).length + (w g).length + (w (a * g)).length ≤ r →
      ∀ x : X.carrier, indicatorVector X.indicator x ≠ 0 →
        X.evaluation (a * g) x =
          (X.evaluation a * X.evaluation g) x

theorem eventually_rooted_of_growing_word_radius
    {G ι : Type u} [Group G]
    (X : ℕ → RootedIndicatorMarkovModel G ι)
    (w : G → List ι)
    (hroot : ∀ n, (X n).IsRootedAtRadius w n)
    (a g : G) :
    ∀ᶠ n in Filter.atTop,
      ∀ x : (X n).carrier,
        indicatorVector (X n).indicator x ≠ 0 →
          (X n).evaluation (a * g) x =
            ((X n).evaluation a * (X n).evaluation g) x := by
  filter_upwards [Filter.eventually_ge_atTop
    ((w a).length + (w g).length + (w (a * g)).length)]
      with n hn
  exact (hroot n).out a g hn

theorem exists_rooted_word_radius_normalized_markov_contraction
    {G : Type u} [Group G]
    (P : SoficGroups.KazhdanPair.{u, u} G)
    (S : Finset G) (honeS : 1 ∈ S)
    (hcover : P.generators ⊆ S)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (w : G → List ↥S)
    (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℕ, ∀ X : RootedIndicatorMarkovModel G ↥S,
      X.IsGenerated (fun i : ↥S => (i : G)) w →
      X.IsRootedAtRadius w r →
      permutationMarkov X.generator (indicatorVector X.indicator) ≠
        indicatorVector X.indicator →
      ‖((permutationMarkov X.generator)^[k])
          (normalizedIndicatorDefect X.generator X.indicator)‖ <
        kazhdanMarkovContractionFactor P S ^ k + ε := by
  classical
  letI : Nonempty (↥S) := ⟨⟨1, honeS⟩⟩
  by_contra h
  push Not at h
  choose X hgenerated hradius hdefect hbad using h
  let V : ℕ → Type u := fun n => (X n).carrier
  let p : ∀ n, ↥S → Equiv.Perm (V n) :=
    fun n => (X n).generator
  let f : ∀ n, V n → ℝ := fun n => (X n).indicator
  let σ : ∀ n, G → Equiv.Perm (V n) :=
    fun n => (X n).evaluation
  have hf : ∀ n x, f n x = 0 ∨ f n x = 1 :=
    fun n => (hgenerated n).indicator_mem
  have hw : ∀ n g, σ n g = ((w g).map (p n)).prod :=
    fun n => (hgenerated n).word_evaluation
  have hone : ∀ n, σ n 1 = 1 :=
    fun n => (hgenerated n).identity_evaluation
  have hgenerator : ∀ n (i : ↥S), σ n (i : G) = p n i :=
    fun n => (hgenerated n).generator_evaluation
  have hroots : ∀ a g : G, ∀ᶠ n in Filter.atTop,
      ∀ x : V n, indicatorVector (f n) x ≠ 0 →
        σ n (a * g) x = (σ n a * σ n g) x := by
    intro a g
    exact eventually_rooted_of_growing_word_radius
      X w hradius a g
  have hstrict :=
    eventually_normalizedIndicatorDefect_markov_pow_lt_of_rooted
      P S honeS hcover hsymmetric p f σ w hf hdefect
        hw hone hgenerator hroots k ε hε
  have hbad' : ∀ n,
      kazhdanMarkovContractionFactor P S ^ k + ε ≤
        ‖((permutationMarkov (p n))^[k])
          (normalizedIndicatorDefect (p n) (f n))‖ :=
    hbad
  obtain ⟨n, hlt, hge⟩ :=
    (hstrict.and (Filter.Eventually.of_forall hbad')).exists
  exact (not_lt_of_ge hge) hlt

theorem permutationMarkov_iterate_difference
    {ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (x : EuclideanSpace ℂ V)
    (k : ℕ) :
    ((permutationMarkov p)^[k + 1]) x -
        ((permutationMarkov p)^[k]) x =
      ((permutationMarkovLinear p) ^ k)
        (permutationMarkov p x - x) := by
  rw [Function.iterate_succ_apply]
  rw [← permutationMarkovLinear_pow_apply p k
    (permutationMarkov p x),
    ← permutationMarkovLinear_pow_apply p k x,
    ← map_sub]

theorem norm_normalizedIndicatorDefect_markov_pow
    {ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ) (k : ℕ) :
    ‖((permutationMarkov p)^[k])
        (normalizedIndicatorDefect p f)‖ =
      ‖((permutationMarkovLinear p) ^ k)
          (permutationMarkov p (indicatorVector f) -
            indicatorVector f)‖ /
        ‖permutationMarkov p (indicatorVector f) -
          indicatorVector f‖ := by
  rw [← permutationMarkovLinear_pow_apply]
  simp [normalizedIndicatorDefect, map_smul,
    norm_smul, norm_inv, div_eq_mul_inv,
    Complex.norm_real, mul_comm]

theorem exists_rooted_word_radius_markov_iterate_contraction
    {G : Type u} [Group G]
    (P : SoficGroups.KazhdanPair.{u, u} G)
    (S : Finset G) (honeS : 1 ∈ S)
    (hcover : P.generators ⊆ S)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (w : G → List ↥S)
    (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℕ, ∀ X : RootedIndicatorMarkovModel G ↥S,
      X.IsGenerated (fun i : ↥S => (i : G)) w →
      X.IsRootedAtRadius w r →
      ‖((permutationMarkov X.generator)^[k + 1])
            (indicatorVector X.indicator) -
          ((permutationMarkov X.generator)^[k])
            (indicatorVector X.indicator)‖ ≤
        (kazhdanMarkovContractionFactor P S ^ k + ε) *
          ‖permutationMarkov X.generator
              (indicatorVector X.indicator) -
            indicatorVector X.indicator‖ := by
  obtain ⟨r, hr⟩ :=
    exists_rooted_word_radius_normalized_markov_contraction
      P S honeS hcover hsymmetric w k ε hε
  refine ⟨r, ?_⟩
  intro X hgenerated hroot
  by_cases hfixed :
      permutationMarkov X.generator
        (indicatorVector X.indicator) =
          indicatorVector X.indicator
  · rw [Function.iterate_fixed hfixed (k + 1),
      Function.iterate_fixed hfixed k, hfixed]
    simp
  · have hpositive :
        0 < ‖permutationMarkov X.generator
          (indicatorVector X.indicator) -
            indicatorVector X.indicator‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hfixed)
    have hnormalized := hr X hgenerated hroot hfixed
    rw [norm_normalizedIndicatorDefect_markov_pow]
      at hnormalized
    have hdenormalized :=
      (div_lt_iff₀ hpositive).mp hnormalized
    rw [permutationMarkov_iterate_difference]
    exact hdenormalized.le

end KunRootedWordPower

end SoficGroups

end
