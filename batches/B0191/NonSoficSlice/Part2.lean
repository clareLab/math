-- Cut from NonSoficGroup.lean of openai/ten-proofs (Apache-2.0), commit
-- 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6.  Changed for this package: a slice of its
-- declarations, five patches, module system, two files; see provenance/README.md.
module

public import NonSoficSlice.Part1

/-!
Part 2 of the slice of `NonSoficGroup.lean` (openai/ten-proofs, Apache-2.0); see
`provenance/`.  The slice was one file of 10,509 lines; it is cut here, between two
top-level namespace blocks, only to respect the 10,000-line limit per file.
-/

@[expose] public section

noncomputable section

namespace SoficGroups

namespace KunActualSoficRootRadius

open Filter Topology
open scoped BigOperators Pointwise

def modelMultiplicationBad {G : Type*} [Group G]
    (M : SoficGroups.PermutationModel G) (g h : G) :
    Finset (Fin M.size) :=
  Finset.univ.filter (fun x =>
    M.action (g * h) x ≠ (M.action g * M.action h) x)

@[simp]
theorem mem_modelMultiplicationBad {G : Type*} [Group G]
    (M : SoficGroups.PermutationModel G) (g h : G)
    (x : Fin M.size) :
    x ∈ modelMultiplicationBad M g h ↔
      M.action (g * h) x ≠ (M.action g * M.action h) x := by
  simp only [modelMultiplicationBad, Finset.mem_filter,
    Finset.mem_univ, true_and]

theorem modelMultiplicationBad_density_tendsto_zero
    {G : Type*} [Group G]
    (A : SoficGroups.SoficApproximation G) (g h : G) :
    Tendsto
      (fun n =>
        ((modelMultiplicationBad (A.model n) g h).card : ℝ) /
          (A.model n).size)
      atTop (𝓝 0) := by
  simpa [modelMultiplicationBad, SoficGroups.normalizedHamming,
    hammingDist] using A.multiplicative g h

def modelSeparationBad {G : Type*} [Group G]
    (M : SoficGroups.PermutationModel G) (g h : G) :
    Finset (Fin M.size) :=
  SoficGroups.agreementSet (M.action g) (M.action h)

@[simp]
theorem mem_modelSeparationBad {G : Type*} [Group G]
    (M : SoficGroups.PermutationModel G) (g h : G)
    (x : Fin M.size) :
    x ∈ modelSeparationBad M g h ↔ M.action g x = M.action h x := by
  simp [modelSeparationBad, SoficGroups.agreementSet]

theorem modelSeparationBad_density_tendsto_zero
    {G : Type*} [Group G]
    (A : SoficGroups.SoficApproximation G)
    {g h : G} (hne : g ≠ h) :
    Tendsto
      (fun n =>
        ((modelSeparationBad (A.model n) g h).card : ℝ) /
          (A.model n).size)
      atTop (𝓝 0) := by
  have hdist :=
    SoficGroups.CompressionCriterion.normalizedHamming_distinct_tendsto
      A hne
  have hlimit :
      Tendsto
        (fun n =>
          (1 : ℝ) - SoficGroups.normalizedHamming
            ((A.model n).action g) ((A.model n).action h))
        atTop (𝓝 0) := by
    have hone :
        Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    simpa using hone.sub hdist
  convert hlimit using 1
  funext n
  have hcard :
      (SoficGroups.agreementSet
        ((A.model n).action g) ((A.model n).action h)).card +
        hammingDist
          (fun x => (A.model n).action g x)
          (fun x => (A.model n).action h x) =
        (A.model n).size := by
    simpa using SoficGroups.agreementSet_card_add_hammingDist
      ((A.model n).action g) ((A.model n).action h)
  have hreal :
      ((SoficGroups.agreementSet
          ((A.model n).action g) ((A.model n).action h)).card : ℝ) +
        (hammingDist
          (fun x => (A.model n).action g x)
          (fun x => (A.model n).action h x) : ℝ) =
          (A.model n).size := by
    exact_mod_cast hcard
  have hden : ((A.model n).size : ℝ) ≠ 0 := by
    exact_mod_cast (A.model n).size_pos.ne'
  simp only [modelSeparationBad, SoficGroups.normalizedHamming,
    Fintype.card_fin]
  field_simp
  linarith

def finiteMultiplicationBad {G : Type*} [Group G]
    (M : SoficGroups.PermutationModel G) (F : Finset G) :
    Finset (Fin M.size) := by
  classical
  exact (F.product F).biUnion fun q =>
    modelMultiplicationBad M q.1 q.2

def finiteSeparationBad {G : Type*} [Group G]
    (M : SoficGroups.PermutationModel G) (F : Finset G) :
    Finset (Fin M.size) := by
  classical
  exact ((F.product F).filter fun q => q.1 ≠ q.2).biUnion fun q =>
    modelSeparationBad M q.1 q.2

def finiteRootBad {G : Type*} [Group G]
    (M : SoficGroups.PermutationModel G) (F : Finset G) :
    Finset (Fin M.size) :=
  finiteMultiplicationBad M F ∪ finiteSeparationBad M F

theorem finiteMultiplicationBad_density_tendsto_zero
    {G : Type*} [Group G]
    (A : SoficGroups.SoficApproximation G) (F : Finset G) :
    Tendsto
      (fun n =>
        ((finiteMultiplicationBad (A.model n) F).card : ℝ) /
          (A.model n).size)
      atTop (𝓝 0) := by
  classical
  have h := SoficGroups.finite_union_bad_density_tendsto_zero
    (F.product F)
    (fun n => (Finset.univ : Finset (Fin (A.model n).size)))
    (fun n (q : G × G) =>
      modelMultiplicationBad (A.model n) q.1 q.2)
    (fun q _ => by
      simpa only [Finset.univ_inter, Finset.card_univ,
        Fintype.card_fin] using
        modelMultiplicationBad_density_tendsto_zero A q.1 q.2)
  simpa only [finiteMultiplicationBad, Finset.univ_inter,
    Finset.card_univ, Fintype.card_fin] using h

theorem finiteSeparationBad_density_tendsto_zero
    {G : Type*} [Group G]
    (A : SoficGroups.SoficApproximation G) (F : Finset G) :
    Tendsto
      (fun n =>
        ((finiteSeparationBad (A.model n) F).card : ℝ) /
          (A.model n).size)
      atTop (𝓝 0) := by
  classical
  have h := SoficGroups.finite_union_bad_density_tendsto_zero
    ((F.product F).filter fun q : G × G => q.1 ≠ q.2)
    (fun n => (Finset.univ : Finset (Fin (A.model n).size)))
    (fun n (q : G × G) =>
      modelSeparationBad (A.model n) q.1 q.2)
    (fun q hq => by
      simpa only [Finset.univ_inter, Finset.card_univ,
        Fintype.card_fin] using
        modelSeparationBad_density_tendsto_zero
          A (Finset.mem_filter.mp hq).2)
  simpa only [finiteSeparationBad, Finset.univ_inter,
    Finset.card_univ, Fintype.card_fin] using h

theorem finiteRootBad_density_tendsto_zero
    {G : Type*} [Group G]
    (A : SoficGroups.SoficApproximation G) (F : Finset G) :
    Tendsto
      (fun n =>
        ((finiteRootBad (A.model n) F).card : ℝ) /
          (A.model n).size)
      atTop (𝓝 0) := by
  have hsum :
      Tendsto
        (fun n =>
          ((finiteMultiplicationBad (A.model n) F).card : ℝ) /
              (A.model n).size +
            ((finiteSeparationBad (A.model n) F).card : ℝ) /
              (A.model n).size)
        atTop (𝓝 0) := by
    simpa using
      (finiteMultiplicationBad_density_tendsto_zero A F).add
        (finiteSeparationBad_density_tendsto_zero A F)
  refine squeeze_zero (fun n => by positivity) ?_ hsum
  intro n
  have hcard :
      ((finiteRootBad (A.model n) F).card : ℝ) ≤
        (finiteMultiplicationBad (A.model n) F).card +
          (finiteSeparationBad (A.model n) F).card := by
    exact_mod_cast Finset.card_union_le
      (finiteMultiplicationBad (A.model n) F)
      (finiteSeparationBad (A.model n) F)
  calc
    ((finiteRootBad (A.model n) F).card : ℝ) /
        (A.model n).size ≤
      (((finiteMultiplicationBad (A.model n) F).card : ℝ) +
        (finiteSeparationBad (A.model n) F).card) /
          (A.model n).size :=
        div_le_div_of_nonneg_right hcard (by positivity)
    _ = ((finiteMultiplicationBad (A.model n) F).card : ℝ) /
          (A.model n).size +
        ((finiteSeparationBad (A.model n) F).card : ℝ) /
          (A.model n).size := by
        rw [add_div]

theorem normalizedHamming_mul_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (p p' q q' : Equiv.Perm V) :
    SoficGroups.normalizedHamming (p * q) (p' * q') ≤
      SoficGroups.normalizedHamming p p' +
        SoficGroups.normalizedHamming q q' := by
  calc
    SoficGroups.normalizedHamming (p * q) (p' * q') ≤
        SoficGroups.normalizedHamming (p * q) (p' * q) +
          SoficGroups.normalizedHamming (p' * q) (p' * q') :=
      SoficGroups.normalizedHamming_triangle _ _ _
    _ = SoficGroups.normalizedHamming p p' +
          SoficGroups.normalizedHamming q q' := by
      rw [SoficGroups.normalizedHamming_mul_right,
        SoficGroups.normalizedHamming_mul_left]

theorem action_list_prod_tendsto
    {G : Type*} [Group G]
    (A : SoficGroups.SoficApproximation G) (l : List G) :
    Tendsto
      (fun n =>
        SoficGroups.normalizedHamming
          ((A.model n).action l.prod)
          ((l.map (A.model n).action).prod))
      atTop (𝓝 0) := by
  induction l with
  | nil =>
      simp [SoficGroups.PermutationModel.map_one,
        SoficGroups.normalizedHamming_self]
  | cons g l ih =>
      simp only [List.map_cons, List.prod_cons]
      have hmul := A.multiplicative g l.prod
      have hupper :
          Tendsto
            (fun n =>
              SoficGroups.normalizedHamming
                  ((A.model n).action (g * l.prod))
                  ((A.model n).action g * (A.model n).action l.prod) +
                SoficGroups.normalizedHamming
                  ((A.model n).action l.prod)
                  ((l.map (A.model n).action).prod))
            atTop (𝓝 0) := by
        simpa using hmul.add ih
      refine squeeze_zero
        (fun n => SoficGroups.normalizedHamming_nonneg _ _) ?_ hupper
      intro n
      have htriangle := SoficGroups.normalizedHamming_triangle
        ((A.model n).action (g * l.prod))
        ((A.model n).action g * (A.model n).action l.prod)
        ((A.model n).action g *
          (l.map (A.model n).action).prod)
      rw [SoficGroups.normalizedHamming_mul_left] at htriangle
      exact htriangle

def chosenWordEvaluation
    {G ι : Type*} [Group G]
    (A : SoficGroups.SoficApproximation G)
    (s : ι → G) (w : G → List ι) (n : ℕ) (g : G) :
    Equiv.Perm (Fin (A.model n).size) :=
  ((w g).map fun i => (A.model n).action (s i)).prod

theorem chosenWordEvaluation_tendsto_action
    {G ι : Type*} [Group G]
    (A : SoficGroups.SoficApproximation G)
    (s : ι → G) (w : G → List ι)
    (hw : ∀ g, ((w g).map s).prod = g) (g : G) :
    Tendsto
      (fun n =>
        SoficGroups.normalizedHamming
          ((A.model n).action g)
          (chosenWordEvaluation A s w n g))
      atTop (𝓝 0) := by
  have h := action_list_prod_tendsto A ((w g).map s)
  simpa [chosenWordEvaluation, List.map_map,
    Function.comp_def, hw g] using h

theorem chosenWordEvaluation_multiplicative_tendsto
    {G ι : Type*} [Group G]
    (A : SoficGroups.SoficApproximation G)
    (s : ι → G) (w : G → List ι)
    (hw : ∀ g, ((w g).map s).prod = g) (g h : G) :
    Tendsto
      (fun n =>
        SoficGroups.normalizedHamming
          (chosenWordEvaluation A s w n (g * h))
          (chosenWordEvaluation A s w n g *
            chosenWordEvaluation A s w n h))
      atTop (𝓝 0) := by
  have hgh := chosenWordEvaluation_tendsto_action A s w hw (g * h)
  have hgh' :
      Tendsto
        (fun n =>
          SoficGroups.normalizedHamming
            (chosenWordEvaluation A s w n (g * h))
            ((A.model n).action (g * h)))
        atTop (𝓝 0) := by
    convert hgh using 1
    funext n
    exact SoficGroups.normalizedHamming_comm _ _
  have hg := chosenWordEvaluation_tendsto_action A s w hw g
  have hh := chosenWordEvaluation_tendsto_action A s w hw h
  have hmul := A.multiplicative g h
  have hupper :
      Tendsto
        (fun n =>
          SoficGroups.normalizedHamming
              (chosenWordEvaluation A s w n (g * h))
              ((A.model n).action (g * h)) +
            SoficGroups.normalizedHamming
              ((A.model n).action (g * h))
              ((A.model n).action g * (A.model n).action h) +
            (SoficGroups.normalizedHamming
                ((A.model n).action g)
                (chosenWordEvaluation A s w n g) +
              SoficGroups.normalizedHamming
                ((A.model n).action h)
                (chosenWordEvaluation A s w n h)))
        atTop (𝓝 0) := by
    simpa using (hgh'.add hmul).add (hg.add hh)
  refine squeeze_zero
    (fun n => SoficGroups.normalizedHamming_nonneg _ _) ?_ hupper
  intro n
  have hfirst := SoficGroups.normalizedHamming_triangle
    (chosenWordEvaluation A s w n (g * h))
    ((A.model n).action (g * h))
    (chosenWordEvaluation A s w n g *
      chosenWordEvaluation A s w n h)
  have hsecond := SoficGroups.normalizedHamming_triangle
    ((A.model n).action (g * h))
    ((A.model n).action g * (A.model n).action h)
    (chosenWordEvaluation A s w n g *
      chosenWordEvaluation A s w n h)
  have hproduct := normalizedHamming_mul_le
    ((A.model n).action g) (chosenWordEvaluation A s w n g)
    ((A.model n).action h) (chosenWordEvaluation A s w n h)
  linarith

def chosenWordMultiplicationBad
    {G ι : Type*} [Group G]
    (A : SoficGroups.SoficApproximation G)
    (s : ι → G) (w : G → List ι) (n : ℕ) (g h : G) :
    Finset (Fin (A.model n).size) :=
  Finset.univ.filter (fun x =>
    chosenWordEvaluation A s w n (g * h) x ≠
      (chosenWordEvaluation A s w n g *
        chosenWordEvaluation A s w n h) x)

@[simp]
theorem mem_chosenWordMultiplicationBad
    {G ι : Type*} [Group G]
    (A : SoficGroups.SoficApproximation G)
    (s : ι → G) (w : G → List ι) (n : ℕ) (g h : G)
    (x : Fin (A.model n).size) :
    x ∈ chosenWordMultiplicationBad A s w n g h ↔
      chosenWordEvaluation A s w n (g * h) x ≠
        (chosenWordEvaluation A s w n g *
          chosenWordEvaluation A s w n h) x := by
  simp only [chosenWordMultiplicationBad, Finset.mem_filter,
    Finset.mem_univ, true_and]

theorem chosenWordMultiplicationBad_density_tendsto_zero
    {G ι : Type*} [Group G]
    (A : SoficGroups.SoficApproximation G)
    (s : ι → G) (w : G → List ι)
    (hw : ∀ g, ((w g).map s).prod = g) (g h : G) :
    Tendsto
      (fun n =>
        ((chosenWordMultiplicationBad A s w n g h).card : ℝ) /
          (A.model n).size)
      atTop (𝓝 0) := by
  simpa [chosenWordMultiplicationBad,
    SoficGroups.normalizedHamming, hammingDist] using
      chosenWordEvaluation_multiplicative_tendsto A s w hw g h

def chosenFiniteMultiplicationBad
    {G ι : Type*} [Group G]
    (A : SoficGroups.SoficApproximation G)
    (s : ι → G) (w : G → List ι)
    (F : Finset G) (n : ℕ) : Finset (Fin (A.model n).size) := by
  classical
  exact (F.product F).biUnion fun q =>
    chosenWordMultiplicationBad A s w n q.1 q.2

theorem chosenFiniteMultiplicationBad_density_tendsto_zero
    {G ι : Type*} [Group G]
    (A : SoficGroups.SoficApproximation G)
    (s : ι → G) (w : G → List ι)
    (hw : ∀ g, ((w g).map s).prod = g) (F : Finset G) :
    Tendsto
      (fun n =>
        ((chosenFiniteMultiplicationBad A s w F n).card : ℝ) /
          (A.model n).size)
      atTop (𝓝 0) := by
  classical
  have h := SoficGroups.finite_union_bad_density_tendsto_zero
    (F.product F)
    (fun n => (Finset.univ : Finset (Fin (A.model n).size)))
    (fun n (q : G × G) =>
      chosenWordMultiplicationBad A s w n q.1 q.2)
    (fun q _ => by
      simpa only [Finset.univ_inter, Finset.card_univ,
        Fintype.card_fin] using
        chosenWordMultiplicationBad_density_tendsto_zero
          A s w hw q.1 q.2)
  simpa only [chosenFiniteMultiplicationBad, Finset.univ_inter,
    Finset.card_univ, Fintype.card_fin] using h

theorem chosenFiniteMultiplicationBad_rooted
    {G ι : Type*} [Group G]
    (A : SoficGroups.SoficApproximation G)
    (s : ι → G) (w : G → List ι)
    (F : Finset G) (n : ℕ)
    {g h : G} (hg : g ∈ F) (hh : h ∈ F)
    {x : Fin (A.model n).size}
    (hx : x ∉ chosenFiniteMultiplicationBad A s w F n) :
    chosenWordEvaluation A s w n (g * h) x =
      (chosenWordEvaluation A s w n g *
        chosenWordEvaluation A s w n h) x := by
  classical
  have hnot : x ∉ chosenWordMultiplicationBad A s w n g h := by
    intro hbad
    apply hx
    exact Finset.mem_biUnion.mpr
      ⟨(g, h), Finset.mem_product.mpr ⟨hg, hh⟩, hbad⟩
  simpa using hnot

def chosenFiniteRootBad
    {G ι : Type*} [Group G]
    (A : SoficGroups.SoficApproximation G)
    (s : ι → G) (w : G → List ι)
    (F : Finset G) (n : ℕ) : Finset (Fin (A.model n).size) :=
  finiteRootBad (A.model n) F ∪
    chosenFiniteMultiplicationBad A s w F n

theorem chosenFiniteRootBad_density_tendsto_zero
    {G ι : Type*} [Group G]
    (A : SoficGroups.SoficApproximation G)
    (s : ι → G) (w : G → List ι)
    (hw : ∀ g, ((w g).map s).prod = g) (F : Finset G) :
    Tendsto
      (fun n =>
        ((chosenFiniteRootBad A s w F n).card : ℝ) /
          (A.model n).size)
      atTop (𝓝 0) := by
  have hsum :
      Tendsto
        (fun n =>
          ((finiteRootBad (A.model n) F).card : ℝ) /
              (A.model n).size +
            ((chosenFiniteMultiplicationBad A s w F n).card : ℝ) /
              (A.model n).size)
        atTop (𝓝 0) := by
    simpa using
      (finiteRootBad_density_tendsto_zero A F).add
        (chosenFiniteMultiplicationBad_density_tendsto_zero
          A s w hw F)
  refine squeeze_zero (fun n => by positivity) ?_ hsum
  intro n
  have hcard :
      ((chosenFiniteRootBad A s w F n).card : ℝ) ≤
        (finiteRootBad (A.model n) F).card +
          (chosenFiniteMultiplicationBad A s w F n).card := by
    exact_mod_cast Finset.card_union_le
      (finiteRootBad (A.model n) F)
      (chosenFiniteMultiplicationBad A s w F n)
  calc
    ((chosenFiniteRootBad A s w F n).card : ℝ) /
        (A.model n).size ≤
      (((finiteRootBad (A.model n) F).card : ℝ) +
        (chosenFiniteMultiplicationBad A s w F n).card) /
          (A.model n).size :=
        div_le_div_of_nonneg_right hcard (by positivity)
    _ = ((finiteRootBad (A.model n) F).card : ℝ) /
          (A.model n).size +
        ((chosenFiniteMultiplicationBad A s w F n).card : ℝ) /
          (A.model n).size := by
        rw [add_div]

theorem exists_generator_word_of_symmetric_generates
    {G : Type*} [Group G]
    (S : Finset G)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (hgenerates : Subgroup.closure (S : Set G) = ⊤)
    (g : G) :
    ∃ l : List ↥S,
      ((l.map fun i : ↥S => (i : G)).prod) = g := by
  classical
  have hg : g ∈ Subgroup.closure (S : Set G) := by
    rw [hgenerates]
    simp
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
      exact ⟨[⟨x, hx⟩], by simp⟩
  | one =>
      exact ⟨[], by simp⟩
  | mul x y _ _ ihx ihy =>
      obtain ⟨lx, hlx⟩ := ihx
      obtain ⟨ly, hly⟩ := ihy
      refine ⟨lx ++ ly, ?_⟩
      rw [List.map_append, List.prod_append, hlx, hly]
  | inv x _ ih =>
      obtain ⟨l, hl⟩ := ih
      let invLetter : ↥S → ↥S :=
        fun i => ⟨(i : G)⁻¹, hsymmetric (i : G) i.property⟩
      refine ⟨(l.map invLetter).reverse, ?_⟩
      rw [List.map_reverse, List.map_map]
      change ((l.map fun i : ↥S => (i : G)⁻¹).reverse).prod = x⁻¹
      have hmap :
          (l.map fun i : ↥S => (i : G)⁻¹) =
            (l.map (fun i : ↥S => (i : G))).map
              (fun x : G => x⁻¹) := by
        rw [List.map_map]
        rfl
      rw [hmap, ← List.prod_inv_reverse, hl]

def symmetricGeneratorWord
    {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (hgenerates : Subgroup.closure (S : Set G) = ⊤)
    (g : G) : List ↥S := by
  classical
  by_cases hone : g = 1
  · exact []
  · by_cases hg : g ∈ S
    · exact [⟨g, hg⟩]
    · exact (exists_generator_word_of_symmetric_generates
        S hsymmetric hgenerates g).choose

theorem symmetricGeneratorWord_prod
    {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (hgenerates : Subgroup.closure (S : Set G) = ⊤)
    (g : G) :
    (((symmetricGeneratorWord S hsymmetric hgenerates g).map
      fun i : ↥S => (i : G)).prod) = g := by
  classical
  unfold symmetricGeneratorWord
  split <;> rename_i hone
  · simp [hone]
  · split <;> rename_i hg
    · simp
    · exact (exists_generator_word_of_symmetric_generates
        S hsymmetric hgenerates g).choose_spec

@[simp]
theorem symmetricGeneratorWord_one
    {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (hgenerates : Subgroup.closure (S : Set G) = ⊤) :
    symmetricGeneratorWord S hsymmetric hgenerates (1 : G) = [] := by
  simp [symmetricGeneratorWord]

theorem symmetricGeneratorWord_generator
    {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (hgenerates : Subgroup.closure (S : Set G) = ⊤)
    (i : ↥S) (hi : (i : G) ≠ 1) :
    symmetricGeneratorWord S hsymmetric hgenerates (i : G) = [i] := by
  classical
  simp [symmetricGeneratorWord, hi, i.property]

theorem chosen_symmetric_wordEvaluation_one
    {G : Type*} [Group G] [DecidableEq G]
    (A : SoficGroups.SoficApproximation G)
    (S : Finset G)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (hgenerates : Subgroup.closure (S : Set G) = ⊤)
    (n : ℕ) :
    chosenWordEvaluation A (fun i : ↥S => (i : G))
      (symmetricGeneratorWord S hsymmetric hgenerates) n 1 = 1 := by
  simp [chosenWordEvaluation]

theorem chosen_symmetric_wordEvaluation_generator
    {G : Type*} [Group G] [DecidableEq G]
    (A : SoficGroups.SoficApproximation G)
    (S : Finset G)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (hgenerates : Subgroup.closure (S : Set G) = ⊤)
    (n : ℕ) (i : ↥S) :
    chosenWordEvaluation A (fun j : ↥S => (j : G))
      (symmetricGeneratorWord S hsymmetric hgenerates)
      n (i : G) =
        (A.model n).action (i : G) := by
  classical
  by_cases hi : (i : G) = 1
  · simp [chosenWordEvaluation, hi,
      SoficGroups.PermutationModel.map_one]
  · rw [chosenWordEvaluation,
      symmetricGeneratorWord_generator S hsymmetric hgenerates i hi]
    simp

theorem generator_word_prod_mem_pow
    {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (l : List ↥S) :
    ((l.map fun i : ↥S => (i : G)).prod) ∈ S ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simpa [pow_succ', List.prod_cons] using
        (Finset.mul_mem_mul a.property ih)

theorem mem_generator_pow_of_chosen_word_length
    {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (hone : 1 ∈ S)
    (w : G → List ↥S)
    (hw : ∀ g, ((w g).map fun i : ↥S => (i : G)).prod = g)
    {g : G} {r : ℕ} (hgr : (w g).length ≤ r) :
    g ∈ S ^ r := by
  have hword : g ∈ S ^ (w g).length := by
    simpa only [hw g] using generator_word_prod_mem_pow S (w g)
  exact Finset.pow_subset_pow_right hone hgr hword

def chosenCayleyRadiusBad
    {G : Type*} [Group G] [DecidableEq G]
    (A : SoficGroups.SoficApproximation G)
    (S : Finset G) (w : G → List ↥S) (n r : ℕ) :
    Finset (Fin (A.model n).size) :=
  chosenFiniteRootBad A (fun i : ↥S => (i : G)) w (S ^ r) n

theorem chosenCayleyRadiusBad_density_tendsto_zero
    {G : Type*} [Group G] [DecidableEq G]
    (A : SoficGroups.SoficApproximation G)
    (S : Finset G) (w : G → List ↥S)
    (hw : ∀ g, ((w g).map fun i : ↥S => (i : G)).prod = g)
    (r : ℕ) :
    Tendsto
      (fun n =>
        ((chosenCayleyRadiusBad A S w n r).card : ℝ) /
          (A.model n).size)
      atTop (𝓝 0) :=
  chosenFiniteRootBad_density_tendsto_zero
    A (fun i : ↥S => (i : G)) w hw (S ^ r)

theorem chosenCayleyRadiusBad_rooted
    {G : Type*} [Group G] [DecidableEq G]
    (A : SoficGroups.SoficApproximation G)
    (S : Finset G) (hone : 1 ∈ S)
    (w : G → List ↥S)
    (hw : ∀ g, ((w g).map fun i : ↥S => (i : G)).prod = g)
    (n r : ℕ) (a g : G)
    (hword : (w a).length + (w g).length +
      (w (a * g)).length ≤ r)
    {x : Fin (A.model n).size}
    (hx : x ∉ chosenCayleyRadiusBad A S w n r) :
    chosenWordEvaluation A (fun i : ↥S => (i : G)) w n (a * g) x =
      (chosenWordEvaluation A (fun i : ↥S => (i : G)) w n a *
        chosenWordEvaluation A (fun i : ↥S => (i : G)) w n g) x := by
  have ha : (w a).length ≤ r := by omega
  have hg : (w g).length ≤ r := by omega
  have ha' : a ∈ S ^ r :=
    mem_generator_pow_of_chosen_word_length S hone w hw ha
  have hg' : g ∈ S ^ r :=
    mem_generator_pow_of_chosen_word_length S hone w hw hg
  apply chosenFiniteMultiplicationBad_rooted
    A (fun i : ↥S => (i : G)) w (S ^ r) n ha' hg'
  intro hbad
  exact hx (Finset.mem_union_right _ hbad)

end KunActualSoficRootRadius

namespace KunDirectedIndicatorJensen

open scoped BigOperators

def realIndicator {V : Type*} [DecidableEq V]
    (T : Finset V) (x : V) : ℝ :=
  if x ∈ T then 1 else 0

def realPermutationMarkov {V ι : Type*} [Fintype ι]
    (σ : ι → Equiv.Perm V) (f : V → ℝ) (x : V) : ℝ :=
  (∑ i : ι, f ((σ i).symm x)) / Fintype.card ι

theorem sq_realIndicator_displacement
    {V : Type*} [DecidableEq V]
    (p : Equiv.Perm V) (T : Finset V) (x : V) :
    (realIndicator T (p x) - realIndicator T x) ^ 2 =
      (if x ∈ T ∧ p x ∉ T then (1 : ℝ) else 0) +
      (if x ∉ T ∧ p x ∈ T then (1 : ℝ) else 0) := by
  classical
  by_cases hx : x ∈ T <;> by_cases hp : p x ∈ T <;>
    simp [realIndicator, hx, hp]

theorem sum_sq_realIndicator_displacement
    {V : Type*} [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (T : Finset V) :
    (∑ x : V,
      (realIndicator T (p x) - realIndicator T x) ^ 2) =
      2 * ((T.filter fun x => p x ∉ T).card : ℝ) := by
  classical
  simp_rw [sq_realIndicator_displacement]
  rw [Finset.sum_add_distrib]
  have hleave :
      (∑ x : V,
        if x ∈ T ∧ p x ∉ T then (1 : ℝ) else 0) =
        ((T.filter fun x => p x ∉ T).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
    congr 1
    ext x
    simp
  have henter :
      (∑ x : V,
        if x ∉ T ∧ p x ∈ T then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun x => x ∉ T ∧ p x ∈ T).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  rw [hleave, henter,
    SoficGroups.KunThomFiberCoarea.card_entering_eq_card_exiting]
  ring

theorem sum_sq_realIndicator_inverse_displacement
    {V : Type*} [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (T : Finset V) :
    (∑ x : V,
      (realIndicator T (p.symm x) - realIndicator T x) ^ 2) =
      2 * ((T.filter fun x => p x ∉ T).card : ℝ) := by
  classical
  calc
    (∑ x : V,
      (realIndicator T (p.symm x) - realIndicator T x) ^ 2) =
        ∑ x : V,
          (realIndicator T (p.symm (p x)) -
            realIndicator T (p x)) ^ 2 := by
          exact (Equiv.sum_comp p
            (fun x : V =>
              (realIndicator T (p.symm x) - realIndicator T x) ^ 2)).symm
    _ = ∑ x : V,
          (realIndicator T (p x) - realIndicator T x) ^ 2 := by
          apply Finset.sum_congr rfl
          intro x _
          rw [p.symm_apply_apply]
          ring
    _ = 2 * ((T.filter fun x => p x ∉ T).card : ℝ) :=
      sum_sq_realIndicator_displacement p T

theorem sum_sum_sq_realIndicator_inverse_displacement
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (T : Finset V) :
    (∑ i : ι, ∑ x : V,
      (realIndicator T ((σ i).symm x) - realIndicator T x) ^ 2) =
      2 * (SoficGroups.boundary σ T : ℝ) := by
  classical
  simp_rw [sum_sq_realIndicator_inverse_displacement]
  unfold SoficGroups.boundary
  push_cast
  rw [Finset.mul_sum]

theorem realPermutationMarkov_sub_sq_le_average_sq
    {V ι : Type*} [Fintype ι] [Nonempty ι]
    (σ : ι → Equiv.Perm V) (f : V → ℝ) (x : V) :
    (realPermutationMarkov σ f x - f x) ^ 2 ≤
      (∑ i : ι,
        (f ((σ i).symm x) - f x) ^ 2) /
        (Fintype.card ι : ℝ) := by
  classical
  have hd : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr
      (inferInstance : Nonempty ι)
  have hmean :
      realPermutationMarkov σ f x - f x =
        (∑ i : ι, (f ((σ i).symm x) - f x)) /
          (Fintype.card ι : ℝ) := by
    unfold realPermutationMarkov
    rw [Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hcauchy :
      (∑ i : ι, (f ((σ i).symm x) - f x)) ^ 2 ≤
        (Fintype.card ι : ℝ) *
          ∑ i : ι, (f ((σ i).symm x) - f x) ^ 2 := by
    simpa only [Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq
        (s := Finset.univ)
        (f := fun i : ι => f ((σ i).symm x) - f x))
  rw [hmean, div_pow]
  calc
    (∑ i : ι, (f ((σ i).symm x) - f x)) ^ 2 /
        (Fintype.card ι : ℝ) ^ 2 ≤
      ((Fintype.card ι : ℝ) *
        ∑ i : ι, (f ((σ i).symm x) - f x) ^ 2) /
          (Fintype.card ι : ℝ) ^ 2 :=
        (div_le_div_iff_of_pos_right (sq_pos_of_pos hd)).mpr hcauchy
    _ = (∑ i : ι,
        (f ((σ i).symm x) - f x) ^ 2) /
          (Fintype.card ι : ℝ) := by
        field_simp

theorem realPermutationMarkov_indicator_defect_sq_le_boundary
    {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [Nonempty ι]
    (σ : ι → Equiv.Perm V) (T : Finset V) :
    (∑ x : V,
      (realPermutationMarkov σ (realIndicator T) x -
        realIndicator T x) ^ 2) ≤
      2 * (SoficGroups.boundary σ T : ℝ) /
        (Fintype.card ι : ℝ) := by
  classical
  calc
    (∑ x : V,
      (realPermutationMarkov σ (realIndicator T) x -
        realIndicator T x) ^ 2) ≤
      ∑ x : V,
        (∑ i : ι,
          (realIndicator T ((σ i).symm x) -
            realIndicator T x) ^ 2) / (Fintype.card ι : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          exact realPermutationMarkov_sub_sq_le_average_sq
            σ (realIndicator T) x
    _ = (∑ i : ι, ∑ x : V,
          (realIndicator T ((σ i).symm x) -
            realIndicator T x) ^ 2) / (Fintype.card ι : ℝ) := by
          rw [← Finset.sum_div, Finset.sum_comm]
    _ = 2 * (SoficGroups.boundary σ T : ℝ) /
          (Fintype.card ι : ℝ) := by
          rw [sum_sum_sq_realIndicator_inverse_displacement]

end KunDirectedIndicatorJensen

namespace KunFinitePermutationMarkovMass

open scoped BigOperators

def realIndicator {V : Type*} [DecidableEq V]
    (T : Finset V) (x : V) : ℝ :=
  if x ∈ T then 1 else 0

def realPermutationMarkov {V ι : Type*} [Fintype ι]
    (σ : ι → Equiv.Perm V) (f : V → ℝ) (x : V) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f ((σ i).symm x)

theorem realPermutationMarkov_nonneg {V ι : Type*}
    [Fintype ι]
    (σ : ι → Equiv.Perm V) (f : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) (x : V) :
    0 ≤ realPermutationMarkov σ f x := by
  unfold realPermutationMarkov
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ => hf ((σ i).symm x))

theorem realPermutationMarkov_le_one {V ι : Type*}
    [Fintype ι] [Nonempty ι]
    (σ : ι → Equiv.Perm V) (f : V → ℝ)
    (hf : ∀ x, f x ≤ 1) (x : V) :
    realPermutationMarkov σ f x ≤ 1 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum :
      (∑ i : ι, f ((σ i).symm x)) ≤ ∑ _i : ι, (1 : ℝ) := by
    exact Finset.sum_le_sum fun i _ => hf ((σ i).symm x)
  calc
    realPermutationMarkov σ f x =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f ((σ i).symm x) := rfl
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left hsum
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = 1 := by
      simp [hcard]

theorem sum_realPermutationMarkov {V ι : Type*}
    [Fintype V] [Fintype ι] [Nonempty ι]
    (σ : ι → Equiv.Perm V) (f : V → ℝ) :
    (∑ x : V, realPermutationMarkov σ f x) = ∑ x : V, f x := by
  classical
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  calc
    (∑ x : V, realPermutationMarkov σ f x) =
        (Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, ∑ x : V, f ((σ i).symm x) := by
      simp only [realPermutationMarkov, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = (Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, ∑ x : V, f x := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp (σ i).symm f
    _ = ∑ x : V, f x := by
      simp [hcard]

theorem realPermutationMarkov_iterate_nonneg {V ι : Type*}
    [Fintype ι]
    (σ : ι → Equiv.Perm V) (f : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) (k : ℕ) :
    ∀ x, 0 ≤ ((realPermutationMarkov σ)^[k]) f x := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    intro x
    rw [Function.iterate_succ_apply']
    exact realPermutationMarkov_nonneg σ _ ih x

theorem realPermutationMarkov_iterate_le_one {V ι : Type*}
    [Fintype ι] [Nonempty ι]
    (σ : ι → Equiv.Perm V) (f : V → ℝ)
    (hf : ∀ x, f x ≤ 1) (k : ℕ) :
    ∀ x, ((realPermutationMarkov σ)^[k]) f x ≤ 1 := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    intro x
    rw [Function.iterate_succ_apply']
    exact realPermutationMarkov_le_one σ _ ih x

theorem sum_realPermutationMarkov_iterate {V ι : Type*}
    [Fintype V] [Fintype ι] [Nonempty ι]
    (σ : ι → Equiv.Perm V) (f : V → ℝ) (k : ℕ) :
    (∑ x : V, ((realPermutationMarkov σ)^[k]) f x) =
      ∑ x : V, f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (sum_realPermutationMarkov σ
      (((realPermutationMarkov σ)^[k]) f)).trans ih

theorem sum_realIndicator {V : Type*}
    [Fintype V] [DecidableEq V] (T : Finset V) :
    (∑ x : V, realIndicator T x) = (T.card : ℝ) := by
  classical
  simp [realIndicator]

theorem sum_realPermutationMarkov_iterate_indicator {V ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (σ : ι → Equiv.Perm V) (T : Finset V) (k : ℕ) :
    (∑ x : V,
      ((realPermutationMarkov σ)^[k]) (realIndicator T) x) =
        (T.card : ℝ) := by
  rw [sum_realPermutationMarkov_iterate]
  exact sum_realIndicator T

theorem realPermutationMarkov_iterate_indicator_mem_unitInterval
    {V ι : Type*}
    [DecidableEq V] [Fintype ι] [Nonempty ι]
    (σ : ι → Equiv.Perm V) (T : Finset V) (k : ℕ) (x : V) :
    0 ≤ ((realPermutationMarkov σ)^[k]) (realIndicator T) x ∧
      ((realPermutationMarkov σ)^[k]) (realIndicator T) x ≤ 1 := by
  constructor
  · apply realPermutationMarkov_iterate_nonneg
    intro y
    by_cases hy : y ∈ T
    · simp [realIndicator, hy]
    · simp [realIndicator, hy]
  · apply realPermutationMarkov_iterate_le_one
    intro y
    by_cases hy : y ∈ T
    · simp [realIndicator, hy]
    · simp [realIndicator, hy]

end KunFinitePermutationMarkovMass

namespace KunResidualExpanderDecomposition

open Filter Topology
open scoped BigOperators symmDiff

theorem boundary_eq_sum_indicator {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (A : Finset V) :
    SoficGroups.boundary σ A =
      ∑ i : ι, ∑ x : V,
        if x ∈ A ∧ σ i x ∉ A then 1 else 0 := by
  classical
  unfold SoficGroups.boundary
  apply Finset.sum_congr rfl
  intro i _
  have hfilter :
      (A.filter fun x => σ i x ∉ A) =
        Finset.univ.filter fun x : V => x ∈ A ∧ σ i x ∉ A := by
    ext x
    simp
  rw [hfilter, Finset.card_eq_sum_ones, Finset.sum_filter]

theorem boundary_eq_sum_entering_indicator {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (A : Finset V) :
    SoficGroups.boundary σ A =
      ∑ i : ι, ∑ x : V,
        if x ∉ A ∧ σ i x ∈ A then 1 else 0 := by
  classical
  unfold SoficGroups.boundary
  apply Finset.sum_congr rfl
  intro i _
  rw [← SoficGroups.KunThomFiberCoarea.card_entering_eq_card_exiting
    (σ i) A, Finset.card_eq_sum_ones, Finset.sum_filter]

theorem boundary_complement {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (A : Finset V) :
    SoficGroups.boundary σ (Finset.univ \ A) =
      SoficGroups.boundary σ A := by
  rw [boundary_eq_sum_indicator σ (Finset.univ \ A),
    boundary_eq_sum_entering_indicator σ A]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  simp

theorem boundary_le_degree_mul_card {V ι : Type*}
    [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (A : Finset V) :
    SoficGroups.boundary σ A ≤ Fintype.card ι * A.card := by
  unfold SoficGroups.boundary
  calc
    (∑ i : ι, (A.filter fun x => σ i x ∉ A).card) ≤
        ∑ _i : ι, A.card := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.card_filter_le _ _
    _ = Fintype.card ι * A.card := by
      simp

theorem boundary_inter_add_boundary_sdiff_le {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (R U : Finset V) :
    SoficGroups.boundary σ (R ∩ U) +
        SoficGroups.boundary σ (R \ U) ≤
      SoficGroups.boundary σ R + 2 * SoficGroups.boundary σ U := by
  classical
  have hpoint (i : ι) (x : V) :
      (if x ∈ R ∩ U ∧ σ i x ∉ R ∩ U then 1 else 0) +
          (if x ∈ R \ U ∧ σ i x ∉ R \ U then 1 else 0) ≤
        (if x ∈ R ∧ σ i x ∉ R then 1 else 0) +
          (if x ∈ U ∧ σ i x ∉ U then 1 else 0) +
          (if x ∉ U ∧ σ i x ∈ U then 1 else 0) := by
    by_cases hxR : x ∈ R <;>
      by_cases hxU : x ∈ U <;>
      by_cases hyR : σ i x ∈ R <;>
      by_cases hyU : σ i x ∈ U <;>
      simp [hxR, hxU, hyR, hyU]
  calc
    SoficGroups.boundary σ (R ∩ U) +
        SoficGroups.boundary σ (R \ U) =
      ∑ i : ι, ∑ x : V,
        ((if x ∈ R ∩ U ∧ σ i x ∉ R ∩ U then 1 else 0) +
         (if x ∈ R \ U ∧ σ i x ∉ R \ U then 1 else 0)) := by
          rw [boundary_eq_sum_indicator, boundary_eq_sum_indicator]
          simp_rw [Finset.sum_add_distrib]
    _ ≤ ∑ i : ι, ∑ x : V,
        ((if x ∈ R ∧ σ i x ∉ R then 1 else 0) +
         (if x ∈ U ∧ σ i x ∉ U then 1 else 0) +
         (if x ∉ U ∧ σ i x ∈ U then 1 else 0)) := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro x _
          exact hpoint i x
    _ = SoficGroups.boundary σ R +
        2 * SoficGroups.boundary σ U := by
          rw [boundary_eq_sum_indicator σ R,
            boundary_eq_sum_indicator σ U]
          have henter := boundary_eq_sum_entering_indicator σ U
          rw [boundary_eq_sum_indicator σ U] at henter
          simp_rw [Finset.sum_add_distrib]
          omega

theorem exists_minimum_sparse_residual_cut {V ι : Type*}
    [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (R : Finset V) (γ : ℝ)
    (hsparse : ∃ T : Finset V, T ⊆ R ∧
      (SoficGroups.boundary σ T : ℝ) < γ * (T.card : ℝ)) :
    ∃ T : Finset V, T ⊆ R ∧
      (SoficGroups.boundary σ T : ℝ) < γ * (T.card : ℝ) ∧
      ∀ E : Finset V, E ⊆ R →
        (SoficGroups.boundary σ E : ℝ) < γ * (E.card : ℝ) →
        T.card ≤ E.card := by
  classical
  let candidates : Finset (Finset V) :=
    R.powerset.filter fun T =>
      (SoficGroups.boundary σ T : ℝ) < γ * (T.card : ℝ)
  have hcandidates : candidates.Nonempty := by
    obtain ⟨T, hTR, hT⟩ := hsparse
    refine ⟨T, ?_⟩
    simp [candidates, hTR, hT]
  obtain ⟨T, hT, hminimum⟩ :=
    Finset.exists_min_image candidates Finset.card hcandidates
  have hT' := (Finset.mem_filter.mp hT)
  refine ⟨T, Finset.mem_powerset.mp hT'.1, hT'.2, ?_⟩
  intro E hER hE
  apply hminimum E
  simp [candidates, hER, hE]

theorem close_residual_inter_properties {V : Type*} [DecidableEq V]
    (R T U : Finset V) (hTR : T ⊆ R)
    (hclose : 3 * (U ∆ T).card < T.card) :
    (R ∩ U).Nonempty ∧
      U.card ≤ 2 * (R ∩ U).card ∧
      (R ∩ U).card < 2 * T.card := by
  classical
  have hmissing :
      (T \ U).card ≤ (U ∆ T).card :=
    Finset.card_le_card
      (Finset.symmDiff_subset_sdiff' (s := U) (t := T))
  have hexcess :
      (U \ T).card ≤ (U ∆ T).card :=
    Finset.card_le_card
      (Finset.symmDiff_subset_sdiff (s := U) (t := T))
  have hTinter :
      (T ∩ U).card ≤ (R ∩ U).card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_inter.mpr
      ⟨hTR (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
  have hUinter :
      (U ∩ T).card ≤ (R ∩ U).card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_inter.mpr
      ⟨hTR (Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩
  have hTsplit := Finset.card_sdiff_add_card_inter T U
  have hUsplit := Finset.card_sdiff_add_card_inter U T
  have hintercomm : (T ∩ U).card = (U ∩ T).card := by
    rw [Finset.inter_comm]
  have hPsub : (R ∩ U).card ≤ U.card :=
    Finset.card_le_card Finset.inter_subset_right
  have hPpos : 0 < (R ∩ U).card := by omega
  exact ⟨Finset.card_pos.mp hPpos, by omega, by omega⟩

theorem minimum_sparse_cut_expands_close_residual_part
    {V ι : Type*} [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (R T U : Finset V) (γ : ℝ)
    (hTR : T ⊆ R)
    (hminimum : ∀ E : Finset V, E ⊆ R →
      (SoficGroups.boundary σ E : ℝ) < γ * (E.card : ℝ) →
      T.card ≤ E.card)
    (hclose : 3 * (U ∆ T).card < T.card) :
    ∀ E : Finset V, E ⊆ R ∩ U →
      2 * E.card ≤ (R ∩ U).card →
      γ * (E.card : ℝ) ≤ (SoficGroups.boundary σ E : ℝ) := by
  intro E hE hhalf
  by_contra h
  have hbad :
      (SoficGroups.boundary σ E : ℝ) < γ * (E.card : ℝ) :=
    lt_of_not_ge h
  have hER : E ⊆ R := hE.trans Finset.inter_subset_left
  have hmin := hminimum E hER hbad
  have hsize := (close_residual_inter_properties R T U hTR hclose).2.2
  omega

theorem exists_expanding_residual_finpartition
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (B : Finset V) (γ α : ℝ)
    (hα : 0 ≤ α)
    (himprove : ∀ T : Finset V, T ⊆ Finset.univ \ B →
      (SoficGroups.boundary σ T : ℝ) < γ * (T.card : ℝ) →
      ∃ U : Finset V, 3 * (U ∆ T).card < T.card ∧
        (SoficGroups.boundary σ U : ℝ) ≤ α * (U.card : ℝ))
    (R : Finset V) (hRB : R ⊆ Finset.univ \ B) :
    ∃ P : Finpartition R,
      (∀ C ∈ P.parts, ∀ E : Finset V, E ⊆ C →
        2 * E.card ≤ C.card →
          γ * (E.card : ℝ) ≤ (SoficGroups.boundary σ E : ℝ)) ∧
      (∑ C ∈ P.parts, (SoficGroups.boundary σ C : ℝ)) ≤
        (SoficGroups.boundary σ R : ℝ) +
          4 * α * (R.card : ℝ) := by
  classical
  have hmain : ∀ R : Finset V, R ⊆ Finset.univ \ B →
      ∃ P : Finpartition R,
        (∀ C ∈ P.parts, ∀ E : Finset V, E ⊆ C →
          2 * E.card ≤ C.card →
            γ * (E.card : ℝ) ≤
              (SoficGroups.boundary σ E : ℝ)) ∧
        (∑ C ∈ P.parts, (SoficGroups.boundary σ C : ℝ)) ≤
          (SoficGroups.boundary σ R : ℝ) +
            4 * α * (R.card : ℝ) := by
    intro R
    refine Finset.strongInductionOn R ?_
    intro R ih hRgood
    by_cases hR : R.Nonempty
    · by_cases hsparse : ∃ T : Finset V, T ⊆ R ∧
          (SoficGroups.boundary σ T : ℝ) < γ * (T.card : ℝ)
      · obtain ⟨T, hTR, hTsparse, hTminimum⟩ :=
          exists_minimum_sparse_residual_cut σ R γ hsparse
        obtain ⟨U, hclose, hUboundary⟩ :=
          himprove T (hTR.trans hRgood) hTsparse
        have hpiece :=
          close_residual_inter_properties R T U hTR hclose
        let C : Finset V := R ∩ U
        have hCnonempty : C.Nonempty := by
          simpa only [C] using hpiece.1
        have hCR : C ⊆ R := Finset.inter_subset_left
        have hstrict : R \ C ⊂ R :=
          Finset.sdiff_ssubset hCR hCnonempty
        have hresgood : R \ C ⊆ Finset.univ \ B :=
          Finset.Subset.trans Finset.sdiff_subset hRgood
        obtain ⟨Q, hQexpand, hQbudget⟩ :=
          ih (R \ C) hstrict hresgood
        have hdisjoint : Disjoint (R \ C) C :=
          Finset.sdiff_disjoint
        have hunion : (R \ C) ⊔ C = R := by
          change (R \ C) ∪ C = R
          exact Finset.sdiff_union_of_subset hCR
        let P : Finpartition R :=
          Q.extend hCnonempty.ne_empty hdisjoint hunion
        have hCnot : C ∉ Q.parts := by
          intro hCQ
          have hsub := Q.subset hCQ
          obtain ⟨x, hx⟩ := hCnonempty
          exact (Finset.mem_sdiff.mp (hsub hx)).2 hx
        refine ⟨P, ?_, ?_⟩
        · intro D hD E hED hhalf
          have hparts : D = C ∨ D ∈ Q.parts := by
            simpa [P, Finpartition.extend] using hD
          rcases hparts with rfl | hDQ
          · exact minimum_sparse_cut_expands_close_residual_part
              σ R T U γ hTR hTminimum hclose E
              (by simpa only [C] using hED)
              (by simpa only [C] using hhalf)
          · exact hQexpand D hDQ E hED hhalf
        · have hUcard : (U.card : ℝ) ≤
              2 * (C.card : ℝ) := by
            exact_mod_cast hpiece.2.1
          have hUcost :
              2 * (SoficGroups.boundary σ U : ℝ) ≤
                4 * α * (C.card : ℝ) := by
            have hscale := mul_le_mul_of_nonneg_left hUcard hα
            nlinarith
          have hsplit :
              (SoficGroups.boundary σ C : ℝ) +
                  (SoficGroups.boundary σ (R \ C) : ℝ) ≤
                (SoficGroups.boundary σ R : ℝ) +
                  2 * (SoficGroups.boundary σ U : ℝ) := by
            have h := boundary_inter_add_boundary_sdiff_le σ R U
            have hres : R \ C = R \ U := by
              ext x
              simp [C]
            simpa only [C, hres, Nat.cast_add, Nat.cast_mul,
              Nat.cast_ofNat] using
              (show
                ((SoficGroups.boundary σ (R ∩ U) +
                  SoficGroups.boundary σ (R \ U) : ℕ) : ℝ) ≤
                ((SoficGroups.boundary σ R +
                  2 * SoficGroups.boundary σ U : ℕ) : ℝ)
                from by exact_mod_cast h)
          have hcard :
              ((R \ C).card : ℝ) + (C.card : ℝ) =
                (R.card : ℝ) := by
            exact_mod_cast Finset.card_sdiff_add_card_eq_card hCR
          calc
            (∑ D ∈ P.parts, (SoficGroups.boundary σ D : ℝ)) =
                (SoficGroups.boundary σ C : ℝ) +
                  ∑ D ∈ Q.parts,
                    (SoficGroups.boundary σ D : ℝ) := by
                  simp [P, Finpartition.extend, hCnot]
            _ ≤ (SoficGroups.boundary σ C : ℝ) +
                  ((SoficGroups.boundary σ (R \ C) : ℝ) +
                    4 * α * ((R \ C).card : ℝ)) :=
                    add_le_add (le_refl _) hQbudget
            _ ≤ (SoficGroups.boundary σ R : ℝ) +
                  2 * (SoficGroups.boundary σ U : ℝ) +
                    4 * α * ((R \ C).card : ℝ) := by
                  linarith
            _ ≤ (SoficGroups.boundary σ R : ℝ) +
                  4 * α * (C.card : ℝ) +
                    4 * α * ((R \ C).card : ℝ) := by
                  linarith
            _ = (SoficGroups.boundary σ R : ℝ) +
                  4 * α * (R.card : ℝ) := by
                  nlinarith [hcard]
      · refine ⟨Finpartition.indiscrete hR.ne_empty, ?_, ?_⟩
        · intro C hC E hEC _
          have hCR : C = R := by
            simpa [Finpartition.indiscrete] using hC
          subst C
          by_contra h
          apply hsparse
          exact ⟨E, hEC, lt_of_not_ge h⟩
        · simp only [Finpartition.indiscrete, Finset.sum_singleton]
          have hnonneg : 0 ≤ 4 * α * (R.card : ℝ) := by
            positivity
          linarith
    · have hzero : R = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hR
      subst R
      refine ⟨Finpartition.empty (Finset V), ?_, ?_⟩
      · simp
      · simp [SoficGroups.boundary]
  exact hmain R hRB

theorem exists_expanding_clean_finpartition
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (B : Finset V) (γ α : ℝ)
    (hα : 0 ≤ α)
    (himprove : ∀ T : Finset V, T ⊆ Finset.univ \ B →
      (SoficGroups.boundary σ T : ℝ) < γ * (T.card : ℝ) →
      ∃ U : Finset V, 3 * (U ∆ T).card < T.card ∧
        (SoficGroups.boundary σ U : ℝ) ≤ α * (U.card : ℝ)) :
    ∃ P : Finpartition (Finset.univ \ B),
      (∀ C ∈ P.parts, ∀ E : Finset V, E ⊆ C →
        2 * E.card ≤ C.card →
          γ * (E.card : ℝ) ≤ (SoficGroups.boundary σ E : ℝ)) ∧
      (∑ C ∈ P.parts, (SoficGroups.boundary σ C : ℝ)) ≤
        (Fintype.card ι : ℝ) * (B.card : ℝ) +
          4 * α * ((Finset.univ \ B).card : ℝ) := by
  obtain ⟨P, hP, hbudget⟩ :=
    exists_expanding_residual_finpartition σ B γ α hα himprove
      (Finset.univ \ B) (Finset.Subset.refl _)
  refine ⟨P, hP, ?_⟩
  calc
    (∑ C ∈ P.parts, (SoficGroups.boundary σ C : ℝ)) ≤
        (SoficGroups.boundary σ (Finset.univ \ B) : ℝ) +
          4 * α * ((Finset.univ \ B).card : ℝ) := hbudget
    _ = (SoficGroups.boundary σ B : ℝ) +
          4 * α * ((Finset.univ \ B).card : ℝ) := by
            rw [boundary_complement]
    _ ≤ (Fintype.card ι : ℝ) * (B.card : ℝ) +
          4 * α * ((Finset.univ \ B).card : ℝ) := by
            have hdegree := boundary_le_degree_mul_card σ B
            have hdegreeReal :
                (SoficGroups.boundary σ B : ℝ) ≤
                  (Fintype.card ι : ℝ) * (B.card : ℝ) := by
              exact_mod_cast hdegree
            linarith

noncomputable def completeCleanFinpartition
    {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset V) (P : Finpartition (Finset.univ \ B)) :
    Finpartition (Finset.univ : Finset V) := by
  classical
  let parts : Finset (Finset V) :=
    P.parts ∪ (⊥ : Finpartition B).parts
  refine Finpartition.ofExistsUnique parts ?_ ?_ ?_
  · intro C _
    exact Finset.subset_univ C
  · intro x _
    by_cases hx : x ∈ B
    · refine ⟨{x}, ⟨?_, by simp⟩, ?_⟩
      · exact Finset.mem_union_right _
          (Finpartition.mem_bot_iff.mpr ⟨x, hx, rfl⟩)
      · intro C hC
        obtain ⟨hpart, hxC⟩ := hC
        rcases Finset.mem_union.mp hpart with hclean | hbad
        · have hxc := P.subset hclean hxC
          exact ((Finset.mem_sdiff.mp hxc).2 hx).elim
        · obtain ⟨y, _, hy⟩ := Finpartition.mem_bot_iff.mp hbad
          subst C
          simp only [Finset.mem_singleton] at hxC
          subst y
          rfl
    · have hxclean : x ∈ (Finset.univ \ B : Finset V) := by
        simp [hx]
      obtain ⟨C, ⟨hCP, hxC⟩, hunique⟩ :=
        P.existsUnique_mem hxclean
      refine ⟨C, ⟨Finset.mem_union_left _ hCP, hxC⟩, ?_⟩
      intro D hD
      obtain ⟨hpart, hxD⟩ := hD
      rcases Finset.mem_union.mp hpart with hclean | hbad
      · exact hunique D ⟨hclean, hxD⟩
      · obtain ⟨y, hyB, hy⟩ := Finpartition.mem_bot_iff.mp hbad
        subst D
        simp only [Finset.mem_singleton] at hxD
        exact (hx (hxD.symm ▸ hyB)).elim
  · intro hempty
    rcases Finset.mem_union.mp hempty with hclean | hbad
    · exact P.empty_notMem_parts hclean
    · obtain ⟨x, _, hx⟩ := Finpartition.mem_bot_iff.mp hbad
      simp at hx

@[simp]
theorem completeCleanFinpartition_parts
    {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset V) (P : Finpartition (Finset.univ \ B)) :
    (completeCleanFinpartition B P).parts =
      P.parts ∪ (⊥ : Finpartition B).parts := by
  rfl

theorem disjoint_clean_parts_singleton_bad_parts
    {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset V) (P : Finpartition (Finset.univ \ B)) :
    Disjoint P.parts (⊥ : Finpartition B).parts := by
  apply Finset.disjoint_left.mpr
  intro C hCP hCB
  obtain ⟨x, hxB, hxC⟩ := Finpartition.mem_bot_iff.mp hCB
  subst C
  have hxclean := P.subset hCP (Finset.mem_singleton_self x)
  exact (Finset.mem_sdiff.mp hxclean).2 hxB

theorem sum_singleton_bad_boundary_le
    {V ι : Type*} [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (B : Finset V) :
    (∑ C ∈ (⊥ : Finpartition B).parts,
      (SoficGroups.boundary σ C : ℝ)) ≤
        (Fintype.card ι : ℝ) * (B.card : ℝ) := by
  classical
  calc
    (∑ C ∈ (⊥ : Finpartition B).parts,
      (SoficGroups.boundary σ C : ℝ)) =
        ∑ x ∈ B, (SoficGroups.boundary σ {x} : ℝ) := by
          simp [Finpartition.parts_bot]
    _ ≤ ∑ _x ∈ B, (Fintype.card ι : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          have h := boundary_le_degree_mul_card σ ({x} : Finset V)
          have h' :
              SoficGroups.boundary σ ({x} : Finset V) ≤
                Fintype.card ι := by
            simpa only [Finset.card_singleton, mul_one] using h
          exact_mod_cast h'
    _ = (Fintype.card ι : ℝ) * (B.card : ℝ) := by
          simp [mul_comm]

theorem completeCleanFinpartition_half_expansion
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (B : Finset V)
    (P : Finpartition (Finset.univ \ B)) (γ : ℝ)
    (hexpand : ∀ C ∈ P.parts, ∀ E : Finset V, E ⊆ C →
      2 * E.card ≤ C.card →
        γ * (E.card : ℝ) ≤ (SoficGroups.boundary σ E : ℝ)) :
    ∀ C ∈ (completeCleanFinpartition B P).parts,
      ∀ E : Finset V, E ⊆ C →
        2 * E.card ≤ C.card →
          γ * (E.card : ℝ) ≤ (SoficGroups.boundary σ E : ℝ) := by
  classical
  intro C hC E hEC hhalf
  rw [completeCleanFinpartition_parts] at hC
  rcases Finset.mem_union.mp hC with hclean | hbad
  · exact hexpand C hclean E hEC hhalf
  · obtain ⟨x, _, hx⟩ := Finpartition.mem_bot_iff.mp hbad
    subst C
    have hE : E = ∅ := by
      apply Finset.card_eq_zero.mp
      simp only [Finset.card_singleton] at hhalf
      omega
    subst E
    simp [SoficGroups.boundary]

theorem exists_expanding_full_finpartition
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (B : Finset V) (γ α : ℝ)
    (hα : 0 ≤ α)
    (himprove : ∀ T : Finset V, T ⊆ Finset.univ \ B →
      (SoficGroups.boundary σ T : ℝ) < γ * (T.card : ℝ) →
      ∃ U : Finset V, 3 * (U ∆ T).card < T.card ∧
        (SoficGroups.boundary σ U : ℝ) ≤ α * (U.card : ℝ)) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      (∀ C ∈ P.parts, ∀ E : Finset V, E ⊆ C →
        2 * E.card ≤ C.card →
          γ * (E.card : ℝ) ≤ (SoficGroups.boundary σ E : ℝ)) ∧
      (∑ C ∈ P.parts, (SoficGroups.boundary σ C : ℝ)) ≤
        2 * (Fintype.card ι : ℝ) * (B.card : ℝ) +
          4 * α * (Fintype.card V : ℝ) := by
  classical
  obtain ⟨Q, hQexpand, hQbudget⟩ :=
    exists_expanding_clean_finpartition σ B γ α hα himprove
  let P : Finpartition (Finset.univ : Finset V) :=
    completeCleanFinpartition B Q
  refine ⟨P, ?_, ?_⟩
  · exact completeCleanFinpartition_half_expansion
      σ B Q γ hQexpand
  · have hbad := sum_singleton_bad_boundary_le σ B
    have hdisjoint :=
      disjoint_clean_parts_singleton_bad_parts B Q
    have hclean :
        ((Finset.univ \ B).card : ℝ) ≤
          (Fintype.card V : ℝ) := by
      exact_mod_cast
        (Finset.card_le_card
          (Finset.sdiff_subset :
            Finset.univ \ B ⊆ (Finset.univ : Finset V)))
    have hscaled := mul_le_mul_of_nonneg_left hclean
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hα)
    calc
      (∑ C ∈ P.parts, (SoficGroups.boundary σ C : ℝ)) =
          (∑ C ∈ Q.parts, (SoficGroups.boundary σ C : ℝ)) +
            (∑ C ∈ (⊥ : Finpartition B).parts,
              (SoficGroups.boundary σ C : ℝ)) := by
                change
                  (∑ C ∈ (completeCleanFinpartition B Q).parts,
                    (SoficGroups.boundary σ C : ℝ)) = _
                rw [completeCleanFinpartition_parts,
                  Finset.sum_union hdisjoint]
      _ ≤ ((Fintype.card ι : ℝ) * (B.card : ℝ) +
            4 * α * ((Finset.univ \ B).card : ℝ)) +
          (Fintype.card ι : ℝ) * (B.card : ℝ) :=
            add_le_add hQbudget hbad
      _ ≤ 2 * (Fintype.card ι : ℝ) * (B.card : ℝ) +
          4 * α * (Fintype.card V : ℝ) := by
            nlinarith

theorem exists_expanding_full_finpartition_sequence
    (ι : Type*) [Fintype ι]
    (V : ℕ → Type*)
    [∀ n, Fintype (V n)]
    [∀ n, Nonempty (V n)]
    [∀ n, DecidableEq (V n)]
    (σ : (n : ℕ) → ι → Equiv.Perm (V n))
    (B : (n : ℕ) → Finset (V n))
    (γ : ℝ) (hγ : 0 < γ)
    (α : ℕ → ℝ)
    (hα : ∀ n, 0 ≤ α n)
    (hαzero : Tendsto α atTop (nhds 0))
    (hbad : Tendsto
      (fun n => ((B n).card : ℝ) / Fintype.card (V n))
      atTop (nhds 0))
    (himprove : ∀ n (T : Finset (V n)),
      T ⊆ Finset.univ \ B n →
      (SoficGroups.boundary (σ n) T : ℝ) <
        γ * (T.card : ℝ) →
      ∃ U : Finset (V n), 3 * (U ∆ T).card < T.card ∧
        (SoficGroups.boundary (σ n) U : ℝ) ≤
          α n * (U.card : ℝ)) :
    ∃ P : (n : ℕ) → Finpartition (Finset.univ : Finset (V n)),
      0 < γ ∧
      (∀ n, ∀ C ∈ (P n).parts, ∀ E : Finset (V n), E ⊆ C →
        2 * E.card ≤ C.card →
          γ * (E.card : ℝ) ≤
            (SoficGroups.boundary (σ n) E : ℝ)) ∧
      Tendsto
        (fun n =>
          (∑ C ∈ (P n).parts,
            (SoficGroups.boundary (σ n) C : ℝ)) /
              Fintype.card (V n))
        atTop (nhds 0) := by
  classical
  have hchoose (n : ℕ) :=
    exists_expanding_full_finpartition
      (σ n) (B n) γ (α n) (hα n) (himprove n)
  let P : (n : ℕ) → Finpartition (Finset.univ : Finset (V n)) :=
    fun n => (hchoose n).choose
  have hexpand (n : ℕ) :
      ∀ C ∈ (P n).parts, ∀ E : Finset (V n), E ⊆ C →
        2 * E.card ≤ C.card →
          γ * (E.card : ℝ) ≤
            (SoficGroups.boundary (σ n) E : ℝ) :=
    (hchoose n).choose_spec.1
  have hbudget (n : ℕ) :
      (∑ C ∈ (P n).parts,
        (SoficGroups.boundary (σ n) C : ℝ)) ≤
        2 * (Fintype.card ι : ℝ) * ((B n).card : ℝ) +
          4 * α n * (Fintype.card (V n) : ℝ) :=
    (hchoose n).choose_spec.2
  have hpositive (n : ℕ) :
      (0 : ℝ) < Fintype.card (V n) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hupper (n : ℕ) :
      (∑ C ∈ (P n).parts,
        (SoficGroups.boundary (σ n) C : ℝ)) /
          Fintype.card (V n) ≤
        (2 * (Fintype.card ι : ℝ)) *
          (((B n).card : ℝ) / Fintype.card (V n)) +
            4 * α n := by
    calc
      (∑ C ∈ (P n).parts,
        (SoficGroups.boundary (σ n) C : ℝ)) /
          Fintype.card (V n) ≤
        (2 * (Fintype.card ι : ℝ) * ((B n).card : ℝ) +
          4 * α n * (Fintype.card (V n) : ℝ)) /
            Fintype.card (V n) :=
              div_le_div_of_nonneg_right (hbudget n)
                (hpositive n).le
      _ = (2 * (Fintype.card ι : ℝ)) *
            (((B n).card : ℝ) / Fintype.card (V n)) +
          4 * α n := by
            field_simp [(hpositive n).ne']
  have hlimit : Tendsto
      (fun n =>
        (2 * (Fintype.card ι : ℝ)) *
          (((B n).card : ℝ) / Fintype.card (V n)) +
            4 * α n)
      atTop (nhds 0) := by
    simpa using
      (hbad.const_mul (2 * (Fintype.card ι : ℝ))).add
        (hαzero.const_mul 4)
  refine ⟨P, hγ, hexpand, ?_⟩
  exact squeeze_zero
    (fun n => div_nonneg
      (Finset.sum_nonneg fun C _ => Nat.cast_nonneg _)
      (hpositive n).le)
    hupper hlimit

end KunResidualExpanderDecomposition

namespace KunDiagonalGoodRootGraphLoss

open scoped BigOperators symmDiff

def goodPermutationGraph {V : Type*} [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (B : Finset V) : Finset (V × V) :=
  (SoficGroups.permutationGraph p).filter
    (fun z => z.1 ∉ B ∧ z.2 ∉ B)

theorem goodPermutationGraph_subset {V : Type*}
    [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (B : Finset V) :
    goodPermutationGraph p B ⊆ SoficGroups.permutationGraph p :=
  Finset.filter_subset _ _

theorem card_filter_permutationGraph_fst_mem {V : Type*}
    [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (B : Finset V) :
    ((SoficGroups.permutationGraph p).filter
      fun z => z.1 ∈ B).card = B.card := by
  classical
  apply Finset.card_bij (fun z _ => z.1)
  · intro z hz
    exact (Finset.mem_filter.mp hz).2
  · intro z hz w hw hfirst
    have hzgraph := (Finset.mem_filter.mp hz).1
    have hwgraph := (Finset.mem_filter.mp hw).1
    have hzsecond :=
      (SoficGroups.mem_permutationGraph p z.1 z.2).mp hzgraph
    have hwsecond :=
      (SoficGroups.mem_permutationGraph p w.1 w.2).mp hwgraph
    apply Prod.ext hfirst
    simpa [hzsecond, hwsecond] using congrArg p hfirst
  · intro x hx
    refine ⟨(x, p x), ?_, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨(SoficGroups.mem_permutationGraph p x (p x)).mpr rfl, hx⟩

theorem card_filter_permutationGraph_snd_mem {V : Type*}
    [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (B : Finset V) :
    ((SoficGroups.permutationGraph p).filter
      fun z => z.2 ∈ B).card = B.card := by
  classical
  apply Finset.card_bij (fun z _ => z.2)
  · intro z hz
    exact (Finset.mem_filter.mp hz).2
  · intro z hz w hw hsecond
    have hzgraph := (Finset.mem_filter.mp hz).1
    have hwgraph := (Finset.mem_filter.mp hw).1
    have hzsecond :=
      (SoficGroups.mem_permutationGraph p z.1 z.2).mp hzgraph
    have hwsecond :=
      (SoficGroups.mem_permutationGraph p w.1 w.2).mp hwgraph
    apply Prod.ext
    · apply p.injective
      simpa [hzsecond, hwsecond] using hsecond
    · exact hsecond
  · intro y hy
    refine ⟨(p.symm y, y), ?_, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, hy⟩
    apply (SoficGroups.mem_permutationGraph p (p.symm y) y).mpr
    simp

theorem permutationGraph_sdiff_goodPermutationGraph_subset {V : Type*}
    [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (B : Finset V) :
    SoficGroups.permutationGraph p \ goodPermutationGraph p B ⊆
      ((SoficGroups.permutationGraph p).filter fun z => z.1 ∈ B) ∪
        ((SoficGroups.permutationGraph p).filter fun z => z.2 ∈ B) := by
  intro z hz
  obtain ⟨hzgraph, hzgood⟩ := Finset.mem_sdiff.mp hz
  by_cases hfirst : z.1 ∈ B
  · exact Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hzgraph, hfirst⟩)
  · have hsecond : z.2 ∈ B := by
      by_contra h
      apply hzgood
      exact Finset.mem_filter.mpr ⟨hzgraph, hfirst, h⟩
    exact Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hzgraph, hsecond⟩)

theorem card_permutationGraph_sdiff_goodPermutationGraph_le {V : Type*}
    [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (B : Finset V) :
    (SoficGroups.permutationGraph p \ goodPermutationGraph p B).card ≤
      2 * B.card := by
  calc
    (SoficGroups.permutationGraph p \ goodPermutationGraph p B).card ≤
        (((SoficGroups.permutationGraph p).filter fun z => z.1 ∈ B) ∪
          ((SoficGroups.permutationGraph p).filter
            fun z => z.2 ∈ B)).card :=
      Finset.card_le_card
        (permutationGraph_sdiff_goodPermutationGraph_subset p B)
    _ ≤ ((SoficGroups.permutationGraph p).filter
          fun z => z.1 ∈ B).card +
        ((SoficGroups.permutationGraph p).filter
          fun z => z.2 ∈ B).card := Finset.card_union_le _ _
    _ = 2 * B.card := by
      rw [card_filter_permutationGraph_fst_mem,
        card_filter_permutationGraph_snd_mem]
      omega

theorem card_goodPermutationGraph_add_graph_loss {V : Type*}
    [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (B : Finset V) :
    (SoficGroups.permutationGraph p \ goodPermutationGraph p B).card +
        (goodPermutationGraph p B).card = Fintype.card V := by
  calc
    (SoficGroups.permutationGraph p \ goodPermutationGraph p B).card +
        (goodPermutationGraph p B).card =
        (SoficGroups.permutationGraph p).card :=
      Finset.card_sdiff_add_card_eq_card
        (goodPermutationGraph_subset p B)
    _ = Fintype.card V :=
      SoficGroups.KunThomFiberCoarea.permutationGraph_card p

theorem card_goodPermutationGraph_ge_card_sub_twice_bad {V : Type*}
    [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (B : Finset V) :
    (Fintype.card V : ℝ) - 2 * (B.card : ℝ) ≤
      ((goodPermutationGraph p B).card : ℝ) := by
  have hloss :
      (((SoficGroups.permutationGraph p \
        goodPermutationGraph p B).card : ℕ) : ℝ) ≤
          2 * (B.card : ℝ) := by
    exact_mod_cast card_permutationGraph_sdiff_goodPermutationGraph_le p B
  have htotal :
      (((SoficGroups.permutationGraph p \
        goodPermutationGraph p B).card : ℕ) : ℝ) +
          ((goodPermutationGraph p B).card : ℝ) =
        (Fintype.card V : ℝ) := by
    exact_mod_cast card_goodPermutationGraph_add_graph_loss p B
  linarith

theorem boundary_goodPermutationGraph_le_commutationDefect_add {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (p : Equiv.Perm V) (B : Finset V) :
    SoficGroups.boundary
        (fun i => (σ i).prodCongr (σ i)) (goodPermutationGraph p B) ≤
      SoficGroups.permutationCommutationDefect σ p +
        2 * Fintype.card ι * B.card := by
  have hboundary :=
    SoficGroups.KunThomFiberCoarea.boundary_le_boundary_add_sdiff
      (fun i => (σ i).prodCongr (σ i))
      (goodPermutationGraph p B) (SoficGroups.permutationGraph p)
  rw [SoficGroups.boundary_permutationGraph_eq_commutationDefect,
    Finset.sdiff_eq_empty_iff_subset.mpr
      (goodPermutationGraph_subset p B),
    Finset.card_empty, zero_add] at hboundary
  calc
    SoficGroups.boundary
        (fun i => (σ i).prodCongr (σ i)) (goodPermutationGraph p B) ≤
      SoficGroups.permutationCommutationDefect σ p +
        Fintype.card ι *
          (SoficGroups.permutationGraph p \
            goodPermutationGraph p B).card := hboundary
    _ ≤ SoficGroups.permutationCommutationDefect σ p +
        Fintype.card ι * (2 * B.card) := by
      gcongr
      exact card_permutationGraph_sdiff_goodPermutationGraph_le p B
    _ = SoficGroups.permutationCommutationDefect σ p +
        2 * Fintype.card ι * B.card := by
      ring

end KunDiagonalGoodRootGraphLoss

namespace KunCompletedPrunedComponent

open scoped BigOperators

theorem hasAlmostCentralizerImprovement_zero
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) :
    SoficGroups.HasAlmostCentralizerImprovement σ 0 := by
  refine ⟨fun p hp => ⟨p, ?_, ?_⟩⟩
  · simpa using hp
  · simp

theorem boundary_complement
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (A : Finset V) :
    SoficGroups.boundary σ (Finset.univ \ A) =
      SoficGroups.boundary σ A := by
  classical
  unfold SoficGroups.boundary
  apply Finset.sum_congr rfl
  intro i _
  calc
    ((Finset.univ \ A).filter
        (fun x => σ i x ∉ Finset.univ \ A)).card =
        (Finset.univ.filter
          (fun x => x ∉ A ∧ σ i x ∈ A)).card := by
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      grind
    _ = (A.filter fun x => σ i x ∉ A).card :=
      SoficGroups.KunThomFiberCoarea.card_entering_eq_card_exiting
        (σ i) A

end KunCompletedPrunedComponent

namespace MatchedComponentCompletion

open scoped BigOperators

end MatchedComponentCompletion

namespace MatchedComponentExitBudget

open Filter Topology
open scoped BigOperators

end MatchedComponentExitBudget

namespace KunRealComplexMarkovBridge

open scoped BigOperators ComplexOrder InnerProductSpace Topology

def realMarkov {ι V : Type*} [Fintype ι]
    (p : ι → Equiv.Perm V) (f : V → ℝ) (x : V) : ℝ :=
  (∑ i, f ((p i).symm x)) / (Fintype.card ι : ℝ)

def permutationUnitary {V : Type*} [Fintype V] (p : Equiv.Perm V) :
    EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ p

def indicatorVector {V : Type*}
    (f : V → ℝ) : EuclideanSpace ℂ V :=
  WithLp.toLp 2 fun x => (f x : ℂ)

@[simp]
theorem indicatorVector_apply {V : Type*}
    (f : V → ℝ) (x : V) :
    indicatorVector f x = (f x : ℂ) := rfl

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

theorem indicatorVector_realMarkov
    {ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ) :
    indicatorVector (realMarkov p f) =
      permutationMarkov p (indicatorVector f) := by
  ext x
  rw [indicatorVector_apply, permutationMarkov_apply]
  simp only [indicatorVector_apply]
  change (((∑ i, f ((p i).symm x)) /
    (Fintype.card ι : ℝ) : ℝ) : ℂ) =
      (∑ i, (f ((p i).symm x) : ℂ)) / (Fintype.card ι : ℂ)
  norm_cast

theorem indicatorVector_iterate_realMarkov
    {ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ) (k : ℕ) :
    indicatorVector (((realMarkov p)^[k]) f) =
      ((permutationMarkov p)^[k]) (indicatorVector f) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        indicatorVector_realMarkov, ih]

theorem norm_indicatorVector_sub_sq
    {V : Type*} [Fintype V] (f g : V → ℝ) :
    ‖indicatorVector f - indicatorVector g‖ ^ 2 =
      ∑ x, (f x - g x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro x _
  change ‖(f x : ℂ) - (g x : ℂ)‖ ^ 2 = (f x - g x) ^ 2
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem norm_permutationMarkov_indicator_sub_sq
    {ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ) :
    ‖permutationMarkov p (indicatorVector f) - indicatorVector f‖ ^ 2 =
      ∑ x, (realMarkov p f x - f x) ^ 2 := by
  rw [← indicatorVector_realMarkov, norm_indicatorVector_sub_sq]

theorem norm_iterate_permutationMarkov_indicator_sub_sq
    {ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ) (k : ℕ) :
    ‖((permutationMarkov p)^[k]) (indicatorVector f) -
        indicatorVector f‖ ^ 2 =
      ∑ x, ((((realMarkov p)^[k]) f) x - f x) ^ 2 := by
  rw [← indicatorVector_iterate_realMarkov,
    norm_indicatorVector_sub_sq]

theorem norm_iterate_permutationMarkov_indicator_sub_iterate_sq
    {ι V : Type*} [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ) (k : ℕ) :
    ‖((permutationMarkov p)^[k + 1]) (indicatorVector f) -
        ((permutationMarkov p)^[k]) (indicatorVector f)‖ ^ 2 =
      ∑ x, ((((realMarkov p)^[k + 1]) f) x -
        (((realMarkov p)^[k]) f) x) ^ 2 := by
  rw [← indicatorVector_iterate_realMarkov,
    ← indicatorVector_iterate_realMarkov,
    norm_indicatorVector_sub_sq]

end KunRealComplexMarkovBridge

namespace KunRootedWordPower

section

open Filter Topology
open SoficGroups.KunRootedIndicatorCrossing
open SoficGroups.KunThomInvariantOrthogonal
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Pointwise

universe u v

theorem RootedIndicatorMarkovModel.IsRootedAtRadius.mono
    {G ι : Type u} [Group G]
    {X : RootedIndicatorMarkovModel G ι}
    {w : G → List ι} {r R : ℕ}
    (h : X.IsRootedAtRadius w R) (hr : r ≤ R) :
    X.IsRootedAtRadius w r :=
  ⟨fun a g hword => h.out a g (hword.trans hr)⟩

theorem exists_rooted_word_radius_all_markov_iterate_contractions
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
      ∀ j ≤ k,
        ‖((permutationMarkov X.generator)^[j + 1])
              (indicatorVector X.indicator) -
            ((permutationMarkov X.generator)^[j])
              (indicatorVector X.indicator)‖ ≤
          (kazhdanMarkovContractionFactor P S ^ j + ε) *
            ‖permutationMarkov X.generator
                (indicatorVector X.indicator) -
              indicatorVector X.indicator‖ := by
  classical
  have hexists : ∀ j : ℕ, ∃ r : ℕ,
      ∀ X : RootedIndicatorMarkovModel G ↥S,
        X.IsGenerated (fun i : ↥S => (i : G)) w →
        X.IsRootedAtRadius w r →
        ‖((permutationMarkov X.generator)^[j + 1])
              (indicatorVector X.indicator) -
            ((permutationMarkov X.generator)^[j])
              (indicatorVector X.indicator)‖ ≤
          (kazhdanMarkovContractionFactor P S ^ j + ε) *
            ‖permutationMarkov X.generator
                (indicatorVector X.indicator) -
              indicatorVector X.indicator‖ :=
    fun j => exists_rooted_word_radius_markov_iterate_contraction
      P S honeS hcover hsymmetric w j ε hε
  choose r hr using hexists
  let R := ∑ j ∈ Finset.range (k + 1), r j
  refine ⟨R, ?_⟩
  intro X hgenerated hroot j hj
  have hjmem : j ∈ Finset.range (k + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj)
  have hrj : r j ≤ R := by
    exact Finset.single_le_sum
      (f := r) (fun i _ => Nat.zero_le _) hjmem
  exact hr j X hgenerated (hroot.mono hrj)

theorem norm_iterate_sub_le_sum_successive
    {E : Type*} [NormedAddCommGroup E]
    (F : E → E) (x : E) (k : ℕ) :
    ‖(F^[k]) x - x‖ ≤
      ∑ j ∈ Finset.range k,
        ‖(F^[j + 1]) x - (F^[j]) x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      calc
        ‖(F^[k + 1]) x - x‖ =
            ‖((F^[k]) x - x) +
              ((F^[k + 1]) x - (F^[k]) x)‖ := by
              congr 1
              abel
        _ ≤ ‖(F^[k]) x - x‖ +
              ‖(F^[k + 1]) x - (F^[k]) x‖ :=
          norm_add_le _ _
        _ ≤ (∑ j ∈ Finset.range k,
              ‖(F^[j + 1]) x - (F^[j]) x‖) +
              ‖(F^[k + 1]) x - (F^[k]) x‖ :=
          add_le_add ih (le_refl _)

theorem sum_geometric_budget_le
    (q : ℝ) (hqzero : 0 ≤ q) (hqone : q < 1) (k : ℕ) :
    (∑ j ∈ Finset.range k,
      (q ^ j +
        (((k + 1 : ℕ) : ℝ) * (1 - q))⁻¹)) ≤
      2 / (1 - q) := by
  have hgap : 0 < 1 - q := sub_pos.mpr hqone
  have hkpos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hgeom :
      (∑ j ∈ Finset.range k, q ^ j) ≤ (1 - q)⁻¹ := by
    simpa using
      (geom_sum_Ico_le_of_lt_one (m := 0) (n := k)
        hqzero hqone)
  have hratio :
      (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hkpos).2
    rw [one_mul]
    exact_mod_cast Nat.le_succ k
  have hnoise :
      (k : ℝ) *
        (((k + 1 : ℕ) : ℝ) * (1 - q))⁻¹ ≤
        (1 - q)⁻¹ := by
    calc
      (k : ℝ) *
          (((k + 1 : ℕ) : ℝ) * (1 - q))⁻¹ =
        ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) *
          (1 - q)⁻¹ := by
            field_simp
      _ ≤ 1 * (1 - q)⁻¹ :=
        mul_le_mul_of_nonneg_right hratio
          (inv_nonneg.mpr hgap.le)
      _ = (1 - q)⁻¹ := one_mul _
  calc
    (∑ j ∈ Finset.range k,
      (q ^ j + (((k + 1 : ℕ) : ℝ) * (1 - q))⁻¹)) =
        (∑ j ∈ Finset.range k, q ^ j) +
          (k : ℝ) *
            (((k + 1 : ℕ) : ℝ) * (1 - q))⁻¹ := by
              rw [Finset.sum_add_distrib]
              simp
    _ ≤ (1 - q)⁻¹ + (1 - q)⁻¹ :=
      add_le_add hgeom hnoise
    _ = 2 / (1 - q) := by ring

theorem exists_rooted_word_radius_geometric_markov_displacement
    {G : Type u} [Group G]
    (P : SoficGroups.KazhdanPair.{u, u} G)
    (S : Finset G) (honeS : 1 ∈ S)
    (hcover : P.generators ⊆ S)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (w : G → List ↥S)
    (k : ℕ) :
    ∃ r : ℕ, ∀ X : RootedIndicatorMarkovModel G ↥S,
      X.IsGenerated (fun i : ↥S => (i : G)) w →
      X.IsRootedAtRadius w r →
      ‖((permutationMarkov X.generator)^[k])
          (indicatorVector X.indicator) -
        indicatorVector X.indicator‖ ≤
      (2 / (1 - kazhdanMarkovContractionFactor P S)) *
        ‖permutationMarkov X.generator
            (indicatorVector X.indicator) -
          indicatorVector X.indicator‖ := by
  let q := kazhdanMarkovContractionFactor P S
  have hqzero : 0 ≤ q :=
    kazhdanMarkovContractionFactor_nonneg P S
  have hqone : q < 1 :=
    kazhdanMarkovContractionFactor_lt_one P S ⟨1, honeS⟩
  let ε : ℝ := (((k + 1 : ℕ) : ℝ) * (1 - q))⁻¹
  have hε : 0 < ε :=
    inv_pos.mpr (mul_pos (by positivity) (sub_pos.mpr hqone))
  obtain ⟨r, hr⟩ :=
    exists_rooted_word_radius_all_markov_iterate_contractions
      P S honeS hcover hsymmetric w k ε hε
  refine ⟨r, ?_⟩
  intro X hgenerated hroot
  let d : ℝ :=
    ‖permutationMarkov X.generator
        (indicatorVector X.indicator) -
      indicatorVector X.indicator‖
  have hsteps : ∀ j ∈ Finset.range k,
      ‖((permutationMarkov X.generator)^[j + 1])
          (indicatorVector X.indicator) -
        ((permutationMarkov X.generator)^[j])
          (indicatorVector X.indicator)‖ ≤
        (q ^ j + ε) * d := by
    intro j hj
    exact hr X hgenerated hroot j
      (Nat.le_of_lt (Finset.mem_range.mp hj))
  calc
    ‖((permutationMarkov X.generator)^[k])
        (indicatorVector X.indicator) -
      indicatorVector X.indicator‖ ≤
        ∑ j ∈ Finset.range k,
          ‖((permutationMarkov X.generator)^[j + 1])
              (indicatorVector X.indicator) -
            ((permutationMarkov X.generator)^[j])
              (indicatorVector X.indicator)‖ :=
      norm_iterate_sub_le_sum_successive
        (permutationMarkov X.generator)
        (indicatorVector X.indicator) k
    _ ≤ ∑ j ∈ Finset.range k, (q ^ j + ε) * d :=
      Finset.sum_le_sum hsteps
    _ = (∑ j ∈ Finset.range k, (q ^ j + ε)) * d := by
      rw [Finset.sum_mul]
    _ ≤ (2 / (1 - q)) * d :=
      mul_le_mul_of_nonneg_right
        (sum_geometric_budget_le q hqzero hqone k)
        (norm_nonneg _)
    _ = (2 / (1 - kazhdanMarkovContractionFactor P S)) *
        ‖permutationMarkov X.generator
            (indicatorVector X.indicator) -
          indicatorVector X.indicator‖ := by
      rfl

end

section

open Filter Topology
open SoficGroups.KunRootedIndicatorCrossing
open SoficGroups.KunThomInvariantOrthogonal
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Pointwise

universe u

theorem rooted_realMarkov_eq_mass_realPermutationMarkov
    {ι V : Type*} [Fintype ι]
    (p : ι → Equiv.Perm V) :
    SoficGroups.KunRealComplexMarkovBridge.realMarkov p =
      SoficGroups.KunFinitePermutationMarkovMass.realPermutationMarkov p := by
  funext f x
  simp [SoficGroups.KunRealComplexMarkovBridge.realMarkov,
    SoficGroups.KunFinitePermutationMarkovMass.realPermutationMarkov,
    div_eq_mul_inv, mul_comm]

theorem rooted_markov_real_iterate_sq_error
    {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    (p : ι → Equiv.Perm V) (T : Finset V) (k : ℕ) :
    ‖((permutationMarkov p)^[k])
        (indicatorVector
          (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T)) -
        indicatorVector
          (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T)‖ ^ 2 =
      ∑ x : V,
        ((((SoficGroups.KunFinitePermutationMarkovMass.realPermutationMarkov p)^[k])
            (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T)) x -
          if x ∈ T then (1 : ℝ) else 0) ^ 2 := by
  have h :=
    SoficGroups.KunRealComplexMarkovBridge.norm_iterate_permutationMarkov_indicator_sub_sq
      p (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T) k
  have hcomplex :
      SoficGroups.KunRealComplexMarkovBridge.permutationMarkov p =
        SoficGroups.KunRootedIndicatorCrossing.permutationMarkov p := rfl
  have hvector :
      SoficGroups.KunRealComplexMarkovBridge.indicatorVector
          (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T) =
        SoficGroups.KunRootedIndicatorCrossing.indicatorVector
          (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T) := rfl
  rw [rooted_realMarkov_eq_mass_realPermutationMarkov] at h
  rw [hcomplex, hvector] at h
  simpa [SoficGroups.KunFinitePermutationMarkovMass.realIndicator] using h

theorem rooted_indicator_defect_sq_le_boundary
    {ι V : Type*} [Fintype ι] [Nonempty ι]
    [Fintype V] [DecidableEq V]
    (p : ι → Equiv.Perm V) (T : Finset V) :
    ‖permutationMarkov p
        (indicatorVector
          (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T)) -
        indicatorVector
          (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T)‖ ^ 2 ≤
      2 * (SoficGroups.boundary p T : ℝ) /
        (Fintype.card ι : ℝ) := by
  have hcomplex :
      SoficGroups.KunRealComplexMarkovBridge.permutationMarkov p =
        SoficGroups.KunRootedIndicatorCrossing.permutationMarkov p := rfl
  have hvector :
      SoficGroups.KunRealComplexMarkovBridge.indicatorVector
          (SoficGroups.KunDirectedIndicatorJensen.realIndicator T) =
        SoficGroups.KunRootedIndicatorCrossing.indicatorVector
          (SoficGroups.KunDirectedIndicatorJensen.realIndicator T) := rfl
  have hreal :
      SoficGroups.KunRealComplexMarkovBridge.realMarkov p
          (SoficGroups.KunDirectedIndicatorJensen.realIndicator T) =
        SoficGroups.KunDirectedIndicatorJensen.realPermutationMarkov p
          (SoficGroups.KunDirectedIndicatorJensen.realIndicator T) := rfl
  have henergy :=
    SoficGroups.KunRealComplexMarkovBridge.norm_permutationMarkov_indicator_sub_sq
      p (SoficGroups.KunDirectedIndicatorJensen.realIndicator T)
  rw [hcomplex, hvector, hreal] at henergy
  have hindicator :
      SoficGroups.KunFinitePermutationMarkovMass.realIndicator T =
        SoficGroups.KunDirectedIndicatorJensen.realIndicator T := by
    funext x
    simp [SoficGroups.KunFinitePermutationMarkovMass.realIndicator,
      SoficGroups.KunDirectedIndicatorJensen.realIndicator]
  rw [hindicator]
  calc
    ‖permutationMarkov p
        (indicatorVector
          (SoficGroups.KunDirectedIndicatorJensen.realIndicator T)) -
        indicatorVector
          (SoficGroups.KunDirectedIndicatorJensen.realIndicator T)‖ ^ 2 =
      ∑ x,
        (SoficGroups.KunDirectedIndicatorJensen.realPermutationMarkov p
          (SoficGroups.KunDirectedIndicatorJensen.realIndicator T) x -
            SoficGroups.KunDirectedIndicatorJensen.realIndicator T x) ^ 2 := by
          exact henergy
    _ ≤ 2 * (SoficGroups.boundary p T : ℝ) /
        (Fintype.card ι : ℝ) :=
      SoficGroups.KunDirectedIndicatorJensen.realPermutationMarkov_indicator_defect_sq_le_boundary
        p T

end

end KunRootedWordPower

namespace KunActualRootedModelBridge

open SoficGroups.KunActualSoficRootRadius
open SoficGroups.KunRootedIndicatorCrossing
open SoficGroups.KunRootedWordPower
open SoficGroups.KunThomInvariantOrthogonal
open scoped BigOperators

universe u

def sourceFiniteIndicator
    {V : Type*} [DecidableEq V] (T : Finset V) (x : V) : ℝ :=
  if x ∈ T then 1 else 0

def sourceRootedIndicatorMarkovModel
    {G : Type} [Group G] [DecidableEq G]
    (A : SoficGroups.SoficApproximation G)
    (S : Finset G)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (hgenerates : Subgroup.closure (S : Set G) = ⊤)
    (n : ℕ) (T : Finset (Fin (A.model n).size)) :
    RootedIndicatorMarkovModel G ↥S where
  carrier := Fin (A.model n).size
  fintype := inferInstance
  generator i := (A.model n).action (i : G)
  indicator := sourceFiniteIndicator T
  evaluation :=
    chosenWordEvaluation A (fun i : ↥S => (i : G))
      (symmetricGeneratorWord S hsymmetric hgenerates) n

theorem sourceRootedIndicatorMarkovModel_isGenerated
    {G : Type} [Group G] [DecidableEq G]
    (A : SoficGroups.SoficApproximation G)
    (S : Finset G)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (hgenerates : Subgroup.closure (S : Set G) = ⊤)
    (n : ℕ) (T : Finset (Fin (A.model n).size)) :
    (sourceRootedIndicatorMarkovModel
      A S hsymmetric hgenerates n T).IsGenerated
        (fun i : ↥S => (i : G))
        (symmetricGeneratorWord S hsymmetric hgenerates) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    change sourceFiniteIndicator T x = 0 ∨
      sourceFiniteIndicator T x = 1
    by_cases hx : x ∈ T
    · right
      unfold sourceFiniteIndicator
      split
      · rfl
      · rename_i hnot
        exact (hnot hx).elim
    · left
      unfold sourceFiniteIndicator
      split
      · rename_i hmem
        exact (hx hmem).elim
      · rfl
  · intro g
    rfl
  · exact chosen_symmetric_wordEvaluation_one
      A S hsymmetric hgenerates n
  · intro i
    exact chosen_symmetric_wordEvaluation_generator
      A S hsymmetric hgenerates n i

theorem sourceRootedIndicatorMarkovModel_isRootedAtRadius
    {G : Type} [Group G] [DecidableEq G]
    (A : SoficGroups.SoficApproximation G)
    (S : Finset G) (hone : 1 ∈ S)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (hgenerates : Subgroup.closure (S : Set G) = ⊤)
    (n r : ℕ) (T : Finset (Fin (A.model n).size))
    (hgood : Disjoint T
      (chosenCayleyRadiusBad A S
        (symmetricGeneratorWord S hsymmetric hgenerates) n r)) :
    (sourceRootedIndicatorMarkovModel
      A S hsymmetric hgenerates n T).IsRootedAtRadius
        (symmetricGeneratorWord S hsymmetric hgenerates) r := by
  refine ⟨?_⟩
  intro a g hword x hx
  have hxreal : sourceFiniteIndicator T x ≠ 0 := by
    intro hzero
    apply hx
    change (sourceFiniteIndicator T x : ℂ) = 0
    exact_mod_cast hzero
  have hxT : x ∈ T := by
    by_contra hnot
    apply hxreal
    unfold sourceFiniteIndicator
    split
    · rename_i hmem
      exact (hnot hmem).elim
    · rfl
  have hxgood := Finset.disjoint_left.mp hgood hxT
  exact chosenCayleyRadiusBad_rooted
    A S hone (symmetricGeneratorWord S hsymmetric hgenerates)
    (symmetricGeneratorWord_prod S hsymmetric hgenerates)
    n r a g hword hxgood

end KunActualRootedModelBridge

namespace KunSharpThresholdCut

open MeasureTheory Set
open scoped BigOperators ENNReal symmDiff

def upperLevel {V : Type*} [Fintype V]
    (f : V → ℝ) (t : ℝ) : Finset V :=
  Finset.univ.filter (fun x => t < f x)

def highCrossingProfile {V ι : Type*} [Fintype V] [Fintype ι]
    (σ : ι → Equiv.Perm V) (f : V → ℝ) (a t : ℝ) : ℝ :=
  Finset.univ.sum (fun i : ι =>
    (Finset.univ.filter (fun x : V => a < f x)).sum (fun x =>
      (Ico (f (σ i x)) (f x)).indicator (fun _ => (1 : ℝ)) t))

theorem highCrossingProfile_eq_boundary {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (f : V → ℝ) (a t : ℝ)
    (hat : a < t) :
    highCrossingProfile σ f a t =
      (SoficGroups.boundary σ (upperLevel f t) : ℝ) := by
  classical
  unfold highCrossingProfile SoficGroups.boundary upperLevel
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  simp only [mem_Ico, indicator,
    Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs
  all_goals grind

theorem integrableOn_crossingIndicator
    (a b c d : ℝ) :
    IntegrableOn ((Ico a b).indicator (fun _ => (1 : ℝ)))
      (Ioo c d) := by
  exact (integrableOn_const (μ := volume)
    (C := (1 : ℝ)) (s := Ioo c d)
    (by simp [Real.volume_Ioo])).indicator measurableSet_Ico

theorem integrableOn_highCrossingProfile {V ι : Type*}
    [Fintype V] [Fintype ι]
    (σ : ι → Equiv.Perm V) (f : V → ℝ) (a c d : ℝ) :
    IntegrableOn (highCrossingProfile σ f a) (Ioo c d) := by
  unfold highCrossingProfile
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun x _ =>
      integrableOn_crossingIndicator (f (σ i x)) (f x) c d

theorem setIntegral_crossingIndicator_le_abs
    (a b c d : ℝ) :
    (∫ t in Ioo c d,
      (Ico a b).indicator (fun _ => (1 : ℝ)) t) ≤ |b - a| := by
  calc
    (∫ t in Ioo c d,
        (Ico a b).indicator (fun _ => (1 : ℝ)) t) =
        (volume.restrict (Ioo c d)).real (Ico a b) := by
          exact integral_indicator_one (μ := volume.restrict (Ioo c d))
            measurableSet_Ico
    _ = volume.real (Ico a b ∩ Ioo c d) :=
      measureReal_restrict_apply measurableSet_Ico
    _ ≤ volume.real (Ico a b) :=
      measureReal_mono inter_subset_left
        (by simp [Real.volume_Ico])
    _ = max (b - a) 0 := Real.volume_real_Ico
    _ ≤ |b - a| := max_le (le_abs_self _) (abs_nonneg _)

theorem setIntegral_highCrossingProfile_le_variation {V ι : Type*}
    [Fintype V] [Fintype ι]
    (σ : ι → Equiv.Perm V) (f : V → ℝ) (a c d : ℝ) :
    (∫ t in Ioo c d, highCrossingProfile σ f a t) ≤
      ∑ i : ι, ∑ x ∈ Finset.univ.filter (fun x : V => a < f x),
        |f (σ i x) - f x| := by
  classical
  let H : Finset V := Finset.univ.filter fun x : V => a < f x
  have hint (i : ι) (x : V) :
      Integrable
        ((Ico (f (σ i x)) (f x)).indicator (fun _ => (1 : ℝ)))
        (volume.restrict (Ioo c d)) :=
    integrableOn_crossingIndicator (f (σ i x)) (f x) c d
  calc
    (∫ t in Ioo c d, highCrossingProfile σ f a t) =
        ∑ i : ι, ∑ x ∈ H, (∫ t in Ioo c d,
          (Ico (f (σ i x)) (f x)).indicator (fun _ => (1 : ℝ)) t) := by
      unfold highCrossingProfile
      change (∫ t in Ioo c d, ∑ i : ι, ∑ x ∈ H,
        (Ico (f (σ i x)) (f x)).indicator (fun _ => (1 : ℝ)) t) = _
      rw [integral_finsetSum Finset.univ
        (fun i _ => integrable_finsetSum H
          (fun x _ => hint i x))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum H (fun x _ => hint i x)]
    _ ≤ ∑ i : ι, ∑ x ∈ H, |f (σ i x) - f x| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro x _
      calc
        (∫ t in Ioo c d,
          (Ico (f (σ i x)) (f x)).indicator (fun _ => (1 : ℝ)) t) ≤
            |f x - f (σ i x)| :=
              setIntegral_crossingIndicator_le_abs
                (f (σ i x)) (f x) c d
        _ = |f (σ i x) - f x| := abs_sub_comm _ _
    _ = ∑ i : ι, ∑ x ∈ Finset.univ.filter
        (fun x : V => a < f x), |f (σ i x) - f x| := by
      rfl

theorem card_symmDiff_upperLevel_le_nine_sq_error {V : Type*}
    [Fintype V] [DecidableEq V]
    (T : Finset V) (f : V → ℝ) (t : ℝ)
    (hlow : (1 / 3 : ℝ) ≤ t) (hhigh : t ≤ (2 / 3 : ℝ)) :
    (((upperLevel f t ∆ T).card : ℝ)) ≤
      9 * ∑ x : V, (f x - if x ∈ T then (1 : ℝ) else 0) ^ 2 := by
  classical
  let D : Finset V := upperLevel f t ∆ T
  have hpoint (x : V) (hx : x ∈ D) :
      (1 : ℝ) ≤
        9 * (f x - if x ∈ T then (1 : ℝ) else 0) ^ 2 := by
    rcases (Finset.mem_symmDiff.mp hx) with hx | hx
    · obtain ⟨hxlevel, hxT⟩ := hx
      have hfx : t < f x := (Finset.mem_filter.mp hxlevel).2
      simp only [if_neg hxT]
      nlinarith [sq_nonneg (3 * f x - 1)]
    · obtain ⟨hxT, hxlevel⟩ := hx
      have hfx : f x ≤ t := by
        apply le_of_not_gt
        intro h
        exact hxlevel
          (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
      simp only [if_pos hxT]
      nlinarith [sq_nonneg (3 * f x - 2)]
  have hcard :
      (D.card : ℝ) = ∑ x : V, if x ∈ D then (1 : ℝ) else 0 := by
    simp
  change (D.card : ℝ) ≤ _
  rw [hcard]
  calc
    (∑ x : V, if x ∈ D then (1 : ℝ) else 0) ≤
        ∑ x : V,
          9 * (f x - if x ∈ T then (1 : ℝ) else 0) ^ 2 := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x ∈ D
      · simpa only [if_pos hx] using hpoint x hx
      · simp only [if_neg hx]
        positivity
    _ = 9 * ∑ x : V,
        (f x - if x ∈ T then (1 : ℝ) else 0) ^ 2 := by
      rw [Finset.mul_sum]

theorem exists_upperLevel_boundary_and_symmDiff_le {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (T : Finset V) (f : V → ℝ) :
    ∃ t ∈ Ioo (1 / 3 : ℝ) (2 / 3 : ℝ),
      (SoficGroups.boundary σ (upperLevel f t) : ℝ) ≤
          3 * ∑ i : ι,
            ∑ x ∈ Finset.univ.filter
              (fun x : V => (1 / 3 : ℝ) < f x),
                |f (σ i x) - f x| ∧
        (((upperLevel f t ∆ T).card : ℝ)) ≤
          9 * ∑ x : V,
            (f x - if x ∈ T then (1 : ℝ) else 0) ^ 2 := by
  have hpos : volume (Ioo (1 / 3 : ℝ) (2 / 3 : ℝ)) ≠ 0 := by
    norm_num [Real.volume_Ioo]
  have hfin : volume (Ioo (1 / 3 : ℝ) (2 / 3 : ℝ)) ≠ ∞ := by
    simp [Real.volume_Ioo]
  obtain ⟨t, ht, hmean⟩ :=
    exists_le_setAverage (μ := volume)
      (s := Ioo (1 / 3 : ℝ) (2 / 3 : ℝ))
      hpos hfin
      (integrableOn_highCrossingProfile σ f (1 / 3) _ _)
  refine ⟨t, ht, ?_, ?_⟩
  · rw [← highCrossingProfile_eq_boundary σ f (1 / 3) t ht.1]
    calc
      highCrossingProfile σ f (1 / 3) t ≤
          ⨍ u in Ioo (1 / 3 : ℝ) (2 / 3 : ℝ),
            highCrossingProfile σ f (1 / 3) u := hmean
      _ = 3 * (∫ u in Ioo (1 / 3 : ℝ) (2 / 3 : ℝ),
            highCrossingProfile σ f (1 / 3) u) := by
        rw [setAverage_eq, Real.volume_real_Ioo]
        norm_num
      _ ≤ 3 * ∑ i : ι,
          ∑ x ∈ Finset.univ.filter
            (fun x : V => (1 / 3 : ℝ) < f x),
              |f (σ i x) - f x| :=
        mul_le_mul_of_nonneg_left
          (setIntegral_highCrossingProfile_le_variation
            σ f (1 / 3) (1 / 3) (2 / 3)) (by norm_num)
  · exact card_symmDiff_upperLevel_le_nine_sq_error
      T f t ht.1.le ht.2.le

end KunSharpThresholdCut

namespace KunActualFinalRestrictedVariation

open scoped BigOperators

def realMarkov {V ι : Type*} [Fintype ι]
    (σ : ι → Equiv.Perm V) (f : V → ℝ) (x : V) : ℝ :=
  (∑ i : ι, f ((σ i).symm x)) / (Fintype.card ι : ℝ)

theorem sum_permutation_mul_eq_sum_inverse_mul
    {V : Type*} [Fintype V]
    (p : Equiv.Perm V) (f : V → ℝ) :
    (∑ x : V, f (p x) * f x) =
      ∑ x : V, f x * f (p.symm x) := by
  calc
    (∑ x : V, f (p x) * f x) =
        ∑ x : V, f (p (p.symm x)) * f (p.symm x) :=
      (Equiv.sum_comp p.symm
        (fun x : V => f (p x) * f x)).symm
    _ = ∑ x : V, f x * f (p.symm x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [p.apply_symm_apply]

theorem sum_sq_displacement_eq_twice_inverse_residual
    {V : Type*} [Fintype V]
    (p : Equiv.Perm V) (f : V → ℝ) :
    (∑ x : V, (f (p x) - f x) ^ 2) =
      2 * ∑ x : V, f x * (f x - f (p.symm x)) := by
  have hsquare :
      (∑ x : V, f (p x) ^ 2) = ∑ x : V, f x ^ 2 :=
    Equiv.sum_comp p (fun x : V => f x ^ 2)
  have hcross := sum_permutation_mul_eq_sum_inverse_mul p f
  calc
    (∑ x : V, (f (p x) - f x) ^ 2) =
        (∑ x : V, f (p x) ^ 2) +
          (∑ x : V, f x ^ 2) -
            2 * ∑ x : V, f (p x) * f x := by
      calc
        (∑ x : V, (f (p x) - f x) ^ 2) =
            ∑ x : V,
              (f (p x) ^ 2 + f x ^ 2 -
                2 * (f (p x) * f x)) := by
          apply Finset.sum_congr rfl
          intro x _
          ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum]
    _ = 2 * ∑ x : V, f x * (f x - f (p.symm x)) := by
      rw [hsquare, hcross]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      ring_nf

theorem sum_sum_sq_displacement_eq_twice_card_mul_realMarkov_residual
    {V ι : Type*} [Fintype V] [Fintype ι] [Nonempty ι]
    (σ : ι → Equiv.Perm V) (f : V → ℝ) :
    (∑ i : ι, ∑ x : V, (f (σ i x) - f x) ^ 2) =
      2 * (Fintype.card ι : ℝ) *
        ∑ x : V, f x * (f x - realMarkov σ f x) := by
  classical
  have hd : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr
      (inferInstance : Nonempty ι)
  calc
    (∑ i : ι, ∑ x : V, (f (σ i x) - f x) ^ 2) =
        2 * ∑ x : V, ∑ i : ι,
          f x * (f x - f ((σ i).symm x)) := by
      simp_rw [sum_sq_displacement_eq_twice_inverse_residual]
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ = 2 * (Fintype.card ι : ℝ) *
        ∑ x : V, f x * (f x - realMarkov σ f x) := by
      rw [mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      unfold realMarkov
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      field_simp

theorem sum_sq_le_card_of_unit_interval_mass
    {V : Type*} [Fintype V]
    (T : Finset V) (f : V → ℝ)
    (hfzero : ∀ x, 0 ≤ f x) (hfone : ∀ x, f x ≤ 1)
    (hmass : (∑ x : V, f x) = (T.card : ℝ)) :
    (∑ x : V, f x ^ 2) ≤ (T.card : ℝ) := by
  calc
    (∑ x : V, f x ^ 2) ≤ ∑ x : V, f x := by
      apply Finset.sum_le_sum
      intro x _
      nlinarith [mul_nonneg (hfzero x)
        (sub_nonneg.mpr (hfone x))]
    _ = (T.card : ℝ) := hmass

theorem realMarkov_residual_pairing_le_sqrt_card_mul_residual
    {V ι : Type*} [Fintype V] [Fintype ι]
    (σ : ι → Equiv.Perm V) (T : Finset V) (f : V → ℝ)
    (hfzero : ∀ x, 0 ≤ f x) (hfone : ∀ x, f x ≤ 1)
    (hmass : (∑ x : V, f x) = (T.card : ℝ)) :
    (∑ x : V, f x * (f x - realMarkov σ f x)) ≤
      Real.sqrt (T.card : ℝ) *
        Real.sqrt (∑ x : V,
          (realMarkov σ f x - f x) ^ 2) := by
  have hsquare := sum_sq_le_card_of_unit_interval_mass
    T f hfzero hfone hmass
  calc
    (∑ x : V, f x * (f x - realMarkov σ f x)) ≤
        Real.sqrt (∑ x : V, f x ^ 2) *
          Real.sqrt (∑ x : V,
            (f x - realMarkov σ f x) ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f
        (fun x => f x - realMarkov σ f x)
    _ ≤ Real.sqrt (T.card : ℝ) *
          Real.sqrt (∑ x : V,
            (f x - realMarkov σ f x) ^ 2) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsquare)
        (Real.sqrt_nonneg _)
    _ = Real.sqrt (T.card : ℝ) *
          Real.sqrt (∑ x : V,
            (realMarkov σ f x - f x) ^ 2) := by
      congr 2
      apply Finset.sum_congr rfl
      intro x _
      ring

theorem sum_sum_sq_displacement_le_twice_card_mul_sqrt_card_mul_residual
    {V ι : Type*} [Fintype V]
    [Fintype ι] [Nonempty ι]
    (σ : ι → Equiv.Perm V) (T : Finset V) (f : V → ℝ)
    (hfzero : ∀ x, 0 ≤ f x) (hfone : ∀ x, f x ≤ 1)
    (hmass : (∑ x : V, f x) = (T.card : ℝ)) :
    (∑ i : ι, ∑ x : V, (f (σ i x) - f x) ^ 2) ≤
      2 * (Fintype.card ι : ℝ) * Real.sqrt (T.card : ℝ) *
        Real.sqrt (∑ x : V,
          (realMarkov σ f x - f x) ^ 2) := by
  rw [sum_sum_sq_displacement_eq_twice_card_mul_realMarkov_residual]
  have hpair := realMarkov_residual_pairing_le_sqrt_card_mul_residual
    σ T f hfzero hfone hmass
  have hfactor : 0 ≤ 2 * (Fintype.card ι : ℝ) := by positivity
  nlinarith [mul_nonneg hfactor
    (sub_nonneg.mpr hpair)]

theorem card_highSupport_le_three_card
    {V : Type*} [Fintype V]
    (T : Finset V) (f : V → ℝ)
    (hfzero : ∀ x, 0 ≤ f x)
    (hmass : (∑ x : V, f x) = (T.card : ℝ)) :
    (((Finset.univ.filter fun x : V =>
      (1 / 3 : ℝ) < f x).card : ℝ)) ≤ 3 * (T.card : ℝ) := by
  classical
  let H : Finset V :=
    Finset.univ.filter fun x : V => (1 / 3 : ℝ) < f x
  have hpoint (x : V) (hx : x ∈ H) :
      (1 : ℝ) ≤ 3 * f x := by
    have hx' : (1 / 3 : ℝ) < f x :=
      (Finset.mem_filter.mp hx).2
    linarith
  have hhigh : (H.card : ℝ) ≤ 3 * ∑ x ∈ H, f x := by
    calc
      (H.card : ℝ) = ∑ _x ∈ H, (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ H, 3 * f x :=
        Finset.sum_le_sum fun x hx => hpoint x hx
      _ = 3 * ∑ x ∈ H, f x := by rw [Finset.mul_sum]
  have hsum : (∑ x ∈ H, f x) ≤ ∑ x : V, f x := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ H)
    intro x _ _
    exact hfzero x
  change (H.card : ℝ) ≤ 3 * (T.card : ℝ)
  calc
    (H.card : ℝ) ≤ 3 * ∑ x ∈ H, f x := hhigh
    _ ≤ 3 * ∑ x : V, f x :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 3 * (T.card : ℝ) := by rw [hmass]

theorem filtered_variation_sq_le_card_mul_filtered_energy
    {V ι : Type*} [Fintype ι]
    (σ : ι → Equiv.Perm V) (f : V → ℝ) (H : Finset V) :
    (∑ i : ι, ∑ x ∈ H, |f (σ i x) - f x|) ^ 2 ≤
      (Fintype.card ι : ℝ) * (H.card : ℝ) *
        ∑ i : ι, ∑ x ∈ H, (f (σ i x) - f x) ^ 2 := by
  classical
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ.product H)
    (fun _ : ι × V => (1 : ℝ))
    (fun z : ι × V => |f (σ z.1 z.2) - f z.2|)
  simpa [Finset.sum_product, sq_abs, mul_assoc] using hcs

theorem filtered_variation_sq_le_card_mul_energy
    {V ι : Type*} [Fintype V] [Fintype ι]
    (σ : ι → Equiv.Perm V) (f : V → ℝ) (H : Finset V) :
    (∑ i : ι, ∑ x ∈ H, |f (σ i x) - f x|) ^ 2 ≤
      (Fintype.card ι : ℝ) * (H.card : ℝ) *
        ∑ i : ι, ∑ x : V, (f (σ i x) - f x) ^ 2 := by
  classical
  have henergy :
      (∑ i : ι, ∑ x ∈ H, (f (σ i x) - f x) ^ 2) ≤
        ∑ i : ι, ∑ x : V, (f (σ i x) - f x) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ H)
    intro x _ _
    exact sq_nonneg _
  calc
    (∑ i : ι, ∑ x ∈ H, |f (σ i x) - f x|) ^ 2 ≤
        (Fintype.card ι : ℝ) * (H.card : ℝ) *
          ∑ i : ι, ∑ x ∈ H, (f (σ i x) - f x) ^ 2 :=
      filtered_variation_sq_le_card_mul_filtered_energy σ f H
    _ ≤ (Fintype.card ι : ℝ) * (H.card : ℝ) *
          ∑ i : ι, ∑ x : V, (f (σ i x) - f x) ^ 2 :=
      mul_le_mul_of_nonneg_left henergy
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem highSupport_variation_sq_le_three_mul_reference_energy
    {V ι : Type*} [Fintype V] [Fintype ι]
    (σ : ι → Equiv.Perm V) (f : V → ℝ) (T : Finset V)
    (hhigh :
      ((Finset.univ.filter
        (fun x : V => (1 / 3 : ℝ) < f x)).card : ℝ) ≤
          3 * (T.card : ℝ)) :
    (∑ i : ι,
      ∑ x ∈ Finset.univ.filter
        (fun x : V => (1 / 3 : ℝ) < f x),
          |f (σ i x) - f x|) ^ 2 ≤
      3 * (Fintype.card ι : ℝ) * (T.card : ℝ) *
        ∑ i : ι, ∑ x : V, (f (σ i x) - f x) ^ 2 := by
  have henergy :
      0 ≤ ∑ i : ι, ∑ x : V, (f (σ i x) - f x) ^ 2 :=
    Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun x _ => sq_nonneg _
  calc
    (∑ i : ι,
      ∑ x ∈ Finset.univ.filter
        (fun x : V => (1 / 3 : ℝ) < f x),
          |f (σ i x) - f x|) ^ 2 ≤
        (Fintype.card ι : ℝ) *
          ((Finset.univ.filter
            (fun x : V => (1 / 3 : ℝ) < f x)).card : ℝ) *
          ∑ i : ι, ∑ x : V, (f (σ i x) - f x) ^ 2 :=
      filtered_variation_sq_le_card_mul_energy σ f
        (Finset.univ.filter fun x : V => (1 / 3 : ℝ) < f x)
    _ ≤ (Fintype.card ι : ℝ) * (3 * (T.card : ℝ)) *
        ∑ i : ι, ∑ x : V, (f (σ i x) - f x) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hhigh (Nat.cast_nonneg _)) henergy
    _ = 3 * (Fintype.card ι : ℝ) * (T.card : ℝ) *
        ∑ i : ι, ∑ x : V, (f (σ i x) - f x) ^ 2 := by
      ring

theorem high_variation_le_of_markov_square_bounds
    {d t α η b r E H : ℝ}
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hα : 0 ≤ α) (hη : 0 ≤ η)
    (hbase : b ^ 2 ≤ t)
    (hresidual : r ≤ η * b)
    (henergy : E ≤ 2 * d * Real.sqrt t * r)
    (hcauchy : H ^ 2 ≤ 3 * d * t * E)
    (hsmall : 486 * d ^ 2 * η ≤ 4 * α ^ 2) :
    9 * H ≤ 2 * α * t := by
  have hsqrt : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hsqrt_sq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht
  have hb_sqrt : b ≤ Real.sqrt t := Real.le_sqrt_of_sq_le hbase
  have hr_sqrt : r ≤ η * Real.sqrt t :=
    hresidual.trans (mul_le_mul_of_nonneg_left hb_sqrt hη)
  have henergy' : E ≤ 2 * d * η * t := by
    calc
      E ≤ 2 * d * Real.sqrt t * r := henergy
      _ ≤ 2 * d * Real.sqrt t * (η * Real.sqrt t) :=
        mul_le_mul_of_nonneg_left hr_sqrt
          (mul_nonneg (mul_nonneg (by norm_num) hd) hsqrt)
      _ = 2 * d * η * (Real.sqrt t) ^ 2 := by ring
      _ = 2 * d * η * t := by rw [hsqrt_sq]
  have hcauchy' : H ^ 2 ≤ 6 * d ^ 2 * η * t ^ 2 := by
    calc
      H ^ 2 ≤ 3 * d * t * E := hcauchy
      _ ≤ 3 * d * t * (2 * d * η * t) :=
        mul_le_mul_of_nonneg_left henergy'
          (mul_nonneg (mul_nonneg (by norm_num) hd) ht)
      _ = 6 * d ^ 2 * η * t ^ 2 := by ring
  have hsquare : (9 * H) ^ 2 ≤ (2 * α * t) ^ 2 := by
    have hsmall' := mul_le_mul_of_nonneg_right hsmall (sq_nonneg t)
    nlinarith
  nlinarith [mul_nonneg hα ht]

theorem highSupport_variation_le_of_realMarkov_residual_and_highSupport
    {V ι : Type*} [Fintype V]
    [Fintype ι] [Nonempty ι]
    (σ : ι → Equiv.Perm V) (T : Finset V) (f : V → ℝ)
    (α η b : ℝ)
    (hfzero : ∀ x, 0 ≤ f x) (hfone : ∀ x, f x ≤ 1)
    (hmass : (∑ x : V, f x) = (T.card : ℝ))
    (hhigh :
      ((Finset.univ.filter
        (fun x : V => (1 / 3 : ℝ) < f x)).card : ℝ) ≤
          3 * (T.card : ℝ))
    (hα : 0 ≤ α) (hη : 0 ≤ η)
    (hbase : b ^ 2 ≤ (T.card : ℝ))
    (hresidual :
      Real.sqrt (∑ x : V,
        (realMarkov σ f x - f x) ^ 2) ≤ η * b)
    (hsmall :
      486 * (Fintype.card ι : ℝ) ^ 2 * η ≤ 4 * α ^ 2) :
    9 * (∑ i : ι,
      ∑ x ∈ Finset.univ.filter
        (fun x : V => (1 / 3 : ℝ) < f x),
          |f (σ i x) - f x|) ≤ 2 * α * (T.card : ℝ) := by
  exact high_variation_le_of_markov_square_bounds
    (d := (Fintype.card ι : ℝ))
    (t := (T.card : ℝ))
    (α := α) (η := η) (b := b)
    (r := Real.sqrt (∑ x : V,
      (realMarkov σ f x - f x) ^ 2))
    (E := ∑ i : ι, ∑ x : V, (f (σ i x) - f x) ^ 2)
    (H := ∑ i : ι,
      ∑ x ∈ Finset.univ.filter
        (fun x : V => (1 / 3 : ℝ) < f x),
          |f (σ i x) - f x|)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hα hη hbase hresidual
    (sum_sum_sq_displacement_le_twice_card_mul_sqrt_card_mul_residual
      σ T f hfzero hfone hmass)
    (highSupport_variation_sq_le_three_mul_reference_energy
      σ f T hhigh)
    hsmall

theorem highSupport_variation_le_of_realMarkov_residual
    {V ι : Type*} [Fintype V]
    [Fintype ι] [Nonempty ι]
    (σ : ι → Equiv.Perm V) (T : Finset V) (f : V → ℝ)
    (α η b : ℝ)
    (hfzero : ∀ x, 0 ≤ f x) (hfone : ∀ x, f x ≤ 1)
    (hmass : (∑ x : V, f x) = (T.card : ℝ))
    (hα : 0 ≤ α) (hη : 0 ≤ η)
    (hbase : b ^ 2 ≤ (T.card : ℝ))
    (hresidual :
      Real.sqrt (∑ x : V,
        (realMarkov σ f x - f x) ^ 2) ≤ η * b)
    (hsmall :
      486 * (Fintype.card ι : ℝ) ^ 2 * η ≤ 4 * α ^ 2) :
    9 * (∑ i : ι,
      ∑ x ∈ Finset.univ.filter
        (fun x : V => (1 / 3 : ℝ) < f x),
          |f (σ i x) - f x|) ≤ 2 * α * (T.card : ℝ) := by
  exact highSupport_variation_le_of_realMarkov_residual_and_highSupport
    σ T f α η b hfzero hfone hmass
    (card_highSupport_le_three_card T f hfzero hmass)
    hα hη hbase hresidual hsmall

end KunActualFinalRestrictedVariation

namespace MatchedFirstStageWordRadiusTransfer

open Filter Topology
open scoped BigOperators

end MatchedFirstStageWordRadiusTransfer

namespace SourceCompressionMatching

open Filter Topology
open scoped BigOperators symmDiff

end SourceCompressionMatching

namespace SourceCompressionTransportCrossing

open Filter Topology
open scoped BigOperators

end SourceCompressionTransportCrossing

namespace KunResidualRetainedSelection

open Filter Topology
open scoped BigOperators Pointwise symmDiff

end KunResidualRetainedSelection

namespace KunUniversalGoodRootReferenceCuts

open scoped symmDiff

theorem reference_difference_le_symmDiff_add_missing
    {α : Type*} [DecidableEq α]
    (U T W : Finset α) (hsub : T ⊆ W) :
    (U \ W).card + (W \ U).card ≤
      (U ∆ T).card + (W \ T).card := by
  have hdisjoint : Disjoint (U \ W) (W \ U) :=
    Finset.disjoint_of_subset_right Finset.sdiff_subset
      Finset.sdiff_disjoint
  have htw : (T ∆ W).card = (W \ T).card := by
    rw [Finset.symmDiff_def,
      Finset.sdiff_eq_empty_iff_subset.mpr hsub,
      Finset.empty_union]
  calc
    (U \ W).card + (W \ U).card = (U ∆ W).card := by
      rw [Finset.symmDiff_def,
        Finset.card_union_of_disjoint hdisjoint]
    _ ≤ ((U ∆ T) ∪ (T ∆ W)).card :=
      Finset.card_le_card (symmDiff_triangle U T W)
    _ ≤ (U ∆ T).card + (T ∆ W).card :=
      Finset.card_union_le _ _
    _ = (U ∆ T).card + (W \ T).card := by rw [htw]

theorem reference_difference_le_of_good_root_threshold
    {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [Nonempty ι]
    (σ : ι → Equiv.Perm V) (p : Equiv.Perm V)
    (B : Finset V) (T U : Finset (V × V))
    (t : ℕ) (q : ℝ) (hq : q < 1)
    (hsub : T ⊆ SoficGroups.permutationGraph p)
    (hmissing :
      (SoficGroups.permutationGraph p \ T).card ≤ 2 * B.card)
    (hbad :
      2 * (Fintype.card ι : ℝ) * (B.card : ℝ) ≤ (t : ℝ))
    (hdefect : SoficGroups.permutationCommutationDefect σ p ≤ 2 * t)
    (hboundary :
      SoficGroups.boundary (fun i => (σ i).prodCongr (σ i)) T ≤
        SoficGroups.permutationCommutationDefect σ p +
          2 * Fintype.card ι * B.card)
    (hthreshold :
      ((U ∆ T).card : ℝ) ≤
        72 * (SoficGroups.boundary
          (fun i => (σ i).prodCongr (σ i)) T : ℝ) /
            ((Fintype.card ι : ℝ) * (1 - q) ^ 2)) :
    (((U \ SoficGroups.permutationGraph p).card +
      (SoficGroups.permutationGraph p \ U).card : ℕ) : ℝ) ≤
        (216 / ((Fintype.card ι : ℝ) * (1 - q) ^ 2) +
          1 / (Fintype.card ι : ℝ)) * (t : ℝ) := by
  have hd : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr
      (inferInstance : Nonempty ι)
  have hden : 0 < (Fintype.card ι : ℝ) * (1 - q) ^ 2 :=
    mul_pos hd (sq_pos_of_pos (sub_pos.mpr hq))
  have hdefect_real :
      (SoficGroups.permutationCommutationDefect σ p : ℝ) ≤
        2 * (t : ℝ) := by
    exact_mod_cast hdefect
  have hboundary_real :
      (SoficGroups.boundary
        (fun i => (σ i).prodCongr (σ i)) T : ℝ) ≤
          3 * (t : ℝ) := by
    have hbound :
        (SoficGroups.boundary
          (fun i => (σ i).prodCongr (σ i)) T : ℝ) ≤
            (SoficGroups.permutationCommutationDefect σ p : ℝ) +
              2 * (Fintype.card ι : ℝ) * (B.card : ℝ) := by
      exact_mod_cast hboundary
    linarith
  have hmissing_real :
      ((SoficGroups.permutationGraph p \ T).card : ℝ) ≤
        (t : ℝ) / (Fintype.card ι : ℝ) := by
    have hm :
        ((SoficGroups.permutationGraph p \ T).card : ℝ) ≤
          2 * (B.card : ℝ) := by
      exact_mod_cast hmissing
    apply (le_div_iff₀ hd).2
    nlinarith
  have htransfer :
      (((U \ SoficGroups.permutationGraph p).card +
        (SoficGroups.permutationGraph p \ U).card : ℕ) : ℝ) ≤
          ((U ∆ T).card : ℝ) +
            ((SoficGroups.permutationGraph p \ T).card : ℝ) := by
    exact_mod_cast reference_difference_le_symmDiff_add_missing
      U T (SoficGroups.permutationGraph p) hsub
  calc
    (((U \ SoficGroups.permutationGraph p).card +
      (SoficGroups.permutationGraph p \ U).card : ℕ) : ℝ) ≤
        ((U ∆ T).card : ℝ) +
          ((SoficGroups.permutationGraph p \ T).card : ℝ) := htransfer
    _ ≤ 72 * (SoficGroups.boundary
          (fun i => (σ i).prodCongr (σ i)) T : ℝ) /
            ((Fintype.card ι : ℝ) * (1 - q) ^ 2) +
          (t : ℝ) / (Fintype.card ι : ℝ) :=
      add_le_add hthreshold hmissing_real
    _ ≤ 72 * (3 * (t : ℝ)) /
          ((Fintype.card ι : ℝ) * (1 - q) ^ 2) +
          (t : ℝ) / (Fintype.card ι : ℝ) := by
      gcongr
    _ = (216 / ((Fintype.card ι : ℝ) * (1 - q) ^ 2) +
          1 / (Fintype.card ι : ℝ)) * (t : ℝ) := by
      ring

private theorem rooted_reference_cut_bounds_of_slow_tolerance
    {h d C t N Δ u e : ℝ}
    (hh : 0 < h) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (ht : 0 ≤ t) (hN : 0 < N)
    (hdifference : Δ ≤ C * t)
    (hcard : u ≤ N + Δ)
    (hboundary : e ≤ (h * t / (2 * (h + 8 * d) * N)) * u)
    (hslow : 5 * (4 + h * C) * t ≤ h * N) :
    2 * Δ ≤ N ∧
      (h + 8 * d) * e ≤ h * t ∧
      5 * (4 * e + h * Δ) ≤ h * N := by
  have hden : 0 < h + 8 * d := by nlinarith
  have hCt : 5 * (C * t) ≤ N := by
    have hscaled : h * (5 * (C * t)) ≤ h * N := by
      nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) ht]
    exact le_of_mul_le_mul_left hscaled hh
  have hCtzero : 0 ≤ C * t := mul_nonneg hC ht
  have hnear : 2 * Δ ≤ N := by nlinarith
  have hu : u ≤ 2 * N := by nlinarith
  have hcoefficient : 0 ≤ h * t / (2 * (h + 8 * d) * N) := by
    positivity
  have he : e ≤ h * t / (h + 8 * d) := by
    calc
      e ≤ (h * t / (2 * (h + 8 * d) * N)) * u := hboundary
      _ ≤ (h * t / (2 * (h + 8 * d) * N)) * (2 * N) :=
        mul_le_mul_of_nonneg_left hu hcoefficient
      _ = h * t / (h + 8 * d) := by field_simp
  have himprovement : (h + 8 * d) * e ≤ h * t := by
    have he' := (le_div_iff₀ hden).mp he
    nlinarith
  have het : e ≤ t := by
    calc
      e ≤ h * t / (h + 8 * d) := he
      _ ≤ t := (div_le_iff₀ hden).2 (by nlinarith)
  refine ⟨hnear, himprovement, ?_⟩
  calc
    5 * (4 * e + h * Δ) ≤ 5 * (4 * t + h * (C * t)) := by
      gcongr
    _ = 5 * (4 + h * C) * t := by ring
    _ ≤ h * N := hslow

theorem hasAlmostCentralizerImprovement_of_universal_good_root_thresholds
    {V ι : Type*}
    [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype ι] [Nonempty ι]
    (σ : ι → Equiv.Perm V) (tolerance : ℕ)
    (h q : ℝ) (hpositive : 0 < h) (hq : q < 1)
    (B : Finset V)
    (good : Equiv.Perm V → Finset (V × V))
    (hexp : ∀ A : Finset V,
      h * min (A.card : ℝ)
        ((Fintype.card V : ℝ) - A.card) ≤
          (SoficGroups.boundary σ A : ℝ))
    (hbad :
      2 * (Fintype.card ι : ℝ) * (B.card : ℝ) ≤
        (tolerance : ℝ))
    (hgood_subset : ∀ p : Equiv.Perm V,
      good p ⊆ SoficGroups.permutationGraph p)
    (hgood_missing : ∀ p : Equiv.Perm V,
      (SoficGroups.permutationGraph p \ good p).card ≤
        2 * B.card)
    (hgood_boundary : ∀ p : Equiv.Perm V,
      SoficGroups.boundary
        (fun i => (σ i).prodCongr (σ i)) (good p) ≤
          SoficGroups.permutationCommutationDefect σ p +
            2 * Fintype.card ι * B.card)
    (hslow :
      5 * (4 + h *
        (216 / ((Fintype.card ι : ℝ) * (1 - q) ^ 2) +
          1 / (Fintype.card ι : ℝ))) * (tolerance : ℝ) ≤
            h * (Fintype.card V : ℝ))
    (hthreshold : ∀ p : Equiv.Perm V,
      SoficGroups.permutationCommutationDefect σ p ≤ 2 * tolerance →
        ∃ U : Finset (V × V),
          ((U ∆ good p).card : ℝ) ≤
            72 * (SoficGroups.boundary
              (fun i => (σ i).prodCongr (σ i)) (good p) : ℝ) /
                ((Fintype.card ι : ℝ) * (1 - q) ^ 2) ∧
          (SoficGroups.boundary
            (fun i => (σ i).prodCongr (σ i)) U : ℝ) ≤
              (h * (tolerance : ℝ) /
                (2 * (h + 8 * (Fintype.card ι : ℝ)) *
                  (Fintype.card V : ℝ))) * (U.card : ℝ)) :
    SoficGroups.HasAlmostCentralizerImprovement σ tolerance := by
  let d : ℝ := Fintype.card ι
  let C : ℝ := 216 / (d * (1 - q) ^ 2) + 1 / d
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast Fintype.card_pos_iff.mpr
      (inferInstance : Nonempty ι)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  apply SoficGroups.KunThomFiberCoarea.hasAlmostCentralizerImprovement_of_rooted_reference_cuts
    σ tolerance h hpositive hexp
  intro p hp
  obtain ⟨U, hnear_good, hboundary⟩ := hthreshold p hp
  have hdifference :
      (((U \ SoficGroups.permutationGraph p).card +
        (SoficGroups.permutationGraph p \ U).card : ℕ) : ℝ) ≤
          C * (tolerance : ℝ) := by
    simpa only [C, d] using
      reference_difference_le_of_good_root_threshold
        σ p B (good p) U tolerance q hq
        (hgood_subset p) (hgood_missing p)
        hbad hp (hgood_boundary p) hnear_good
  have hN : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr
      (inferInstance : Nonempty V)
  have hcardnat :
      U.card ≤ Fintype.card V +
        ((U \ SoficGroups.permutationGraph p).card +
          (SoficGroups.permutationGraph p \ U).card) := by
    have hinter := Finset.card_sdiff_add_card_inter
      U (SoficGroups.permutationGraph p)
    have hsubset :
        (U ∩ SoficGroups.permutationGraph p).card ≤
          (SoficGroups.permutationGraph p).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hgraph := SoficGroups.KunThomFiberCoarea.permutationGraph_card p
    omega
  have hcard :
      (U.card : ℝ) ≤ (Fintype.card V : ℝ) +
        (((U \ SoficGroups.permutationGraph p).card +
          (SoficGroups.permutationGraph p \ U).card : ℕ) : ℝ) := by
    exact_mod_cast hcardnat
  have hslow' :
      5 * (4 + h * C) * (tolerance : ℝ) ≤
        h * (Fintype.card V : ℝ) := by
    simpa only [C, d] using hslow
  have hboundary' :
      (SoficGroups.boundary
        (fun i => (σ i).prodCongr (σ i)) U : ℝ) ≤
        (h * (tolerance : ℝ) /
          (2 * (h + 8 * d) * (Fintype.card V : ℝ))) *
            (U.card : ℝ) := by
    simpa only [d] using hboundary
  obtain ⟨hnear, himprovement, hdistance⟩ :=
    rooted_reference_cut_bounds_of_slow_tolerance
      hpositive hd.le hC (Nat.cast_nonneg tolerance) hN
      hdifference hcard hboundary' hslow'
  refine ⟨U, ?_, ?_, ?_⟩
  · exact_mod_cast hnear
  · simpa only [d] using himprovement
  · have hleft :
        ((U \ SoficGroups.permutationGraph p).card : ℝ) ≤
          (((U \ SoficGroups.permutationGraph p).card +
            (SoficGroups.permutationGraph p \ U).card : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right
        (U \ SoficGroups.permutationGraph p).card
        (SoficGroups.permutationGraph p \ U).card
    nlinarith [mul_nonneg hpositive.le
      (sub_nonneg.mpr hleft)]

end KunUniversalGoodRootReferenceCuts

namespace KunRootedWordPower

open Filter Topology
open SoficGroups.KunRootedIndicatorCrossing
open SoficGroups.KunThomInvariantOrthogonal
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Pointwise symmDiff

universe u

local instance rootedSparseModelDecidableEq
    {G ι : Type u} (X : RootedIndicatorMarkovModel G ι) :
    DecidableEq X.carrier :=
  Classical.decEq X.carrier

theorem exists_rooted_word_radius_real_markov_sq_error_le_boundary
    {G : Type u} [Group G]
    (P : SoficGroups.KazhdanPair.{u, u} G)
    (S : Finset G) (honeS : 1 ∈ S)
    (hcover : P.generators ⊆ S)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (w : G → List ↥S)
    (k : ℕ) :
    ∃ r : ℕ, ∀ X : RootedIndicatorMarkovModel G ↥S,
      X.IsGenerated (fun i : ↥S => (i : G)) w →
      X.IsRootedAtRadius w r →
      ∀ T : Finset X.carrier,
        (∀ x : X.carrier,
          X.indicator x = if x ∈ T then (1 : ℝ) else 0) →
        (∑ x : X.carrier,
          ((((SoficGroups.KunFinitePermutationMarkovMass.realPermutationMarkov
              X.generator)^[k])
            (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T)) x -
              if x ∈ T then (1 : ℝ) else 0) ^ 2) ≤
          8 * (SoficGroups.boundary X.generator T : ℝ) /
            ((S.card : ℝ) *
              (1 - kazhdanMarkovContractionFactor P S) ^ 2) := by
  letI : Nonempty (↥S) := ⟨⟨1, honeS⟩⟩
  let q := kazhdanMarkovContractionFactor P S
  have hgap : 0 < 1 - q :=
    sub_pos.mpr
      (kazhdanMarkovContractionFactor_lt_one P S ⟨1, honeS⟩)
  have hdegree : 0 < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, honeS⟩
  obtain ⟨r, hr⟩ :=
    exists_rooted_word_radius_geometric_markov_displacement
      P S honeS hcover hsymmetric w k
  refine ⟨r, ?_⟩
  intro X hgenerated hroot T hindicator
  let χ : X.carrier → ℝ :=
    SoficGroups.KunFinitePermutationMarkovMass.realIndicator T
  have hχ : X.indicator = χ := by
    funext x
    simpa [χ,
      SoficGroups.KunFinitePermutationMarkovMass.realIndicator]
      using hindicator x
  have hgeo := hr X hgenerated hroot
  rw [hχ] at hgeo
  have hjensen :
      ‖permutationMarkov X.generator (indicatorVector χ) -
        indicatorVector χ‖ ^ 2 ≤
        2 * (SoficGroups.boundary X.generator T : ℝ) /
          (S.card : ℝ) := by
    simpa [χ, Fintype.card_coe] using
      rooted_indicator_defect_sq_le_boundary X.generator T
  have hcoef : 0 ≤ 2 / (1 - q) :=
    div_nonneg (by norm_num) hgap.le
  have hsquare :
      ‖((permutationMarkov X.generator)^[k])
          (indicatorVector χ) - indicatorVector χ‖ ^ 2 ≤
        (2 / (1 - q)) ^ 2 *
          ‖permutationMarkov X.generator (indicatorVector χ) -
            indicatorVector χ‖ ^ 2 := by
    calc
      ‖((permutationMarkov X.generator)^[k])
          (indicatorVector χ) - indicatorVector χ‖ ^ 2 ≤
        ((2 / (1 - q)) *
          ‖permutationMarkov X.generator (indicatorVector χ) -
            indicatorVector χ‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _)
          (mul_nonneg hcoef (norm_nonneg _))).mpr hgeo
      _ = (2 / (1 - q)) ^ 2 *
          ‖permutationMarkov X.generator (indicatorVector χ) -
            indicatorVector χ‖ ^ 2 := by
        rw [mul_pow]
  rw [← rooted_markov_real_iterate_sq_error X.generator T k]
  change
    ‖((permutationMarkov X.generator)^[k])
        (indicatorVector χ) - indicatorVector χ‖ ^ 2 ≤
      8 * (SoficGroups.boundary X.generator T : ℝ) /
        ((S.card : ℝ) * (1 - q) ^ 2)
  calc
    ‖((permutationMarkov X.generator)^[k])
        (indicatorVector χ) - indicatorVector χ‖ ^ 2 ≤
      (2 / (1 - q)) ^ 2 *
        ‖permutationMarkov X.generator (indicatorVector χ) -
          indicatorVector χ‖ ^ 2 := hsquare
    _ ≤ (2 / (1 - q)) ^ 2 *
        (2 * (SoficGroups.boundary X.generator T : ℝ) /
          (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hjensen (sq_nonneg _)
    _ = 8 * (SoficGroups.boundary X.generator T : ℝ) /
        ((S.card : ℝ) * (1 - q) ^ 2) := by
      field_simp
      ring

theorem rooted_final_realMarkov_eq_mass_realPermutationMarkov
    {ι V : Type*} [Fintype ι]
    (p : ι → Equiv.Perm V) :
    SoficGroups.KunActualFinalRestrictedVariation.realMarkov p =
      SoficGroups.KunFinitePermutationMarkovMass.realPermutationMarkov p := by
  funext f x
  simp [SoficGroups.KunActualFinalRestrictedVariation.realMarkov,
    SoficGroups.KunFinitePermutationMarkovMass.realPermutationMarkov,
    div_eq_mul_inv, mul_comm]

theorem rooted_real_markov_iterate_residual_sqrt_eq
    {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    (p : ι → Equiv.Perm V) (T : Finset V) (k : ℕ) :
    Real.sqrt
      (∑ x : V,
        (SoficGroups.KunActualFinalRestrictedVariation.realMarkov p
          ((((SoficGroups.KunFinitePermutationMarkovMass.realPermutationMarkov p)^[k])
            (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T))) x -
          ((((SoficGroups.KunFinitePermutationMarkovMass.realPermutationMarkov p)^[k])
            (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T)) x)) ^ 2) =
      ‖((permutationMarkov p)^[k + 1])
          (indicatorVector
            (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T)) -
        ((permutationMarkov p)^[k])
          (indicatorVector
            (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T))‖ := by
  have hcomplex :
      SoficGroups.KunRealComplexMarkovBridge.permutationMarkov p =
        SoficGroups.KunRootedIndicatorCrossing.permutationMarkov p := rfl
  have hvector :
      SoficGroups.KunRealComplexMarkovBridge.indicatorVector
          (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T) =
        SoficGroups.KunRootedIndicatorCrossing.indicatorVector
          (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T) := rfl
  have henergy :=
    SoficGroups.KunRealComplexMarkovBridge.norm_iterate_permutationMarkov_indicator_sub_iterate_sq
      p (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T) k
  rw [hcomplex, hvector,
    rooted_realMarkov_eq_mass_realPermutationMarkov] at henergy
  have hfinal := rooted_final_realMarkov_eq_mass_realPermutationMarkov p
  have hsum :
      (∑ x : V,
        (SoficGroups.KunActualFinalRestrictedVariation.realMarkov p
          ((((SoficGroups.KunFinitePermutationMarkovMass.realPermutationMarkov p)^[k])
            (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T))) x -
          ((((SoficGroups.KunFinitePermutationMarkovMass.realPermutationMarkov p)^[k])
            (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T)) x)) ^ 2) =
      ‖((permutationMarkov p)^[k + 1])
          (indicatorVector
            (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T)) -
        ((permutationMarkov p)^[k])
          (indicatorVector
            (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T))‖ ^ 2 := by
    rw [hfinal]
    simpa only [Function.iterate_succ_apply'] using henergy.symm
  rw [hsum, Real.sqrt_sq (norm_nonneg _)]

theorem exists_rooted_word_radius_sparse_cut_of_boundary
    {G : Type u} [Group G]
    (P : SoficGroups.KazhdanPair.{u, u} G)
    (S : Finset G) (honeS : 1 ∈ S)
    (hcover : P.generators ⊆ S)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (w : G → List ↥S)
    (γ α : ℝ) (_hγ : 0 < γ) (hα : 0 < α)
    (hγsmall :
      216 * γ <
        (S.card : ℝ) *
          (1 - kazhdanMarkovContractionFactor P S) ^ 2) :
    ∃ (k r : ℕ), ∀ X : RootedIndicatorMarkovModel G ↥S,
      X.IsGenerated (fun i : ↥S => (i : G)) w →
      X.IsRootedAtRadius w r →
      ∀ T : Finset X.carrier,
        T.Nonempty →
        (∀ x : X.carrier,
          X.indicator x = if x ∈ T then (1 : ℝ) else 0) →
        (SoficGroups.boundary X.generator T : ℝ) <
          γ * (T.card : ℝ) →
        ∃ U : Finset X.carrier,
          (((U ∆ T).card : ℝ)) ≤
            9 * (∑ x : X.carrier,
              ((((SoficGroups.KunFinitePermutationMarkovMass.realPermutationMarkov
                X.generator)^[k])
                  (SoficGroups.KunFinitePermutationMarkovMass.realIndicator T)) x -
                if x ∈ T then (1 : ℝ) else 0) ^ 2) ∧
          (((U ∆ T).card : ℝ)) ≤
            72 * (SoficGroups.boundary X.generator T : ℝ) /
              ((S.card : ℝ) *
                (1 - kazhdanMarkovContractionFactor P S) ^ 2) ∧
          3 * (U ∆ T).card < T.card ∧
          (SoficGroups.boundary X.generator U : ℝ) ≤
            α * (U.card : ℝ) := by
  classical
  letI : Nonempty (↥S) := ⟨⟨1, honeS⟩⟩
  let q := kazhdanMarkovContractionFactor P S
  have hqzero : 0 ≤ q :=
    kazhdanMarkovContractionFactor_nonneg P S
  have hqone : q < 1 :=
    kazhdanMarkovContractionFactor_lt_one P S ⟨1, honeS⟩
  have hgap : 0 < 1 - q := sub_pos.mpr hqone
  have hdegree : 0 < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, honeS⟩
  let η : ℝ := 4 * α ^ 2 / (486 * (S.card : ℝ) ^ 2)
  have hη : 0 < η := by
    dsimp [η]
    positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hη hqone
  let ε : ℝ := (η - q ^ k) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  obtain ⟨rnear, hnear⟩ :=
    exists_rooted_word_radius_real_markov_sq_error_le_boundary
      P S honeS hcover hsymmetric w k
  obtain ⟨rfinal, hfinal⟩ :=
    exists_rooted_word_radius_markov_iterate_contraction
      P S honeS hcover hsymmetric w k ε hε
  refine ⟨k, max rnear rfinal, ?_⟩
  intro X hgenerated hroot T hT hindicator hboundary
  have hrootnear := hroot.mono (le_max_left rnear rfinal)
  have hrootfinal := hroot.mono (le_max_right rnear rfinal)
  let χ : X.carrier → ℝ :=
    SoficGroups.KunFinitePermutationMarkovMass.realIndicator T
  let f : X.carrier → ℝ :=
    ((SoficGroups.KunFinitePermutationMarkovMass.realPermutationMarkov
      X.generator)^[k]) χ
  let b : ℝ :=
    ‖permutationMarkov X.generator (indicatorVector χ) -
      indicatorVector χ‖
  have hχ : X.indicator = χ := by
    funext x
    simpa [χ,
      SoficGroups.KunFinitePermutationMarkovMass.realIndicator]
      using hindicator x
  have hD :
      (∑ x : X.carrier,
        (f x - if x ∈ T then (1 : ℝ) else 0) ^ 2) ≤
        8 * (SoficGroups.boundary X.generator T : ℝ) /
          ((S.card : ℝ) * (1 - q) ^ 2) := by
    simpa [f, χ, q] using
      hnear X hgenerated hrootnear T hindicator
  have hstep := hfinal X hgenerated hrootfinal
  rw [hχ] at hstep
  have hresidual :
      Real.sqrt
        (∑ x : X.carrier,
          (SoficGroups.KunActualFinalRestrictedVariation.realMarkov
            X.generator f x - f x) ^ 2) ≤ η * b := by
    calc
      Real.sqrt
          (∑ x : X.carrier,
            (SoficGroups.KunActualFinalRestrictedVariation.realMarkov
              X.generator f x - f x) ^ 2) =
          ‖((permutationMarkov X.generator)^[k + 1])
              (indicatorVector χ) -
            ((permutationMarkov X.generator)^[k])
              (indicatorVector χ)‖ := by
            simpa [f, χ] using
              rooted_real_markov_iterate_residual_sqrt_eq
                X.generator T k
      _ ≤ (q ^ k + ε) * b := hstep
      _ ≤ η * b := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        dsimp [ε]
        linarith
  have hfzero : ∀ x : X.carrier, 0 ≤ f x := by
    intro x
    exact (SoficGroups.KunFinitePermutationMarkovMass.realPermutationMarkov_iterate_indicator_mem_unitInterval
      X.generator T k x).1
  have hfone : ∀ x : X.carrier, f x ≤ 1 := by
    intro x
    exact (SoficGroups.KunFinitePermutationMarkovMass.realPermutationMarkov_iterate_indicator_mem_unitInterval
      X.generator T k x).2
  have hmass : (∑ x : X.carrier, f x) = (T.card : ℝ) :=
    SoficGroups.KunFinitePermutationMarkovMass.sum_realPermutationMarkov_iterate_indicator
      X.generator T k
  have hjensen :
      b ^ 2 ≤
        2 * (SoficGroups.boundary X.generator T : ℝ) /
          (S.card : ℝ) := by
    simpa [b, χ, Fintype.card_coe] using
      rooted_indicator_defect_sq_le_boundary X.generator T
  have hgaple : 1 - q ≤ 1 := by linarith
  have hgapzero : 0 ≤ 1 - q := hgap.le
  have hgap_sq_le_one : (1 - q) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (1 - q)]
  have hgamma_degree : 2 * γ ≤ (S.card : ℝ) := by
    have hsmalldegree :
        (S.card : ℝ) * (1 - q) ^ 2 ≤ (S.card : ℝ) := by
      nlinarith [mul_nonneg hdegree.le
        (sub_nonneg.mpr hgap_sq_le_one)]
    change 216 * γ < (S.card : ℝ) * (1 - q) ^ 2
      at hγsmall
    nlinarith only [hγsmall, hsmalldegree, _hγ]
  have hbase : b ^ 2 ≤ (T.card : ℝ) := by
    refine hjensen.trans ?_
    apply (div_le_iff₀ hdegree).2
    have hscaled :=
      mul_le_mul_of_nonneg_right hgamma_degree
        (Nat.cast_nonneg T.card)
    have hboundary' :=
      mul_le_mul_of_nonneg_left hboundary.le
        (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith only [hscaled, hboundary']
  have hsmall :
      486 * (Fintype.card (↥S) : ℝ) ^ 2 * η ≤
        4 * α ^ 2 := by
    dsimp [η]
    rw [Fintype.card_coe]
    field_simp
    exact le_rfl
  have hvariation :=
    SoficGroups.KunActualFinalRestrictedVariation.highSupport_variation_le_of_realMarkov_residual
      X.generator T f α η b hfzero hfone hmass
        hα.le hη.le hbase hresidual hsmall
  obtain ⟨t, _ht, hcut, hdistance⟩ :=
    SoficGroups.KunSharpThresholdCut.exists_upperLevel_boundary_and_symmDiff_le
      X.generator T f
  let U : Finset X.carrier :=
    SoficGroups.KunSharpThresholdCut.upperLevel f t
  have hquant :
      (((U ∆ T).card : ℝ)) ≤
        72 * (SoficGroups.boundary X.generator T : ℝ) /
          ((S.card : ℝ) * (1 - q) ^ 2) := by
    calc
      (((U ∆ T).card : ℝ)) ≤
          9 * ∑ x : X.carrier,
            (f x - if x ∈ T then (1 : ℝ) else 0) ^ 2 :=
        hdistance
      _ ≤ 9 *
          (8 * (SoficGroups.boundary X.generator T : ℝ) /
            ((S.card : ℝ) * (1 - q) ^ 2)) :=
        mul_le_mul_of_nonneg_left hD (by norm_num)
      _ = 72 * (SoficGroups.boundary X.generator T : ℝ) /
          ((S.card : ℝ) * (1 - q) ^ 2) := by ring
  have hTpos : 0 < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT
  have hdenom :
      0 < (S.card : ℝ) * (1 - q) ^ 2 :=
    mul_pos hdegree (sq_pos_of_pos hgap)
  have hscaled :
      216 * (SoficGroups.boundary X.generator T : ℝ) <
        ((S.card : ℝ) * (1 - q) ^ 2) * (T.card : ℝ) := by
    calc
      216 * (SoficGroups.boundary X.generator T : ℝ) <
        216 * (γ * (T.card : ℝ)) :=
        mul_lt_mul_of_pos_left hboundary (by norm_num)
      _ = (216 * γ) * (T.card : ℝ) := by ring
      _ < ((S.card : ℝ) * (1 - q) ^ 2) * (T.card : ℝ) :=
        mul_lt_mul_of_pos_right hγsmall hTpos
  have hclose_real :
      (3 : ℝ) * (((U ∆ T).card : ℝ)) < (T.card : ℝ) := by
    calc
      (3 : ℝ) * (((U ∆ T).card : ℝ)) ≤
          216 * (SoficGroups.boundary X.generator T : ℝ) /
            ((S.card : ℝ) * (1 - q) ^ 2) := by
        calc
          (3 : ℝ) * (((U ∆ T).card : ℝ)) ≤
            3 * (72 * (SoficGroups.boundary X.generator T : ℝ) /
              ((S.card : ℝ) * (1 - q) ^ 2)) :=
            mul_le_mul_of_nonneg_left hquant (by norm_num)
          _ = 216 * (SoficGroups.boundary X.generator T : ℝ) /
              ((S.card : ℝ) * (1 - q) ^ 2) := by ring
      _ < (T.card : ℝ) :=
        (div_lt_iff₀ hdenom).2 (by nlinarith only [hscaled])
  have hclose : 3 * (U ∆ T).card < T.card := by
    exact_mod_cast hclose_real
  have hsub : T ⊆ U ∪ (U ∆ T) := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact Finset.mem_union.mpr (Or.inl hxU)
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_symmDiff.mpr (Or.inr ⟨hx, hxU⟩)))
  have hcard : T.card ≤ U.card + (U ∆ T).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le U (U ∆ T))
  have hcardreal :
      (T.card : ℝ) ≤ (U.card : ℝ) + (((U ∆ T).card : ℝ)) := by
    exact_mod_cast hcard
  have hlarge :
      2 * (T.card : ℝ) ≤ 3 * (U.card : ℝ) := by
    linarith only [hcardreal, hclose_real]
  have hscaledlarge :=
    mul_le_mul_of_nonneg_left hlarge hα.le
  have hboundaryU :
      (SoficGroups.boundary X.generator U : ℝ) ≤
        α * (U.card : ℝ) := by
    change
      (SoficGroups.boundary X.generator
        (SoficGroups.KunSharpThresholdCut.upperLevel f t) : ℝ) ≤ _
    nlinarith only [hcut, hvariation, hscaledlarge]
  exact ⟨U, by simpa [f, χ] using hdistance,
    by simpa [q] using hquant, hclose, hboundaryU⟩

end KunRootedWordPower

namespace SourceCompressionRetainedDiscard

open Filter Topology
open scoped BigOperators symmDiff

end SourceCompressionRetainedDiscard

namespace SourceGeneratedWordCrossing

open Filter Topology
open scoped BigOperators

theorem action_list_prod_tendsto
    {G : Type*} [Group G]
    (A : SoficGroups.SoficApproximation G) (l : List G) :
    Tendsto
      (fun n =>
        SoficGroups.normalizedHamming
          ((A.model n).action l.prod)
          ((l.map (A.model n).action).prod))
      atTop (nhds 0) := by
  induction l with
  | nil =>
      simp [SoficGroups.PermutationModel.map_one,
        SoficGroups.normalizedHamming_self]
  | cons g l ih =>
      simp only [List.map_cons, List.prod_cons]
      have hupper : Tendsto
          (fun n =>
            SoficGroups.normalizedHamming
                ((A.model n).action (g * l.prod))
                ((A.model n).action g * (A.model n).action l.prod) +
              SoficGroups.normalizedHamming
                ((A.model n).action l.prod)
                ((l.map (A.model n).action).prod))
          atTop (nhds 0) := by
        simpa using (A.multiplicative g l.prod).add ih
      refine squeeze_zero
        (fun n => SoficGroups.normalizedHamming_nonneg _ _) ?_ hupper
      intro n
      have htriangle := SoficGroups.normalizedHamming_triangle
        ((A.model n).action (g * l.prod))
        ((A.model n).action g * (A.model n).action l.prod)
        ((A.model n).action g *
          (l.map (A.model n).action).prod)
      rw [SoficGroups.normalizedHamming_mul_left] at htriangle
      exact htriangle

end SourceGeneratedWordCrossing

namespace KunRootedUniversalToleranceNumerics

theorem rooted_graph_boundary_lt_of_slow_tolerance
    {h d q t N b c e : ℝ}
    (hh : 0 < h) (hd : 0 < d) (hq : q < 1)
    (ht : 0 < t)
    (hbad : 2 * d * b ≤ t)
    (hmissing : N - 2 * b ≤ c)
    (hboundary : e ≤ 3 * t)
    (hslow :
      5 * (4 + h *
        (216 / (d * (1 - q) ^ 2) + 1 / d)) * t ≤ h * N) :
    e < (d * (1 - q) ^ 2 / 288) * c := by
  let δ : ℝ := d * (1 - q) ^ 2
  let γ : ℝ := δ / 288
  let C : ℝ := 216 / δ + 1 / d
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hγ : 0 < γ := by
    dsimp [γ]
    positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hslowCscaled : h * (5 * C * t) ≤ h * N := by
    have hslow' : 5 * (4 + h * C) * t ≤ h * N := by
      simpa only [C, δ] using hslow
    nlinarith [mul_pos hh ht]
  have hslowC : 5 * C * t ≤ N :=
    le_of_mul_le_mul_left hslowCscaled hh
  have hb : 2 * b ≤ t / d := by
    apply (le_div_iff₀ hd).2
    nlinarith [hbad]
  have hgraph : N - t / d ≤ c := by
    linarith
  have hgraphscaled : γ * (N - t / d) ≤ γ * c :=
    mul_le_mul_of_nonneg_left hgraph hγ.le
  have hNscaled : γ * (5 * C * t) ≤ γ * N :=
    mul_le_mul_of_nonneg_left hslowC hγ.le
  have hγC : γ * C = (3 / 4 : ℝ) + γ / d := by
    change
      (δ / 288) * (216 / δ + 1 / d) =
        (3 / 4 : ℝ) + (δ / 288) / d
    field_simp [ne_of_gt hδ, ne_of_gt hd]
    ring
  have hidentity :
      γ * (5 * C * t) - γ * (t / d) =
        (15 / 4 : ℝ) * t + 4 * (γ / d) * t := by
    calc
      γ * (5 * C * t) - γ * (t / d) =
          5 * (γ * C) * t - (γ / d) * t := by ring
      _ = 5 * ((3 / 4 : ℝ) + γ / d) * t -
          (γ / d) * t := by rw [hγC]
      _ = (15 / 4 : ℝ) * t + 4 * (γ / d) * t := by ring
  have hpositive : 0 ≤ 4 * (γ / d) * t := by
    positivity
  have hstrict : 3 * t < γ * c := by
    nlinarith [hgraphscaled, hNscaled, hidentity]
  simpa only [γ, δ] using lt_of_le_of_lt hboundary hstrict

theorem rooted_graph_coefficient_small
    {d q : ℝ} (hd : 0 < d) (hq : q < 1) :
    0 < d * (1 - q) ^ 2 / 288 ∧
      216 * (d * (1 - q) ^ 2 / 288) < d * (1 - q) ^ 2 := by
  have hgap : 0 < d * (1 - q) ^ 2 := by
    positivity
  constructor
  · positivity
  · nlinarith

end KunRootedUniversalToleranceNumerics

namespace SourceBothCompressionNormalization

end SourceBothCompressionNormalization

namespace KunCompletedProductDiagonalSparseCut

open SoficGroups.KunDiagonalGoodRootGraphLoss
open SoficGroups.KunRootedIndicatorCrossing
open SoficGroups.KunRootedWordPower
open SoficGroups.KunThomInvariantOrthogonal
open scoped BigOperators symmDiff

universe u

def completedDiagonalPermutationHom {V : Type*} :
    Equiv.Perm V →* Equiv.Perm (V × V) where
  toFun p := p.prodCongr p
  map_one' := by
    ext z <;> rfl
  map_mul' := by
    intro p q
    ext z <;> rfl

def completedGoodPermutationGraphIndicator
    {V : Type*} [DecidableEq V]
    (T : Finset (V × V)) (z : V × V) : ℝ :=
  if z ∈ T then 1 else 0

def completedGoodPermutationGraphRootedModel
    {G ι V : Type u} [Fintype V] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (φ : G → Equiv.Perm V)
    (p : Equiv.Perm V) (B : Finset V) :
    RootedIndicatorMarkovModel G ι where
  carrier := V × V
  fintype := inferInstance
  generator i := completedDiagonalPermutationHom (σ i)
  indicator := completedGoodPermutationGraphIndicator
    (goodPermutationGraph p B)
  evaluation g := completedDiagonalPermutationHom (φ g)

theorem completedGoodPermutationGraphRootedModel_isGenerated
    {G ι V : Type u} [Group G] [Fintype ι]
    [Fintype V] [DecidableEq V]
    (s : ι → G) (w : G → List ι)
    (σ : ι → Equiv.Perm V) (φ : G → Equiv.Perm V)
    (hword : ∀ g : G, φ g = ((w g).map σ).prod)
    (hone : φ 1 = 1)
    (hgenerator : ∀ i : ι, φ (s i) = σ i)
    (p : Equiv.Perm V) (B : Finset V) :
    (completedGoodPermutationGraphRootedModel σ φ p B).IsGenerated s w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    change
      completedGoodPermutationGraphIndicator
          (goodPermutationGraph p B) z = 0 ∨
        completedGoodPermutationGraphIndicator
          (goodPermutationGraph p B) z = 1
    unfold completedGoodPermutationGraphIndicator
    by_cases hz : z ∈ goodPermutationGraph p B
    · exact Or.inr (if_pos hz)
    · exact Or.inl (if_neg hz)
  · intro g
    change
      completedDiagonalPermutationHom (φ g) =
        ((w g).map
          fun i : ι => completedDiagonalPermutationHom (σ i)).prod
    rw [hword g, map_list_prod, List.map_map]
    rfl
  · change
      completedDiagonalPermutationHom (φ 1) =
        (1 : Equiv.Perm (V × V))
    rw [hone, map_one]
  · intro i
    change
      completedDiagonalPermutationHom (φ (s i)) =
        completedDiagonalPermutationHom (σ i)
    rw [hgenerator i]

theorem completedGoodPermutationGraphRootedModel_isRootedAtRadius
    {G ι V : Type u} [Group G]
    [Fintype V] [DecidableEq V]
    (w : G → List ι) (σ : ι → Equiv.Perm V)
    (φ : G → Equiv.Perm V)
    (p : Equiv.Perm V) (B : Finset V) (r : ℕ)
    (hroot : ∀ a g : G,
      (w a).length + (w g).length + (w (a * g)).length ≤ r →
        ∀ x : V, x ∉ B →
          φ (a * g) x = (φ a * φ g) x) :
    (completedGoodPermutationGraphRootedModel
      σ φ p B).IsRootedAtRadius w r := by
  refine ⟨?_⟩
  intro a g hword z hz
  have hzreal :
      completedGoodPermutationGraphIndicator
        (goodPermutationGraph p B) z ≠ 0 := by
    intro hzero
    apply hz
    change
      (completedGoodPermutationGraphIndicator
        (goodPermutationGraph p B) z : ℂ) = 0
    exact_mod_cast hzero
  have hzgraph : z ∈ goodPermutationGraph p B := by
    by_contra hnot
    apply hzreal
    exact if_neg hnot
  have hgood : z.1 ∉ B ∧ z.2 ∉ B :=
    (Finset.mem_filter.mp hzgraph).2
  apply Prod.ext
  · exact hroot a g hword z.1 hgood.1
  · exact hroot a g hword z.2 hgood.2

theorem exists_completed_goodPermutationGraph_sparse_cut
    {G : Type u} [Group G]
    (P : SoficGroups.KazhdanPair.{u, u} G)
    (S : Finset G) (honeS : 1 ∈ S)
    (hcover : P.generators ⊆ S)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (w : G → List ↥S)
    (γ α : ℝ) (hγ : 0 < γ) (hα : 0 < α)
    (hγsmall :
      216 * γ <
        (S.card : ℝ) *
          (1 - kazhdanMarkovContractionFactor P S) ^ 2) :
    ∃ r : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V]
        (σ : ↥S → Equiv.Perm V) (φ : G → Equiv.Perm V),
      (∀ g : G, φ g = ((w g).map σ).prod) →
      φ 1 = 1 →
      (∀ i : ↥S, φ (i : G) = σ i) →
      ∀ (p : Equiv.Perm V) (B : Finset V),
      (∀ a g : G,
        (w a).length + (w g).length + (w (a * g)).length ≤ r →
          ∀ x : V, x ∉ B →
            φ (a * g) x = (φ a * φ g) x) →
      let T := goodPermutationGraph p B
      T.Nonempty →
      (SoficGroups.boundary
        (fun i : ↥S => (σ i).prodCongr (σ i)) T : ℝ) <
          γ * (T.card : ℝ) →
      ∃ U : Finset (V × V),
        (((U ∆ T).card : ℝ)) ≤
          72 * (SoficGroups.boundary
            (fun i : ↥S => (σ i).prodCongr (σ i)) T : ℝ) /
              ((S.card : ℝ) *
                (1 - kazhdanMarkovContractionFactor P S) ^ 2) ∧
        3 * (U ∆ T).card < T.card ∧
        (SoficGroups.boundary
          (fun i : ↥S => (σ i).prodCongr (σ i)) U : ℝ) ≤
            α * (U.card : ℝ) := by
  classical
  obtain ⟨k, r, hr⟩ :=
    exists_rooted_word_radius_sparse_cut_of_boundary
      P S honeS hcover hsymmetric w γ α hγ hα hγsmall
  refine ⟨r, ?_⟩
  intro V _ _ σ φ hword hone hgenerator p B hroot
  have hproductInstance :
      (instDecidableEqProd : DecidableEq (V × V)) =
        Classical.decEq (V × V) :=
    Subsingleton.elim _ _
  letI : DecidableEq (V × V) := Classical.decEq (V × V)
  dsimp only
  intro hT hboundary
  rw [hproductInstance] at hboundary ⊢
  let X : RootedIndicatorMarkovModel G ↥S :=
    completedGoodPermutationGraphRootedModel σ φ p B
  let T : Finset X.carrier := goodPermutationGraph p B
  have hgenerated : X.IsGenerated (fun i : ↥S => (i : G)) w :=
    completedGoodPermutationGraphRootedModel_isGenerated
      (fun i : ↥S => (i : G)) w σ φ
        hword hone hgenerator p B
  have hrooted : X.IsRootedAtRadius w r :=
    completedGoodPermutationGraphRootedModel_isRootedAtRadius
      w σ φ p B r hroot
  have hindicator : ∀ z : X.carrier,
      X.indicator z = if z ∈ T then (1 : ℝ) else 0 := by
    intro z
    by_cases hz : z ∈ goodPermutationGraph p B
    · have hzT : z ∈ T := hz
      rw [if_pos hzT]
      change
        completedGoodPermutationGraphIndicator
          (goodPermutationGraph p B) z = 1
      exact if_pos hz
    · have hzT : z ∉ T := hz
      rw [if_neg hzT]
      change
        completedGoodPermutationGraphIndicator
          (goodPermutationGraph p B) z = 0
      exact if_neg hz
  have hT' : T.Nonempty := hT
  have hboundary' :
      (SoficGroups.boundary X.generator T : ℝ) <
        γ * (T.card : ℝ) := by
    change
      (SoficGroups.boundary
        (fun i : ↥S => (σ i).prodCongr (σ i))
        (goodPermutationGraph p B) : ℝ) <
          γ * ((goodPermutationGraph p B).card : ℝ)
    exact hboundary
  obtain ⟨U, _hmarkov, hdistance, hclose, hcut⟩ :=
    hr X hgenerated hrooted T hT' hindicator hboundary'
  refine ⟨U, ?_, ?_, ?_⟩
  · exact hdistance
  · exact hclose
  · exact hcut

end KunCompletedProductDiagonalSparseCut

namespace KunTransportedAmbientOverlap

open Filter Topology
open scoped BigOperators symmDiff

end KunTransportedAmbientOverlap

namespace KunUniformCompletedRootRadiusImprovement

open SoficGroups.KunDiagonalGoodRootGraphLoss
open SoficGroups.KunThomInvariantOrthogonal
open scoped BigOperators symmDiff

universe u

theorem exists_uniform_radius_hasAlmostCentralizerImprovement
    {G : Type u} [Group G]
    (P : SoficGroups.KazhdanPair.{u, u} G)
    (S : Finset G) (honeS : 1 ∈ S)
    (hcover : P.generators ⊆ S)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (w : G → List ↥S)
    (h α : ℝ) (hpositive : 0 < h) (hα : 0 < α) :
    ∃ r : ℕ,
      ∀ (V : Type u) [Fintype V] [Nonempty V] [DecidableEq V]
        (σ : ↥S → Equiv.Perm V) (φ : G → Equiv.Perm V)
        (tolerance : ℕ) (B : Finset V),
      (∀ g : G, φ g = ((w g).map σ).prod) →
      φ 1 = 1 →
      (∀ i : ↥S, φ (i : G) = σ i) →
      (∀ A : Finset V,
        h * min (A.card : ℝ)
          ((Fintype.card V : ℝ) - A.card) ≤
            (SoficGroups.boundary σ A : ℝ)) →
      (5 * (4 + h *
        (216 / ((S.card : ℝ) *
          (1 - kazhdanMarkovContractionFactor P S) ^ 2) +
            1 / (S.card : ℝ))) * (tolerance : ℝ) ≤
              h * (Fintype.card V : ℝ)) →
      (tolerance = 0 ∨
        (0 < (tolerance : ℝ) ∧
          α ≤ h * (tolerance : ℝ) /
            (2 * (h + 8 * (S.card : ℝ)) *
              (Fintype.card V : ℝ)) ∧
          2 * (S.card : ℝ) * (B.card : ℝ) ≤
            (tolerance : ℝ) ∧
          ∀ a g : G,
            (w a).length + (w g).length +
                (w (a * g)).length ≤ r →
              ∀ x : V, x ∉ B →
                φ (a * g) x = (φ a * φ g) x)) →
      SoficGroups.HasAlmostCentralizerImprovement σ tolerance := by
  classical
  letI : Nonempty (↥S) := ⟨⟨1, honeS⟩⟩
  let d : ℝ := S.card
  let q : ℝ := kazhdanMarkovContractionFactor P S
  let γ : ℝ := d * (1 - q) ^ 2 / 288
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast Finset.card_pos.mpr ⟨1, honeS⟩
  have hq : q < 1 := by
    exact kazhdanMarkovContractionFactor_lt_one
      P S ⟨1, honeS⟩
  have hγpair :=
    SoficGroups.KunRootedUniversalToleranceNumerics.rooted_graph_coefficient_small
      hd hq
  have hγ : 0 < γ := by
    simpa only [γ] using hγpair.1
  have hγsmall :
      216 * γ < (S.card : ℝ) * (1 - q) ^ 2 := by
    simpa only [γ, d] using hγpair.2
  obtain ⟨r, hspectral⟩ :=
    SoficGroups.KunCompletedProductDiagonalSparseCut.exists_completed_goodPermutationGraph_sparse_cut
      P S honeS hcover hsymmetric w γ α hγ hα
        (by simpa only [q] using hγsmall)
  refine ⟨r, ?_⟩
  intro V _ _ _ σ φ tolerance B hword hone hgenerator
    hexp hslow hcase
  rcases hcase with htzero | ⟨ht, htarget, hbadS, hlocal⟩
  · subst tolerance
    exact SoficGroups.KunCompletedPrunedComponent.hasAlmostCentralizerImprovement_zero σ
  have hbad :
      2 * (Fintype.card (↥S) : ℝ) * (B.card : ℝ) ≤
        (tolerance : ℝ) := by
    simpa only [Fintype.card_coe] using hbadS
  have hslowq :
      5 * (4 + h *
        (216 / ((Fintype.card (↥S) : ℝ) * (1 - q) ^ 2) +
          1 / (Fintype.card (↥S) : ℝ))) *
            (tolerance : ℝ) ≤
              h * (Fintype.card V : ℝ) := by
    simpa only [Fintype.card_coe, q] using hslow
  apply
    SoficGroups.KunUniversalGoodRootReferenceCuts.hasAlmostCentralizerImprovement_of_universal_good_root_thresholds
      σ tolerance h q hpositive hq B
      (fun p => goodPermutationGraph p B) hexp
      hbad
      (fun p => goodPermutationGraph_subset p B)
      (fun p => card_permutationGraph_sdiff_goodPermutationGraph_le p B)
      (fun p =>
        boundary_goodPermutationGraph_le_commutationDefect_add σ p B)
      hslowq
  intro p hp
  let T : Finset (V × V) := goodPermutationGraph p B
  have hcard :
      (Fintype.card V : ℝ) - 2 * (B.card : ℝ) ≤
        (T.card : ℝ) := by
    exact card_goodPermutationGraph_ge_card_sub_twice_bad p B
  have hboundary :
      (SoficGroups.boundary
        (fun i : ↥S => (σ i).prodCongr (σ i)) T : ℝ) ≤
          3 * (tolerance : ℝ) := by
    have hbound :=
      boundary_goodPermutationGraph_le_commutationDefect_add σ p B
    have hbound_real :
        (SoficGroups.boundary
          (fun i : ↥S => (σ i).prodCongr (σ i)) T : ℝ) ≤
          (SoficGroups.permutationCommutationDefect σ p : ℝ) +
            2 * (Fintype.card (↥S) : ℝ) * (B.card : ℝ) := by
      exact_mod_cast hbound
    have hp_real :
        (SoficGroups.permutationCommutationDefect σ p : ℝ) ≤
          2 * (tolerance : ℝ) := by
      exact_mod_cast hp
    linarith
  have hsparse :
      (SoficGroups.boundary
        (fun i : ↥S => (σ i).prodCongr (σ i)) T : ℝ) <
          γ * (T.card : ℝ) := by
    have hslowS :
        5 * (4 + h *
          (216 / (d * (1 - q) ^ 2) + 1 / d)) *
            (tolerance : ℝ) ≤
              h * (Fintype.card V : ℝ) := by
      simpa only [d, q] using hslow
    have hbad' :
        2 * d * (B.card : ℝ) ≤ (tolerance : ℝ) := by
      simpa only [d] using hbadS
    have hs :=
      SoficGroups.KunRootedUniversalToleranceNumerics.rooted_graph_boundary_lt_of_slow_tolerance
        hpositive hd hq ht hbad' hcard hboundary hslowS
    simpa only [γ] using hs
  have hT : T.Nonempty := by
    apply Finset.card_pos.mp
    have hnonnegative :
        0 ≤ (SoficGroups.boundary
          (fun i : ↥S => (σ i).prodCongr (σ i)) T : ℝ) := by
      positivity
    have hpositiveT : 0 < (T.card : ℝ) := by
      nlinarith
    exact_mod_cast hpositiveT
  obtain ⟨U, hreference, _hclose, hcut⟩ :=
    hspectral V σ φ hword hone hgenerator p B hlocal hT hsparse
  refine ⟨U, ?_, ?_⟩
  · simpa only [T, q, Fintype.card_coe] using hreference
  · calc
      (SoficGroups.boundary
        (fun i : ↥S => (σ i).prodCongr (σ i)) U : ℝ) ≤
          α * (U.card : ℝ) := hcut
      _ ≤ (h * (tolerance : ℝ) /
          (2 * (h + 8 * (Fintype.card (↥S) : ℝ)) *
            (Fintype.card V : ℝ))) * (U.card : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        simpa only [Fintype.card_coe] using htarget

end KunUniformCompletedRootRadiusImprovement

namespace CompletedChosenWordLocalRoot

open Filter Topology
open scoped BigOperators

theorem normalizedHamming_mul_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (p p' q q' : Equiv.Perm V) :
    SoficGroups.normalizedHamming (p * q) (p' * q') ≤
      SoficGroups.normalizedHamming p p' +
        SoficGroups.normalizedHamming q q' := by
  calc
    SoficGroups.normalizedHamming (p * q) (p' * q') ≤
        SoficGroups.normalizedHamming (p * q) (p' * q) +
          SoficGroups.normalizedHamming (p' * q) (p' * q') :=
      SoficGroups.normalizedHamming_triangle _ _ _
    _ = SoficGroups.normalizedHamming p p' +
        SoficGroups.normalizedHamming q q' := by
      rw [SoficGroups.normalizedHamming_mul_right,
        SoficGroups.normalizedHamming_mul_left]

theorem list_permutation_hamming_tendsto
    (V : ℕ → Type*)
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {ι : Type*}
    (σ τ : ∀ n, ι → Equiv.Perm (V n))
    (hletter : ∀ i : ι,
      Tendsto
        (fun n => SoficGroups.normalizedHamming (σ n i) (τ n i))
        atTop (nhds 0))
    (l : List ι) :
    Tendsto
      (fun n => SoficGroups.normalizedHamming
        ((l.map (σ n)).prod) ((l.map (τ n)).prod))
      atTop (nhds 0) := by
  induction l with
  | nil =>
      simp [SoficGroups.normalizedHamming_self]
  | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      have hupper : Tendsto
          (fun n =>
            SoficGroups.normalizedHamming (σ n i) (τ n i) +
              SoficGroups.normalizedHamming
                ((l.map (σ n)).prod) ((l.map (τ n)).prod))
          atTop (nhds 0) := by
        simpa using (hletter i).add ih
      refine squeeze_zero
        (fun n => SoficGroups.normalizedHamming_nonneg _ _) ?_ hupper
      intro n
      exact normalizedHamming_mul_le
        (σ n i) (τ n i)
        ((l.map (σ n)).prod) ((l.map (τ n)).prod)

theorem approximate_action_list_prod_tendsto
    {G : Type*} [Group G]
    (V : ℕ → Type*)
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (p : ∀ n, G → Equiv.Perm (V n))
    (hone : ∀ n, p n 1 = 1)
    (hmul : ∀ a g : G,
      Tendsto
        (fun n => SoficGroups.normalizedHamming
          (p n (a * g)) (p n a * p n g))
        atTop (nhds 0))
    (l : List G) :
    Tendsto
      (fun n => SoficGroups.normalizedHamming
        (p n l.prod) ((l.map (p n)).prod))
      atTop (nhds 0) := by
  induction l with
  | nil =>
      simp [hone, SoficGroups.normalizedHamming_self]
  | cons a l ih =>
      simp only [List.map_cons, List.prod_cons]
      have hupper : Tendsto
          (fun n =>
            SoficGroups.normalizedHamming
                (p n (a * l.prod)) (p n a * p n l.prod) +
              SoficGroups.normalizedHamming
                (p n l.prod) ((l.map (p n)).prod))
          atTop (nhds 0) := by
        simpa using (hmul a l.prod).add ih
      refine squeeze_zero
        (fun n => SoficGroups.normalizedHamming_nonneg _ _) ?_ hupper
      intro n
      have h := SoficGroups.normalizedHamming_triangle
        (p n (a * l.prod))
        (p n a * p n l.prod)
        (p n a * (l.map (p n)).prod)
      rw [SoficGroups.normalizedHamming_mul_left] at h
      exact h

def chosenWordEvaluation
    {G ι V : Type*}
    (σ : ι → Equiv.Perm V) (w : G → List ι) (g : G) :
    Equiv.Perm V :=
  ((w g).map σ).prod

theorem chosenWordEvaluation_tendsto_action
    {G ι : Type*} [Group G]
    (V : ℕ → Type*)
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (p : ∀ n, G → Equiv.Perm (V n))
    (hone : ∀ n, p n 1 = 1)
    (hmul : ∀ a g : G,
      Tendsto
        (fun n => SoficGroups.normalizedHamming
          (p n (a * g)) (p n a * p n g))
        atTop (nhds 0))
    (s : ι → G) (w : G → List ι)
    (hw : ∀ g : G, ((w g).map s).prod = g)
    (σ : ∀ n, ι → Equiv.Perm (V n))
    (hletter : ∀ i : ι,
      Tendsto
        (fun n => SoficGroups.normalizedHamming
          (σ n i) (p n (s i)))
        atTop (nhds 0))
    (g : G) :
    Tendsto
      (fun n => SoficGroups.normalizedHamming
        (chosenWordEvaluation (σ n) w g) (p n g))
      atTop (nhds 0) := by
  have hσ : Tendsto
      (fun n => SoficGroups.normalizedHamming
        (chosenWordEvaluation (σ n) w g)
        (((w g).map fun i => p n (s i)).prod))
      atTop (nhds 0) := by
    exact list_permutation_hamming_tendsto V
      σ (fun n i => p n (s i)) hletter (w g)
  have hp : Tendsto
      (fun n => SoficGroups.normalizedHamming
        (p n g) (((w g).map fun i => p n (s i)).prod))
      atTop (nhds 0) := by
    have h := approximate_action_list_prod_tendsto
      V p hone hmul ((w g).map s)
    simpa [List.map_map, Function.comp_def, hw g] using h
  have hp' : Tendsto
      (fun n => SoficGroups.normalizedHamming
        (((w g).map fun i => p n (s i)).prod) (p n g))
      atTop (nhds 0) := by
    have heq :
        (fun n => SoficGroups.normalizedHamming
          (((w g).map fun i => p n (s i)).prod) (p n g)) =
        (fun n => SoficGroups.normalizedHamming
          (p n g) (((w g).map fun i => p n (s i)).prod)) := by
      funext n
      exact SoficGroups.normalizedHamming_comm _ _
    rw [heq]
    exact hp
  have hupper : Tendsto
      (fun n =>
        SoficGroups.normalizedHamming
          (chosenWordEvaluation (σ n) w g)
          (((w g).map fun i => p n (s i)).prod) +
        SoficGroups.normalizedHamming
          (((w g).map fun i => p n (s i)).prod) (p n g))
      atTop (nhds 0) := by
    simpa using hσ.add hp'
  exact squeeze_zero
    (fun n => SoficGroups.normalizedHamming_nonneg _ _)
    (fun n => SoficGroups.normalizedHamming_triangle _ _ _)
    hupper

theorem chosenWordEvaluation_multiplicative_tendsto
    {G ι : Type*} [Group G]
    (V : ℕ → Type*)
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (p : ∀ n, G → Equiv.Perm (V n))
    (hone : ∀ n, p n 1 = 1)
    (hmul : ∀ a g : G,
      Tendsto
        (fun n => SoficGroups.normalizedHamming
          (p n (a * g)) (p n a * p n g))
        atTop (nhds 0))
    (s : ι → G) (w : G → List ι)
    (hw : ∀ g : G, ((w g).map s).prod = g)
    (σ : ∀ n, ι → Equiv.Perm (V n))
    (hletter : ∀ i : ι,
      Tendsto
        (fun n => SoficGroups.normalizedHamming
          (σ n i) (p n (s i)))
        atTop (nhds 0))
    (a g : G) :
    Tendsto
      (fun n => SoficGroups.normalizedHamming
        (chosenWordEvaluation (σ n) w (a * g))
        (chosenWordEvaluation (σ n) w a *
          chosenWordEvaluation (σ n) w g))
      atTop (nhds 0) := by
  let φ : ∀ n, G → Equiv.Perm (V n) :=
    fun n k => chosenWordEvaluation (σ n) w k
  have hφ (k : G) : Tendsto
      (fun n => SoficGroups.normalizedHamming (φ n k) (p n k))
      atTop (nhds 0) :=
    chosenWordEvaluation_tendsto_action
      V p hone hmul s w hw σ hletter k
  have hpa : Tendsto
      (fun n => SoficGroups.normalizedHamming (p n a) (φ n a))
      atTop (nhds 0) := by
    have heq :
        (fun n => SoficGroups.normalizedHamming (p n a) (φ n a)) =
        (fun n => SoficGroups.normalizedHamming (φ n a) (p n a)) := by
      funext n
      exact SoficGroups.normalizedHamming_comm _ _
    rw [heq]
    exact hφ a
  have hpg : Tendsto
      (fun n => SoficGroups.normalizedHamming (p n g) (φ n g))
      atTop (nhds 0) := by
    have heq :
        (fun n => SoficGroups.normalizedHamming (p n g) (φ n g)) =
        (fun n => SoficGroups.normalizedHamming (φ n g) (p n g)) := by
      funext n
      exact SoficGroups.normalizedHamming_comm _ _
    rw [heq]
    exact hφ g
  have hupper : Tendsto
      (fun n =>
        SoficGroups.normalizedHamming
          (φ n (a * g)) (p n (a * g)) +
        (SoficGroups.normalizedHamming
          (p n (a * g)) (p n a * p n g) +
        (SoficGroups.normalizedHamming (p n a) (φ n a) +
          SoficGroups.normalizedHamming (p n g) (φ n g))))
      atTop (nhds 0) := by
    simpa using (hφ (a * g)).add
      ((hmul a g).add (hpa.add hpg))
  change Tendsto
    (fun n => SoficGroups.normalizedHamming
      (φ n (a * g)) (φ n a * φ n g)) atTop (nhds 0)
  refine squeeze_zero
    (fun n => SoficGroups.normalizedHamming_nonneg _ _) ?_ hupper
  intro n
  calc
    SoficGroups.normalizedHamming
        (φ n (a * g)) (φ n a * φ n g) ≤
      SoficGroups.normalizedHamming
        (φ n (a * g)) (p n (a * g)) +
      SoficGroups.normalizedHamming
        (p n (a * g)) (φ n a * φ n g) :=
      SoficGroups.normalizedHamming_triangle _ _ _
    _ ≤ SoficGroups.normalizedHamming
        (φ n (a * g)) (p n (a * g)) +
      (SoficGroups.normalizedHamming
        (p n (a * g)) (p n a * p n g) +
        SoficGroups.normalizedHamming
          (p n a * p n g) (φ n a * φ n g)) := by
      gcongr
      exact SoficGroups.normalizedHamming_triangle _ _ _
    _ ≤ SoficGroups.normalizedHamming
        (φ n (a * g)) (p n (a * g)) +
      (SoficGroups.normalizedHamming
        (p n (a * g)) (p n a * p n g) +
        (SoficGroups.normalizedHamming (p n a) (φ n a) +
          SoficGroups.normalizedHamming (p n g) (φ n g))) := by
      gcongr
      exact normalizedHamming_mul_le
        (p n a) (φ n a) (p n g) (φ n g)

end CompletedChosenWordLocalRoot

namespace CompletedSourceChosenWordRestrictionTransfer

open Filter Topology
open SoficGroups.MatchedComponentCompletion
open SoficGroups.MatchedComponentExitBudget
open SoficGroups.MatchedFirstStageWordRadiusTransfer
open scoped BigOperators

end CompletedSourceChosenWordRestrictionTransfer

namespace CompletedSourceFinalGeneratorTransfer

open Filter Topology
open SoficGroups.MatchedComponentCompletion
open SoficGroups.CompletedSourceChosenWordRestrictionTransfer

end CompletedSourceFinalGeneratorTransfer

namespace CompletedPrescribedSpectralRadiusSchedule

open Filter Topology
open scoped Pointwise

theorem mem_generator_pow_of_chosen_word_length
    {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (hone : 1 ∈ S)
    (w : G → List ↥S)
    (hw : ∀ a : G,
      ((w a).map fun i : ↥S => (i : G)).prod = a)
    {a : G} {r : ℕ} (ha : (w a).length ≤ r) :
    a ∈ S ^ r := by
  have hprod : ∀ l : List ↥S,
      ((l.map fun i : ↥S => (i : G)).prod) ∈ S ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
        simpa [pow_succ', List.prod_cons] using
          (Finset.mul_mem_mul i.property ih)
  apply Finset.pow_subset_pow_right hone ha
  simpa only [hw a] using hprod (w a)

end CompletedPrescribedSpectralRadiusSchedule

namespace KunSourceUnconditionalFullDecomposition

section

open Filter Topology
open SoficGroups.KunActualSoficRootRadius
open SoficGroups.KunActualRootedModelBridge
open SoficGroups.KunRootedWordPower
open SoficGroups.KunThomInvariantOrthogonal
open scoped BigOperators symmDiff

theorem exists_source_sparse_cut_at_radius
    {G : Type} [Group G] [DecidableEq G]
    (P : SoficGroups.KazhdanPair.{0, 0} G)
    (S : Finset G) (hone : 1 ∈ S)
    (hcover : P.generators ⊆ S)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (hgenerates : Subgroup.closure (S : Set G) = ⊤)
    (γ α : ℝ) (hγ : 0 < γ) (hα : 0 < α)
    (hsmall :
      216 * γ <
        (S.card : ℝ) *
          (1 - kazhdanMarkovContractionFactor P S) ^ 2) :
    ∃ r : ℕ,
      ∀ (A : SoficGroups.SoficApproximation G) (n : ℕ)
        (T : Finset (Fin (A.model n).size)),
      Disjoint T
        (chosenCayleyRadiusBad A S
          (symmetricGeneratorWord S hsymmetric hgenerates) n r) →
      (SoficGroups.boundary
        (fun i : ↥S => (A.model n).action (i : G)) T : ℝ) <
          γ * (T.card : ℝ) →
      ∃ U : Finset (Fin (A.model n).size),
        3 * (U ∆ T).card < T.card ∧
          (SoficGroups.boundary
            (fun i : ↥S => (A.model n).action (i : G)) U : ℝ) ≤
              α * (U.card : ℝ) := by
  classical
  obtain ⟨k, r, hr⟩ :=
    exists_rooted_word_radius_sparse_cut_of_boundary
      P S hone hcover hsymmetric
      (symmetricGeneratorWord S hsymmetric hgenerates)
      γ α hγ hα hsmall
  refine ⟨r, ?_⟩
  intro A n T hgood hboundary
  have hvertexInstance :
      (instDecidableEqFin (A.model n).size :
        DecidableEq (Fin (A.model n).size)) =
          Classical.decEq (Fin (A.model n).size) :=
    Subsingleton.elim _ _
  letI : DecidableEq (Fin (A.model n).size) :=
    Classical.decEq (Fin (A.model n).size)
  rw [hvertexInstance] at hboundary ⊢
  have hT : T.Nonempty := by
    by_contra hnot
    have hempty : T = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hnot
    subst T
    simp [SoficGroups.boundary] at hboundary
  let X :=
    sourceRootedIndicatorMarkovModel
      A S hsymmetric hgenerates n T
  have hgenerated :
      X.IsGenerated (fun i : ↥S => (i : G))
        (symmetricGeneratorWord S hsymmetric hgenerates) :=
    sourceRootedIndicatorMarkovModel_isGenerated
      A S hsymmetric hgenerates n T
  have hrooted :
      X.IsRootedAtRadius
        (symmetricGeneratorWord S hsymmetric hgenerates) r :=
    sourceRootedIndicatorMarkovModel_isRootedAtRadius
      A S hone hsymmetric hgenerates n r T hgood
  have hboundary' :
      (SoficGroups.boundary X.generator T : ℝ) <
        γ * (T.card : ℝ) := by
    change
      (SoficGroups.boundary
        (fun i : ↥S => (A.model n).action (i : G)) T : ℝ) <
          γ * (T.card : ℝ)
    exact hboundary
  obtain ⟨U, _hmarkov, _hreference, hclose, hcut⟩ :=
    hr X hgenerated hrooted T hT
      (by
        intro x
        dsimp only [X, sourceRootedIndicatorMarkovModel,
          sourceFiniteIndicator]
        split
        next hleft =>
          split
          next => rfl
          next hright =>
            exfalso
            apply hright
            exact Finset.mem_def.mpr (Finset.mem_def.mp hleft)
        next hleft =>
          split
          next hright =>
            exfalso
            apply hleft
            exact Finset.mem_def.mpr (Finset.mem_def.mp hright)
          next => rfl)
      hboundary'
  exact ⟨U, hclose, hcut⟩

theorem exists_source_full_finpartition_sequence_of_kazhdan
    {G : Type} [Group G] [DecidableEq G]
    (A : SoficGroups.SoficApproximation G)
    (P : SoficGroups.KazhdanPair.{0, 0} G)
    (S : Finset G) (hone : 1 ∈ S)
    (hcover : P.generators ⊆ S)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (hgenerates : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (γ : ℝ)
      (Q : (n : ℕ) →
        Finpartition
          (Finset.univ : Finset (Fin (A.model n).size))),
      0 < γ ∧
        (∀ n, ∀ C ∈ (Q n).parts,
          ∀ E : Finset (Fin (A.model n).size),
            E ⊆ C →
            2 * E.card ≤ C.card →
            γ * (E.card : ℝ) ≤
              (SoficGroups.boundary
                (fun i : ↥S =>
                  (A.model n).action (i : G)) E : ℝ)) ∧
        Tendsto
          (fun n =>
            (∑ C ∈ (Q n).parts,
              (SoficGroups.boundary
                (fun i : ↥S =>
                  (A.model n).action (i : G)) C : ℝ)) /
                  (A.model n).size)
          atTop (𝓝 0) := by
  classical
  letI : Nonempty (↥S) := ⟨⟨1, hone⟩⟩
  let q : ℝ := kazhdanMarkovContractionFactor P S
  let γ : ℝ := (S.card : ℝ) * (1 - q) ^ 2 / 288
  have hq : q < 1 :=
    kazhdanMarkovContractionFactor_lt_one P S ⟨1, hone⟩
  have hd : 0 < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, hone⟩
  have hγ : 0 < γ := by
    dsimp [γ]
    positivity
  have hsmall :
      216 * γ <
        (S.card : ℝ) *
          (1 - kazhdanMarkovContractionFactor P S) ^ 2 := by
    have hgap : 0 < (S.card : ℝ) * (1 - q) ^ 2 := by
      positivity
    dsimp [γ, q]
    nlinarith
  let α : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hα (j : ℕ) : 0 < α j := by
    dsimp [α]
    positivity
  have hαzero : Tendsto α atTop (𝓝 0) := by
    simpa [α] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hsparse (j : ℕ) :=
    exists_source_sparse_cut_at_radius
      P S hone hcover hsymmetric hgenerates
      γ (α j) hγ (hα j) hsmall
  let radius : ℕ → ℕ := fun j => (hsparse j).choose
  let w : G → List ↥S :=
    symmetricGeneratorWord S hsymmetric hgenerates
  have hw : ∀ g : G,
      ((w g).map fun i : ↥S => (i : G)).prod = g := by
    intro g
    exact symmetricGeneratorWord_prod S hsymmetric hgenerates g
  let e : ℕ → ℕ → ℝ := fun n j =>
    ((chosenCayleyRadiusBad A S w n (radius j)).card : ℝ) /
      (A.model n).size
  have henonnegative : ∀ n j, 0 ≤ e n j := by
    intro n j
    dsimp [e]
    positivity
  have hezero (j : ℕ) :
      Tendsto (fun n => e n j) atTop (𝓝 0) := by
    simpa only [e] using
      chosenCayleyRadiusBad_density_tendsto_zero
        A S w hw (radius j)
  obtain ⟨m, hm, he⟩ :=
    SoficGroups.exists_diverging_radius_with_vanishing_diagonal_error
      e henonnegative hezero
  let B : (n : ℕ) → Finset (Fin (A.model n).size) :=
    fun n => chosenCayleyRadiusBad A S w n (radius (m n))
  let a : ℕ → ℝ := fun n => α (m n)
  let σ : (n : ℕ) → ↥S → Equiv.Perm (Fin (A.model n).size) :=
    fun n i => (A.model n).action (i : G)
  letI (n : ℕ) : Nonempty (Fin (A.model n).size) :=
    ⟨⟨0, (A.model n).size_pos⟩⟩
  have hazero : Tendsto a atTop (𝓝 0) := by
    exact hαzero.comp hm
  have hbad :
      Tendsto
        (fun n =>
          ((B n).card : ℝ) /
            Fintype.card (Fin (A.model n).size))
        atTop (𝓝 0) := by
    simpa only [B, e, Fintype.card_fin] using he
  have himprove :
      ∀ n (T : Finset (Fin (A.model n).size)),
        T ⊆ Finset.univ \ B n →
        (SoficGroups.boundary (σ n) T : ℝ) <
          γ * (T.card : ℝ) →
        ∃ U : Finset (Fin (A.model n).size),
          3 * (U ∆ T).card < T.card ∧
            (SoficGroups.boundary (σ n) U : ℝ) ≤
              a n * (U.card : ℝ) := by
    intro n T hT hboundary
    have hdisjoint : Disjoint T (B n) := by
      apply Finset.disjoint_left.mpr
      intro x hx hbadx
      exact (Finset.mem_sdiff.mp (hT hx)).2 hbadx
    have hgood :
        Disjoint T
          (chosenCayleyRadiusBad A S
            (symmetricGeneratorWord S hsymmetric hgenerates)
            n ((hsparse (m n)).choose)) := by
      simpa only [B, w, radius] using hdisjoint
    have hboundary' :
        (SoficGroups.boundary
          (fun i : ↥S => (A.model n).action (i : G)) T : ℝ) <
            γ * (T.card : ℝ) := by
      simpa only [σ] using hboundary
    obtain ⟨U, hclose, hcut⟩ :=
      (hsparse (m n)).choose_spec A n T hgood hboundary'
    refine ⟨U, hclose, ?_⟩
    simpa only [σ, a] using hcut
  obtain ⟨Q, hγ', hQ, hbudget⟩ :=
    SoficGroups.KunResidualExpanderDecomposition.exists_expanding_full_finpartition_sequence
        (↥S) (fun n => Fin (A.model n).size)
        σ B γ hγ a
        (fun n => (hα (m n)).le)
        hazero hbad himprove
  refine ⟨γ, Q, hγ', ?_, ?_⟩
  · simpa only [σ] using hQ
  · simpa only [σ, Fintype.card_fin] using hbudget

end

section

open Filter Topology

end

end KunSourceUnconditionalFullDecomposition

namespace KunActualCompressedSourceGroupFoundations

universe v

end KunActualCompressedSourceGroupFoundations

namespace KunExactKazhdanGeneratorChange

universe u v

end KunExactKazhdanGeneratorChange

namespace KunExactActualSourceAmbientGenerators

section

open SoficGroups.KunExactKazhdanGeneratorChange

end

section

end

end KunExactActualSourceAmbientGenerators

namespace KunUnconditionalActualSourceGeneratorData

open SoficGroups.KunExactKazhdanGeneratorChange
open SoficGroups.KunExactActualSourceAmbientGenerators

end KunUnconditionalActualSourceGeneratorData

namespace SourceCommonComponentComparisonBad

open Filter Topology
open scoped BigOperators

end SourceCommonComponentComparisonBad

namespace SourceCommonOffsetMidrankEnergy

open Filter Topology
open scoped BigOperators

end SourceCommonOffsetMidrankEnergy

namespace SourceCommonComponentRankNoBad

open Filter Topology
open scoped BigOperators

end SourceCommonComponentRankNoBad

namespace KunPositiveWordMidrankEnergy

open Filter Topology
open scoped BigOperators

end KunPositiveWordMidrankEnergy

namespace KunAdditiveMedianPoincare

open SoficGroups.CheegerPoincare
open Filter Topology
open scoped BigOperators

end KunAdditiveMedianPoincare

namespace KunCompletedComponentMidrankVariation

open Filter Topology
open scoped BigOperators

end KunCompletedComponentMidrankVariation

namespace KunGlobalActualAdditiveMidrankVariance

open Filter Topology
open scoped BigOperators

end KunGlobalActualAdditiveMidrankVariance

namespace KunCommonRankArcInvariance

open Filter Topology
open scoped BigOperators

end KunCommonRankArcInvariance

namespace ChosenCayleyMatchedComponentRealization

open Filter Topology
open SoficGroups.KunActualSoficRootRadius
open SoficGroups.KunResidualRetainedSelection
open scoped BigOperators Pointwise symmDiff

end ChosenCayleyMatchedComponentRealization

namespace CanonicalProductRadiusBadMatchedCapture

open Filter Topology
open SoficGroups.KunActualSoficRootRadius
open SoficGroups.ChosenCayleyMatchedComponentRealization
open SoficGroups.MatchedComponentCompletion
open SoficGroups.MatchedComponentExitBudget
open scoped BigOperators Pointwise symmDiff

end CanonicalProductRadiusBadMatchedCapture

namespace CompletedSelectedCentralizerPairwiseSource

open Filter Topology
open SoficGroups.MatchedComponentCompletion
open SoficGroups.MatchedFirstStageWordRadiusTransfer
open SoficGroups.CanonicalProductRadiusBadMatchedCapture
open scoped BigOperators Pointwise

end CompletedSelectedCentralizerPairwiseSource

namespace KunActualSelectedCentralizerFiniteModel

open Filter Topology

end KunActualSelectedCentralizerFiniteModel

namespace SourceTopLevelCompression

open Filter

end SourceTopLevelCompression

namespace ThompsonFFiniteQuotient

variable {G : Type*} [Group G]

end ThompsonFFiniteQuotient

namespace ThompsonFTwoRelatorLEF

open scoped commutatorElement

end ThompsonFTwoRelatorLEF

namespace ThompsonFLocalWitness

open ThompsonPrefixInsertion

end ThompsonFLocalWitness

section

end

namespace KunUnconditionalActualSourceDecomposition

open Filter Topology
open SoficGroups.KunSourceUnconditionalFullDecomposition
open SoficGroups.KunExactActualSourceAmbientGenerators
open SoficGroups.KunUnconditionalActualSourceGeneratorData

end KunUnconditionalActualSourceDecomposition

namespace KunCombinedPrescribedRootSourceTolerance

open Filter Topology

end KunCombinedPrescribedRootSourceTolerance

namespace KunLiteralSourceSelectedComponents

open Filter Topology
open scoped BigOperators Pointwise

end KunLiteralSourceSelectedComponents

namespace KunActualBothTransportedOverlapScales

open Filter Topology
open scoped BigOperators

end KunActualBothTransportedOverlapScales
namespace SourceProductThroughAlpha

open Filter Topology
open scoped BigOperators

universe v

end SourceProductThroughAlpha

namespace SourceRetainedActualMatching

open Filter Topology
open scoped BigOperators symmDiff

end SourceRetainedActualMatching

namespace KunActualBothTransportedOverlapScales

open Filter Topology
open scoped BigOperators

end KunActualBothTransportedOverlapScales

namespace KunLiteralNineSourceCompletedCentralizerModels

open Filter Topology
open scoped BigOperators

end KunLiteralNineSourceCompletedCentralizerModels

namespace KunActualFirstStageReferenceExpansion

open Filter Topology
open scoped BigOperators

end KunActualFirstStageReferenceExpansion

namespace SourceProductThroughAlpha

open Filter Topology
open scoped BigOperators

end SourceProductThroughAlpha

namespace KunLiteralSourceSelectedComponents

open Filter Topology
open SoficGroups.CanonicalProductRadiusBadMatchedCapture
open SoficGroups.SourceProductThroughAlpha
open scoped BigOperators Pointwise

end KunLiteralSourceSelectedComponents

namespace SourceGuardedCanonicalSelection

open Filter Topology
open scoped BigOperators Pointwise symmDiff

end SourceGuardedCanonicalSelection

namespace KunActualSourceURetainedNoPremise

open Filter Topology
open scoped BigOperators symmDiff

end KunActualSourceURetainedNoPremise

namespace KunLiteralSourceSelectedComponents

open Filter Topology
open scoped BigOperators Pointwise

end KunLiteralSourceSelectedComponents

namespace SourceProductThroughAlpha

open scoped BigOperators

end SourceProductThroughAlpha

namespace KunGuardedCanonicalMatchedDensity

open Filter Topology

end KunGuardedCanonicalMatchedDensity

namespace KunActualCanonicalSelectedPruning

open Filter Topology
open SoficGroups.MatchedComponentCompletion

end KunActualCanonicalSelectedPruning

namespace KunActualCanonicalPrunedSourceBadDensity

open Filter Topology
open SoficGroups.MatchedComponentCompletion
open SoficGroups.CanonicalProductRadiusBadMatchedCapture

end KunActualCanonicalPrunedSourceBadDensity

namespace KunActualTwicePrunedFirstFactorRootBad

open Filter Topology
open SoficGroups.MatchedComponentCompletion
open SoficGroups.MatchedComponentExitBudget
open SoficGroups.KunActualSoficRootRadius
open SoficGroups.CanonicalProductRadiusBadMatchedCapture
open SoficGroups.CompletedSourceFinalGeneratorTransfer
open scoped BigOperators Pointwise

end KunActualTwicePrunedFirstFactorRootBad

namespace KunActualSelectedPrunedSourceFiniteModelBridge

open Filter Topology
open SoficGroups.MatchedComponentCompletion
open SoficGroups.KunActualSoficRootRadius
open scoped BigOperators Pointwise

end KunActualSelectedPrunedSourceFiniteModelBridge

namespace KunActualCanonicalSelectedFiniteModelComposition

open Filter Topology
open SoficGroups.MatchedComponentCompletion
open SoficGroups.CanonicalProductRadiusBadMatchedCapture

end KunActualCanonicalSelectedFiniteModelComposition

namespace KunLiteralSourceSelectedComponents

end KunLiteralSourceSelectedComponents

namespace KunActualSourceSelectedCompletedGeneratorExpansion

open Filter Topology
open scoped BigOperators

end KunActualSourceSelectedCompletedGeneratorExpansion

namespace KunLiteralNineSourceFiniteModels

open Filter Topology
open SoficGroups.CanonicalProductRadiusBadMatchedCapture
open scoped BigOperators Pointwise

end KunLiteralNineSourceFiniteModels

namespace SourceTopLevelCompressionFinal

open SoficGroups.SourceTopLevelCompression
open SoficGroups.KunLiteralNineSourceFiniteModels

end SourceTopLevelCompressionFinal

end SoficGroups

end
