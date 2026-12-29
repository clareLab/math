module

public import B0187.Groups.CommutatorEmbedding
public import B0187.Rank.UniqueExtension

@[expose] public section

namespace B0187

noncomputable section

open Statements
open scoped commutatorElement

variable {R G : Type*} [Ring R] [Group G]

def restrictUnit (S : Subring R) (u : Rˣ) (hu : u.val ∈ S) (hi : (u⁻¹).val ∈ S) : Sˣ where
  val := ⟨_, hu⟩
  inv := ⟨_, hi⟩
  val_inv := Subtype.ext (Units.mul_inv u)
  inv_val := Subtype.ext (Units.inv_mul u)

def restrictUnitHom (S : Subring R) (f : G →* Rˣ) (h : ∀ g, (f g).val ∈ S) : G →* Sˣ where
  toFun g := restrictUnit S (f g) (h g) (by rw [← map_inv]; exact h _)
  map_one' := Units.ext (Subtype.ext (congrArg Units.val (map_one f)))
  map_mul' x y := Units.ext (Subtype.ext (congrArg Units.val (map_mul f x y)))

theorem exists_regular_subring_embedding {k : Type*} [Field k] {d : G → G → ℝ}
    (hc : Countable G) (h : IsRankMetric k G d) :
    ∃ (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (B : Subring (RankUltraproduct k n ω))
      (f : G →* Bˣ), (∀ i, 0 < n i) ∧ Countable B ∧ IsVonNeumannRegular B ∧ IsSimpleRing B ∧
      StrictRankComparison ((quotientRank k n ω).comap B.subtype) ∧
      (∀ x : B, x ∈ Set.center B → (x : RankUltraproduct k n ω) ∈ Set.center _) ∧
      Function.Injective f ∧ (∀ g h, entryRank ((quotientRank k n ω).comap B.subtype)
        (↑(f g) - ↑(f h)) = d g h) ∧ ∃ b : Bˣ, ∀ g, ∃ a : Bˣ, ⁅a, b⁆ = f g := by
  obtain ⟨ω, n, f, hn, hf, he, b₀, hcom⟩ := exists_commutator_embedding h
  choose a hab using hcom
  let b := fun _ : G => b₀
  let S := Set.range (fun g => (f g).val) ∪
    (Set.range (fun g => (a g).val) ∪ Set.range (fun g => ((a g)⁻¹).val)) ∪
    (Set.range (fun g => (b g).val) ∪ Set.range (fun g => ((b g)⁻¹).val))
  have hs : S.Countable :=
    ((Set.countable_range _).union ((Set.countable_range _).union (Set.countable_range _))).union
      ((Set.countable_range _).union (Set.countable_range _))
  obtain ⟨B, hB, hS, hv, hcmp, hcen⟩ := exists_comparison_subring
    isVonNeumannRegular_rankUltraproduct (strictRankComparison_quotientRank hn) S hs
  have ht := isSylvesterRank_comap B.subtype (isSylvesterRank_quotientRank hn)
  have hfaith := faithful_comap_of_injective (isFaithful_quotientRank hn) B.subtype
    Subtype.val_injective
  let i := restrictUnitHom B f fun g => hS (Or.inl (Or.inl ⟨g, rfl⟩))
  refine ⟨ω, n, B, i, hn, hB, hv, isSimpleRing_of_strictRankComparison ht hcmp hfaith,
    hcmp, hcen, ?_, ?_, ?_⟩
  · intro g g' hgg
    exact hf (Units.ext (congrArg (fun u : Bˣ => u.val.val) hgg))
  · intro g g'
    exact he g g'
  · let y := restrictUnit B (b 1) (hS (Or.inr (Or.inl ⟨1, rfl⟩)))
      (hS (Or.inr (Or.inr ⟨1, rfl⟩)))
    refine ⟨y, fun g => ?_⟩
    let x := restrictUnit B (a g) (hS (Or.inl (Or.inr (Or.inl ⟨g, rfl⟩))))
      (hS (Or.inl (Or.inr (Or.inr ⟨g, rfl⟩))))
    exact ⟨x, Units.ext (Subtype.ext (congrArg Units.val (hab g)))⟩

end

end B0187
