module

public import B0198.Arithmetic.LocalNormSubgroup

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] (a : Kˣ)

theorem localNorm_iff_of_mul (x y : Kˣ) (v : Place K) (h : localNorm a (x⁻¹ * y) v) :
    localNorm a x v ↔ localNorm a y v := by
  constructor
  · intro hx
    simpa using localNorm_mul a _ _ v hx h
  · intro hy
    simpa using localNorm_inv a _ v (localNorm_mul a _ _ v h (localNorm_inv a y v hy))

theorem exists_localSquare_pattern (S : Finset (PrimeIdeal K)) (f : Place K → Kˣ) :
    ∃ b : Kˣ, ∀ v ∈ allPlaces S, ¬ nonsplit (b⁻¹ * f v) v := by
  let ξ : LocalClasses S :=
    ⟨fun p => (localSquareClasses S (f (.inl p.val))).1 p,
      fun v => (localSquareClasses S (f (.inr v))).2 v⟩
  obtain ⟨b, hb⟩ := localSquareClasses_surjective S ξ
  refine ⟨b, fun v hv => ?_⟩
  have he := map_mul (localSquareClasses S) b⁻¹ (f v)
  rw [map_inv, hb] at he
  cases v with
  | inl p =>
    let q : S := ⟨p, inl_mem_disjSum.mp hv⟩
    have e := congrFun (congrArg Prod.fst he) q
    change localClass (p.adicCompletion K) (QuotientGroup.mk (b⁻¹ * f (.inl p))) =
      (ξ.1 q)⁻¹ * ξ.1 q at e
    rw [inv_mul_cancel, localClass_mk, squareClass_one_iff] at e
    exact not_not.mpr e
  | inr w =>
    have e := congrFun (congrArg Prod.snd he) w
    change localClass w.Completion (QuotientGroup.mk (b⁻¹ * f (.inr w))) =
      (ξ.2 w)⁻¹ * ξ.2 w at e
    rw [inv_mul_cancel, localClass_mk, squareClass_one_iff] at e
    exact not_not.mpr e

theorem exists_localNorm_pattern (S : Finset (PrimeIdeal K)) (f : Place K → Kˣ) :
    ∃ b : Kˣ, ∀ v ∈ allPlaces S, localNorm a b v ↔ localNorm a (f v) v := by
  obtain ⟨b, hb⟩ := exists_localSquare_pattern S f
  exact ⟨b, fun v hv => localNorm_iff_of_mul a _ _ v
    (localNorm_of_square_right a _ v (hb v hv))⟩

theorem localNormSubgroup_index_lower (S : Finset (PrimeIdeal K))
    (h : ∀ v ∈ allPlaces S, nonsplit a v → ∃ b : Kˣ, ¬ localNorm a b v) :
    2 ^ ((allPlaces S).filter (nonsplit a)).card ≤
      (localNormSubgroup a (allPlaces S)).index := by
  let U := (allPlaces S).filter (nonsplit a)
  let N := localNormSubgroup a (allPlaces S)
  have := localNormSubgroup_finiteIndex a S
  choose! g hg using h
  have hp (A : Finset (Place K)) :
      ∃ b : Kˣ, ∀ v ∈ U, localNorm a b v ↔ v ∉ A := by
    obtain ⟨x, hx⟩ := exists_localNorm_pattern a S (fun v => if v ∈ A then g v else 1)
    refine ⟨x, fun v hv => ?_⟩
    obtain ⟨hv', hn⟩ := mem_filter.mp hv
    rw [hx v hv']
    split
    · rename_i h
      simp [h, hg v hv' hn]
    · rename_i h
      simp [h, localNorm_one]
  choose b hb using hp
  have hi : Set.InjOn (fun A => (QuotientGroup.mk (b A) : Kˣ ⧸ N)) ↑U.powerset := by
    intro A hA B hB he
    have hn : (b A)⁻¹ * b B ∈ N := QuotientGroup.eq.mp he
    ext v
    by_cases hv : v ∈ U
    · rw [← not_iff_not, ← hb A v hv, ← hb B v hv]
      exact localNorm_iff_of_mul a _ _ v (hn v (mem_filter.mp hv).1)
    · exact iff_of_false (fun h => hv (mem_powerset.mp hA h)) (fun h => hv (mem_powerset.mp hB h))
  have hf : Finite (Kˣ ⧸ N) := Subgroup.finiteIndex_iff_finite_quotient.mp this
  have he := Nat.card_le_card_of_injective (fun A : (↑U.powerset : Set (Finset (Place K))) =>
    (QuotientGroup.mk (b A.val) : Kˣ ⧸ N)) (fun A B e => Subtype.ext (hi A.property B.property e))
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, card_powerset] at he
  exact he

end B0198.Arithmetic
