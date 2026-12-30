module

public import B0192.GraphRing.VirtualCharacter

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}

theorem graphCombination_of_virtual_characters
    (hG : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      ∃ (V : Subgroup G) (h : H ≤ V) (χ : V →* Multiplicative ℤ), V.FiniteIndex ∧
        ∃ x : H, χ (Subgroup.inclusion h x) ≠ 1)
    (hi : ∀ v, X.IsLinnell _ (i v)) (hR : IsSylvesterDomain (X.treeRing T i)) :
    (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
      ∀ U : DivRep (X.treeRing T i), U.IsUniversal → X.IsHughesFree ⊤ (X.treeRep T i U) := by
  apply X.graphCombination_of_separable_kernels _ hi hR
  intro H hn hf
  obtain ⟨V, h, χ, hv, x, hx⟩ := hG H hn hf
  obtain ⟨α, ha, he⟩ := exists_surjective_same_kernel (χ.comp (Subgroup.inclusion h)) x hx
  refine ⟨α, kernelSubgroup χ, ha, fun y => ?_, separable_kernel_of_finiteIndex χ⟩
  rw [← he, mem_kernelSubgroup]
  exact ⟨fun hy => hy.choose_spec, fun hy => ⟨h y.2, hy⟩⟩

theorem graphCombination_of_filtration (V : ℕ → Subgroup G) (ht : V 0 = ⊤)
    (hf : ∀ n, (V n).FiniteIndex) (hs : ∀ x : G, x ≠ 1 → ∃ n, x ∉ V n)
    (hc : ∀ (n : ℕ) (x : V n), (x : G) ∉ V (n + 1) →
      ∃ χ : V n →* Multiplicative ℤ, χ x ≠ 1)
    (hi : ∀ v, X.IsLinnell _ (i v)) (hR : IsSylvesterDomain (X.treeRing T i)) :
    (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
      ∀ U : DivRep (X.treeRing T i), U.IsUniversal → X.IsHughesFree ⊤ (X.treeRep T i U) := by
  classical
  apply X.graphCombination_of_virtual_characters _ hi hR
  intro H hn _
  have hex : ∃ n, ¬ H ≤ V n := by
    have hne : ¬ (H : Set G) ⊆ (⊥ : Subgroup G) :=
      fun h => hn (le_bot_iff.mp h)
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hne
    obtain ⟨n, h⟩ := hs x hx'
    exact ⟨n, fun he => h (he hx)⟩
  have he := Nat.find_spec hex
  cases h : Nat.find hex with
  | zero =>
    rw [h, ht] at he
    exact (he le_top).elim
  | succ n =>
    have hle : H ≤ V n :=
      not_not.mp (Nat.find_min hex (show n < Nat.find hex by omega))
    rw [h] at he
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (show ¬ (H : Set G) ⊆ V (n + 1) from he)
    obtain ⟨χ, hχ⟩ := hc n ⟨x, hle hx⟩ hx'
    exact ⟨V n, hle, χ, hf n, ⟨x, hx⟩, hχ⟩

end B0192.CrossedProduct
