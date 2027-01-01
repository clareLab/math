module

public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
public import B0198.RamifiedCharacters.Arithmetic.InertiaOnRadicals
public import B0198.RamifiedCharacters.Algebra.RamifiedPrimitive

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField B0198.Twists
open scoped Pointwise

theorem ramified_local_condition : Statements.RamifiedLocalCondition := by
  classical
  intro F L _ _ _ _ _ n ρ S a p unram hpS odd hodd
  have over := primeAbove_spec (L := L) p
  refine ⟨?_, fun τ hτ hσ u => ?_⟩
  · obtain ⟨τ, hτ, -, hper, -⟩ := inertia_on_radicals F L p (primeAbove L p) odd over.1 over.2
      (Quotient.out a) hodd
    have moved : τ (squareRoot L a) ≠ squareRoot L a := by
      intro h
      have k := (hper 1 (squareRoot L a) (by rw [pow_one]; exact squareRoot_sq L a) 1).mp
        (by rw [pow_one]; exact h)
      exact absurd k (by decide)
    refine ⟨τ, hτ, fun y => ?_⟩
    rw [quadraticCharacter_smul, ite_eq_right_of_eq_false _ _ (eq_false moved),
      unram p hpS _ over.1 over.2 τ hτ]
    simp
  · let τ' : decomposition L (.inl p) := ⟨τ, Ideal.inertia_le_stabilizer _ hτ⟩
    have key := ramified_primitive (K := ℚ_[2]) (by norm_num)
      (localTwist L ρ (.inl p)
        ((quadraticCharacter L a).comp (decomposition L (.inl p)).subtype))
      (fun g => u.1 g) τ' hσ
    have loc : restrictionH1 (decomposition L (.inl p)) (B0198.Twists.twist ρ
        (quadraticCharacter L a)) (localTwist L ρ (.inl p)
          ((quadraticCharacter L a).comp (decomposition L (.inl p)).subtype))
        (fun _ => rfl) (Submodule.Quotient.mk u) = 0 ↔
        ∃ x, ∀ g : decomposition L (.inl p), u.1 g =
          localTwist L ρ (.inl p)
            ((quadraticCharacter L a).comp (decomposition L (.inl p)).subtype) g x - x := by
      unfold restrictionH1
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Iff.rfl
    rw [loc]
    exact key.trans ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.1 g.2⟩

end B0198.RamifiedCharacters
