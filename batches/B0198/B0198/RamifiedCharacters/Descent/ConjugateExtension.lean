module

public import B0198.RamifiedCharacters.Descent.CharacterBound
public import B0198.RamifiedCharacters.Descent.MissingVertex

public section

namespace B0198.RamifiedCharacters

theorem conjugate_extension : Statements.ConjugateExtension := by
  classical
  intro G B _ _ _ j _ _ _ _ _ ρ T K S ht hk hs H hf
  let V := B → ZMod (2 ^ j)
  let σ : G → V →+ V := fun g => if g ∈ K then AddMonoidHom.id V else ρ g
  have trivial (k : K) (v : V) : σ k v = v := by simp [σ, k.property]
  obtain ⟨hfin, bound⟩ := character_bound j σ (conjugates T) K S trivial hs hf
  let A := binaryCocycles ρ T
  let C := binaryCocycles σ (conjugates T)
  have incl : A ≤ C := by
    intro z hz
    obtain ⟨cont, cross, kill, zero⟩ := hz
    refine ⟨cont, ?_, kill, ?_⟩
    · intro g h
      rw [cross]
      by_cases hg : g ∈ K
      · have eq : ρ g (z h) = z h := hk ⟨g, hg⟩ _ (kill h)
        simp [σ, hg, eq]
      · simp [σ, hg]
    · rintro u ⟨g, t, h, rfl⟩
      have e : z 1 = 0 := by
        have h1 := cross 1 1
        rw [one_mul, show ρ 1 (z 1) = z 1 from hk 1 _ (kill 1)] at h1
        exact add_left_cancel (show z 1 + z 1 = z 1 + 0 by rw [← h1, add_zero])
      have eq : ρ t (z g⁻¹) = z g⁻¹ := hk ⟨t, ht h⟩ _ (kill _)
      rw [mul_assoc, cross g, cross t, zero t h, eq, zero_add, ← cross, mul_inv_cancel, e]
  let f : A → C := fun a => ⟨a.val, incl a.property⟩
  have inj : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun z : C => z.val) h)
  obtain ⟨E, hE, h⟩ := missing_vertex j ρ T (Finite.of_injective f inj)
  exact ⟨E, hE.trans ((Nat.card_le_card_of_injective f inj).trans bound), h⟩

end B0198.RamifiedCharacters
