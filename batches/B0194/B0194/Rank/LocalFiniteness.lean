module

public import B0194.Lemmas
public import B0194.Rank.GroupAlgebraRegularity
public import B0194.Rank.TranslationDifference
public import B0194.Rank.RegularEmbedding

@[expose] public noncomputable section

namespace B0194

universe u

theorem localFinitenessAndUnits : Statements.LocalFinitenessAndUnits.{u} := by
  intro G _ k
  let F := ∀ S : Finset G, ∃ H : Subgroup G, (∀ g ∈ S, g ∈ H) ∧ Finite H
  let R := ∀ m n (A : Mat (MonoidAlgebra k G) m n),
    ∃ B : Mat (MonoidAlgebra k G) n m, A * B * A = A
  let U := ∀ n (A : Mat (MonoidAlgebra k G) n n), tau k A = n → IsUnit A
  have fr : F → R := fun h _ _ => locally_finite_inner_inverse h
  have ru : R → U := by
    intro hr n A ha
    obtain ⟨B, hb⟩ := hr _ _ A
    exact (tauSylvester k G).isUnit_of_full_rank (eq_zero_of_tau_eq_zero k) A B hb ha
  have hn : ¬F → ∃ x : MonoidAlgebra k G, augmentation x = 0 ∧
      tau k (Matrix.of fun (_ _ : Fin 1) => x) = 1 := by
    intro h
    obtain ⟨S, hs⟩ := not_forall.mp h
    exact ⟨_, augmentation_translationDifference k S, tau_translationDifference k S hs⟩
  have uf : U → F := by
    intro hu
    by_contra hf
    obtain ⟨x, hx, hr⟩ := hn hf
    have hh := isUnit_of_scalar_matrix x (hu 1 _ (by rwa [Nat.cast_one]))
    obtain ⟨y, hy, _⟩ := isUnit_iff_exists.mp hh
    have he := congrArg augmentation hy
    rw [augmentation_mul, hx, zero_mul, augmentation_one] at he
    exact zero_ne_one he
  exact ⟨⟨fr, uf ∘ ru⟩, ⟨ru ∘ fr, uf⟩, hn⟩

end B0194
