module

public import B0198.RamifiedCharacters.Arithmetic.AbsoluteCharacters
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedSquareRoot

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField

theorem restricted_kummer : Statements.RestrictedKummer := by
  classical
  intro K L _ _ _ _ _ _ _ T P odd over
  obtain ⟨e, spec⟩ := quadratic_kummer K L (by norm_num)
  let H := binaryCharacters (absoluteInertia T P)
  let c (a : powerClasses K 2 T) := e.symm a.val
  have trivial (a : powerClasses K 2 T) (g : Gal(L/K)) (hg : g ∈ absoluteInertia T P) :
      (c a).val g = 0 := by
    obtain ⟨p, hp, hi⟩ := hg
    obtain ⟨x, hx, hv⟩ := a.property
    obtain ⟨z, hz, he⟩ := (spec (c a) x).mp ((e.apply_symm_apply a.val).trans hx.symm)
    exact (he g).mp (unramified_square_root K L p (P p) (odd p hp) (over p).1
      (over p).2 x (by simpa using hv p hp) z hz g hi)
  let f (a : powerClasses K 2 T) : H :=
    ⟨(c a).val, (c a).property.1, (c a).property.2.1, trivial a⟩
  have inj : Function.Injective f := by
    intro a b h
    have hc : c a = c b := Subtype.ext (congrArg (fun z : H => z.val) h)
    exact Subtype.ext (e.symm.injective hc)
  obtain ⟨fin, bound⟩ := absolute_character_bound K L T T P (Finset.Subset.refl _) over
  have bij : Function.Bijective f := inj.bijective_of_nat_card_le (by simpa using bound)
  let E := Equiv.ofBijective f bij
  refine ⟨E.symm, ?_⟩
  intro χ x
  obtain ⟨a, rfl⟩ := E.surjective χ
  rw [E.symm_apply_apply]
  have eq := spec (c a) x
  rw [show e (c a) = a.val from e.apply_symm_apply _] at eq
  exact eq

end B0198.RamifiedCharacters
