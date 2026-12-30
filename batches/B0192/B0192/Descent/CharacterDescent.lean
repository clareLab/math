module

public import B0192.Descent.FreeProduct
public import B0192.Descent.Restriction

public section

namespace B0192

open MulAction

universe u

variable {G K : Type u} [Group G] [DivisionRing K]

theorem hasLinnellDivisionRings_of_character (ht : IsTorsionFreeGroup G)
    (hv : IsVirtuallyLocallyIndicable G) (H : Subgroup G) (hh : HasLinnellDivisionRings K H)
    (χ : G →* Multiplicative ℤ) (hc : χ.ker ≤ H) : HasLinnellDivisionRings K G := by
  obtain ⟨N, hn, hf, hl⟩ := hv
  obtain ⟨f, he⟩ := exists_freeGroupHom_of_character χ
  let T := freeGroupAction f
  intro X
  obtain ⟨D, hd, _⟩ := hh (X.restrict H)
  have hi (v : T.V) : ∃ i : DivRep (X.sub (stabilizer G v)), X.IsLinnell _ i := by
    rw [stabilizer_freeGroupAction, he]
    exact ⟨_, X.isLinnell_coefficientRep hc (X.isLinnell_of_restrict H hd)⟩
  choose i h using hi
  exact (graphDescent G K T N X i ht hl h).1

end B0192
