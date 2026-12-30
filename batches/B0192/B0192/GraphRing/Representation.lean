module

public import B0192.GraphRing.Uniqueness

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction

variable {G K : Type u} [Group G] [DivisionRing K] (X : CrossedProduct K G)
  {T : TreeAction G} {N : Subgroup G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  {j : DivRep (X.sub ⊤)}

def topInclusion : X.R →+* X.sub ⊤ :=
  (RingHom.id X.R).codRestrict (X.sub ⊤) X.mem_sub_top

theorem existsUnique_treeRingHom_of_isLinnell [N.FiniteIndex] (hN : IsLocallyIndicable N)
    (hi : ∀ v, X.IsLinnell _ (i v)) (hj : X.IsLinnell ⊤ j) :
    ∃! q : X.treeRing T i →+* j.D, ∀ x, q (X.treeRingOf T i x) = j.map (X.topInclusion x) := by
  apply (treeRingExtension G K T X i (fun v => (hi v).2.1) j.D
    (j.map.comp X.topInclusion)).2
  intro v
  let L := stabilizer G v
  let h : L ≤ ⊤ := le_top
  obtain ⟨e, he, -⟩ := X.existsUnique_ringEquiv_of_isLinnell hN (hi v)
    (X.isLinnell_coefficientRep h hj)
  exact ⟨(X.coefficientField j L).subtype.comp e.toRingHom,
    fun x => congrArg (X.coefficientField j L).subtype (he x)⟩

theorem treeRingOf_injective_of_isLinnell [N.FiniteIndex] (hN : IsLocallyIndicable N)
    (hi : ∀ v, X.IsLinnell _ (i v)) (hj : X.IsLinnell ⊤ j) :
    Function.Injective (X.treeRingOf T i) := by
  obtain ⟨q, hq, -⟩ := X.existsUnique_treeRingHom_of_isLinnell (T := T) (i := i) hN hi hj
  intro x y he
  have hh := congrArg q he
  rw [hq, hq] at hh
  exact congrArg Subtype.val (hj.1 hh)

theorem rightRank_le_treeRep_of_isLinnell [N.FiniteIndex] (hN : IsLocallyIndicable N)
    (hi : ∀ v, X.IsLinnell _ (i v)) (hj : X.IsLinnell ⊤ j)
    {U : DivRep (X.treeRing T i)} (hU : U.IsUniversal)
    (m n : ℕ) (A : Matrix (Fin m) (Fin n) (X.sub ⊤)) :
    rightRank (A.map j.map) ≤ rightRank (A.map (X.treeRep T i U).map) := by
  obtain ⟨q, hq, -⟩ := X.existsUnique_treeRingHom_of_isLinnell (T := T) (i := i) hN hi hj
  let B := A.map (fun x => X.treeRingOf T i x)
  have he : B.map q = A.map j.map := by
    ext a b
    exact hq (A a b)
  rw [← he]
  exact hU.2.2 ⟨j.D, q⟩ m n B

end B0192.CrossedProduct
