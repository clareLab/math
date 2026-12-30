module

public import B0192.GraphRing.DirectedLimit
public import B0192.Sylvester.UltraproductRepresentation

@[expose] public section

namespace B0192.CrossedProduct

universe u

open Filter Matrix MulAction

variable {G K : Type u} [Group G] [DivisionRing K] (X : CrossedProduct K G)
  {I : Type u} (l : Ultrafilter I) (H : I → Subgroup G) (hh : ∀ g, ∀ᶠ i in l, g ∈ H i)
  {S : I → Type u} [∀ i, Ring (S i)] {N : Subgroup G} [N.FiniteIndex] (hN : IsLocallyIndicable N)

include hh hN

theorem isLinnell_of_ultraproduct {R : Type u} [Ring R]
    (a : X.R →+* R) (b : ∀ i, X.sub (H i) →+* S i)
    (f : R →+* ReducedProduct l S)
    (hf : ∀ x, f (a x) = reducedMap l S (partialMap S (fun i => X.sub (H i)) b x))
    (V : ∀ i, DivRep (S i)) (hv : ∀ i, X.IsLinnell (H i) ((V i).comp (b i)))
    (U : DivRep R) (hu : (U.comp (a.comp (X.sub ⊤).subtype)).IsEpic)
    (hr : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin m) (Fin n) (∀ i, S i)),
      B.map (reducedMap l S) = A.map f →
      ∀ᶠ i in l, rightRank ((B.map (Pi.evalRingHom S i)).map (V i).map) =
        rightRank (A.map U.map)) :
    X.IsLinnell ⊤ (U.comp (a.comp (X.sub ⊤).subtype)) := by
  refine X.isLinnell_of_fg_coefficientRep hu ?_
  intro M hm hfg
  have hle := eventually_le_of_fg H hh hfg
  obtain ⟨j, hj⟩ := hle.exists
  have hd := X.isLinnell_coefficientRep hj (hv j)
  refine X.isLinnell_coefficientRep_of_rank hd hm ?_
  intro n A
  let C := A.map (a.comp (X.sub M).subtype)
  let B : Matrix (Fin n) (Fin n) (∀ i, S i) := Matrix.of fun x y =>
    partialMap S (fun i => X.sub (H i)) b (A x y).val
  have he : B.map (reducedMap l S) = C.map f := by
    ext x y : 1
    exact (hf (A x y).val).symm
  obtain ⟨i, hi, heq⟩ := (hle.and (hr n n C B he)).exists
  have hb : B.map (Pi.evalRingHom S i) =
      A.map ((b i).comp (Subring.inclusion (X.sub_mono hi))) := by
    ext x y : 1
    exact partialMap_apply S (fun i => X.sub (H i)) b _ i (X.sub_mono hi (A x y).2)
  rw [hb] at heq
  exact (X.columnRank_of_isLinnell hN hi hd (hv i) A).trans heq

theorem exists_universal_treeRep_of_ultraproduct
    (T : TreeAction G) (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v)))
    (hi : ∀ v, (i v).IsEpic)
    (hs : ∀ j, ∃ V : DivRep (X.restrictedTreeRing T i (H j)), V.IsUniversal ∧
      X.IsLinnell (H j) (V.comp (X.restrictedTreeMap T i (H j)))) :
    ∃ U : DivRep (X.treeRing T i), U.IsUniversal ∧ X.IsLinnell ⊤ (X.treeRep T i U) := by
  choose V hv hl using hs
  obtain ⟨f, p, hf, he⟩ := X.exists_treeRing_approximation H hh T i hi
  obtain ⟨U, hu, hr⟩ := exists_universal_of_ultraproduct l V f p hf hv
  exact ⟨U, hu, X.isLinnell_of_ultraproduct l H hh hN (X.treeRingOf T i)
    (fun j => X.restrictedTreeMap T i (H j)) f he V hl U (X.isEpic_treeRep T i hi hu.2.1) hr⟩

end B0192.CrossedProduct
