module

public import B0192.Sylvester.Ultraproduct

@[expose] public section

namespace B0192

universe u

open Filter Matrix

variable {I : Type u} {S : I → Type u} [∀ i, Ring (S i)] {R : Type u} [Ring R]
  (l : Ultrafilter I) (V : ∀ i, DivRep (S i))

def reducedRepresentation :
    ReducedProduct l S →+* ReducedProduct l (fun i => (V i).D) :=
  (eventualCongruence l S).lift ((reducedMap l (fun i => (V i).D)).comp
    (RingHom.pi fun i => (V i).map.comp (Pi.evalRingHom S i))) (by
      intro x y h
      change ∀ᶠ i in l, x i = y i at h
      exact (reducedMap_eq l (fun i => (V i).D)).mpr (h.mono fun i he =>
        congrArg (V i).map he))

theorem exists_epic_of_ultraproduct (f : R →+* ReducedProduct l S) :
    ∃ U : DivRep R, U.IsEpic ∧
      (∀ a b, U.map a = U.map b → reducedRepresentation l V (f a) =
        reducedRepresentation l V (f b)) ∧
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin m) (Fin n) (∀ i, S i)),
        B.map (reducedMap l S) = A.map f →
        ∀ᶠ i in l, rightRank ((B.map (Pi.evalRingHom S i)).map (V i).map) =
          rightRank (A.map U.map) := by
  let D := fun i => (V i).D
  let _ := ultraproductDivisionRing l D
  let g := (reducedRepresentation l V).comp f
  let F := Subfield.closure (Set.range g)
  let U : DivRep R := ⟨F, g.codRestrict F fun x => Subfield.subset_closure ⟨x, rfl⟩⟩
  refine ⟨U, ?_, fun _ _ h => congrArg F.subtype h, ?_⟩
  · have hle : F ≤ (Subfield.closure (Set.range U.map)).map F.subtype := by
      refine Subfield.closure_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      exact Subfield.mem_map.mpr ⟨U.map x, Subfield.subset_closure ⟨x, rfl⟩, rfl⟩
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨y, hy, he⟩ := Subfield.mem_map.mp (hle x.2)
    exact (show y = x from Subtype.ext he) ▸ hy
  intro m n A B hb
  let C : Matrix (Fin m) (Fin n) (∀ i, D i) :=
    Matrix.of fun a b i => (V i).map (B a b i)
  have he : C.map (reducedMap l D) = (A.map U.map).map F.subtype := by
    ext a b : 1
    exact congrArg (reducedRepresentation l V) (congrArg (fun M => M a b) hb)
  filter_upwards [eventually_columnRank_eq l D C] with i hi
  exact hi.trans ((congrArg columnRank he).trans (columnRank_map F.subtype (A.map U.map)))

theorem exists_universal_of_ultraproduct (f : R →+* ReducedProduct l S)
    (p : ∀ i, S i →+* R)
    (hf : ∀ x, reducedProductMap l S p (f x) = reducedDiagonal (R := R) (l : Filter I) x)
    (hv : ∀ i, (V i).IsUniversal) :
    ∃ U : DivRep R, U.IsUniversal ∧
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin m) (Fin n) (∀ i, S i)),
        B.map (reducedMap l S) = A.map f →
        ∀ᶠ i in l, rightRank ((B.map (Pi.evalRingHom S i)).map (V i).map) =
          rightRank (A.map U.map) := by
  obtain ⟨U, hu, he, hr⟩ := exists_epic_of_ultraproduct l V f
  refine ⟨U, ⟨fun a b hab => ?_, hu, fun W m n A => ?_⟩, hr⟩
  · have hh := he a b hab
    obtain ⟨x, hx⟩ := reducedMap_surjective l S (f a)
    obtain ⟨y, hy⟩ := reducedMap_surjective l S (f b)
    rw [← hx, ← hy] at hh
    have hm := (reducedMap_eq l (fun i => (V i).D)
      (x := fun i => (V i).map (x i)) (y := fun i => (V i).map (y i))).mp hh
    have h₁ := (reducedProductMap_eq l S p x a).mp (by rw [hx, hf])
    have h₂ := (reducedProductMap_eq l S p y b).mp (by rw [hy, hf])
    obtain ⟨i, hi, hxi, hyi⟩ := (hm.and (h₁.and h₂)).exists
    exact hxi.symm.trans ((congrArg (p i) ((hv i).1 hi)).trans hyi)
  · obtain ⟨B, hb⟩ := exists_matrix_lift (A.map f)
    obtain ⟨i, hi, heq⟩ := ((hr m n A B hb).and (eventually_map_matrix_eq f p hf hb)).exists
    rw [← hi, ← heq]
    exact (hv i).2.2 (W.comp (p i)) m n (B.map (Pi.evalRingHom S i))

end B0192
