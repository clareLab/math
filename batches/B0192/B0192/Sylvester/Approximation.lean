module

public import B0192.Sylvester.ReducedProduct

@[expose] public section

namespace B0192

open Filter Matrix

variable {I : Type*} {l : Filter I} {S : I → Type*} [∀ i, Ring (S i)]
  {R : Type*} [Ring R] {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype ι] [Fintype κ] in
theorem exists_matrix_lift (A : Matrix ι κ (ReducedProduct l S)) :
    ∃ B : Matrix ι κ (∀ i, S i), B.map (reducedMap l S) = A := by
  choose b hb using fun i j => reducedMap_surjective l S (A i j)
  exact ⟨Matrix.of b, by ext i j : 1; exact hb i j⟩

theorem eventually_matrix_eq {A B : Matrix ι κ (∀ i, S i)}
    (h : A.map (reducedMap l S) = B.map (reducedMap l S)) :
    ∀ᶠ i in l, A.map (Pi.evalRingHom S i) = B.map (Pi.evalRingHom S i) := by
  have he : ∀ᶠ i in l, ∀ a b, A a b i = B a b i := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    exact (reducedMap_eq l S).mp (congrArg (fun M => M a b) h)
  exact he.mono fun _ hi => Matrix.ext hi

theorem eventually_innerRank_le {A : Matrix ι κ (∀ i, S i)} :
    ∀ᶠ i in l, innerRank (A.map (Pi.evalRingHom S i)) ≤ innerRank (A.map (reducedMap l S)) := by
  obtain ⟨r, P, Q, hr, hpq⟩ := exists_eq_mul_innerRank (A.map (reducedMap l S))
  obtain ⟨P', rfl⟩ := exists_matrix_lift P
  obtain ⟨Q', rfl⟩ := exists_matrix_lift Q
  rw [← Matrix.map_mul] at hpq
  filter_upwards [eventually_matrix_eq hpq] with i hi
  rw [hi, Matrix.map_mul, ← hr]
  simpa using innerRank_mul_le_card (P'.map (Pi.evalRingHom S i)) (Q'.map (Pi.evalRingHom S i))

variable (f : R →+* ReducedProduct l S) (p : ∀ i, S i →+* R)
  (hf : ∀ x, reducedProductMap l S p (f x) = reducedDiagonal (R := R) l x)

include hf in
theorem eventually_map_matrix_eq {A : Matrix ι κ R} {B : Matrix ι κ (∀ i, S i)}
    (h : B.map (reducedMap l S) = A.map f) :
    ∀ᶠ i in l, (B.map (Pi.evalRingHom S i)).map (p i) = A := by
  have he : ∀ᶠ i in l, ∀ a b, p i (B a b i) = A a b := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    apply (reducedProductMap_eq l S p (B a b) (A a b)).mp
    have hh : reducedMap l S (B a b) = f (A a b) := congrArg (fun M => M a b) h
    rw [hh, hf]
  exact he.mono fun _ hi => Matrix.ext hi

include hf in
theorem eventually_innerRank_eq {A : Matrix ι κ R} {B : Matrix ι κ (∀ i, S i)}
    (h : B.map (reducedMap l S) = A.map f) :
    ∀ᶠ i in l, innerRank (B.map (Pi.evalRingHom S i)) = innerRank A := by
  filter_upwards [eventually_map_matrix_eq f p hf h, eventually_innerRank_le (l := l) (A := B)]
    with i hi hb
  rw [h] at hb
  refine le_antisymm (hb.trans (innerRank_map_le f A)) ?_
  exact hi ▸ innerRank_map_le (p i) (B.map (Pi.evalRingHom S i))

include hf in
theorem isSylvesterDomain_of_reducedProduct [l.NeBot]
    (hs : ∀ᶠ i in l, IsSylvesterDomain (S i)) : IsSylvesterDomain R := by
  refine ⟨⟨0, 1, fun h => ?_⟩, fun m n r A B hab => ?_⟩
  · have he : reducedMap l S 0 = reducedMap l S 1 := by
      rw [map_zero, map_one, ← map_zero f, ← map_one f, h]
    obtain ⟨i, hi, h01⟩ := (hs.and ((reducedMap_eq l S).mp he)).exists
    let := hi.1
    exact zero_ne_one (α := S i) h01
  obtain ⟨A', ha⟩ := exists_matrix_lift (A.map f)
  obtain ⟨B', hb⟩ := exists_matrix_lift (B.map f)
  have he : (A' * B').map (reducedMap l S) = (0 : Matrix _ _ (∀ i, S i)).map (reducedMap l S) := by
    rw [Matrix.map_mul, ha, hb, ← Matrix.map_mul, hab, Matrix.map_zero _ (map_zero f),
      Matrix.map_zero _ (map_zero _)]
  obtain ⟨i, hi, heq, hA, hB⟩ := (hs.and ((eventually_matrix_eq he).and
    ((eventually_innerRank_eq f p hf ha).and (eventually_innerRank_eq f p hf hb)))).exists
  rw [Matrix.map_mul, Matrix.map_zero _ (map_zero _)] at heq
  rw [← hA, ← hB]
  exact hi.2 m n r _ _ heq

end B0192
