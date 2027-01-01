module

public import B0198.Moment.Means.BoxIdentity
public import B0198.Moment.Means.CandidateCount
public import B0198.Moment.Means.SpecifiedCubes

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums Finset

variable {D : Datum}

theorem pointValue_injective (n : ℕ) (ax : Fin n → Axis) {x y : Points (axisList n ax)}
    (h : ∀ i, pointValue n ax x i = pointValue n ax y i) : x = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    have h0 : a = b := h 0
    have hs : x = y := ih (fun i => ax i.succ) fun i => h i.succ
    rw [h0, hs]

theorem pointValue_surjective (n : ℕ) (ax : Fin n → Axis) (f : (i : Fin n) → (ax i).carrier) :
    ∃ x : Points (axisList n ax), ∀ i, pointValue n ax x i = f i := by
  induction n with
  | zero => exact ⟨(), fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih (fun i => ax i.succ) fun i => f i.succ
    refine ⟨(f 0, x), fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact hx j

def IsCandidateTuple (fr : CubeFrame D) (t : ActiveTuple fr.k D.F) : Prop :=
  (∀ i, t.1 i ∈ candidates D fr.k fr.X (fr.prefixRecords i)) ∧
    t.2.1 ∈ candidates D fr.k fr.X fr.recordA ∧ t.2.2 ∈ candidates D fr.k fr.X fr.recordB

theorem isCandidateTuple_of_tupleAt (fr : CubeFrame D) {x : Points fr.prefixAxes}
    {a : fr.axisA.carrier} {b : fr.axisB.carrier} {t : ActiveTuple fr.k D.F}
    (h : fr.tupleAt x a b = some t) : IsCandidateTuple fr t := by
  rw [tupleAt_eq_some_iff] at h
  have hp := fun i => (padding_spec (exists_padding fr.k fr.X (fr.prefixRecords i))).1 _ _ (h.1 i)
  exact ⟨hp, (padding_spec (exists_padding fr.k fr.X fr.recordA)).1 _ _ h.2.1,
    (padding_spec (exists_padding fr.k fr.X fr.recordB)).1 _ _ h.2.2⟩

theorem tupleAt_injective (fr : CubeFrame D) {x x' : Points fr.prefixAxes}
    {a a' : fr.axisA.carrier} {b b' : fr.axisB.carrier} {t : ActiveTuple fr.k D.F}
    (h : fr.tupleAt x a b = some t) (h' : fr.tupleAt x' a' b' = some t) :
    x = x' ∧ a = a' ∧ b = b' := by
  rw [tupleAt_eq_some_iff] at h h'
  refine ⟨pointValue_injective fr.k _ fun i => ?_, padding_injective
    (exists_padding fr.k fr.X fr.recordA) h.2.1 h'.2.1,
    padding_injective (exists_padding fr.k fr.X fr.recordB) h.2.2 h'.2.2⟩
  exact padding_injective (exists_padding fr.k fr.X (fr.prefixRecords i)) (h.1 i) (h'.1 i)

theorem exists_point_of_candidate (fr : CubeFrame D) {t : ActiveTuple fr.k D.F}
    (ht : IsCandidateTuple fr t) :
    ∃ x : Points fr.prefixAxes, ∃ a : fr.axisA.carrier, ∃ b : fr.axisB.carrier,
      fr.tupleAt x a b = some t := by
  have hP : ∀ i, ∃ n, padding D fr.k fr.X (fr.prefixRecords i) n = some (t.1 i) := fun i =>
    ((padding_spec (exists_padding fr.k fr.X (fr.prefixRecords i))).2 _ (ht.1 i)).exists
  choose f hf using hP
  obtain ⟨x, hx⟩ := pointValue_surjective fr.k
    (fun i => paddedAxis D fr.X (fr.prefixRecords i).1) f
  obtain ⟨a, ha⟩ := ((padding_spec (exists_padding fr.k fr.X fr.recordA)).2 _ ht.2.1).exists
  obtain ⟨b, hb⟩ := ((padding_spec (exists_padding fr.k fr.X fr.recordB)).2 _ ht.2.2).exists
  refine ⟨x, a, b, (tupleAt_eq_some_iff fr x a b t).mpr ⟨fun i => ?_, ha, hb⟩⟩
  show padding D fr.k fr.X (fr.prefixRecords i) (pointValue fr.k _ x i) = some (t.1 i)
  rw [hx i]
  exact hf i

open scoped Classical in
def candTuples (fr : CubeFrame D) : Finset (ActiveTuple fr.k D.F) :=
  Fintype.piFinset (fun i => (candidates_finite fr.k fr.X (fr.prefixRecords i)).toFinset) ×ˢ
    (candidates_finite fr.k fr.X fr.recordA).toFinset ×ˢ
      (candidates_finite fr.k fr.X fr.recordB).toFinset

theorem mem_candTuples (fr : CubeFrame D) (t : ActiveTuple fr.k D.F) :
    t ∈ candTuples fr ↔ IsCandidateTuple fr t := by
  unfold candTuples IsCandidateTuple
  simp only [Finset.mem_product, Fintype.mem_piFinset, Set.Finite.mem_toFinset]

def tupleValue (fr : CubeFrame D) (G : ActiveTuple fr.k D.F → ℂ) (x : Points fr.prefixAxes)
    (a : fr.axisA.carrier) (b : fr.axisB.carrier) : ℂ :=
  match fr.tupleAt x a b with
  | some t => G t
  | none => 0

theorem isSome_of_tupleValue_ne_zero {fr : CubeFrame D} {G : ActiveTuple fr.k D.F → ℂ}
    {x : Points fr.prefixAxes} {a : fr.axisA.carrier} {b : fr.axisB.carrier}
    (h : tupleValue fr G x a b ≠ 0) : (fr.tupleAt x a b).isSome := by
  unfold tupleValue at h
  rcases e : fr.tupleAt x a b with _ | t
  · rw [e] at h
    exact absurd rfl h
  · rfl

open scoped Classical in
theorem sum_points_eq_sum_tuples (fr : CubeFrame D) (G : ActiveTuple fr.k D.F → ℂ)
    (T : Finset (ActiveTuple fr.k D.F)) (hT : ∀ t, IsCandidateTuple fr t → G t ≠ 0 → t ∈ T)
    (hT' : ∀ t ∈ T, IsCandidateTuple fr t) :
    ∑ x, ∑ a, ∑ b, tupleValue fr G x a b = ∑ t ∈ T, G t := by
  rw [← Finset.sum_product', ← Finset.sum_product']
  have hget : ∀ q : (Points fr.prefixAxes × fr.axisA.carrier) × fr.axisB.carrier,
      ∀ hq : tupleValue fr G q.1.1 q.1.2 q.2 ≠ 0,
        fr.tupleAt q.1.1 q.1.2 q.2 = some ((fr.tupleAt q.1.1 q.1.2 q.2).get
          (isSome_of_tupleValue_ne_zero hq)) := fun q hq => (Option.some_get _).symm
  have hval : ∀ q : (Points fr.prefixAxes × fr.axisA.carrier) × fr.axisB.carrier,
      ∀ t, fr.tupleAt q.1.1 q.1.2 q.2 = some t → tupleValue fr G q.1.1 q.1.2 q.2 = G t := by
    intro q t ht
    unfold tupleValue
    rw [ht]
  refine Finset.sum_bij_ne_zero (fun p _ hp => (fr.tupleAt p.1.1 p.1.2 p.2).get
    (isSome_of_tupleValue_ne_zero hp)) ?_ ?_ ?_ ?_
  · intro p _ hp
    have h := hget p hp
    refine hT _ (isCandidateTuple_of_tupleAt fr h) ?_
    rw [← hval p _ h]
    exact hp
  · intro p _ hp p' _ hp' e
    have h1 := hget p hp
    have h2 := hget p' hp'
    rw [e] at h1
    obtain ⟨e1, e2, e3⟩ := tupleAt_injective fr h1 h2
    exact Prod.ext (Prod.ext e1 e2) e3
  · intro t ht hGt
    obtain ⟨x, a, b, hxt⟩ := exists_point_of_candidate fr (hT' t ht)
    have hne : tupleValue fr G x a b ≠ 0 := by
      rw [hval ((x, a), b) t hxt]
      exact hGt
    refine ⟨((x, a), b), Finset.mem_univ _, hne, ?_⟩
    exact Option.some_injective _ ((hget ((x, a), b) hne).symm.trans hxt)
  · intro p _ hp
    exact hval p _ (hget p hp)

end B0198.Moment.Means
