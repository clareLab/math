module

public import B0198.Moment.Means.BoxIdentity

@[expose] public section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums Finset

variable {D : Datum}

def IsPaddingList (D : Datum) (k X : ℕ) (e : GridRecord D k)
    (π : Fin (paddedLength D X e.1) → Option (PrimeIdeal D.F)) : Prop :=
  (∀ n p, π n = some p → p ∈ candidates D k X e) ∧
    ∀ p ∈ candidates D k X e, ∃! n, π n = some p

theorem padding_spec {k X : ℕ} {e : GridRecord D k} (h : ∃ π, IsPaddingList D k X e π) :
    IsPaddingList D k X e (padding D k X e) :=
  Classical.epsilon_spec h

theorem padding_injective {k X : ℕ} {e : GridRecord D k} (h : ∃ π, IsPaddingList D k X e π)
    {n m : Fin (paddedLength D X e.1)} {p : PrimeIdeal D.F}
    (hn : padding D k X e n = some p) (hm : padding D k X e m = some p) : n = m := by
  obtain ⟨h1, h2⟩ := padding_spec h
  obtain ⟨n', -, hu⟩ := h2 p (h1 n p hn)
  exact (hu n hn).trans (hu m hm).symm

theorem exists_paddingList {k X : ℕ} {e : GridRecord D k} (hfin : (candidates D k X e).Finite)
    (hcard : (candidates D k X e).ncard ≤ paddedLength D X e.1) :
    ∃ π, IsPaddingList D k X e π := by
  classical
  set s := hfin.toFinset
  have hs : s.card ≤ paddedLength D X e.1 := by
    rwa [← Set.ncard_eq_toFinset_card _ hfin]
  let ι : s → Fin (paddedLength D X e.1) := fun p => Fin.castLE hs (s.equivFin p)
  have hι : Function.Injective ι := fun p q hpq =>
    s.equivFin.injective (Fin.castLE_injective hs hpq)
  refine ⟨fun n => if h : ∃ p, ι p = n then some (Classical.choose h).1 else none, ?_, ?_⟩
  · intro n p hp
    dsimp only at hp
    split_ifs at hp with h
    rw [← Option.some_injective _ hp]
    exact hfin.mem_toFinset.mp (Classical.choose h).2
  · intro p hp
    have hps : p ∈ s := hfin.mem_toFinset.mpr hp
    have h : ∃ q, ι q = ι ⟨p, hps⟩ := ⟨_, rfl⟩
    refine ⟨ι ⟨p, hps⟩, ?_, ?_⟩
    · dsimp only
      split_ifs
      rw [hι (Classical.choose_spec h)]
    · intro m hm
      dsimp only at hm
      split_ifs at hm with h'
      have hq : (Classical.choose h').1 = p := Option.some_injective _ hm
      rw [← Classical.choose_spec h']
      exact congrArg ι (Subtype.ext hq)

theorem specified_vertices (fr : CubeFrame D) (spec : Specification fr)
    {x y : Points fr.prefixAxes} {a r : fr.axisA.carrier} {b s : fr.axisB.carrier}
    (hbd : boundary fr.prefixAxes (fr.specifiedFixed spec) x y a r b s)
    (hP : fr.specifiedFixed spec x a b) (ε : Fin fr.prefixAxes.length → Bool) (α β : Bool) :
    fr.specifiedFixed spec (vertex fr.prefixAxes ε x y) (if α then r else a)
      (if β then s else b) := by
  obtain ⟨hf, hc⟩ := hbd
  rw [faces_iff] at hf
  rw [corners_iff] at hc
  cases α <;> cases β <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · by_cases hε : ∃ i, ε i = true
    · exact hf ε hε
    · have hε' : ε = fun _ => false :=
        funext fun i => Bool.eq_false_iff.mpr fun h => hε ⟨i, h⟩
      rw [hε', vertex_false]
      exact hP
  · exact (hc ε).2.1
  · exact (hc ε).1
  · exact (hc ε).2.2

theorem specified_cube (fr : CubeFrame D) (spec : Specification fr)
    (hpad : ∀ e : GridRecord D fr.k, ∃ π, IsPaddingList D fr.k fr.X e π)
    {x y : Points fr.prefixAxes} {a r : fr.axisA.carrier} {b s : fr.axisB.carrier}
    (hxy : apart fr.prefixAxes x y) (har : a ≠ r) (hbs : b ≠ s)
    (hbd : boundary fr.prefixAxes (fr.specifiedFixed spec) x y a r b s)
    (hP : fr.specifiedFixed spec x a b) :
    ∃ t₀ t₁ : ActiveTuple fr.k D.F, fr.tupleAt x a b = some t₀ ∧ fr.tupleAt y r s = some t₁ ∧
      (∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E)) ∧ (∀ i, t₀.1 i ≠ t₁.1 i) ∧
      t₀.2.1 ≠ t₁.2.1 ∧ t₀.2.2 ≠ t₁.2.2 := by
  have hall := specified_vertices fr spec hbd hP
  obtain ⟨t₀, ht₀, -⟩ := hP
  have h1 := hall (fun _ => true) true true
  simp only [↓reduceIte, vertex_true] at h1
  obtain ⟨t₁, ht₁, -⟩ := h1
  refine ⟨t₀, t₁, ht₀, ht₁, ?_, ?_⟩
  · rintro ⟨e, α, β⟩
    obtain ⟨t, ht, hsat⟩ := hall (fun j => e (Fin.cast (length_prefixAxes fr) j)) α β
    rw [tupleAt_vertex fr ht₀ ht₁, prefixFlip_surjective] at ht
    rw [Option.some_injective _ ht]
    exact hsat
  rw [tupleAt_eq_some_iff] at ht₀ ht₁
  refine ⟨fun i heq => ?_, fun heq => har ?_, fun heq => hbs ?_⟩
  · have h0 := ht₀.1 i
    rw [heq] at h0
    exact (apart_axisList_iff fr.k (fun i => paddedAxis D fr.X (fr.prefixRecords i).1) x y).mp
      hxy i (padding_injective (hpad (fr.prefixRecords i)) h0 (ht₁.1 i))
  · have h0 := ht₀.2.1
    rw [heq] at h0
    exact padding_injective (hpad fr.recordA) h0 ht₁.2.1
  · have h0 := ht₀.2.2
    rw [heq] at h0
    exact padding_injective (hpad fr.recordB) h0 ht₁.2.2

end B0198.Moment.Means
