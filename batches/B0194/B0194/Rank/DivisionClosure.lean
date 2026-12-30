module

public import B0194.Rank.SchurComplement

@[expose] public noncomputable section

namespace B0194

variable {R : Type*} [Ring R] (T : Subring R)

theorem le_divisionClosure : T ≤ divisionClosure T :=
  le_sInf fun _ h => h.1

theorem inv_mem_divisionClosure {x y : R} (hx : x ∈ divisionClosure T)
    (hu : x * y = 1) (hv : y * x = 1) : y ∈ divisionClosure T := by
  unfold divisionClosure at *
  exact Subring.mem_sInf.mpr fun S h => h.2 x y (Subring.mem_sInf.mp hx S h) hu hv

namespace SylvesterRank

def Admissible (x : R) : Prop :=
  ∀ U : Set R, (T : Set R) ⊆ U → HasLinearization T U →
    ∃ V : Set R, U ⊆ V ∧ HasLinearization T V ∧ x ∈ V

variable {T} {x y : R}

theorem admissible_of_mem (hx : x ∈ T) : Admissible T x :=
  fun U hs h => ⟨U, Set.Subset.rfl, h, hs hx⟩

theorem Admissible.sub (hx : Admissible T x) (hy : Admissible T y) :
    Admissible T (x - y) := by
  intro U hs h
  obtain ⟨V, hv, hV, hx'⟩ := hx U hs h
  obtain ⟨W, hw, hW, hy'⟩ := hy V (hs.trans hv) hV
  have hz := hw (hv (hs T.zero_mem))
  have ho := hw (hv (hs T.one_mem))
  have hi := hW.insert_schur hz (hw hx') hy' ho ho (one_mul 1) (one_mul 1)
  rw [mul_one, mul_one] at hi
  exact ⟨_, (hv.trans hw).trans (Set.subset_insert _ _), hi, Set.mem_insert _ _⟩

theorem Admissible.mul (hx : Admissible T x) (hy : Admissible T y) :
    Admissible T (x * y) := by
  intro U hs h
  obtain ⟨V, hv, hV, hx'⟩ := hx U hs h
  obtain ⟨W, hw, hW, hy'⟩ := hy V (hs.trans hv) hV
  have hz := hw (hv (hs T.zero_mem))
  have hn := hw (hv (hs (T.neg_mem T.one_mem)))
  have he : (-1 : R) * -1 = 1 := by simp
  have hi := hW.insert_schur hz hz (hw hx') hy' hn he he
  simp only [mul_neg_one, neg_mul, zero_sub, neg_neg] at hi
  exact ⟨_, (hv.trans hw).trans (Set.subset_insert _ _), hi, Set.mem_insert _ _⟩

theorem Admissible.inv (hx : Admissible T x) (hu : x * y = 1) (hv : y * x = 1) :
    Admissible T y := by
  intro U hs h
  obtain ⟨V, ht, hV, hx'⟩ := hx U hs h
  have hz := ht (hs T.zero_mem)
  have hi := hV.insert_schur hz hz (ht (hs (T.neg_mem T.one_mem))) (ht (hs T.one_mem))
    hx' hu hv
  simp only [neg_one_mul, mul_one, zero_sub, neg_neg] at hi
  exact ⟨_, ht.trans (Set.subset_insert _ _), hi, Set.mem_insert _ _⟩

theorem admissible_of_mem_divisionClosure (hx : x ∈ divisionClosure T) : Admissible T x := by
  have hz : Admissible T 0 := admissible_of_mem T.zero_mem
  let S : Subring R :=
    { carrier := {a | Admissible T a}
      zero_mem' := hz
      one_mem' := admissible_of_mem T.one_mem
      mul_mem' := fun ha hb => Admissible.mul ha hb
      neg_mem' := fun ha => by simpa using hz.sub ha
      add_mem' := fun ha hb => by simpa using Admissible.sub ha (hz.sub hb) }
  have hs : divisionClosure T ≤ S :=
    sInf_le ⟨fun _ ha => admissible_of_mem ha, fun _ _ ha => Admissible.inv ha⟩
  exact hs hx

theorem divisionClosure_linearization (T : Subring R) :
    HasLinearization (T : Set R) (divisionClosure T : Set R) := by
  classical
  intro m n A ha
  have hw (s : Finset (Fin m × Fin n)) :
      ∃ V : Set R, (T : Set R) ⊆ V ∧ HasLinearization T V ∧ ∀ p ∈ s, A p.1 p.2 ∈ V := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨T, Set.Subset.rfl, ?_, by simp⟩
      exact fun i j X hx => ⟨i, j, 0, X, hx, fun r => by simp⟩
    | @insert p s _ ih =>
      obtain ⟨U, hu, hU, hm⟩ := ih
      obtain ⟨V, hv, hV, hp⟩ := admissible_of_mem_divisionClosure (ha p.1 p.2) U hu hU
      refine ⟨V, hu.trans hv, hV, fun q hq => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hp
      · exact hv (hm q hq)
  obtain ⟨V, _, hV, hm⟩ := hw Finset.univ
  exact hV m n A fun i j => hm (i, j) (Finset.mem_univ _)

theorem LeOn.divisionClosure {ρ σ : SylvesterRank R} (h : ρ.LeOn σ T) :
    ρ.LeOn σ (B0194.divisionClosure T) := by
  intro m n A ha
  obtain ⟨i, j, k, B, hb, he⟩ := divisionClosure_linearization T m n A ha
  have hl := h i j B hb
  rwa [he ρ, he σ, add_le_add_iff_right] at hl

end SylvesterRank

end B0194
