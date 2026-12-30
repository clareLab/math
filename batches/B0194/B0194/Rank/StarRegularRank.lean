module

public import B0194.Rank.StarRegularClosure
public import B0194.Rank.GeneralizedSchur

@[expose] public noncomputable section

namespace B0194

universe u

namespace SylvesterRank

variable {R : Type*} [Ring R] (ρ : SylvesterRank R) (L : AddSubgroup ℝ) (T : Subring R)

def PreservesRankGroup (x : R) : Prop :=
  ∀ U : Set R, (T : Set R) ⊆ U → ρ.RanksIn L U →
    ∃ V : Set R, U ⊆ V ∧ ρ.RanksIn L V ∧ x ∈ V

variable {ρ L T} {x y : R}

theorem preservesRankGroup_of_mem (hx : x ∈ T) : ρ.PreservesRankGroup L T x :=
  fun U ht h => ⟨U, Set.Subset.rfl, h, ht hx⟩

namespace PreservesRankGroup

theorem pair (hx : ρ.PreservesRankGroup L T x) (hy : ρ.PreservesRankGroup L T y)
    (U : Set R) (ht : (T : Set R) ⊆ U) (h : ρ.RanksIn L U) :
    ∃ V : Set R, U ⊆ V ∧ ρ.RanksIn L V ∧ x ∈ V ∧ y ∈ V := by
  obtain ⟨V, hv, hV, hx'⟩ := hx U ht h
  obtain ⟨W, hw, hW, hy'⟩ := hy V (ht.trans hv) hV
  exact ⟨W, hv.trans hw, hW, hw hx', hy'⟩

theorem sub (hx : ρ.PreservesRankGroup L T x) (hy : ρ.PreservesRankGroup L T y) :
    ρ.PreservesRankGroup L T (x - y) := by
  intro U ht h
  obtain ⟨V, hv, hV, ha, hb⟩ := hx.pair hy U ht h
  have ho := hv (ht T.one_mem)
  have he := hV.insert_schur (hv (ht T.zero_mem)) ha hb ho ho (v := 1)
    (by simp) (by simp)
  rw [mul_one, mul_one] at he
  exact ⟨_, hv.trans (Set.subset_insert _ _), he, Set.mem_insert _ _⟩

theorem mul (hx : ρ.PreservesRankGroup L T x) (hy : ρ.PreservesRankGroup L T y) :
    ρ.PreservesRankGroup L T (x * y) := by
  intro U ht h
  obtain ⟨V, hv, hV, ha, hb⟩ := hx.pair hy U ht h
  have hz := hv (ht T.zero_mem)
  have he := hV.insert_schur hz hz ha hb (hv (ht (T.neg_mem T.one_mem)))
    (v := -1) (by simp) (by simp)
  simp only [mul_neg_one, neg_mul, zero_sub, neg_neg] at he
  exact ⟨_, hv.trans (Set.subset_insert _ _), he, Set.mem_insert _ _⟩

theorem neg (hx : ρ.PreservesRankGroup L T x) : ρ.PreservesRankGroup L T (-x) := by
  simpa only [zero_sub] using (preservesRankGroup_of_mem T.zero_mem).sub hx

theorem add (hx : ρ.PreservesRankGroup L T x) (hy : ρ.PreservesRankGroup L T y) :
    ρ.PreservesRankGroup L T (x + y) := by
  simpa only [sub_neg_eq_add] using hx.sub hy.neg

variable [StarRing R]

theorem moorePenrose (hx : ρ.PreservesRankGroup L T x)
    (hs : ρ.PreservesRankGroup L T (star x)) (h1 : x * y * x = x)
    (h2 : y * x * y = y) (h3 : star (x * y) = x * y) (h4 : star (y * x) = y * x) :
    ρ.PreservesRankGroup L T y := by
  let v := star y * y * star y
  let d := star x * x * star x
  have he : star x * v * star x = y := by
    rw [star_mul] at h3 h4
    unfold v
    rw [← mul_assoc, ← mul_assoc, h4, h2, mul_assoc, h3, ← mul_assoc, h2]
  have ha : star x * star y * star x = star x := by
    rw [← star_mul, ← star_mul, ← mul_assoc, h1]
  have hb : -star x * v * d = -star x := by
    unfold d
    rw [neg_mul, neg_mul, ← mul_assoc, ← mul_assoc, he, ← h4, star_mul, ha]
  have hc : d * v * star x = star x := by
    unfold d
    rw [mul_assoc (star x * x) (star x), mul_assoc, he,
      mul_assoc, ← h3, star_mul, ← mul_assoc, ha]
  intro U ht h
  have hd : ρ.PreservesRankGroup L T d := (hs.mul hx).mul hs
  obtain ⟨V, hv, hV, hn, hd'⟩ := hs.neg.pair hd U ht h
  obtain ⟨W, hw, hW, hs'⟩ := hs V (ht.trans hv) hV
  have hz := hw (hv (ht T.zero_mem))
  have hi := hW.insert_schur hz hz (hw hn) hs' (hw hd') hb hc
  rw [neg_mul, neg_mul, he, zero_sub, neg_neg] at hi
  exact ⟨_, (hv.trans hw).trans (Set.subset_insert _ _), hi, Set.mem_insert _ _⟩

end PreservesRankGroup

variable [StarRing R]

theorem preservesRankGroup_of_mem_starRegularClosure
    (hr : ∀ a : R, ∃ b : R, a * b * a = a)
    (hp : ∀ (k : ℕ) (f : Fin k → R), ∑ i, f i * star (f i) = 0 → ∀ i, f i = 0)
    (hs : ∀ a ∈ T, star a ∈ T) (hx : x ∈ starRegularClosure T) :
    ρ.PreservesRankGroup L T x := by
  let P := ρ.PreservesRankGroup L T
  have hz : P 0 := preservesRankGroup_of_mem T.zero_mem
  have ho : P 1 := preservesRankGroup_of_mem T.one_mem
  let S : Subring R :=
    { carrier := {a | P a ∧ P (star a)}
      zero_mem' := ⟨hz, by rwa [star_zero]⟩
      one_mem' := ⟨ho, by rwa [star_one]⟩
      mul_mem' := fun ha hb => ⟨ha.1.mul hb.1, by rw [star_mul]; exact hb.2.mul ha.2⟩
      neg_mem' := fun ha => ⟨ha.1.neg, by rw [star_neg]; exact ha.2.neg⟩
      add_mem' := fun ha hb => ⟨ha.1.add hb.1, by rw [star_add]; exact ha.2.add hb.2⟩ }
  have le : starRegularClosure T ≤ S := by
    refine sInf_le ⟨fun a ha => ⟨preservesRankGroup_of_mem ha,
      preservesRankGroup_of_mem (hs _ ha)⟩, fun a ha => ⟨ha.2, ?_⟩, ?_⟩
    · rw [star_star]
      exact ha.1
    intro a ha
    obtain ⟨B, ⟨hb, hc, hd, he⟩, _⟩ :=
      moorePenroseInverses R hr hp 1 1 (Matrix.of fun _ _ => a)
    let b := B 0 0
    have h1 : a * b * a = a := by
      simpa [Matrix.mul_apply, b] using congrArg (fun M => M 0 0) hb
    have h2 : b * a * b = b := by
      simpa [Matrix.mul_apply, b] using congrArg (fun M => M 0 0) hc
    have h3 : star (a * b) = a * b := by
      simpa [Matrix.mul_apply, b] using congrArg (fun M => M 0 0) hd
    have h4 : star (b * a) = b * a := by
      simpa [Matrix.mul_apply, b] using congrArg (fun M => M 0 0) he
    have ha' : P (star (star a)) := by rw [star_star]; exact ha.1
    refine ⟨b, ⟨ha.1.moorePenrose ha.2 h1 h2 h3 h4, ha.2.moorePenrose ha' ?_ ?_ ?_ ?_⟩, h1⟩
    · rw [← star_mul, ← star_mul, ← mul_assoc, h1]
    · rw [← star_mul, ← star_mul, ← mul_assoc, h2]
    · rw [← star_mul, h4, h4]
    · rw [← star_mul, h3, h3]
  exact (le hx).1

end SylvesterRank

theorem starRegularRankGroup : Statements.StarRegularRankGroup.{u} := by
  classical
  intro R _ _ hr hp ρ L T hs ht m n A ha
  have hw (s : Finset (Fin m × Fin n)) :
      ∃ V : Set R, (T : Set R) ⊆ V ∧ ρ.RanksIn L V ∧ ∀ p ∈ s, A p.1 p.2 ∈ V := by
    induction s using Finset.induction_on with
    | empty => exact ⟨T, Set.Subset.rfl, ht, by simp⟩
    | @insert p s _ ih =>
      obtain ⟨U, hu, hU, hm⟩ := ih
      obtain ⟨V, hv, hV, hv'⟩ := SylvesterRank.preservesRankGroup_of_mem_starRegularClosure
        hr hp hs (ha p.1 p.2) U hu hU
      refine ⟨V, hu.trans hv, hV, fun q hq => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hv'
      · exact hv (hm q hq)
  obtain ⟨V, _, hV, hm⟩ := hw Finset.univ
  exact hV m n A fun i j => hm (i, j) (Finset.mem_univ _)

end B0194
