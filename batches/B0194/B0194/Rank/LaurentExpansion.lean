module

public import B0194.Rank.LaurentWeight

@[expose] public noncomputable section

namespace B0194

open Multiset (mem_add)

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  {φ : MonoidAlgebra E G →+* U} {H : Subgroup G} {χ : H →* Multiplicative ℤ}
  {k : Bool} {g : G} {S : Set G} {a : Weight} {x : U} {o : Ordinal.{0}}
  (p : SylvesterRank U)
  (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
  (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
  {r : SylvesterRank (MonoidAlgebra E G)}
  (hr : ∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = p.rank (A.map φ))
  (hc : CyclicInvariant r χ)

include hz hu hr hc in
theorem RationalExpression.expansion
    (f : G → ℤ) (hf : ∀ t : H, f t = (χ t).toAdd)
    (hi : ∀ b y, Weight.degree b < o → RationalSum φ b y → y ≠ 0 → IsUnit y)
    (he : RationalExpression φ k g S a x)
    (hs : S ⊆ H) (hg : g ∈ H) (ha : Weight.degree a ≤ o) :
    ∃ X, LaurentEvaluation φ χ x X ∧ CoefficientBound φ f k g S a x X := by
  have hf1 : f 1 = 0 := by simpa using hf 1
  induction he with
  | monomial t =>
    refine ⟨_, ?_, CoefficientBound.monomial t⟩
    rw [show f t.1 = (χ ⟨t.1, hg⟩).toAdd from hf ⟨t.1, hg⟩]
    exact .monomial ⟨t.1, hg⟩ t.2.val
  | @inverse S T c w g x y z ex hxy hyx ez ih ij =>
    have hlt : Weight.degree c < o :=
      lt_of_lt_of_le (Weight.lt_degree_of_mem (mem_add.mpr (.inl (by simp)))) ha
    have hw : Weight.degree w ≤ o := by
      rw [add_comm] at ha
      exact (Weight.lt_degree_add _ (by simp)).le.trans ha
    obtain ⟨X, lx, hx⟩ := ih (fun _ ht => hs (.inl ht)) H.one_mem hlt.le
    obtain ⟨Z, lz, hz'⟩ := ij (fun _ ht => hs (.inr ht)) hg hw
    have hn : X ≠ 0 := by
      intro h
      have hh := (lx.rank p hz hu hr hc).1 h
      rw [hh, zero_mul] at hxy
      exact zero_ne_one (p.scalarRank_zero.symm.trans ((congrArg p.scalarRank hxy).trans
        p.scalarRank_one))
    refine hx.inverse hf1 ⟨_, _, ex⟩ hxy hyx lx hn ?_ hz' ⟨_, _, ez⟩ lz
    rintro d ⟨b, hb, hh | hh⟩ hd
    · exact (hd hh.1).elim
    exact hi b _ ((Weight.degree_lt hb).trans hlt) hh hd
  | term _ ih =>
    obtain ⟨X, lx, hx⟩ := ih (fun _ ht => hs (Set.mem_insert_of_mem _ ht)) hg
      ((Weight.lt_degree_singleton _).le.trans ha)
    exact ⟨X, lx, hx.term⟩
  | @add S T a b g h x y ex ey ih ij =>
    have ht : T ⊆ H := fun _ h => hs (.inr h)
    obtain ⟨X, lx, hx⟩ := ih (fun _ h => hs (.inl h)) hg
      ((Weight.lt_degree_add _ (ey.nonempty rfl)).le.trans ha)
    rw [add_comm] at ha
    obtain ⟨Y, ly, hy⟩ := ij ht (ht (ey.head_mem rfl))
      ((Weight.lt_degree_add _ (ex.nonempty rfl)).le.trans ha)
    exact ⟨_, lx.add ly, hx.add hy ⟨_, _, ex⟩ ⟨_, _, ey⟩⟩

end B0194
