module

public import B0089.Levels
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace B0089

open B0009 B0009.Statements B0009.Resolution B0009.Pebbling B0009.Pebbling.XorPebbling
  B0009.Pebbling.Repeated B0009.Pebbling.Repeated.Downloads Finset

variable {p : Shape} {k s a b m L start i j : Nat}
  {T : Statements.Refutation (problem p.graph k) k s Semantic} {X : Finset Nat}

def coveredChains (p : Shape) (X : Finset Nat) (start : Nat) :=
  (range p.r).filter fun i => ∀ z ∈ Ico start p.b, low i z ∈ X

theorem coveredChains_card_mul_le (p : Shape) (X : Finset Nat) (start : Nat) :
    (coveredChains p X start).card * (p.b-start) ≤ X.card := by
  let I := coveredChains p X start
  let F (i : Nat) := (Ico start p.b).image (low i)
  have size (i : Nat) : (F i).card = p.b-start := by
    unfold F
    rw [card_image_of_injective, Nat.card_Ico]
    exact fun _ _ e => by simpa [low] using congrArg offset e
  have disj : (I : Set Nat).PairwiseDisjoint F := by
    intro x _ y _ ne
    refine disjoint_left.mpr ?_
    intro v hx hy
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    obtain ⟨w, _, eq⟩ := mem_image.mp hy
    exact ne (by simpa [low] using congrArg index eq.symm)
  have sub : I.biUnion F ⊆ X := by
    intro v hv
    obtain ⟨u, hu, mem⟩ := mem_biUnion.mp hv
    obtain ⟨z, hz, rfl⟩ := mem_image.mp mem
    exact (mem_filter.mp hu).2 z hz
  have le := card_le_card sub
  rw [card_biUnion disj] at le
  simpa [size, I] using le

theorem Level.separated {u v w x c e : Nat} (left : Level T a b L i u v)
    (right : Level T a b L j w x) (lt : i < j)
    (uc : u ≤ c) (cv : c ≤ v) (we : w ≤ e) (ex : e ≤ x) :
    c < e ∧ progress T c + gapBound p k s < progress T e := by
  have top := left.upper c (left.left.trans uc) cv
  have bot := right.lower e we ex
  have := Nat.mul_le_mul_right (levelStep p k s L) (show i+1 ≤ j from lt)
  have order : c < e := by
    by_contra! h
    have := left.upper e (right.left.trans we) (h.trans cv)
    omega
  exact ⟨order, by omega⟩

open scoped Classical in
noncomputable def missingChains (T : Statements.Refutation (problem p.graph k) k s Semantic)
    (I : Finset Nat) (start u v : Nat) :=
  I.filter fun i => ∃ c, u ≤ c ∧ c ≤ v ∧ ¬InSuffixSupport p k (T.config c) start i

theorem missingChains_disjoint (seg : DownloadSet T a b X) (hk : 0 < k)
    {u v w x : Nat} (left : Level T a b L i u v) (right : Level T a b L j w x)
    (lt : i < j) (start : Nat) :
    let I := range p.r \ coveredChains p X start
    Disjoint (missingChains T I start u v) (missingChains T I start w x) := by
  classical
  intro I
  refine disjoint_left.mpr ?_
  intro c hc hd
  obtain ⟨inI, t, ut, tv, no⟩ := mem_filter.mp hc
  obtain ⟨_, e, we, ex, miss⟩ := mem_filter.mp hd
  obtain ⟨col, hnotin⟩ := mem_sdiff.mp inI
  have absent : ¬∀ z ∈ Ico start p.b, low c z ∈ X :=
    fun all => hnotin (mem_filter.mpr ⟨col, all⟩)
  push Not at absent
  obtain ⟨z, hz, outside⟩ := absent
  obtain ⟨sz, zb⟩ := mem_Ico.mp hz
  obtain ⟨te, diff⟩ := left.separated right lt ut tv we ex
  exact diff.not_ge (progress_le_of_not_mem seg hk (left.left.trans ut) te.le
    (ex.trans right.right) (mem_range.mp col) sz zb outside no miss)

theorem exists_sparse_level (seg : DownloadSet T a b X) (hk : 0 < k) (hm : 0 < m)
    (gain : progress T a + m * levelStep p k s L ≤ progress T b) (start : Nat) :
    ∃ u v, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧ L ≤ T.downloads v - T.downloads u ∧
      let I := range p.r \ coveredChains p X start
      m * (missingChains T I start u v).card ≤ I.card := by
  classical
  let I := range p.r \ coveredChains p X start
  choose u v ok using fun j : Fin m => exists_level T seg.ordered seg.le_last gain j j.isLt
  let fail (j : Fin m) := missingChains T I start (u j) (v j)
  have disj : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fail := by
    intro x _ y _ ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact missingChains_disjoint seg hk (ok x) (ok y) lt start
    · exact (missingChains_disjoint seg hk (ok y) (ok x) gt start).symm
  have sub : univ.biUnion fail ⊆ I := by
    intro t ht
    obtain ⟨j, _, mem⟩ := mem_biUnion.mp ht
    exact (mem_filter.mp mem).1
  have cap := card_le_card sub
  rw [card_biUnion disj] at cap
  obtain ⟨j, _, best⟩ := univ.exists_min_image (fun x => (fail x).card)
    (show (univ : Finset (Fin m)).Nonempty from ⟨⟨0, hm⟩, mem_univ _⟩)
  refine ⟨u j, v j, (ok j).left, (ok j).order, (ok j).right, (ok j).duration, ?_⟩
  have le : ∑ _x : Fin m, (fail j).card ≤ I.card :=
    (sum_le_sum best).trans cap
  simpa [fail, I] using le

end B0089
