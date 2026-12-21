module

public import B0037.LimitRank
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.RingTheory.Congruence.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0037

open Module Statements Filter Topology

noncomputable section

universe u v w

section Def

variable {S : Type*} [Ring S]

structure IsRankFn (r : Mat S → ℝ) : Prop where
  syl : IsSylvester r
  nonneg : ∀ A, 0 ≤ r A
  zero : ∀ {a b : ℕ}, r ⟨a, b, (0 : Matrix (Fin (a + 1)) (Fin (b + 1)) S)⟩ = 0
  add_le : ∀ {a b : ℕ} (A A' : Matrix (Fin (a + 1)) (Fin (b + 1)) S),
    r ⟨a, b, A + A'⟩ ≤ r ⟨a, b, A⟩ + r ⟨a, b, A'⟩
  entry_le : ∀ {a b : ℕ} (A : Matrix (Fin (a + 1)) (Fin (b + 1)) S) (i : Fin (a + 1))
    (j : Fin (b + 1)), r ⟨0, 0, entryMat A i j⟩ ≤ r ⟨a, b, A⟩
  le_sum : ∀ {a b : ℕ} (A : Matrix (Fin (a + 1)) (Fin (b + 1)) S),
    r ⟨a, b, A⟩ ≤ ∑ i, ∑ j, r ⟨0, 0, entryMat A i j⟩
  neg : ∀ {a b : ℕ} (A : Matrix (Fin (a + 1)) (Fin (b + 1)) S), r ⟨a, b, -A⟩ = r ⟨a, b, A⟩

end Def

section Norm

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]

theorem isRankFn_normRank (N : FinMod.{u, v, w} K R) (hN : 0 < N.dim) :
    IsRankFn (normRank N) := by
  have hd : (0 : ℝ) < N.dim := by exact_mod_cast hN
  refine ⟨normRank_isSylvester N hN, normRank_nonneg N, fun {a b} => ?_, fun {a b} A A' => ?_,
    fun {a b} A i j => ?_, fun {a b} A => ?_, fun {a b} A => ?_⟩
  · rw [normRank_mk, rankOn_zero, Nat.cast_zero, zero_div]
  · rw [normRank_mk, normRank_mk, normRank_mk, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast rankOn_add_le A A') hd.le
  · rw [normRank_mk, normRank_mk]
    exact div_le_div_of_nonneg_right (by exact_mod_cast rankOn_entry_le A i j) hd.le
  · have h : ∀ i j, normRank N ⟨0, 0, entryMat A i j⟩ =
        (rankOn K N.carrier (entryMat A i j) : ℝ) / N.dim := fun i j => normRank_mk N _
    simp only [h, ← Finset.sum_div]
    rw [normRank_mk]
    refine div_le_div_of_nonneg_right ?_ hd.le
    have h2 := rankOn_le_sum_entries (K := K) (M := N.carrier) A
    exact_mod_cast h2
  · rw [normRank_mk, normRank_mk, rankOn_neg]

end Norm

section Comp

variable {S S' : Type*} [Ring S] [Ring S']

theorem IsRankFn.comp (f : S → S') (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hmul : ∀ x y, f (x * y) = f x * f y)
    {r : Mat S' → ℝ} (hr : IsRankFn r) : IsRankFn (fun A => r (Mat.map f A)) := by
  have hneg : ∀ x, f (-x) = -f x := fun x => by
    have h := hadd x (-x)
    rw [add_neg_cancel, h0] at h
    exact (neg_eq_of_add_eq_zero_right h.symm).symm
  refine ⟨isSylvester_comp' f h0 h1 hadd hmul hr.syl, fun A => hr.nonneg _, fun {a b} => ?_,
    fun {a b} A A' => ?_, fun {a b} A i j => ?_, fun {a b} A => ?_, fun {a b} A => ?_⟩
  · show r ⟨a, b, (0 : Matrix (Fin (a + 1)) (Fin (b + 1)) S).map f⟩ = 0
    rw [Matrix.map_zero f h0]
    exact hr.zero
  · show r ⟨a, b, (A + A').map f⟩ ≤ r ⟨a, b, A.map f⟩ + r ⟨a, b, A'.map f⟩
    rw [Matrix.map_add f hadd]
    exact hr.add_le _ _
  · show r ⟨0, 0, (entryMat A i j).map f⟩ ≤ r ⟨a, b, A.map f⟩
    exact hr.entry_le (A.map f) i j
  · show r ⟨a, b, A.map f⟩ ≤ ∑ i, ∑ j, r ⟨0, 0, (entryMat A i j).map f⟩
    exact hr.le_sum (A.map f)
  · show r ⟨a, b, (-A).map f⟩ = r ⟨a, b, A.map f⟩
    rw [Matrix.map_neg f hneg]
    exact hr.neg _

end Comp

section Limit

variable {S : Type*} [Ring S]

theorem IsRankFn.of_tendsto {rs : ℕ → Mat S → ℝ} {r : Mat S → ℝ} (h : ∀ i, IsRankFn (rs i))
    (hlim : Tendsto rs atTop (𝓝 r)) : IsRankFn r := by
  have hA : ∀ A, Tendsto (fun i => rs i A) atTop (𝓝 (r A)) := fun A => tendsto_pi_nhds.mp hlim A
  refine ⟨isClosed_sylSet.mem_of_tendsto hlim (Eventually.of_forall fun i => (h i).syl),
    fun A => ge_of_tendsto' (hA A) fun i => (h i).nonneg A, fun {a b} => ?_,
    fun {a b} A A' => le_of_tendsto_of_tendsto' (hA _) ((hA _).add (hA _))
      fun i => (h i).add_le A A',
    fun {a b} A i j => le_of_tendsto_of_tendsto' (hA _) (hA _) fun n => (h n).entry_le A i j,
    fun {a b} A => le_of_tendsto_of_tendsto' (hA _)
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hA _)
      fun n => (h n).le_sum A, fun {a b} A => ?_⟩
  · exact tendsto_nhds_unique (hA _) (Tendsto.congr (fun i => ((h i).zero).symm) tendsto_const_nhds)
  · exact tendsto_nhds_unique (hA ⟨a, b, -A⟩)
      (Tendsto.congr (fun i => ((h i).neg A).symm) (hA ⟨a, b, A⟩))

end Limit

section One

variable {S : Type*} [Ring S]

def of1 (x : S) : Matrix (Fin (0 + 1)) (Fin (0 + 1)) S := Matrix.of fun _ _ => x

theorem of1_add (x y : S) : of1 (x + y) = of1 x + of1 y := Matrix.ext fun _ _ => rfl

theorem of1_neg (x : S) : of1 (-x) = -of1 x := Matrix.ext fun _ _ => rfl

theorem of1_zero : of1 (0 : S) = 0 := Matrix.ext fun _ _ => rfl

theorem of1_mul (x y : S) : of1 (x * y) = of1 x * of1 y := by
  ext i j
  simp [of1, Matrix.mul_apply]

theorem of1_one : of1 (1 : S) = 1 := by
  ext i j
  have hij : i = j := Fin.ext (by have := i.2; have := j.2; omega)
  subst hij
  simp [of1]

def rank1 (r : Mat S → ℝ) (x : S) : ℝ := r ⟨0, 0, of1 x⟩

end One

theorem blockMat_map' {S S' : Type*} [Zero S] [Zero S'] (f : S → S') (hf : f 0 = 0)
    {k l k' l' : ℕ} (A : Matrix (Fin (k + 1)) (Fin (l + 1)) S)
    (C : Matrix (Fin (k' + 1)) (Fin (l + 1)) S) (B : Matrix (Fin (k' + 1)) (Fin (l' + 1)) S) :
    Mat.map f (blockMat A C B) = blockMat (A.map f) (C.map f) (B.map f) := by
  unfold blockMat Mat.map
  dsimp only
  rw [Matrix.reindex_apply, Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.fromBlocks_map,
    Matrix.map_zero f hf]

namespace IsRankFn

variable {S : Type*} [Ring S] {r : Mat S → ℝ} (hr : IsRankFn r)
include hr

theorem rank1_nonneg (x : S) : 0 ≤ rank1 r x := hr.nonneg _

theorem rank1_zero : rank1 r (0 : S) = 0 := by
  unfold rank1
  rw [of1_zero]
  exact hr.zero

theorem rank1_add_le (x y : S) : rank1 r (x + y) ≤ rank1 r x + rank1 r y := by
  unfold rank1
  rw [of1_add]
  exact hr.add_le _ _

theorem rank1_neg (x : S) : rank1 r (-x) = rank1 r x := by
  unfold rank1
  rw [of1_neg]
  exact hr.neg _

theorem rank1_mul_le_left (x y : S) : rank1 r (x * y) ≤ rank1 r y := by
  unfold rank1
  rw [of1_mul]
  exact (hr.syl.2.2.2 (of1 x) (of1 y)).2

theorem rank1_mul_le_right (x y : S) : rank1 r (x * y) ≤ rank1 r x := by
  unfold rank1
  rw [of1_mul]
  exact (hr.syl.2.2.2 (of1 x) (of1 y)).1

omit hr in
def zeroIdeal (hr : IsRankFn r) : TwoSidedIdeal S :=
  TwoSidedIdeal.mk' {x | rank1 r x = 0}
    (by
      show rank1 r 0 = 0
      exact hr.rank1_zero)
    (fun {x y} hx hy => by
      have hx' : rank1 r x = 0 := hx
      have hy' : rank1 r y = 0 := hy
      show rank1 r (x + y) = 0
      have h1 := hr.rank1_add_le x y
      have h2 := hr.rank1_nonneg (x + y)
      linarith)
    (fun {x} hx => by
      have hx' : rank1 r x = 0 := hx
      show rank1 r (-x) = 0
      rw [hr.rank1_neg]
      exact hx')
    (fun {x y} hy => by
      have hy' : rank1 r y = 0 := hy
      show rank1 r (x * y) = 0
      have h1 := hr.rank1_mul_le_left x y
      have h2 := hr.rank1_nonneg (x * y)
      linarith)
    (fun {x y} hx => by
      have hx' : rank1 r x = 0 := hx
      show rank1 r (x * y) = 0
      have h1 := hr.rank1_mul_le_right x y
      have h2 := hr.rank1_nonneg (x * y)
      linarith)

omit hr in
abbrev Quo (hr : IsRankFn r) := hr.zeroIdeal.ringCon.Quotient

omit hr in
def liftQ (hr : IsRankFn r) (x : hr.Quo) : S := Quotient.out (s := hr.zeroIdeal.ringCon.toSetoid) x

omit hr in
def mkQr (hr : IsRankFn r) : S →+* hr.Quo := RingCon.mk' hr.zeroIdeal.ringCon

theorem mkQr_liftQ (x : hr.Quo) : hr.mkQr (hr.liftQ x) = x :=
  Quotient.out_eq (s := hr.zeroIdeal.ringCon.toSetoid) x

theorem mkQr_eq_iff (x y : S) : hr.mkQr x = hr.mkQr y ↔ rank1 r (x - y) = 0 :=
  RingCon.eq _

theorem mkQr_eq_zero (x : S) : hr.mkQr x = 0 ↔ rank1 r x = 0 := by
  have h := hr.mkQr_eq_iff x 0
  rw [map_zero, sub_zero] at h
  exact h

theorem mkQr_surjective : Function.Surjective hr.mkQr := fun x => ⟨hr.liftQ x, hr.mkQr_liftQ x⟩

theorem rank_congr {a b : ℕ} (A A' : Matrix (Fin (a + 1)) (Fin (b + 1)) S)
    (h : ∀ i j, hr.mkQr (A i j) = hr.mkQr (A' i j)) : r ⟨a, b, A⟩ = r ⟨a, b, A'⟩ := by
  have key : ∀ X Y : Matrix (Fin (a + 1)) (Fin (b + 1)) S,
      (∀ i j, hr.mkQr (X i j) = hr.mkQr (Y i j)) → r ⟨a, b, X⟩ ≤ r ⟨a, b, Y⟩ := by
    intro X Y hXY
    have h1 := hr.add_le Y (X - Y)
    rw [add_sub_cancel] at h1
    have h2 := hr.le_sum (X - Y)
    have h3 : ∀ i j, r ⟨0, 0, entryMat (X - Y) i j⟩ = 0 := fun i j =>
      (hr.mkQr_eq_iff (X i j) (Y i j)).mp (hXY i j)
    simp only [h3, Finset.sum_const_zero] at h2
    linarith
  exact le_antisymm (key A A' h) (key A' A fun i j => (h i j).symm)

omit hr in
def rankQ (hr : IsRankFn r) (A : Mat hr.Quo) : ℝ := r (Mat.map hr.liftQ A)

theorem rankQ_eq {a b : ℕ} (A : Matrix (Fin (a + 1)) (Fin (b + 1)) hr.Quo)
    (A' : Matrix (Fin (a + 1)) (Fin (b + 1)) S) (h : ∀ i j, hr.mkQr (A' i j) = A i j) :
    hr.rankQ ⟨a, b, A⟩ = r ⟨a, b, A'⟩ :=
  hr.rank_congr _ _ fun i j => by rw [h, Matrix.map_apply, hr.mkQr_liftQ]

theorem rankQ_mk (A : Mat S) : hr.rankQ (Mat.map hr.mkQr A) = r A := by
  obtain ⟨a, b, A⟩ := A
  exact hr.rankQ_eq _ A fun _ _ => rfl

theorem rankQ_isSylvester : IsSylvester hr.rankQ := by
  obtain ⟨h1, h2, h3, h4⟩ := hr.syl
  have hl : ∀ {a b : ℕ} (A : Matrix (Fin (a + 1)) (Fin (b + 1)) hr.Quo),
      (A.map hr.liftQ).map hr.mkQr = A := fun A => Matrix.ext fun _ _ => hr.mkQr_liftQ _
  have hmat : ∀ (A : Mat hr.Quo) (A' : Mat S), Mat.map hr.mkQr A' = A → hr.rankQ A = r A' := by
    intro A A' hA
    rw [← hA]
    exact hr.rankQ_mk A'
  have hz : ∀ {a b : ℕ}, (0 : Matrix (Fin (a + 1)) (Fin (b + 1)) S).map hr.mkQr = 0 :=
    Matrix.map_zero _ (map_zero hr.mkQr)
  refine ⟨?_, fun A B => ?_, fun A C B => ?_, fun A B => ?_⟩
  · rw [hmat ⟨0, 0, 1⟩ ⟨0, 0, 1⟩ (by
      show (⟨0, 0, (1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) S).map hr.mkQr⟩ : Mat hr.Quo) =
        ⟨0, 0, 1⟩
      rw [Matrix.map_one _ (map_zero hr.mkQr) (map_one hr.mkQr)])]
    exact h1
  · rw [hmat (blockMat A 0 B) (blockMat (A.map hr.liftQ) 0 (B.map hr.liftQ))
      (by rw [blockMat_map' _ (map_zero hr.mkQr), hl, hl, hz])]
    exact h2 _ _
  · rw [hmat (blockMat A C B) (blockMat (A.map hr.liftQ) (C.map hr.liftQ) (B.map hr.liftQ))
      (by rw [blockMat_map' _ (map_zero hr.mkQr), hl, hl, hl])]
    exact h3 _ _ _
  · have e : hr.rankQ ⟨_, _, A * B⟩ = r ⟨_, _, A.map hr.liftQ * B.map hr.liftQ⟩ :=
      hr.rankQ_eq _ _ fun i j => by
        simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply, mkQr_liftQ]
    rw [e]
    exact h4 _ _

theorem rankQ_nonneg (A : Mat hr.Quo) : 0 ≤ hr.rankQ A := hr.nonneg _

theorem rankQ_faithful (A : Mat hr.Quo) (h : hr.rankQ A = 0) : A.2.2 = 0 := by
  obtain ⟨a, b, A⟩ := A
  show A = 0
  refine Matrix.ext fun i j => ?_
  have h1 : r ⟨0, 0, entryMat (A.map hr.liftQ) i j⟩ ≤ r ⟨a, b, A.map hr.liftQ⟩ :=
    hr.entry_le (A.map hr.liftQ) i j
  have h' : r ⟨a, b, A.map hr.liftQ⟩ = 0 := h
  have h0 : rank1 r (hr.liftQ (A i j)) = 0 :=
    le_antisymm (le_trans h1 (le_of_eq h')) (hr.rank1_nonneg _)
  have h2 : hr.mkQr (hr.liftQ (A i j)) = 0 := (hr.mkQr_eq_zero _).mpr h0
  rw [hr.mkQr_liftQ] at h2
  exact h2

theorem quo_regular (hreg : ∀ x : S, ∃ y, x * y * x = x) (x : hr.Quo) :
    ∃ y : hr.Quo, x * y * x = x := by
  obtain ⟨y, hy⟩ := hreg (hr.liftQ x)
  refine ⟨hr.mkQr y, ?_⟩
  rw [← hr.mkQr_liftQ x, ← map_mul, ← map_mul, hy]

theorem quo_countable [Countable S] : Countable hr.Quo :=
  hr.mkQr_surjective.countable

section Alg

variable (K : Type*) [Field K] [Algebra K S]

omit hr in
def mkQ (hr : IsRankFn r) : S →ₐ[K] hr.Quo := RingCon.mkₐ K hr.zeroIdeal.ringCon

end Alg

end IsRankFn

end

end B0037
