module

public import B0096.ArtinGroup.Basic
public import B0096.ArtinGroup.ProjectionMonoid
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RingTheory.Congruence.Defs
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace B0096

noncomputable section

open MonoidAlgebra Pointwise

variable {W : Type*} [DecidableEq W] [Fintype W] (Gr : SimpleGraph W)

section Degree

open Classical in
def totalDegree (m : ProjectionMonoid Gr) : ℕ :=
  ∑ q : W × W, if h : q.1 = q.2 ∨ ¬ Gr.Adj q.1 q.2 then (m ⟨q, h⟩).toList.length else 0

theorem length_le_totalDegree (m : ProjectionMonoid Gr) (q : ProjectionIndex Gr) :
    (m q).toList.length ≤ totalDegree Gr m := by
  unfold totalDegree
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ q.1))
  simp only [q.2, ↓reduceDIte]

theorem totalDegree_mul (m m' : ProjectionMonoid Gr) :
    totalDegree Gr (m * m') = totalDegree Gr m + totalDegree Gr m' := by
  unfold totalDegree
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

theorem totalDegree_one : totalDegree Gr 1 = 0 := by
  unfold totalDegree
  refine Finset.sum_eq_zero fun q _ => ?_
  split_ifs <;> simp

theorem totalDegree_pow (m : ProjectionMonoid Gr) (n : ℕ) :
    totalDegree Gr (m ^ n) = n * totalDegree Gr m := by
  induction n with
  | zero => simp [totalDegree_one]
  | succ n ih => rw [pow_succ, totalDegree_mul, ih, Nat.add_one_mul]

theorem eq_one_of_totalDegree_eq_zero {m : ProjectionMonoid Gr} (h : totalDegree Gr m = 0) :
    m = 1 := by
  funext q
  have hq := length_le_totalDegree Gr m q
  apply FreeMonoid.toListEquiv.injective
  change (m q).toList = ((1 : ProjectionMonoid Gr) q).toList
  have : (m q).toList = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [this, Pi.one_apply, FreeMonoid.toList_one]

theorem eq_one_of_mul_eq_one {m m' : ProjectionMonoid Gr} (h : m * m' = 1) : m = 1 ∧ m' = 1 := by
  have h' := congrArg (totalDegree Gr) h
  rw [totalDegree_mul, totalDegree_one] at h'
  exact ⟨eq_one_of_totalDegree_eq_zero Gr (by omega), eq_one_of_totalDegree_eq_zero Gr (by omega)⟩

theorem one_le_totalDegree_projectionLetter (u : W) :
    1 ≤ totalDegree Gr (projectionLetter Gr u) := by
  refine le_trans ?_ (length_le_totalDegree Gr _ (diagonalIndex Gr u))
  simp [projectionLetter, diagonalIndex]

theorem le_totalDegree_projectionLetter_pow (u : W) (n : ℕ) :
    n ≤ totalDegree Gr (projectionLetter Gr u ^ n) := by
  rw [totalDegree_pow]
  exact Nat.le_mul_of_pos_right n (one_le_totalDegree_projectionLetter Gr u)

end Degree

variable (p : ℕ) [hp : Fact p.Prime]

abbrev ProjectionAlgebra : Type _ :=
  MonoidAlgebra (ZMod p) (ProjectionMonoid Gr)

instance : CharP (ProjectionAlgebra Gr p) p :=
  charP_of_injective_algebraMap (R := ZMod p) (fun a b h => by
    simp only [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
      RingHom.id_apply] at h
    exact MonoidAlgebra.single_right_injective h) p

theorem coeff_mul_eq_zero_left {N : ℕ} {a : ProjectionAlgebra Gr p}
    (ha : ∀ m, totalDegree Gr m < N → a.coeff m = 0) (y : ProjectionAlgebra Gr p)
    {m : ProjectionMonoid Gr} (hm : totalDegree Gr m < N) : (a * y).coeff m = 0 := by
  classical
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_eq_zero fun m₁ _ => ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun m₂ _ => ?_
  split_ifs with h
  · have hle : totalDegree Gr m₁ ≤ totalDegree Gr m := by rw [← h, totalDegree_mul]; omega
    rw [ha m₁ (by omega), zero_mul]
  · rfl

theorem coeff_mul_eq_zero_right {N : ℕ} {b : ProjectionAlgebra Gr p}
    (hb : ∀ m, totalDegree Gr m < N → b.coeff m = 0) (x : ProjectionAlgebra Gr p)
    {m : ProjectionMonoid Gr} (hm : totalDegree Gr m < N) : (x * b).coeff m = 0 := by
  classical
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_eq_zero fun m₁ _ => ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun m₂ _ => ?_
  split_ifs with h
  · have hle : totalDegree Gr m₂ ≤ totalDegree Gr m := by rw [← h, totalDegree_mul]; omega
    rw [hb m₂ (by omega), mul_zero]
  · rfl

def truncation (N : ℕ) : RingCon (ProjectionAlgebra Gr p) where
  r x y := ∀ m, totalDegree Gr m < N → x.coeff m = y.coeff m
  iseqv := ⟨fun _ _ _ => rfl, fun h m hm => (h m hm).symm,
    fun h h' m hm => (h m hm).trans (h' m hm)⟩
  mul' {w x y z} h1 h2 m hm := by
    have ha : ∀ m', totalDegree Gr m' < N → (w - x).coeff m' = 0 := fun m' hm' => by
      rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, h1 m' hm', sub_self]
    have hb : ∀ m', totalDegree Gr m' < N → (y - z).coeff m' = 0 := fun m' hm' => by
      rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, h2 m' hm', sub_self]
    have e : w * y - x * z = (w - x) * y + x * (y - z) := by rw [sub_mul, mul_sub]; abel
    have h3 := congrArg (fun t : ProjectionAlgebra Gr p => t.coeff m) e
    simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_add, Finsupp.sub_apply,
      Finsupp.add_apply, coeff_mul_eq_zero_left Gr p ha y hm,
      coeff_mul_eq_zero_right Gr p hb x hm, add_zero] at h3
    exact sub_eq_zero.1 h3
  add' {w x y z} h1 h2 m hm := by
    rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
      h1 m hm, h2 m hm]

abbrev TruncatedAlgebra (N : ℕ) : Type _ :=
  (truncation Gr p N).Quotient

theorem mk'_eq_mk'_iff {N : ℕ} {x y : ProjectionAlgebra Gr p} :
    (truncation Gr p N).mk' x = (truncation Gr p N).mk' y ↔
      ∀ m, totalDegree Gr m < N → x.coeff m = y.coeff m :=
  RingCon.eq _

instance (N : ℕ) : Finite (TruncatedAlgebra Gr p N) := by
  classical
  have hL : Finite {l : List W | l.length < N} := (List.finite_length_lt W N).to_subtype
  have hD : Finite {m : ProjectionMonoid Gr // totalDegree Gr m < N} := by
    refine Finite.of_injective (fun m (q : ProjectionIndex Gr) =>
      (⟨(m.1 q).toList, lt_of_le_of_lt (length_le_totalDegree Gr m.1 q) m.2⟩ :
        {l : List W | l.length < N})) ?_
    intro m m' h
    apply Subtype.ext
    funext q
    exact FreeMonoid.toListEquiv.injective (congrArg Subtype.val (congrFun h q))
  let s : TruncatedAlgebra Gr p N → ProjectionAlgebra Gr p := fun a =>
    ((truncation Gr p N).mk'_surjective a).choose
  have hs : ∀ a, (truncation Gr p N).mk' (s a) = a := fun a =>
    ((truncation Gr p N).mk'_surjective a).choose_spec
  refine Finite.of_injective (fun a (d : {m : ProjectionMonoid Gr // totalDegree Gr m < N}) =>
    (s a).coeff d.1) ?_
  intro a b h
  rw [← hs a, ← hs b, mk'_eq_mk'_iff]
  intro m hm
  exact congrFun h ⟨m, hm⟩

theorem coeff_mul_one (a b : ProjectionAlgebra Gr p) : (a * b).coeff 1 = a.coeff 1 * b.coeff 1 := by
  rw [MonoidAlgebra.coeff_mul_antidiag a b 1 {(1, 1)}]
  · simp
  · intro q
    simp only [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact one_mul 1
    · intro h
      obtain ⟨h1, h2⟩ := eq_one_of_mul_eq_one Gr h
      exact Prod.ext h1 h2

theorem coeff_pow_eq_zero {y : ProjectionAlgebra Gr p} (hy : y.coeff 1 = 0) (n : ℕ)
    {m : ProjectionMonoid Gr} (hm : totalDegree Gr m < n) : (y ^ n).coeff m = 0 := by
  classical
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    rw [pow_succ, MonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun m₁ _ => ?_
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun m₂ _ => ?_
    split_ifs with h
    · by_cases h2 : m₂ = 1
      · rw [h2, hy, mul_zero]
      · have hd : 0 < totalDegree Gr m₂ := Nat.pos_of_ne_zero fun h0 =>
          h2 (eq_one_of_totalDegree_eq_zero Gr h0)
        have hle : totalDegree Gr m₁ + totalDegree Gr m₂ = totalDegree Gr m := by
          rw [← h, totalDegree_mul]
        rw [ih (m := m₁) (by omega), zero_mul]
    · rfl

theorem mk'_one_add_pow {y : ProjectionAlgebra Gr p} (hy : y.coeff 1 = 0) (N : ℕ) :
    (truncation Gr p N).mk' ((1 + y) ^ p ^ N) = 1 := by
  rw [← map_one (truncation Gr p N).mk', mk'_eq_mk'_iff,
    add_pow_char_pow_of_commute p N (Commute.one_left y), one_pow]
  intro m hm
  have hpN : N < p ^ N := Nat.lt_pow_self hp.out.one_lt
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_pow_eq_zero Gr p hy (p ^ N) (m := m) (by omega),
    add_zero]

theorem coeff_one_single_projectionLetter_pow (u : W) {n : ℕ} (hn : 0 < n) :
    (single (projectionLetter Gr u ^ n) (1 : ZMod p) : ProjectionAlgebra Gr p).coeff 1 = 0 := by
  classical
  have h : projectionLetter Gr u ^ n ≠ 1 := by
    intro h
    have := le_totalDegree_projectionLetter_pow Gr u n
    rw [h, totalDegree_one] at this
    omega
  simp [MonoidAlgebra.coeff_single, h]

theorem coeff_one_one_add_pow {y : ProjectionAlgebra Gr p} (hy : y.coeff 1 = 0) (n : ℕ) :
    ((1 + y) ^ n).coeff 1 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, coeff_mul_one, ih, MonoidAlgebra.coeff_add, Finsupp.add_apply, hy, add_zero,
      one_mul]
    simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]

def letterUnit (N : ℕ) (u : W) : (TruncatedAlgebra Gr p N)ˣ where
  val := (truncation Gr p N).mk' (1 + single (projectionLetter Gr u) 1)
  inv := (truncation Gr p N).mk' ((1 + single (projectionLetter Gr u) 1) ^ (p ^ N - 1))
  val_inv := by
    have h1 : 1 ≤ p ^ N := Nat.one_le_pow _ _ hp.out.pos
    rw [← map_mul, ← pow_succ', Nat.sub_add_cancel h1]
    exact mk'_one_add_pow Gr p
      (by simpa using coeff_one_single_projectionLetter_pow Gr p u Nat.one_pos) N
  inv_val := by
    have h1 : 1 ≤ p ^ N := Nat.one_le_pow _ _ hp.out.pos
    rw [← map_mul, ← pow_succ, Nat.sub_add_cancel h1]
    exact mk'_one_add_pow Gr p
      (by simpa using coeff_one_single_projectionLetter_pow Gr p u Nat.one_pos) N

theorem letterUnit_commute (N : ℕ) {u v : W} (h : Gr.Adj u v) :
    Commute (letterUnit Gr p N u) (letterUnit Gr p N v) := by
  have hc : Commute (1 + single (projectionLetter Gr u) (1 : ZMod p) : ProjectionAlgebra Gr p)
      (1 + single (projectionLetter Gr v) 1) :=
    (Commute.one_left _).add_left ((Commute.one_right _).add_right
      (MonoidAlgebra.single_commute_single (projectionLetter_commute Gr h) (Commute.one_left 1)))
  apply Units.ext
  change (truncation Gr p N).mk' _ * (truncation Gr p N).mk' _ =
    (truncation Gr p N).mk' _ * (truncation Gr p N).mk' _
  rw [← map_mul, ← map_mul, hc.eq]

def truncationHom (N : ℕ) : RightAngledArtinGroup Gr →* (TruncatedAlgebra Gr p N)ˣ :=
  RightAngledArtinGroup.lift (letterUnit Gr p N) fun _ _ h => letterUnit_commute Gr p N h

def augmentationSubgroup (N : ℕ) : Subgroup (TruncatedAlgebra Gr p N)ˣ where
  carrier := {u | ∃ y : ProjectionAlgebra Gr p, y.coeff 1 = 0 ∧
    (u : TruncatedAlgebra Gr p N) = (truncation Gr p N).mk' (1 + y)}
  one_mem' := ⟨0, by simp, by simp⟩
  mul_mem' := by
    rintro a b ⟨y, hy, ha⟩ ⟨z, hz, hb⟩
    refine ⟨y + z + y * z, ?_, ?_⟩
    · rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
        coeff_mul_one, hy, hz]
      simp
    · rw [Units.val_mul, ha, hb, ← map_mul]
      congr 1
      noncomm_ring
  inv_mem' := by
    rintro a ⟨y, hy, ha⟩
    refine ⟨(1 + y) ^ (p ^ N - 1) - 1, ?_, ?_⟩
    · rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_one_one_add_pow Gr p hy]
      simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
    · rw [add_sub_cancel]
      refine Units.inv_eq_of_mul_eq_one_right ?_
      have h1 : 1 ≤ p ^ N := Nat.one_le_pow _ _ hp.out.pos
      rw [ha, ← map_mul, ← pow_succ', Nat.sub_add_cancel h1]
      exact mk'_one_add_pow Gr p hy N

theorem isPGroup_augmentationSubgroup (N : ℕ) : IsPGroup p (augmentationSubgroup Gr p N) := by
  intro g
  obtain ⟨y, hy, ha⟩ := g.2
  refine ⟨N, Subtype.ext (Units.ext ?_)⟩
  change ((g : (TruncatedAlgebra Gr p N)ˣ) : TruncatedAlgebra Gr p N) ^ p ^ N = 1
  rw [ha, ← map_pow]
  exact mk'_one_add_pow Gr p hy N

theorem range_truncationHom_le (N : ℕ) :
    (truncationHom Gr p N).range ≤ augmentationSubgroup Gr p N := by
  rintro _ ⟨a, rfl⟩
  have key : a ∈ (augmentationSubgroup Gr p N).comap (truncationHom Gr p N) := by
    refine PresentedGroup.generated_by _ _ (fun u => ?_) a
    rw [Subgroup.mem_comap]
    exact ⟨single (projectionLetter Gr u) 1,
      by simpa using coeff_one_single_projectionLetter_pow Gr p u Nat.one_pos,
      by rw [truncationHom, RightAngledArtinGroup.lift_of]; rfl⟩
  exact Subgroup.mem_comap.1 key

end

end B0096
