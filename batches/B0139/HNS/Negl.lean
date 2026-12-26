module

public import HNS.KunCores
public import HNS.Complete
public import Mathlib.Data.Set.Finite.List

/-!
# Sets of vanishing density along a sofic approximation

`Negl B`: the density of the finite sets `B n` tends to `0`.  The class is closed
under subsets, bounded multiples, finite unions and preimages under
permutations.  Along a sofic approximation, the points where the model fails to
be multiplicative on a given pair, and the fixed points of a given non-trivial
element, are negligible.
-/

@[expose] public section

namespace HNS

open Filter Topology Finset

section Negl

variable {W : ℕ → Type} [∀ n, Fintype (W n)]

/-- A sequence of finite sets of vanishing density. -/
def Negl (B : ∀ n, Finset (W n)) : Prop :=
  Tendsto (fun n ↦ ((B n).card : ℝ) / Fintype.card (W n)) atTop (𝓝 0)

theorem Negl.of_card_le {B B' : ∀ n, Finset (W n)} (c : ℝ) (hB' : Negl B')
    (h : ∀ n, ((B n).card : ℝ) ≤ c * (B' n).card) : Negl B := by
  unfold Negl at *
  have h0 : Tendsto (fun n ↦ c * (((B' n).card : ℝ) / Fintype.card (W n))) atTop (𝓝 0) := by
    have := Filter.Tendsto.const_mul c hB'
    rwa [mul_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n ↦ ?_)
    (fun n ↦ ?_)
  · change (0 : ℝ) ≤ ((B n).card : ℝ) / Fintype.card (W n)
    positivity
  · change ((B n).card : ℝ) / Fintype.card (W n) ≤
      c * (((B' n).card : ℝ) / Fintype.card (W n))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h n) (Nat.cast_nonneg _)

theorem Negl.mono {B B' : ∀ n, Finset (W n)} (hB' : Negl B') (h : ∀ n, B n ⊆ B' n) :
    Negl B :=
  hB'.of_card_le 1 (fun n ↦ by
    rw [one_mul]
    exact_mod_cast Finset.card_le_card (h n))

theorem Negl.empty : Negl (fun n ↦ (∅ : Finset (W n))) := by
  unfold Negl
  simp

theorem Negl.union [∀ n, DecidableEq (W n)] {B B' : ∀ n, Finset (W n)} (hB : Negl B)
    (hB' : Negl B') : Negl (fun n ↦ B n ∪ B' n) := by
  unfold Negl at *
  have h0 := hB.add hB'
  rw [add_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n ↦ ?_)
    (fun n ↦ ?_)
  · change (0 : ℝ) ≤ ((B n ∪ B' n).card : ℝ) / Fintype.card (W n)
    positivity
  · change ((B n ∪ B' n).card : ℝ) / Fintype.card (W n) ≤
      ((B n).card : ℝ) / Fintype.card (W n) + ((B' n).card : ℝ) / Fintype.card (W n)
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_union_le (B n) (B' n)

theorem Negl.biUnion [∀ n, DecidableEq (W n)] {ι : Type*} (I : Finset ι)
    (B : ι → ∀ n, Finset (W n)) (hB : ∀ i ∈ I, Negl (B i)) :
    Negl (fun n ↦ I.biUnion (fun i ↦ B i n)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Negl.empty (W := W))
  | insert i I hi ih =>
      have h1 := hB i (Finset.mem_insert_self i I)
      have h2 := ih (fun i' hi' ↦ hB i' (Finset.mem_insert_of_mem hi'))
      refine (h1.union h2).mono (fun n ↦ ?_)
      exact (Finset.biUnion_insert (s := I) (a := i) (t := fun i ↦ B i n)).subset

theorem Negl.pre [∀ n, DecidableEq (W n)] {B : ∀ n, Finset (W n)} (hB : Negl B)
    (σ : ∀ n, Equiv.Perm (W n)) : Negl (fun n ↦ univ.filter fun x ↦ σ n x ∈ B n) :=
  hB.of_card_le 1 (fun n ↦ by
    rw [one_mul, card_filter_apply_mem])

/-- A negligible sequence is eventually below any positive density. -/
theorem Negl.exists_le {B : ∀ n, Finset (W n)} (hB : Negl B) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀, ∀ n ≥ n₀, ((B n).card : ℝ) ≤ ε * Fintype.card (W n) := by
  unfold Negl at hB
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hB.eventually (gt_mem_nhds hε))
  refine ⟨n₀, fun n hn ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card (W n)) with h0 | hpos
  · have hc : (B n).card = 0 := by
      have := Finset.card_le_univ (B n)
      omega
    rw [hc, h0]
    simp
  · have hposR : (0 : ℝ) < Fintype.card (W n) := by exact_mod_cast hpos
    exact ((div_lt_iff₀ hposR).mp (hn₀ n hn)).le

end Negl

section Sofic

variable {P : Type} [Group P] (A : SoficGroups.SoficApproximation P)

/-- The points where the model fails to be multiplicative on a pair. -/
def multFail (n : ℕ) (g g' : P) : Finset (Fin (A.model n).size) :=
  univ.filter fun x ↦
    (A.model n).action (g * g') x ≠ (A.model n).action g ((A.model n).action g' x)

/-- The fixed points of an element. -/
def fixSet (n : ℕ) (g : P) : Finset (Fin (A.model n).size) :=
  univ.filter fun x ↦ (A.model n).action g x = x

theorem not_mem_multFail {n : ℕ} {g g' : P} {x : Fin (A.model n).size}
    (hx : x ∉ multFail A n g g') :
    (A.model n).action (g * g') x = (A.model n).action g ((A.model n).action g' x) := by
  unfold multFail at hx
  simpa using hx

theorem not_mem_fixSet {n : ℕ} {g : P} {x : Fin (A.model n).size} (hx : x ∉ fixSet A n g) :
    (A.model n).action g x ≠ x := by
  unfold fixSet at hx
  simpa using hx

theorem negl_multFail (g g' : P) : Negl (fun n ↦ multFail A n g g') := by
  unfold Negl
  exact A.multiplicative g g'

theorem negl_fixSet {g : P} (hg : g ≠ 1) : Negl (fun n ↦ fixSet A n g) := by
  unfold Negl
  have h1 := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub (A.separated g hg)
  rw [sub_self] at h1
  refine h1.congr (fun n ↦ ?_)
  have hsize : (0 : ℝ) < (Fintype.card (Fin (A.model n).size) : ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast (A.model n).size_pos
  have hsplit : (fixSet A n g).card +
      (univ.filter fun x ↦ ¬ ((A.model n).action g x = x)).card =
        Fintype.card (Fin (A.model n).size) := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not (s := univ)
      (fun x ↦ (A.model n).action g x = x)
  have hsplitR : ((fixSet A n g).card : ℝ) +
      ((univ.filter fun x ↦ ¬ ((A.model n).action g x = x)).card : ℝ) =
        (Fintype.card (Fin (A.model n).size) : ℝ) := by exact_mod_cast hsplit
  have hnh : SoficGroups.normalizedHamming ((A.model n).action g) 1 =
      ((univ.filter fun x ↦ ¬ ((A.model n).action g x = x)).card : ℝ) /
        (Fintype.card (Fin (A.model n).size) : ℝ) := rfl
  rw [hnh, eq_div_iff hsize.ne', sub_mul, one_mul, div_mul_cancel₀ _ hsize.ne']
  linarith

/-- Off two multiplicativity failures, the model of `t` twists the model of `g`
into that of any `g'` with `g' t = t g`. -/
theorem act_twist {n : ℕ} {t g g' : P} (hgt : g' * t = t * g) {x : Fin (A.model n).size}
    (h1 : x ∉ multFail A n t g) (h2 : x ∉ multFail A n g' t) :
    (A.model n).action t ((A.model n).action g x) =
      (A.model n).action g' ((A.model n).action t x) := by
  rw [← not_mem_multFail A h1, ← not_mem_multFail A h2, hgt]

/-- Off two multiplicativity failures and a fixed-point set, the models of two
distinct elements differ at a point. -/
theorem act_ne {n : ℕ} {g g' : P} (hne : g ≠ g') {x : Fin (A.model n).size}
    (h1 : x ∉ multFail A n g⁻¹ g) (h2 : x ∉ multFail A n g⁻¹ g')
    (h3 : x ∉ fixSet A n (g⁻¹ * g')) :
    (A.model n).action g x ≠ (A.model n).action g' x := by
  intro hEq
  have e1 := not_mem_multFail A h1
  have e2 := not_mem_multFail A h2
  rw [inv_mul_cancel, (A.model n).map_one] at e1
  apply not_mem_fixSet A h3
  rw [e2, ← hEq, ← e1]
  rfl

end Sofic

end HNS
