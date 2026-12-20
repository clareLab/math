module

public import B0029.Partition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0029
open Finset

def target (n d : ℕ) := d + (n - d) / (d + 1)

variable {n d q : ℕ}

theorem ceiling (nd : d ≤ n) (h : Reaches n d q) : q ≤ target n d := by
  classical
  obtain ⟨P, valid, cover⟩ := h
  have pick (A : Face) (ha : A ∈ layer n d) :
      ∃ U, (A, U) ∈ P ∧ A ⊆ U ∧ U ⊆ range n ∧ q ≤ U.card := by
    obtain ⟨s, e⟩ := mem_powersetCard.mp ha
    obtain ⟨⟨B, U⟩, ⟨m, l, r⟩, _⟩ := cover A s e.ge
    have low : d ≤ B.card := (valid _ m).1
    have eq : B = A := eq_of_subset_of_card_le l (e.le.trans low)
    subst B
    exact ⟨_, m, r, (valid _ m).2.2⟩
  have : Nonempty Face := ⟨∅⟩
  choose! U good using pick
  let f := fun A => shadow (U A) A
  have next (A : Face) (ha : A ∈ layer n d) (X : Face) (hx : X ∈ f A) :
      X ∈ layer n (d + 1) ∧ (A, U A) ∈ P ∧ A ⊆ X ∧ X ⊆ U A := by
    obtain ⟨p, l, r, _⟩ := good A ha
    obtain ⟨a, b, c⟩ := shadow_mem l hx
    exact ⟨mem_powersetCard.mpr ⟨b.trans r, by rw [c, (mem_powersetCard.mp ha).2]⟩, p, a, b⟩
  have sub : (layer n d).biUnion f ⊆ layer n (d + 1) := by
    intro X hx
    obtain ⟨A, hA, hX⟩ := mem_biUnion.mp hx
    exact (next _ hA _ hX).1
  have dis : Set.PairwiseDisjoint (↑(layer n d)) f := by
    intro A ha B hb ne
    refine disjoint_left.mpr fun X ax bx => ne ?_
    have a := next A ha X ax
    have b := next B hb X bx
    obtain ⟨s, e⟩ := mem_powersetCard.mp a.1
    exact congrArg Prod.fst ((cover X s (by omega)).unique
      (y₁ := (A, U A)) (y₂ := (B, U B)) a.2 b.2)
  have bound : n.choose d * (q - d) ≤ n.choose (d + 1) := by
    rw [← layer_size, ← layer_size, ← sum_const_nat (s := layer n d) (f := fun _ => q - d)
      (fun _ _ => rfl)]
    apply le_trans _ (card_le_card sub)
    rw [card_biUnion dis]
    refine sum_le_sum fun A ha => ?_
    obtain ⟨_, l, _, size⟩ := good _ ha
    rw [show f A = shadow (U A) A from rfl, shadow_size l, (mem_powersetCard.mp ha).2]
    omega
  have ineq := Nat.mul_le_mul_right (d + 1) bound
  rw [Nat.choose_succ_right_eq, Nat.mul_assoc] at ineq
  have le := (Nat.le_div_iff_mul_le (by omega : 0 < d + 1)).mpr
    (Nat.le_of_mul_le_mul_left ineq (Nat.choose_pos nd))
  unfold target
  omega

theorem quadratic_range (pos : 0 < d) (size : (q + 2) ^ 2 ≤ 4 * (n + 1)) :
    Reaches n d q := by
  apply Rule.build
  refine ⟨pos, by nlinarith, fun a _ less => .inl ?_⟩
  have le : q ≤ n := by nlinarith
  have h := sq_nonneg ((q : ℤ) - 2 * a)
  zify [less.le, le] at size ⊢
  nlinarith

theorem load_rule (pos : 0 < d) (nd : d ≤ n) (small : (n - d) / (d + 1) ≤ d + 2) :
    Rule n d (target n d) := by
  let k := (n - d) / (d + 1)
  have room : k * (d + 1) ≤ n - d := Nat.div_mul_le_self ..
  have size : d + k ≤ n := by rw [Nat.mul_succ] at room; omega
  refine ⟨pos, size, fun a lo hi => ?_⟩
  change a < d + k at hi
  change a * (d + k - a) ≤ n - (d + k) ∨ a = d + 1 ∧ n - d = (d + k - d) * (d + 1)
  have cap : k ≤ d + 2 := small
  by_cases eq : a = d + 1
  · by_cases tight : n - d = k * (d + 1)
    · exact .inr ⟨eq, by rwa [Nat.add_sub_cancel_left]⟩
    left
    have strict := lt_of_le_of_ne room (Ne.symm tight)
    zify [hi.le, size, nd] at strict cap eq ⊢
    nlinarith
  left
  have alt : a = d ∨ d + 2 ≤ a := by omega
  rcases alt with same|big
  · rw [same, Nat.add_sub_cancel_left]
    rw [Nat.mul_succ, Nat.mul_comm k d] at room
    omega
  zify [hi.le, size, nd] at room lo cap big ⊢
  nlinarith

theorem sharp (pos : 0 < d) (nd : d ≤ n) (small : (n - d) / (d + 1) ≤ d + 2) :
    Reaches n d (target n d) ∧ ∀ q, Reaches n d q → q ≤ target n d :=
  ⟨(load_rule pos nd small).build, fun _ => ceiling nd⟩

theorem range_sharp (pos : 0 < d) (nd : d ≤ n) (cutoff : n ≤ d ^ 2 + 5 * d + 2) :
    Reaches n d (target n d) ∧ ∀ q, Reaches n d q → q ≤ target n d := by
  apply sharp pos nd
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  change n - d < (d + 2 + 1) * (d + 1)
  have h : n < d + (d + 2 + 1) * (d + 1) := by nlinarith
  omega

theorem uniform (pos : 0 < d) : Reaches n d ((4 * (n + 1)).sqrt - 2) := by
  apply quadratic_range pos
  have large : 2 ≤ (4 * (n + 1)).sqrt := Nat.le_sqrt.mpr (by nlinarith)
  rw [Nat.sub_add_cancel large, pow_two]
  exact Nat.sqrt_le _

end B0029
