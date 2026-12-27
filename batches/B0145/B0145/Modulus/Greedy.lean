module

public import B0038.Linear.Eval

@[expose] public section

namespace B0145.Modulus

open Polynomial B0038

universe u

theorem exists_greedy {R : Type*} [Monoid R] (G : R → Prop) (κ : R → ℕ) (n s : ℕ)
    (hκ : ∀ x, κ x ≤ n) :
    ∃ l : List R, (∀ g ∈ l, G g) ∧ l.length * (s + 1) ≤ n ∧
      ∀ h, G h → κ (l.prod * h) ≤ κ l.prod + s := by
  have main : ∀ c, ∀ l : List R, (∀ g ∈ l, G g) → l.length * (s + 1) ≤ κ l.prod →
      n - κ l.prod ≤ c → ∃ l' : List R, (∀ g ∈ l', G g) ∧ l'.length * (s + 1) ≤ n ∧
        ∀ h, G h → κ (l'.prod * h) ≤ κ l'.prod + s := by
    intro c
    induction c with
    | zero =>
      intro l hl hlen hc
      refine ⟨l, hl, hlen.trans (hκ _), fun h _ => ?_⟩
      have := hκ (l.prod * h)
      omega
    | succ c ih =>
      intro l hl hlen hc
      by_cases hall : ∀ h, G h → κ (l.prod * h) ≤ κ l.prod + s
      · exact ⟨l, hl, hlen.trans (hκ _), hall⟩
      · push Not at hall
        obtain ⟨h, hG, hgt⟩ := hall
        refine ih (l ++ [h]) ?_ ?_ ?_
        · intro g hg
          rcases List.mem_append.1 hg with hg | hg
          · exact hl g hg
          · rw [List.mem_singleton] at hg
            rw [hg]
            exact hG
        · rw [List.prod_append, List.prod_singleton, List.length_append, List.length_singleton,
            add_mul, one_mul]
          omega
        · rw [List.prod_append, List.prod_singleton]
          have := hκ (l.prod * h)
          omega
  exact main n [] (by simp) (by simp) (Nat.sub_le _ _)

variable {k : Type u} [Field k]

theorem boxLE_list_prod {N : ℕ} (l : List k[X][X]) (h : ∀ g ∈ l, BoxLE N g) :
    BoxLE (l.length * N) l.prod := by
  induction l with
  | nil =>
    rw [List.prod_nil, List.length_nil, zero_mul]
    exact BoxLE.one 0
  | cons g l ih =>
    rw [List.prod_cons, List.length_cons, add_mul, one_mul, add_comm]
    exact (h g List.mem_cons_self).mul (ih fun g' hg' => h g' (List.mem_cons_of_mem g hg'))

theorem list_prod_ne_zero {R : Type*} [CommMonoidWithZero R] [NoZeroDivisors R] [Nontrivial R]
    (l : List R) (h : ∀ g ∈ l, g ≠ 0) : l.prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (h g List.mem_cons_self)
      (ih fun g' hg' => h g' (List.mem_cons_of_mem g hg'))

theorem natDegree_list_prod_le' {N : ℕ} (l : List k[X]) (h : ∀ g ∈ l, g.natDegree ≤ N) :
    l.prod.natDegree ≤ l.length * N := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.prod_cons, List.length_cons, add_mul, one_mul, add_comm]
    exact natDegree_mul_le.trans (add_le_add (h g List.mem_cons_self)
      (ih fun g' hg' => h g' (List.mem_cons_of_mem g hg')))

end B0145.Modulus
