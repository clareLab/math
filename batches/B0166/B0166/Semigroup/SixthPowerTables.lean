module

public import B0166.Semigroup.TwoLetterWords

@[expose] public section

noncomputable section

namespace B0166

open Finset

def tenPositive (i : ℕ) : Fin 10 := ⟨i % 5, by omega⟩

def tenNegative (i : ℕ) : Fin 10 := ⟨5 + i % 5, by omega⟩

def tenClasses (x : Fin 10) : Finset (Fin 10 → ℕ) :=
  if x.val < 5 then
    {Pi.single (tenPositive x.val) 6,
      twoLetterWord (tenPositive x.val) (tenPositive (x.val + 1)) 4 2,
      twoLetterWord (tenPositive x.val) (tenPositive (x.val + 2)) 4 2,
      twoLetterWord (tenPositive x.val) (tenPositive (x.val + 3)) 4 2,
      twoLetterWord (tenPositive x.val) (tenNegative x.val) 3 3,
      twoLetterWord (tenPositive x.val) (tenNegative (x.val + 1)) 3 3,
      twoLetterWord (tenPositive x.val) (tenNegative x.val) 5 1}
  else
    {Pi.single (tenNegative x.val) 6,
      twoLetterWord (tenNegative x.val) (tenNegative (x.val + 1)) 4 2,
      twoLetterWord (tenNegative x.val) (tenNegative (x.val + 2)) 4 2,
      twoLetterWord (tenNegative x.val) (tenNegative (x.val + 3)) 4 2,
      twoLetterWord (tenPositive (x.val + 2)) (tenNegative x.val) 3 3,
      twoLetterWord (tenPositive (x.val + 3)) (tenNegative x.val) 3 3,
      twoLetterWord (tenNegative x.val) (tenPositive x.val) 5 1}

def tenSigns (x : Fin 10) : ℤ := if x.val < 5 then 1 else -1

theorem tenClasses_disjoint : ∀ x y : Fin 10, x ≠ y → Disjoint (tenClasses x) (tenClasses y) := by
  decide

theorem tenClasses_degree : ∀ x : Fin 10, ∀ α ∈ tenClasses x, wordDegree α = 6 := by
  decide

theorem tenClasses_pure : ∀ x : Fin 10, Pi.single x 6 ∈ tenClasses x := by
  decide

theorem tenClasses_sum : ∀ x : Fin 10,
    ∑ α ∈ tenClasses x, (Nat.multinomial univ α : ℤ) * ∏ g, tenSigns g ^ α g = 0 := by
  decide

def fourClasses (x : Fin 4) : Finset (Fin 4 → ℕ) :=
  if x.val < 3 then
    {Pi.single x 6,
      twoLetterWord x ⟨(x.val + 1) % 3, by omega⟩ 4 2,
      twoLetterWord x ⟨(x.val + 2) % 3, by omega⟩ 4 2,
      twoLetterWord x 3 4 2,
      twoLetterWord x 3 5 1,
      twoLetterWord x ⟨(x.val + 1) % 3, by omega⟩ 3 3,
      threeLetterWord x ⟨(x.val + 1) % 3, by omega⟩ 3 3 2 1}
  else
    {Pi.single 3 6, twoLetterWord 3 0 4 2, twoLetterWord 3 1 4 2, twoLetterWord 3 2 4 2,
      twoLetterWord 3 0 5 1, twoLetterWord 3 0 3 3, twoLetterWord 3 1 3 3}

def fourSigns (x : Fin 4) : ℤ := if x.val < 3 then 1 else -1

theorem fourClasses_disjoint : ∀ x y : Fin 4, x ≠ y → Disjoint (fourClasses x) (fourClasses y) := by
  decide

theorem fourClasses_degree : ∀ x : Fin 4, ∀ α ∈ fourClasses x, wordDegree α = 6 := by
  decide

theorem fourClasses_pure : ∀ x : Fin 4, Pi.single x 6 ∈ fourClasses x := by
  decide

theorem fourClasses_sum : ∀ x : Fin 4,
    ∑ α ∈ fourClasses x, (Nat.multinomial univ α : ℤ) * ∏ g, fourSigns g ^ α g = 0 := by
  decide

theorem classes_disjoint_of {G : Type*} [DecidableEq G] (C : G → Finset (G → ℕ))
    (h : ∀ x y, x ≠ y → Disjoint (C x) (C y)) : ∀ x y α, α ∈ C x → α ∈ C y → x = y := by
  intro x y α hx hy
  by_contra hne
  exact Finset.disjoint_left.mp (h x y hne) hx hy

theorem signedSixth_ten : SignedZeroPowerExample 6 10 := by
  have := WordSemigroup.signedZeroPowerExample_of_classes tenClasses (by norm_num) tenSigns
    (fun g => by unfold tenSigns; split_ifs <;> simp) (classes_disjoint_of _ tenClasses_disjoint)
    tenClasses_degree tenClasses_pure tenClasses_sum
  simpa using this

theorem signedSixth_four : SignedZeroPowerExample 6 4 := by
  have := WordSemigroup.signedZeroPowerExample_of_classes fourClasses (by norm_num) fourSigns
    (fun g => by unfold fourSigns; split_ifs <;> simp) (classes_disjoint_of _ fourClasses_disjoint)
    fourClasses_degree fourClasses_pure fourClasses_sum
  simpa using this

end B0166
