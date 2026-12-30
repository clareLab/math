module

public import B0192.Sylvester.Split
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace B0192

open Matrix

variable {R : Type*} [Ring R]

def sumProduct (S : Set R) : Set R :=
  {x | ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, x = a * b + c * d}

theorem mem_sumProduct {S : Set R} (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) : S ⊆ sumProduct S :=
  fun x hx => ⟨x, hx, 1, h₁, 0, h₀, 0, h₀, by simp⟩

theorem neg_mem_sumProduct {S : Set R} (hn : ∀ a ∈ S, -a ∈ S) :
    ∀ a ∈ sumProduct S, -a ∈ sumProduct S := by
  rintro _ ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩
  exact ⟨_, hn a ha, b, hb, _, hn c hc, d, hd, by simp [add_comm]⟩

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem exists_mul_of_sumProduct {S : Set R} (hz : 0 ∈ S) (A : Matrix ι κ R)
    (h : ∀ i j, A i j ∈ sumProduct S) :
    ∃ (B : Matrix ι ((ι × κ) ⊕ (ι × κ)) R) (C : Matrix ((ι × κ) ⊕ (ι × κ)) κ R),
      A = B * C ∧ (∀ i j, B i j ∈ S) ∧ (∀ i j, C i j ∈ S) := by
  choose a ha b hb c hc d hd he using h
  let L (f : ι → κ → R) : Matrix ι (ι × κ) R :=
    Matrix.of fun i j => if i = j.1 then f i j.2 else 0
  let T (f : ι → κ → R) : Matrix (ι × κ) κ R :=
    Matrix.of fun i j => if i.2 = j then f i.1 j else 0
  have ht (f g : ι → κ → R) (i : ι) (j : κ) : (L f * T g) i j = f i j * g i j := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, L, T, ite_mul, mul_ite]
  refine ⟨fromCols (L a) (L c), fromRows (T b) (T d), ?_, ?_, ?_⟩
  · rw [fromCols_mul_fromRows]
    ext i j
    rw [Matrix.add_apply, ht, ht, he]
  · rintro i (j | j) <;> simp only [fromCols_apply_inl, fromCols_apply_inr, L,
      Matrix.of_apply] <;> split <;> first | apply ha | apply hc | exact hz
  · rintro (i | i) j <;> simp only [fromRows_apply_inl, fromRows_apply_inr, T,
      Matrix.of_apply] <;> split <;> first | apply hb | apply hd | exact hz

theorem nullityBound_of_filtration {P : Prop} (hs : P → SplitRankCondition R)
    (S : ℕ → Set R) (hz : ∀ n, 0 ∈ S n) (ho : ∀ n, 1 ∈ S n)
    (hn : ∀ n a, a ∈ S n → -a ∈ S n) (he : ∀ n, S (n+1) ⊆ sumProduct (S n))
    (h : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (A : Matrix α β R), (∀ i j, A i j ∈ S 0) → NullityBound P A)
    (n : ℕ) (A : Matrix ι κ R) (ha : ∀ i j, A i j ∈ S n) :
    NullityBound P A := by
  induction n generalizing ι κ with
  | zero => exact h A ha
  | succ n ih =>
    obtain ⟨B, C, rfl, hb, hc⟩ := exists_mul_of_sumProduct (hz n) A fun i j => he n (ha i j)
    apply NullityBound.of_product hs B C
    apply ih
    rintro (i | i) (j | j)
    · exact hz n
    · exact hb _ _
    · exact hn n _ (hc _ _)
    · change (1 : Matrix _ _ R) i j ∈ S n
      rw [Matrix.one_apply]
      split
      · exact ho n
      · exact hz n

end B0192
