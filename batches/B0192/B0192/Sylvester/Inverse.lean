module

public import B0192.Sylvester.Generators

@[expose] public section

namespace B0192

open Matrix

variable {R : Type*} [Ring R] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

theorem NullityBound.of_schurComplement {P : Prop} (hs : P → SplitRankCondition R)
    (A : Matrix ι κ R) (B : Matrix ι μ R) (C : Matrix μ κ R)
    (T S : Matrix μ μ R) (ht : T * S = 1) (ht' : S * T = 1)
    (h : NullityBound P (fromBlocks A B (-C) T)) :
    NullityBound P (A + B * S * C) := by
  apply NullityBound.of_stabilization (μ := μ) hs
  refine h.of_equivalent (fromBlocks 1 (-(B * S)) 0 S) (fromBlocks 1 B 0 T)
    (fromBlocks 1 0 (S * C) 1) (fromBlocks 1 0 (-(S * C)) 1) ?_ ?_ ?_
  · simp [fromBlocks_multiply, ht, fromBlocks_one]
  · simp [fromBlocks_multiply, fromBlocks_one]
  · simp [fromBlocks_multiply, Matrix.mul_assoc, ht']

def withInverses (S : Set R) : Set R :=
  S ∪ {x | ∃ y ∈ S, y * x = 1 ∧ x * y = 1}

theorem neg_mem_withInverses {S : Set R} (h : ∀ a ∈ S, -a ∈ S) :
    ∀ a ∈ withInverses S, -a ∈ withInverses S := by
  rintro a (ha | ⟨b, hb, h₁, h₂⟩)
  · exact Or.inl (h a ha)
  · exact Or.inr ⟨-b, h b hb, by rw [neg_mul_neg, h₁], by rw [neg_mul_neg, h₂]⟩

theorem nullityBound_of_withInverses {P : Prop} (hs : P → SplitRankCondition R)
    {S : Set R} (hz : 0 ∈ S) (ho : 1 ∈ S) (hn : ∀ a ∈ S, -a ∈ S)
    (h : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (A : Matrix α β R), (∀ i j, A i j ∈ S) → NullityBound P A)
    (A : Matrix ι κ R) (ha : ∀ i j, A i j ∈ withInverses S) : NullityBound P A := by
  have he (i : ι) (j : κ) : ∃ b t s : R, b ∈ S ∧ t ∈ S ∧ t * s = 1 ∧ s * t = 1 ∧
      b * s = A i j := by
    rcases ha i j with hu | ⟨y, hy, h₁, h₂⟩
    · exact ⟨_, 1, 1, hu, ho, one_mul _, one_mul _, mul_one _⟩
    · exact ⟨1, y, _, ho, hy, h₁, h₂, one_mul _⟩
  choose b t s hb ht hts hst hbs using he
  let B : Matrix ι (ι × κ) R := Matrix.of fun i p => if i = p.1 then b i p.2 else 0
  let C : Matrix (ι × κ) κ R := Matrix.of fun p j => if p.2 = j then 1 else 0
  let T := diagonal (fun p : ι × κ => t p.1 p.2)
  let W := diagonal (fun p : ι × κ => s p.1 p.2)
  have hw : T * W = 1 := by rw [diagonal_mul_diagonal]; simp [hts]
  have hw' : W * T = 1 := by rw [diagonal_mul_diagonal]; simp [hst]
  have hm : A = 0 + B * W * C := by
    rw [zero_add]
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [B, C, W, Matrix.mul_diagonal, ite_mul, mul_ite, hbs]
  rw [hm]
  apply NullityBound.of_schurComplement hs _ _ _ T W hw hw'
  apply h
  rintro (a | a) (d | d)
  · exact hz
  · change (if a = d.1 then b a d.2 else 0) ∈ S
    split <;> first | exact hb _ _ | exact hz
  · apply hn
    change (if a.2 = d then 1 else (0 : R)) ∈ S
    split <;> assumption
  · change T a d ∈ S
    unfold T
    rw [diagonal_apply]
    split <;> first | exact ht _ _ | exact hz

end B0192
