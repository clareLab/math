module

public import B0163.Powers.Shift

@[expose] public section

namespace B0163

open Matrix

variable {R : Type*} [CommRing R] {K : Type*} [AddCommGroup K] [DecidableEq K] {d₁ d₂ d₃ : Type*}

def blockTranslation (b : K) (g : K → Matrix d₁ d₂ R) : Matrix (d₁ × K) (d₂ × K) R :=
  Matrix.of fun x y => if x.2 = y.2 + b then g y.2 x.1 y.1 else 0

theorem blockTranslation_apply (b : K) (g : K → Matrix d₁ d₂ R) (i : d₁) (y : K) (j : d₂)
    (z : K) : blockTranslation b g (i, y) (j, z) = if y = z + b then g z i j else 0 :=
  rfl

theorem blockTranslation_sub (b : K) (g g' : K → Matrix d₁ d₂ R) :
    blockTranslation b g - blockTranslation b g' = blockTranslation b (g - g') := by
  ext ⟨i, y⟩ ⟨j, z⟩
  simp only [Matrix.sub_apply, blockTranslation_apply, Pi.sub_apply]
  split_ifs <;> simp

theorem blockTranslation_add (b : K) (g g' : K → Matrix d₁ d₂ R) :
    blockTranslation b g + blockTranslation b g' = blockTranslation b (g + g') := by
  ext ⟨i, y⟩ ⟨j, z⟩
  simp only [Matrix.add_apply, blockTranslation_apply, Pi.add_apply]
  split_ifs <;> simp

theorem blockTranslation_smul (b : K) (c : R) (g : K → Matrix d₁ d₂ R) :
    c • blockTranslation b g = blockTranslation b (c • g) := by
  ext ⟨i, y⟩ ⟨j, z⟩
  simp only [Matrix.smul_apply, blockTranslation_apply, Pi.smul_apply]
  split_ifs <;> simp

theorem blockTranslation_sum {ι : Type*} (s : Finset ι) (b : K) (g : ι → K → Matrix d₁ d₂ R) :
    ∑ t ∈ s, blockTranslation b (g t) = blockTranslation b (∑ t ∈ s, g t) := by
  ext ⟨i, y⟩ ⟨j, z⟩
  simp only [Matrix.sum_apply, blockTranslation_apply, Finset.sum_apply]
  split_ifs <;> simp

variable [Fintype K]

theorem blockTranslation_mul [Fintype d₂] (b c : K) (g : K → Matrix d₁ d₂ R)
    (g' : K → Matrix d₂ d₃ R) :
    blockTranslation b g * blockTranslation c g' =
      blockTranslation (b + c) (fun z => g (z + c) * g' z) := by
  ext ⟨i, y⟩ ⟨j, z⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have inner : ∀ l : d₂, ∑ w : K,
      blockTranslation b g (i, y) (l, w) * blockTranslation c g' (l, w) (j, z) =
        (if y = z + c + b then g (z + c) i l else 0) * g' z l j := by
    intro l
    rw [Finset.sum_eq_single (z + c)]
    · simp [blockTranslation_apply]
    · intro w _ hw
      simp [blockTranslation_apply, hw]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [inner]
  rw [blockTranslation_apply]
  by_cases h : y = z + (b + c)
  · have h' : y = z + c + b := by rw [h]; abel
    rw [ite_eq_left h]
    simp only [ite_eq_left h', Matrix.mul_apply]
  · have h' : ¬ y = z + c + b := by
      rw [show z + c + b = z + (b + c) by abel]
      exact h
    rw [ite_eq_right h]
    simp [h']

omit [Fintype K] in
theorem blockTranslation_zero_one [DecidableEq d₁] :
    blockTranslation (0 : K) (fun _ => (1 : Matrix d₁ d₁ R)) = 1 := by
  ext ⟨i, y⟩ ⟨j, z⟩
  rw [blockTranslation_apply, add_zero, Matrix.one_apply, Matrix.one_apply]
  by_cases hy : y = z
  · subst hy
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  · have : (i, y) ≠ (j, z) := fun h => hy (congrArg Prod.snd h)
    simp [hy, this]

theorem blockTranslation_mul_comm_const [Fintype d₁] (b c : K) (F G : Matrix d₁ d₁ R)
    (hFG : F * G = G * F) :
    blockTranslation b (fun _ => F) * blockTranslation c (fun _ => G) =
      blockTranslation c (fun _ => G) * blockTranslation b (fun _ => F) := by
  rw [blockTranslation_mul, blockTranslation_mul, add_comm, hFG]

omit [Fintype K] in
theorem blockTranslation_single_eq [DecidableEq d₁] [DecidableEq d₂] [Fintype d₁] [Fintype d₂]
    (b y : K) (M : Matrix d₁ d₂ R) :
    blockTranslation b (Pi.single y M) =
      (Matrix.of fun (x : d₁ × K) (i : d₁) =>
        if x.1 = i ∧ x.2 = y + b then (1 : R) else 0) * M *
      Matrix.of fun (j : d₂) (x : d₂ × K) => if x.1 = j ∧ x.2 = y then (1 : R) else 0 := by
  ext ⟨i, w⟩ ⟨j, z⟩
  have h1 : ∀ j', ((Matrix.of fun (x : d₁ × K) (i : d₁) =>
      if x.1 = i ∧ x.2 = y + b then (1 : R) else 0) * M) (i, w) j' =
        (if w = y + b then 1 else 0) * M i j' := by
    intro j'
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      simp [Ne.symm hi']
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [h1, blockTranslation_apply]
    by_cases hz : z = y
    · subst hz
      by_cases hw : w = z + b
      · simp [hw]
      · simp [hw]
    · simp [hz]
  · intro j' _ hj'
    simp [Ne.symm hj']
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem blockTranslation_mul_inv [Fintype d₁] [DecidableEq d₁] (b : K) (g : K → GL d₁ R) :
    blockTranslation b (fun z => (g z : Matrix d₁ d₁ R)) *
      blockTranslation (-b) (fun z => ((g (z - b))⁻¹ : GL d₁ R)) = 1 := by
  rw [blockTranslation_mul, add_neg_cancel]
  simp only [← sub_eq_add_neg, Units.mul_inv]
  exact blockTranslation_zero_one

theorem blockTranslation_inv_mul [Fintype d₁] [DecidableEq d₁] (b : K) (g : K → GL d₁ R) :
    blockTranslation (-b) (fun z => ((g (z - b))⁻¹ : GL d₁ R)) *
      blockTranslation b (fun z => (g z : Matrix d₁ d₁ R)) = 1 := by
  rw [blockTranslation_mul, neg_add_cancel]
  simp only [add_sub_cancel_right, Units.inv_mul]
  exact blockTranslation_zero_one

def blockTranslationUnit [Fintype d₁] [DecidableEq d₁] (b : K) (g : K → GL d₁ R) :
    GL (d₁ × K) R :=
  ⟨blockTranslation b (fun z => (g z : Matrix d₁ d₁ R)),
    blockTranslation (-b) (fun z => ((g (z - b))⁻¹ : GL d₁ R)), blockTranslation_mul_inv b g,
    blockTranslation_inv_mul b g⟩

theorem blockTranslationUnit_val [Fintype d₁] [DecidableEq d₁] (b : K) (g : K → GL d₁ R) :
    (blockTranslationUnit b g : Matrix (d₁ × K) (d₁ × K) R) =
      blockTranslation b (fun z => (g z : Matrix d₁ d₁ R)) :=
  rfl

theorem blockTranslationUnit_inv_val [Fintype d₁] [DecidableEq d₁] (b : K) (g : K → GL d₁ R) :
    (((blockTranslationUnit b g)⁻¹ : GL (d₁ × K) R) : Matrix (d₁ × K) (d₁ × K) R) =
      blockTranslation (-b) (fun z => ((g (z - b))⁻¹ : GL d₁ R)) :=
  rfl

variable (R K) in
def translation (d₁ : Type*) [Fintype d₁] [DecidableEq d₁] :
    Multiplicative K →* GL (d₁ × K) R where
  toFun x := blockTranslationUnit (Multiplicative.toAdd x) (fun _ => 1)
  map_one' := Units.ext (by
    rw [blockTranslationUnit_val, toAdd_one]
    simp only [Units.val_one]
    exact blockTranslation_zero_one)
  map_mul' x y := Units.ext (by
    rw [Units.val_mul, blockTranslationUnit_val, blockTranslationUnit_val,
      blockTranslationUnit_val, blockTranslation_mul, toAdd_mul]
    simp only [Units.val_one, Matrix.one_mul])

theorem translation_val (d₁ : Type*) [Fintype d₁] [DecidableEq d₁] (x : K) :
    ((translation R K d₁ (Multiplicative.ofAdd x) : GL (d₁ × K) R) :
      Matrix (d₁ × K) (d₁ × K) R) = blockTranslation x (fun _ => (1 : Matrix d₁ d₁ R)) := by
  show ((blockTranslationUnit (Multiplicative.toAdd (Multiplicative.ofAdd x))
    (fun _ => (1 : GL d₁ R)) : GL (d₁ × K) R) : Matrix (d₁ × K) (d₁ × K) R) = _
  rw [blockTranslationUnit_val, toAdd_ofAdd]
  simp only [Units.val_one]

theorem translation_mul_comm_const (d₁ : Type*) [Fintype d₁] [DecidableEq d₁] (x b : K)
    (F : Matrix d₁ d₁ R) :
    ((translation R K d₁ (Multiplicative.ofAdd x) : GL (d₁ × K) R) :
      Matrix (d₁ × K) (d₁ × K) R) * blockTranslation b (fun _ => F) =
      blockTranslation b (fun _ => F) *
        ((translation R K d₁ (Multiplicative.ofAdd x) : GL (d₁ × K) R) :
          Matrix (d₁ × K) (d₁ × K) R) := by
  rw [translation_val]
  exact blockTranslation_mul_comm_const _ _ _ _ (by rw [Matrix.one_mul, Matrix.mul_one])

section Field

variable {k : Type*} [Field k]

theorem rank_blockTranslation_le [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    (b : K) (g : K → Matrix d₁ d₂ k) :
    (blockTranslation b g).rank ≤ ∑ y, (g y).rank := by
  have e : g = ∑ y, Pi.single y (g y) := (Finset.univ_sum_single g).symm
  conv_lhs => rw [e]
  rw [← blockTranslation_sum]
  refine (rank_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [blockTranslation_single_eq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem mul_rank_le_rank_blockTranslation [Fintype d₁] [DecidableEq d₁] (X : Matrix d₁ d₁ k) :
    Fintype.card K * X.rank ≤ (blockTranslation (0 : K) (fun _ => X)).rank := by
  obtain ⟨S, T, hST⟩ := exists_mul_mul_eq_one X
  have h : blockTranslation (0 : K) (fun _ => S) * blockTranslation (0 : K) (fun _ => X) *
      blockTranslation (0 : K) (fun _ => T) = 1 := by
    simp only [blockTranslation_mul, add_zero, hST]
    exact blockTranslation_zero_one
  have h2 := card_le_rank_of_mul_mul_eq_one _ _ _ h
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm] at h2
  exact h2

end Field

end B0163
