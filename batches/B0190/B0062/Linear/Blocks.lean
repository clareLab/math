module

public import B0062.Linear.Perm
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace B0062

open Matrix

noncomputable section

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type*} [Field k]

def blockInj (p : Fin 4) : Matrix (Fin 4 × ι) ι k :=
  Matrix.of fun a x => if a = (p, x) then 1 else 0

def blockProj (p : Fin 4) : Matrix ι (Fin 4 × ι) k :=
  Matrix.of fun y a => if a = (p, y) then 1 else 0

def blk (p q : Fin 4) (A : Matrix ι ι k) : Matrix (Fin 4 × ι) (Fin 4 × ι) k :=
  blockInj p * A * blockProj q

theorem blockProj_mul_blockInj (p p' : Fin 4) :
    (blockProj p * blockInj p' : Matrix ι ι k) = if p = p' then 1 else 0 := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (p, y)]
  · by_cases hp : p = p'
    · subst hp
      by_cases hxy : y = x
      · subst hxy
        simp [blockProj, blockInj]
      · simp [blockProj, blockInj, hxy]
    · simp [blockProj, blockInj, hp]
  · intro b _ hb
    simp [blockProj, hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem sum_blockInj_mul_blockProj :
    ∑ p, (blockInj p * blockProj p : Matrix (Fin 4 × ι) (Fin 4 × ι) k) = 1 := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single a.1]
  · rw [Matrix.mul_apply, Finset.sum_eq_single a.2]
    · by_cases hab : a = b
      · subst hab
        simp [blockProj, blockInj]
      · have h1 : ¬ b = (a.1, a.2) := fun h => hab (by rw [h])
        simp [blockProj, blockInj, hab, h1]
    · intro x _ hx
      have : ¬ a = (a.1, x) := fun h => hx (by rw [h])
      simp [blockInj, this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro p _ hp
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    have : ¬ a = (p, x) := fun h => hp (by rw [h])
    simp [blockInj, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem mul_assoc_five {a b c d e f g : Type*} [Fintype b] [Fintype c] [Fintype d]
    [Fintype e] [Fintype f] (P : Matrix a b k) (Q : Matrix b c k) (R : Matrix c d k)
    (S : Matrix d e k) (T : Matrix e f k) (U : Matrix f g k) :
    P * Q * R * (S * T * U) = P * Q * (R * S) * T * U := by
  simp only [Matrix.mul_assoc]

private theorem mul_assoc_four {a b c d e f : Type*} [Fintype b] [Fintype c] [Fintype d]
    [Fintype e] (P : Matrix a b k) (Q : Matrix b c k) (R : Matrix c d k) (S : Matrix d e k)
    (T : Matrix e f k) : P * (Q * R * S) * T = P * Q * R * (S * T) := by
  simp only [Matrix.mul_assoc]

theorem blk_mul_blk (s p p' q : Fin 4) (A B : Matrix ι ι k) :
    blk s p A * blk p' q B = if p = p' then blk s q (A * B) else 0 := by
  unfold blk
  rw [mul_assoc_five, blockProj_mul_blockInj]
  split_ifs
  · rw [Matrix.mul_one, Matrix.mul_assoc (blockInj s) A B]
  · rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]

theorem blk_add (p q : Fin 4) (A B : Matrix ι ι k) : blk p q (A + B) = blk p q A + blk p q B := by
  unfold blk
  rw [Matrix.mul_add, Matrix.add_mul]

theorem blk_sub (p q : Fin 4) (A B : Matrix ι ι k) : blk p q (A - B) = blk p q A - blk p q B := by
  unfold blk
  rw [Matrix.mul_sub, Matrix.sub_mul]

theorem blk_zero (p q : Fin 4) : blk p q (0 : Matrix ι ι k) = 0 := by
  unfold blk
  rw [Matrix.mul_zero, Matrix.zero_mul]

theorem blk_sum {α : Type*} (s : Finset α) (p q : Fin 4) (A : α → Matrix ι ι k) :
    blk p q (∑ a ∈ s, A a) = ∑ a ∈ s, blk p q (A a) := by
  unfold blk
  rw [Matrix.mul_sum, Matrix.sum_mul]

theorem rank_blk_le (p q : Fin 4) (A : Matrix ι ι k) : (blk p q A).rank ≤ A.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem blockProj_mul_blk_mul_blockInj (p q s t : Fin 4) (A : Matrix ι ι k) :
    blockProj p * blk s t A * blockInj q = if p = s ∧ t = q then A else 0 := by
  unfold blk
  rw [mul_assoc_four, blockProj_mul_blockInj, blockProj_mul_blockInj]
  by_cases h1 : p = s <;> by_cases h2 : t = q <;> simp [h1, h2]

def blockSum (A : Fin 4 → Fin 4 → Matrix ι ι k) : Matrix (Fin 4 × ι) (Fin 4 × ι) k :=
  ∑ s, ∑ t, blk s t (A s t)

theorem blockSum_mul (A B : Fin 4 → Fin 4 → Matrix ι ι k) :
    blockSum A * blockSum B = blockSum fun s u => ∑ t, A s t * B t u := by
  unfold blockSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, blk_mul_blk, blk_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single t]
  · exact Finset.sum_congr rfl fun u _ => ite_eq_left rfl
  · intro t' _ ht'
    exact Finset.sum_eq_zero fun u _ => ite_eq_right (Ne.symm ht')
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem blockSum_add (A B : Fin 4 → Fin 4 → Matrix ι ι k) :
    blockSum (A + B) = blockSum A + blockSum B := by
  unfold blockSum
  simp only [Pi.add_apply, blk_add, Finset.sum_add_distrib]

theorem blockSum_sub (A B : Fin 4 → Fin 4 → Matrix ι ι k) :
    blockSum (A - B) = blockSum A - blockSum B := by
  unfold blockSum
  simp only [Pi.sub_apply, blk_sub, Finset.sum_sub_distrib]

theorem blockProj_mul_blockSum_mul_blockInj (A : Fin 4 → Fin 4 → Matrix ι ι k) (p q : Fin 4) :
    blockProj p * blockSum A * blockInj q = A p q := by
  unfold blockSum
  rw [Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_eq_single p]
  · rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single q]
    · rw [blockProj_mul_blk_mul_blockInj, ite_eq_left ⟨rfl, rfl⟩]
    · intro t _ ht
      rw [blockProj_mul_blk_mul_blockInj, ite_eq_right (fun h => ht h.2)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro s _ hs
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [blockProj_mul_blk_mul_blockInj, ite_eq_right (fun h => hs h.1.symm)]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem rank_le_rank_blockSum (A : Fin 4 → Fin 4 → Matrix ι ι k) (p q : Fin 4) :
    (A p q).rank ≤ (blockSum A).rank := by
  rw [← blockProj_mul_blockSum_mul_blockInj A p q]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem rank_blockSum_le (A : Fin 4 → Fin 4 → Matrix ι ι k) :
    (blockSum A).rank ≤ ∑ s, ∑ t, (A s t).rank := by
  unfold blockSum
  refine (rank_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  refine (rank_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  exact rank_blk_le _ _ _

theorem blockSum_diag_one :
    blockSum (fun s t => if s = t then (1 : Matrix ι ι k) else 0) = 1 := by
  unfold blockSum
  beta_reduce
  rw [← sum_blockInj_mul_blockProj]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s]
  · rw [ite_eq_left rfl]
    unfold blk
    rw [Matrix.mul_one]
  · intro t _ ht
    rw [ite_eq_right (Ne.symm ht), blk_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type*} [Field k]
variable {K : Type*} [CommRing K] {G : Type*} [Group G]
variable (f : K →+* k) (σ : G → Equiv.Perm ι)


def blockModel (X : Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G)) :
    Matrix (Fin 4 × ι) (Fin 4 × ι) k :=
  blockSum fun s t => permModel f σ (X s t)

theorem blockModel_add (X Y : Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G)) :
    blockModel f σ (X + Y) = blockModel f σ X + blockModel f σ Y := by
  unfold blockModel
  rw [← blockSum_add]
  congr 1
  funext s t
  simp only [Pi.add_apply, Matrix.add_apply, permModel_add]

theorem blockModel_sub (X Y : Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G)) :
    blockModel f σ (X - Y) = blockModel f σ X - blockModel f σ Y := by
  unfold blockModel
  rw [← blockSum_sub]
  congr 1
  funext s t
  simp only [Pi.sub_apply, Matrix.sub_apply, permModel_sub]

theorem blockModel_one (hσ : σ 1 = 1) :
    blockModel f σ (1 : Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G)) = 1 := by
  unfold blockModel
  rw [← blockSum_diag_one]
  congr 1
  funext s t
  rw [Matrix.one_apply]
  split_ifs
  · exact permModel_one f σ hσ
  · exact permModel_zero f σ

theorem blockModel_single (p q : Fin 4) (r : MonoidAlgebra K G) :
    blockModel f σ (Matrix.single p q r) = blk p q (permModel f σ r) := by
  unfold blockModel blockSum
  beta_reduce
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · rw [Matrix.single_apply_same]
    · intro t _ ht
      rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm ht), permModel_zero, blk_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro s _ hs
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [Matrix.single_apply_of_row_ne (Ne.symm hs), permModel_zero, blk_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

def mulCount (X Y : Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G)) : ℕ :=
  ∑ s, ∑ u, ∑ t, (X s t).coeff.support.card * (Y t u).coeff.support.card

def entrySupport [DecidableEq G] (X : Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G)) : Finset G :=
  Finset.univ.biUnion fun a : Fin 4 × Fin 4 => (X a.1 a.2).coeff.support

omit [Group G] in
theorem mem_entrySupport [DecidableEq G] {X : Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G)}
    {s t : Fin 4} {v : G} (h : v ∈ (X s t).coeff.support) : v ∈ entrySupport X :=
  Finset.mem_biUnion.mpr ⟨(s, t), Finset.mem_univ _, h⟩

theorem rank_blockModel_mul_sub_le [DecidableEq G]
    (X Y : Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G))
    (E : Finset G) (d : ℝ) (hX : entrySupport X ⊆ E) (hY : entrySupport Y ⊆ E)
    (hd : ∀ v ∈ E, ∀ w ∈ E, (defect σ v w : ℝ) ≤ d) :
    ((blockModel f σ X * blockModel f σ Y - blockModel f σ (X * Y)).rank : ℝ) ≤
      (mulCount X Y : ℝ) * d := by
  have heq : blockModel f σ X * blockModel f σ Y - blockModel f σ (X * Y) =
      blockSum fun s u => ∑ t, (permModel f σ (X s t) * permModel f σ (Y t u) -
        permModel f σ (X s t * Y t u)) := by
    unfold blockModel
    rw [blockSum_mul, ← blockSum_sub]
    congr 1
    funext s u
    simp only [Pi.sub_apply]
    rw [Matrix.mul_apply, permModel_sum, Finset.sum_sub_distrib]
  rw [heq]
  have hterm : ∀ s t u, (((permModel f σ (X s t) * permModel f σ (Y t u) -
      permModel f σ (X s t * Y t u)).rank : ℕ) : ℝ) ≤
      ((X s t).coeff.support.card : ℝ) * ((Y t u).coeff.support.card : ℝ) * d := by
    intro s t u
    refine (Nat.cast_le.mpr (rank_permModel_mul_sub_le f σ _ _)).trans ?_
    push_cast
    calc ∑ v ∈ (X s t).coeff.support, ∑ w ∈ (Y t u).coeff.support, (defect σ v w : ℝ)
        ≤ ∑ v ∈ (X s t).coeff.support, ∑ w ∈ (Y t u).coeff.support, d :=
          Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw =>
            hd v (hX (mem_entrySupport hv)) w (hY (mem_entrySupport hw))
      _ = _ := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          ring
  have h1 := (rank_blockSum_le fun s u => ∑ t, (permModel f σ (X s t) * permModel f σ (Y t u) -
    permModel f σ (X s t * Y t u))).trans
      (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun u _ => rank_sum_le _ _)
  refine (Nat.cast_le.mpr h1).trans ?_
  unfold mulCount
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  exact hterm s t u

theorem blockModel_elementary (hσ : σ 1 = 1) (p q : Fin 4) (r : MonoidAlgebra K G) :
    blockModel f σ (1 + Matrix.single p q r) = 1 + blk p q (permModel f σ r) := by
  rw [blockModel_add, blockModel_one f σ hσ, blockModel_single]

theorem blockModel_elementary_mul_neg (hσ : σ 1 = 1) (p q : Fin 4) (h : p ≠ q)
    (r : MonoidAlgebra K G) :
    blockModel f σ (1 + Matrix.single p q r) * blockModel f σ (1 + Matrix.single p q (-r)) =
      1 := by
  rw [blockModel_elementary f σ hσ, blockModel_elementary f σ hσ, permModel_neg]
  have h1 := blk_mul_blk p q p q (permModel f σ r) (-permModel f σ r)
  rw [ite_eq_right (Ne.symm h)] at h1
  calc (1 + blk p q (permModel f σ r)) * (1 + blk p q (-permModel f σ r))
      = 1 + (blk p q (permModel f σ r) + blk p q (-permModel f σ r)) +
          blk p q (permModel f σ r) * blk p q (-permModel f σ r) := by noncomm_ring
    _ = 1 := by rw [h1, ← blk_add, add_neg_cancel, blk_zero, add_zero, add_zero]

theorem blockModel_sub_one (hσ : σ 1 = 1) (X : Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G)) :
    blockModel f σ X - 1 = blockModel f σ (X - 1) := by
  rw [blockModel_sub, blockModel_one f σ hσ]

omit [Group G] in
theorem rank_permModel_le_blockModel (X : Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G))
    (p q : Fin 4) : (permModel f σ (X p q)).rank ≤ (blockModel f σ X).rank :=
  rank_le_rank_blockSum (fun s t => permModel f σ (X s t)) p q

end

end

end B0062
