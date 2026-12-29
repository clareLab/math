module

public import B0187.Rank.Field
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Order.Filter.Ultrafilter.Defs

@[expose] public section

namespace B0187

noncomputable section

open Filter Topology Matrix Statements

universe u v

section Blocks

variable {R : Type u} [Ring R]

def blockMatrix {a b : ℕ} {ι κ : Type*} (B : Fin a → Fin b → Matrix ι κ R) :
    Matrix (Fin a × ι) (Fin b × κ) R :=
  Matrix.of fun p q => B p.1 q.1 p.2 q.2

theorem rankOn_blockMatrix_le {r : RankFunction R} (hr : IsSylvesterRank r) {a b : ℕ}
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (B : Fin a → Fin b → Matrix ι κ R) :
    rankOn r (blockMatrix B) ≤ ∑ s, ∑ t, rankOn r (B s t) := by
  classical
  let L : Fin a → Matrix (Fin a × ι) ι R := fun s =>
    Matrix.of fun p γ => if p.1 = s then (1 : Matrix ι ι R) p.2 γ else 0
  let K : Fin b → Matrix κ (Fin b × κ) R := fun t =>
    Matrix.of fun γ p => if p.1 = t then (1 : Matrix κ κ R) γ p.2 else 0
  have hL : ∀ s (Y : Matrix ι κ R) p β, (L s * Y) p β = if p.1 = s then Y p.2 β else 0 := by
    intro s Y p β
    by_cases h : p.1 = s <;> simp [L, h, Matrix.mul_apply, Matrix.one_apply]
  have hK : ∀ t (Y : Matrix (Fin a × ι) κ R) α p,
      (Y * K t) α p = if p.1 = t then Y α p.2 else 0 := by
    intro t Y α p
    by_cases h : p.1 = t <;> simp [K, h, Matrix.mul_apply, Matrix.one_apply]
  have hsum : blockMatrix B = ∑ s, ∑ t, L s * B s t * K t := by
    ext ⟨s', α⟩ ⟨t', β⟩
    simp only [Matrix.sum_apply, blockMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single s', Finset.sum_eq_single t']
    · rw [hK, hL]
      simp
    · intro t _ ht
      rw [hK]
      simp [Ne.symm ht]
    · simp
    · intro s _ hs
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [hK, hL]
      simp [Ne.symm hs]
    · simp
  rw [hsum]
  refine (hr.rankOn_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  refine (hr.rankOn_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  exact (hr.rankOn_mul_le_left _ _).trans (hr.rankOn_mul_le_right _ _)

theorem blockMatrix_mul {a b c : ℕ} {ι κ μ : Type*} [Fintype κ]
    (B : Fin a → Fin b → Matrix ι κ R) (C : Fin b → Fin c → Matrix κ μ R) :
    blockMatrix B * blockMatrix C = blockMatrix fun s u => ∑ t, B s t * C t u := by
  ext ⟨s, α⟩ ⟨u, γ⟩
  simp only [blockMatrix, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]

theorem one_eq_blockMatrix {a : ℕ} {ι : Type*} [DecidableEq ι] :
    (1 : Matrix (Fin a × ι) (Fin a × ι) R) =
      blockMatrix fun s t => if s = t then (1 : Matrix ι ι R) else 0 := by
  ext ⟨s, α⟩ ⟨t, β⟩
  by_cases h : s = t
  · subst h
    by_cases h' : α = β
    · subst h'
      simp [blockMatrix]
    · simp [blockMatrix, h']
  · simp [blockMatrix, h]

end Blocks

section Field

variable {k : Type v} [Field k]

theorem rank_blockMatrix_le {a b : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (B : Fin a → Fin b → Matrix ι κ k) :
    ((blockMatrix B).rank : ℝ) ≤ ∑ s, ∑ t, ((B s t).rank : ℝ) := by
  have := rankOn_blockMatrix_le (isSylvesterRank_matrixRank (K := k)) B
  simpa only [rankOn_matrixRank] using this

theorem rank_add_le_real {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M N : Matrix ι κ k) : ((M + N).rank : ℝ) ≤ M.rank + N.rank := by
  have := (isSylvesterRank_matrixRank (K := k)).rankOn_add_le M N
  simpa only [rankOn_matrixRank] using this

theorem rank_neg_real {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : Matrix ι κ k) : ((-M).rank : ℝ) = M.rank := by
  have := (isSylvesterRank_matrixRank (K := k)).rankOn_neg M
  simpa only [rankOn_matrixRank] using this

variable (ω : Ultrafilter ℕ) {n : ℕ → ℕ}

def IsNegligible (M : (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k) : Prop :=
  Tendsto (expandedRank M) ω (𝓝 0)

theorem expandedRank_nonneg (M : (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k) (i : ℕ) :
    0 ≤ expandedRank M i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

variable {ω}

theorem IsNegligible.congr {M N : (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k}
    (hM : IsNegligible ω M) (h : ∀ i, M i = N i) : IsNegligible ω N := by
  have e : M = N := funext h
  rwa [← e]

theorem IsNegligible.add {M N : (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k}
    (hM : IsNegligible ω M) (hN : IsNegligible ω N) : IsNegligible ω fun i => M i + N i := by
  have h := Filter.Tendsto.add (show Tendsto (expandedRank M) ω (𝓝 0) from hM) hN
  rw [add_zero] at h
  refine squeeze_zero (expandedRank_nonneg _) (fun i => ?_) h
  simp only [expandedRank]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (rank_add_le_real _ _) (Nat.cast_nonneg _)

theorem IsNegligible.neg {M : (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k}
    (hM : IsNegligible ω M) : IsNegligible ω fun i => -M i := by
  have e : expandedRank (fun i => -M i) = expandedRank M := by
    funext i
    simp only [expandedRank, rank_neg_real]
  rw [IsNegligible, e]
  exact hM

theorem IsNegligible.sub {M N : (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k}
    (hM : IsNegligible ω M) (hN : IsNegligible ω N) : IsNegligible ω fun i => M i - N i :=
  (hM.add hN.neg).congr fun _ => (sub_eq_add_neg _ _).symm

theorem isNegligible_zero :
    IsNegligible ω fun _i => (0 : Matrix (Fin (n _i)) (Fin (n _i)) k) := by
  have e : expandedRank (fun i => (0 : Matrix (Fin (n i)) (Fin (n i)) k)) = fun _ => 0 := by
    funext i
    simp [expandedRank]
  rw [IsNegligible, e]
  exact tendsto_const_nhds

theorem isNegligible_sum {ι : Type*} (s : Finset ι)
    (M : ι → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k) (h : ∀ x ∈ s, IsNegligible ω (M x)) :
    IsNegligible ω fun i => ∑ x ∈ s, M x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isNegligible_zero (k := k) (ω := ω) (n := n))
  | insert a s ha ih =>
    refine ((h a (Finset.mem_insert_self a s)).add
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))).congr fun i => ?_
    rw [Finset.sum_insert ha]

theorem tendsto_rank_blockMatrix {a b : ℕ}
    (D : Fin a → Fin b → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k)
    (hD : ∀ s t, IsNegligible ω (D s t)) :
    Tendsto (fun i => ((blockMatrix fun s t => D s t i).rank : ℝ) / n i) ω (𝓝 0) := by
  have h : Tendsto (fun i => ∑ s, ∑ t, expandedRank (D s t) i) ω (𝓝 0) := by
    simpa using tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun t _ => hD s t
  refine squeeze_zero (fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun i => ?_) h
  simp only [expandedRank, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (rank_blockMatrix_le _) (Nat.cast_nonneg _)

section Defects

variable {A : Type u} [Ring A] {θ : A → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k}
  (hadd : ∀ a b, IsNegligible ω fun i => θ (a + b) i - θ a i - θ b i)
include hadd

theorem isNegligible_zero_of_add : IsNegligible ω (θ 0) :=
  (hadd 0 0).neg.congr fun i => by simp

theorem isNegligible_sub_of_add (x y : A) :
    IsNegligible ω fun i => θ x i - θ y i - θ (x - y) i :=
  (hadd (x - y) y).congr fun i => by rw [sub_add_cancel, sub_right_comm]

theorem isNegligible_sum_of_add {ι : Type*} (s : Finset ι) (z : ι → A) :
    IsNegligible ω fun i => θ (∑ x ∈ s, z x) i - ∑ x ∈ s, θ (z x) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNegligible_zero_of_add hadd
  | insert a s ha ih =>
    refine ((hadd (z a) (∑ x ∈ s, z x)).add ih).congr fun i => ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    abel

theorem isNegligible_sum_mul_of_add
    (hmul : ∀ a b, IsNegligible ω fun i => θ (a * b) i - θ a i * θ b i) {ι : Type*}
    (s : Finset ι) (y z : ι → A) :
    IsNegligible ω fun i => θ (∑ x ∈ s, y x * z x) i - ∑ x ∈ s, θ (y x) i * θ (z x) i := by
  refine ((isNegligible_sum_of_add hadd s fun x => y x * z x).add
    (isNegligible_sum s _ fun x _ => hmul (y x) (z x))).congr fun i => ?_
  rw [Finset.sum_sub_distrib]
  abel

end Defects

theorem exists_upper_of_blockMatrix {A : Type u} [Ring A]
    (θ : A → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k) {q : ℕ}
    (Z : Matrix (Fin q) (Fin q) A) {L : ℝ}
    (hZ : Tendsto (fun i => ((expandMatrix θ Z i).rank : ℝ) / n i) ω (𝓝 L))
    (D : Fin q → Fin q → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k)
    (hD : ∀ α β, IsNegligible ω (D α β))
    (M : (i : ℕ) → Matrix (Fin q × Fin (n i)) (Fin q × Fin (n i)) k)
    (hM : ∀ i, M i = expandMatrix θ Z i + blockMatrix fun α β => D α β i) :
    ∃ U : ℕ → ℝ, (∀ i, ((M i).rank : ℝ) / n i ≤ U i) ∧ Tendsto U ω (𝓝 L) := by
  refine ⟨fun i => ((expandMatrix θ Z i).rank : ℝ) / n i +
    ((blockMatrix fun α β => D α β i).rank : ℝ) / n i, fun i => ?_, ?_⟩
  · dsimp only
    rw [hM, ← add_div]
    exact div_le_div_of_nonneg_right (rank_add_le_real _ _) (Nat.cast_nonneg _)
  · simpa using hZ.add (tendsto_rank_blockMatrix D hD)

end Field

end

end B0187
