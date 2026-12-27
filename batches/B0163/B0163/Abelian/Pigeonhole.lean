module

public import B0163.Abelian.Hankel

@[expose] public section

namespace B0163

open Matrix Module

variable {k : Type*} [Field k] {d : ℕ}

theorem rank_smul_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] (c : k)
    (M : Matrix m n k) : (c • M).rank ≤ M.rank := by
  rw [show c • M = (c • (1 : Matrix m m k)) * M by rw [Matrix.smul_mul, Matrix.one_mul]]
  exact rank_mul_le_right _ _

theorem rank_mul_mul_sub_le {n : Type*} [Fintype n] [DecidableEq n] (p q Y : Matrix n n k) :
    (q * Y * p - Y).rank ≤ (1 - q).rank + (1 - p).rank := by
  have e : q * Y * p - Y = -((1 - q) * Y * p) - Y * (1 - p) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [e]
  refine (rank_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [rank_neg]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_left _ _)
  · exact rank_mul_le_right _ _

theorem rank_blockHankel_smul {Γ : Type*} [AddCommGroup Γ] (Q : Finset Γ) (c : Γ → k)
    (hc : ∀ a b, c (a + b) = c a * c b) (hc0 : ∀ u, c u ≠ 0) (Y : Γ → Matrix (Fin d) (Fin d) k) :
    (blockHankel (fun u => (c u)⁻¹ • Y u) Q).rank = (blockHankel Y Q).rank := by
  classical
  set D : Matrix (Q × Fin d) (Q × Fin d) k := diagonal fun z => (c z.1.1)⁻¹ with hD
  have hdet : IsUnit D.det := by
    rw [hD, det_diagonal]
    exact (Finset.prod_ne_zero_iff.2 fun z _ => inv_ne_zero (hc0 _)).isUnit
  have e : blockHankel (fun u => (c u)⁻¹ • Y u) Q = D * blockHankel Y Q * D := by
    ext z w
    simp only [blockHankel, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hD,
      diagonal_mul, mul_diagonal, hc, mul_inv]
    ring
  rw [e, rank_mul_eq_left_of_isUnit_det _ _ hdet, rank_mul_eq_right_of_isUnit_det _ _ hdet]

theorem rank_le_rank_blockHankel {Γ : Type*} [AddCommGroup Γ] (Q : Finset Γ) (h0 : (0 : Γ) ∈ Q)
    (Z : Γ → Matrix (Fin d) (Fin d) k) : (Z 0).rank ≤ (blockHankel Z Q).rank := by
  have e : Z 0 = (blockHankel Z Q).submatrix (fun x => (⟨0, h0⟩, x)) (fun x => (⟨0, h0⟩, x)) := by
    ext x y
    simp [blockHankel]
  rw [e]
  exact rank_submatrix_le _ _ _

theorem exists_good_character {m : ℕ} (hm : 0 < m) {Γ : Type*} [AddCommGroup Γ] (Q : Finset Γ)
    (h0 : (0 : Γ) ∈ Q) (Y : Fin m → Γ → Matrix (Fin d) (Fin d) k) (c : Fin m → Γ → k)
    (hc : ∀ i a b, c i (a + b) = c i a * c i b) (hc0 : ∀ i u, c i u ≠ 0)
    (p q : Fin m → Matrix (Fin d) (Fin d) k) (s : ℕ) (hp : ∑ i, (1 - p i).rank ≤ s)
    (hq : ∑ i, (1 - q i).rank ≤ s)
    (hH : ∑ i, (blockHankel (fun u => q i * Y i u * p i) Q).rank ≤ m * d)
    (f : Γ → Matrix (Fin d) (Fin d) k) (hf0 : f 0 = 1) (R : ℕ)
    (hY : ∀ u ∈ Q, ∑ i, (Y i u - c i u • f u).rank ≤ R) :
    ∃ Z : Γ → Matrix (Fin d) (Fin d) k,
      m * (Q.card * ((blockHankel Z Q).rank - d + (Z 0 - 1).rank) +
        ∑ u ∈ Q, (Z u - f u).rank) ≤ 3 * (2 * s + R) * Q.card := by
  classical
  set Z : Fin m → Γ → Matrix (Fin d) (Fin d) k := fun i u => (c i u)⁻¹ • (q i * Y i u * p i)
    with hZ
  have hZf : ∀ u ∈ Q, ∑ i, (Z i u - f u).rank ≤ 2 * s + R := by
    intro u hu
    have hi : ∀ i, (Z i u - f u).rank ≤ (1 - q i).rank + (1 - p i).rank +
        (Y i u - c i u • f u).rank := by
      intro i
      have e : Z i u - f u = (c i u)⁻¹ • (q i * Y i u * p i - Y i u) +
          (c i u)⁻¹ • (Y i u - c i u • f u) := by
        rw [hZ, ← smul_add, sub_add_sub_cancel, smul_sub, smul_smul, inv_mul_cancel₀ (hc0 i u),
          one_smul]
      rw [e]
      exact (rank_add_le _ _).trans (add_le_add ((rank_smul_le _ _).trans
        (rank_mul_mul_sub_le _ _ _)) (rank_smul_le _ _))
    refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have := hY u hu
    omega
  have hr : ∀ i, (blockHankel (Z i) Q).rank = (blockHankel (fun u => q i * Y i u * p i) Q).rank :=
    fun i => rank_blockHankel_smul Q (c i) (hc i) (hc0 i) _
  have hd : ∀ i, d ≤ (blockHankel (Z i) Q).rank + (Z i 0 - 1).rank := by
    intro i
    have h1 := rank_sub_le (Z i 0) (Z i 0 - 1)
    rw [sub_sub_cancel, rank_one, Fintype.card_fin] at h1
    have h2 := rank_le_rank_blockHankel Q h0 (Z i)
    omega
  have hsum0 := hZf 0 h0
  rw [hf0] at hsum0
  have hex : ∑ i, ((blockHankel (Z i) Q).rank - d) ≤ ∑ i, (Z i 0 - 1).rank := by
    have h1 : ∑ i, ((blockHankel (Z i) Q).rank - d) + m * d ≤
        ∑ i, (blockHankel (Z i) Q).rank + ∑ i, (Z i 0 - 1).rank := by
      have : ∀ i, ((blockHankel (Z i) Q).rank - d) + d ≤
          (blockHankel (Z i) Q).rank + (Z i 0 - 1).rank := fun i => by
        have := hd i
        omega
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => this i
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul] at hs
      exact hs
    have h2 : ∑ i, (blockHankel (Z i) Q).rank ≤ m * d := by
      rw [Finset.sum_congr rfl fun i _ => hr i]
      exact hH
    omega
  set G : Fin m → ℕ := fun i => Q.card * ((blockHankel (Z i) Q).rank - d + (Z i 0 - 1).rank) +
    ∑ u ∈ Q, (Z i u - f u).rank with hG
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ G ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hle := Finset.card_nsmul_le_sum Finset.univ G (G i₀) fun i _ => hmin i (Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  refine ⟨Z i₀, hle.trans ?_⟩
  have hsumG : ∑ i, G i = Q.card * (∑ i, ((blockHankel (Z i) Q).rank - d) +
      ∑ i, (Z i 0 - 1).rank) + ∑ u ∈ Q, ∑ i, (Z i u - f u).rank := by
    rw [hG]
    simp only
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm]
  rw [hsumG]
  have h3 : ∑ u ∈ Q, ∑ i, (Z i u - f u).rank ≤ Q.card * (2 * s + R) := by
    have := Finset.sum_le_sum fun u hu => hZf u hu
    rwa [Finset.sum_const, smul_eq_mul] at this
  have h4 : Q.card * (∑ i, ((blockHankel (Z i) Q).rank - d) + ∑ i, (Z i 0 - 1).rank) ≤
      Q.card * (2 * (2 * s + R)) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

end B0163
