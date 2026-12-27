module

public import B0163.Abelian.BlockTranslation

@[expose] public section

namespace B0163

open Matrix

variable {k : Type*} [Field k] {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K] {d : ℕ}

def conjugateTranslation (D : K → GL (Fin d) k) : Multiplicative K →* GL (Fin d × K) k :=
  (MulAut.conj (blockTranslationUnit 0 D)).toMonoidHom.comp (translation k K (Fin d))

theorem conjugateTranslation_val (D : K → GL (Fin d) k) (x : K) :
    ((conjugateTranslation D (Multiplicative.ofAdd x) : GL (Fin d × K) k) :
      Matrix (Fin d × K) (Fin d × K) k) =
      blockTranslation x (fun z => (D (z + x) : Matrix (Fin d) (Fin d) k) *
        (((D z)⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k)) := by
  rw [conjugateTranslation, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    Units.val_mul, Units.val_mul, blockTranslationUnit_val, translation_val,
    blockTranslationUnit_inv_val, blockTranslation_mul, blockTranslation_mul]
  simp only [zero_add, neg_zero, add_zero, sub_zero, Matrix.mul_one]

variable {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]

omit [DecidableEq Γ] in
theorem rank_sub_le_of_defect (g : Γ → GL (Fin d) k) {H : ℕ}
    (hg : ∀ x y, ((g (x + y) : Matrix (Fin d) (Fin d) k) - g x * g y).rank ≤ H) (a u : Γ) :
    ((g (a + u) : Matrix (Fin d) (Fin d) k) *
      (((g a)⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) - g u).rank ≤ H := by
  have e : (g (a + u) : Matrix (Fin d) (Fin d) k) *
      (((g a)⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) - g u =
      ((g (u + a) : Matrix (Fin d) (Fin d) k) - g u * g a) *
        (((g a)⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) := by
    rw [add_comm a u, Matrix.sub_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [e, rank_mul_units]
  exact hg u a

def carrySet (π : Γ →+ K) (σ : K → Γ) (u : Γ) : Finset K :=
  Finset.univ.filter fun z => σ (z + π u) ≠ σ z + u

theorem rank_conjugateTranslation_sub_le (g : Γ → GL (Fin d) k) {H : ℕ}
    (hg : ∀ x y, ((g (x + y) : Matrix (Fin d) (Fin d) k) - g x * g y).rank ≤ H)
    (π : Γ →+ K) (σ : K → Γ) (u : Γ) :
    (((conjugateTranslation (fun z => g (σ z)) (Multiplicative.ofAdd (π u)) :
        GL (Fin d × K) k) : Matrix (Fin d × K) (Fin d × K) k) -
      blockTranslation (π u) (fun _ => (g u : Matrix (Fin d) (Fin d) k))).rank ≤
      Fintype.card K * H + (carrySet π σ u).card * d := by
  set F : K → Matrix (Fin d) (Fin d) k := fun z => (g (σ (z + π u)) : Matrix (Fin d) (Fin d) k) *
    (((g (σ z))⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) - g u with hF
  have e : (fun z => (g (σ (z + π u)) : Matrix (Fin d) (Fin d) k) *
      (((g (σ z))⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k)) -
      (fun _ => (g u : Matrix (Fin d) (Fin d) k)) = F := by
    funext z
    rfl
  rw [conjugateTranslation_val, blockTranslation_sub, e]
  refine (rank_blockTranslation_le _ _).trans ?_
  have hz : ∀ z, (F z).rank ≤ H + if σ (z + π u) ≠ σ z + u then d else 0 := by
    intro z
    by_cases hw : σ (z + π u) ≠ σ z + u
    · rw [ite_eq_left hw]
      exact (Matrix.rank_le_card_width _).trans (by rw [Fintype.card_fin]; omega)
    · rw [ite_eq_right hw, add_zero]
      rw [not_not] at hw
      rw [hF]
      dsimp only
      rw [hw]
      exact rank_sub_le_of_defect g hg (σ z) u
  calc ∑ z, (F z).rank ≤ ∑ z, (H + if σ (z + π u) ≠ σ z + u then d else 0) :=
        Finset.sum_le_sum fun z _ => hz z
    _ = Fintype.card K * H + (carrySet π σ u).card * d := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, carrySet]

omit [DecidableEq Γ] in
theorem rank_commutator_le_of_commute {ι : Type*} [Fintype ι] (A B M : Matrix ι ι k)
    (hAM : A * M = M * A) : (A * B - B * A).rank ≤ 2 * (B - M).rank := by
  have e : A * B - B * A = A * (B - M) - (B - M) * A := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hAM]
    abel
  rw [e]
  refine (rank_sub_le _ _).trans ?_
  have h1 := Matrix.rank_mul_le_right A (B - M)
  have h2 := Matrix.rank_mul_le_left (B - M) A
  omega

theorem rank_commutator_conjugateTranslation_le (g : Γ → GL (Fin d) k) {H : ℕ}
    (hg : ∀ x y, ((g (x + y) : Matrix (Fin d) (Fin d) k) - g x * g y).rank ≤ H)
    (π : Γ →+ K) (σ : K → Γ) (u : Γ) (x : K) :
    (((translation k K (Fin d) (Multiplicative.ofAdd x) : GL (Fin d × K) k) :
        Matrix (Fin d × K) (Fin d × K) k) *
        ((conjugateTranslation (fun z => g (σ z)) (Multiplicative.ofAdd (π u)) :
          GL (Fin d × K) k) : Matrix (Fin d × K) (Fin d × K) k) -
      ((conjugateTranslation (fun z => g (σ z)) (Multiplicative.ofAdd (π u)) :
          GL (Fin d × K) k) : Matrix (Fin d × K) (Fin d × K) k) *
        ((translation k K (Fin d) (Multiplicative.ofAdd x) : GL (Fin d × K) k) :
          Matrix (Fin d × K) (Fin d × K) k)).rank ≤
      2 * (Fintype.card K * H + (carrySet π σ u).card * d) := by
  refine (rank_commutator_le_of_commute _ _
    (blockTranslation (π u) (fun _ => (g u : Matrix (Fin d) (Fin d) k)))
    (translation_mul_comm_const (Fin d) x (π u) _)).trans ?_
  exact Nat.mul_le_mul_left 2 (rank_conjugateTranslation_sub_le g hg π σ u)

end B0163
