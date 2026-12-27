module

public import B0163.Projective.Averages
public import B0163.Rank.Extension

@[expose] public section

namespace B0163

open Matrix Statements

variable {k : Type*} [Field k]

theorem rank_one_sub_of_idempotent {M : ℕ} (E : Matrix (Fin M) (Fin M) k) (hE : E * E = E) :
    (1 - E).rank = M - E.rank := by
  have h1 := Matrix.rank_mul_ge (1 - E) E
  rw [Matrix.sub_mul, Matrix.one_mul, hE, sub_self, Matrix.rank_zero, Fintype.card_fin] at h1
  have h2 := rank_add_le (1 - E) E
  rw [sub_add_cancel, Matrix.rank_one, Fintype.card_fin] at h2
  omega

theorem exists_pseudoInverse {M n : ℕ} (J : Matrix (Fin M) (Fin n) k) :
    ∃ P : Matrix (Fin n) (Fin M) k, J.rank ≤ P.rank ∧
      ((1 : Matrix (Fin M) (Fin M) k) - J * P).rank = M - J.rank ∧
      ((1 : Matrix (Fin n) (Fin n) k) - P * J).rank = n - J.rank := by
  obtain ⟨S, T, hST⟩ := exists_mul_mul_eq_one J
  set P := T * S with hP
  have hE1 : J * P * (J * P) = J * P := by
    rw [hP, show J * (T * S) * (J * (T * S)) = J * T * (S * J * T) * S by
      simp only [Matrix.mul_assoc], hST, Matrix.mul_one, Matrix.mul_assoc]
  have hE2 : P * J * (P * J) = P * J := by
    rw [hP, show T * S * J * (T * S * J) = T * (S * J * T) * (S * J) by
      simp only [Matrix.mul_assoc], hST, Matrix.mul_one, Matrix.mul_assoc]
  have hrP : J.rank ≤ P.rank := rank_le_of_mul_mul_eq_one P (S * J) (J * T) (by
    rw [hP, show S * J * (T * S) * (J * T) = (S * J * T) * (S * J * T) by
      simp only [Matrix.mul_assoc], hST, Matrix.one_mul])
  have hrE1 : (J * P).rank = J.rank := le_antisymm (Matrix.rank_mul_le_left _ _)
    (rank_le_of_mul_mul_eq_one (J * P) S (J * T) (by
      rw [hP, show S * (J * (T * S)) * (J * T) = (S * J * T) * (S * J * T) by
        simp only [Matrix.mul_assoc], hST, Matrix.one_mul]))
  have hrE2 : (P * J).rank = J.rank := le_antisymm (Matrix.rank_mul_le_right _ _)
    (rank_le_of_mul_mul_eq_one (P * J) (S * J) T (by
      rw [hP, show S * J * (T * S * J) * T = (S * J * T) * (S * J * T) by
        simp only [Matrix.mul_assoc], hST, Matrix.one_mul]))
  refine ⟨P, hrP, ?_, ?_⟩
  · rw [rank_one_sub_of_idempotent _ hE1, hrE1]
  · rw [rank_one_sub_of_idempotent _ hE2, hrE2]

variable {G : Type*} [Group G] (α : NormalisedCocycle G)

theorem exists_dimension_change {M n : ℕ} (J : Matrix (Fin M) (Fin n) ℂ) (f : G → GL (Fin n) ℂ)
    (h : ℕ) (hf : ∀ g l, ((f g : Matrix (Fin n) (Fin n) ℂ) * f l -
      ((α.α g l : ℂˣ) : ℂ) • (f (g * l) : Matrix (Fin n) (Fin n) ℂ)).rank ≤ h) :
    ∃ v : G → GL (Fin M) ℂ,
      (∀ g, ((v g : Matrix (Fin M) (Fin M) ℂ) * J - J * (f g : Matrix (Fin n) (Fin n) ℂ)).rank ≤
        2 * nullityAddCorank J) ∧
      ∀ g l, ((v g : Matrix (Fin M) (Fin M) ℂ) * v l -
        ((α.α g l : ℂˣ) : ℂ) • (v (g * l) : Matrix (Fin M) (Fin M) ℂ)).rank ≤
          4 * nullityAddCorank J + h := by
  obtain ⟨P, hrP, h1, h2⟩ := exists_pseudoInverse J
  set e := nullityAddCorank J with he
  have hrJ : J.rank ≤ n := Matrix.rank_le_width J
  have hrJ' : J.rank ≤ M := Matrix.rank_le_height J
  have he' : e = (n - J.rank) + (M - J.rank) := rfl
  set F : G → Matrix (Fin n) (Fin n) ℂ := fun g => (f g : Matrix (Fin n) (Fin n) ℂ) with hF
  set w : G → Matrix (Fin M) (Fin M) ℂ := fun g => J * F g * P with hw
  have hwr : ∀ g, M - (w g).rank ≤ e := by
    intro g
    have hs := Matrix.rank_mul_ge (J * F g) P
    rw [Fintype.card_fin] at hs
    have hJF : (J * F g).rank = J.rank := rank_mul_units J (f g)
    change M - (J * F g * P).rank ≤ e
    omega
  have hv : ∀ g, ∃ v : GL (Fin M) ℂ, ((v : Matrix (Fin M) (Fin M) ℂ) - w g).rank ≤ e := by
    intro g
    obtain ⟨v, hv⟩ := exists_units_rank_sub_le (w g)
    rw [Fintype.card_fin] at hv
    exact ⟨v, hv.trans (hwr g)⟩
  choose v hv using hv
  set V : G → Matrix (Fin M) (Fin M) ℂ := fun g => (v g : Matrix (Fin M) (Fin M) ℂ) with hV
  have hPJ : ((P * J) - 1 : Matrix (Fin n) (Fin n) ℂ).rank ≤ e := by
    rw [rank_sub_comm, h2]
    omega
  refine ⟨v, fun g => ?_, fun g l => ?_⟩
  · have e1 : V g * J - J * F g = (V g - w g) * J + J * F g * (P * J - 1) := by
      simp only [hw, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
      abel
    change (V g * J - J * F g).rank ≤ 2 * e
    rw [e1]
    refine (rank_add_le _ _).trans ?_
    have e2 := (Matrix.rank_mul_le_left (V g - w g) J).trans (hv g)
    have e3 := (Matrix.rank_mul_le_right (J * F g) (P * J - 1)).trans hPJ
    omega
  · set a : ℂ := ((α.α g l : ℂˣ) : ℂ)
    have e1 : V g * V l - a • V (g * l) = (V g - w g) * V l + w g * (V l - w l) +
        (J * F g * (P * J - 1) * F l * P + J * (F g * F l - a • F (g * l)) * P) +
          a • (w (g * l) - V (g * l)) := by
      simp only [hw, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, smul_sub,
        Matrix.smul_mul, Matrix.mul_smul]
      abel
    change (V g * V l - a • V (g * l)).rank ≤ 4 * e + h
    rw [e1]
    have r1 : ((V g - w g) * V l).rank ≤ e := (rank_mul_units _ (v l)).le.trans (hv g)
    have r2 : (w g * (V l - w l)).rank ≤ e := (Matrix.rank_mul_le_right _ _).trans (hv l)
    have r3 : (J * F g * (P * J - 1) * F l * P).rank ≤ e :=
      (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_mul_le_right _ _).trans hPJ))
    have r4 : (J * (F g * F l - a • F (g * l)) * P).rank ≤ h :=
      (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (hf g l))
    have r5 : (a • (w (g * l) - V (g * l))).rank ≤ e := by
      rw [rank_smul_of_ne_zero _ (Units.ne_zero _), rank_sub_comm]
      exact hv _
    have := rank_add_le ((V g - w g) * V l + w g * (V l - w l) +
      (J * F g * (P * J - 1) * F l * P + J * (F g * F l - a • F (g * l)) * P))
      (a • (w (g * l) - V (g * l)))
    have := rank_add_le ((V g - w g) * V l + w g * (V l - w l))
      (J * F g * (P * J - 1) * F l * P + J * (F g * F l - a • F (g * l)) * P)
    have := rank_add_le ((V g - w g) * V l) (w g * (V l - w l))
    have := rank_add_le (J * F g * (P * J - 1) * F l * P) (J * (F g * F l - a • F (g * l)) * P)
    omega

end B0163
