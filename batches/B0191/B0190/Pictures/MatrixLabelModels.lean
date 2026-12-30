module

public import B0187.Groups.Diagonal
public import B0190.Pictures.MatrixTests

@[expose] public section

namespace B0190

open B0187

noncomputable section

open Matrix

variable {α H k : Type*} [Group H] [Field k] {ε : ℝ} {m n : ℕ}

def IsMatrixApproximation {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Finset H)
    (ε : ℝ) (σ : H → GL ι k) : Prop :=
  σ 1 = 1 ∧ ∀ x ∈ F, ∀ y ∈ F,
    (((σ (x * y)).val - (σ x * σ y).val).rank : ℝ) ≤ ε * Fintype.card ι

theorem rank_inverse_sub_one (A : GL (Fin m) k) :
    ((A⁻¹).val - 1).rank = (A.val - 1).rank := by
  rw [← rank_unit_mul A, mul_sub, Units.mul_inv, mul_one, ← neg_sub]
  exact_mod_cast rank_neg_real (A.val - 1)

theorem exists_multiple_matrix_approximation {F : Finset H} {σ : H → GL (Fin m) k}
    (h : IsMatrixApproximation F ε σ) (hd : m ∣ n) :
    ∃ τ : H → GL (Fin n) k, IsMatrixApproximation F ε τ ∧
      ∀ g, (m : ℝ) / 4 ≤ ((σ g).val - 1).rank → n ≤ 4 * (((τ g)⁻¹).val - 1).rank := by
  obtain ⟨q, rfl⟩ := hd
  rw [Nat.mul_comm m q]
  let f := Units.map (diagonalAmplification (k := k) (m := m) q).toMonoidHom
  refine ⟨f ∘ σ, ⟨by simp [h.1], ?_⟩, ?_⟩
  · intro x hx y hy
    simp only [Function.comp_apply, ← map_mul, Fintype.card_fin]
    change ((diagonalAmplification q (σ (x * y)).val -
      diagonalAmplification q (σ x * σ y).val).rank : ℝ) ≤ _
    rw [← map_sub, rank_diagonalAmplification, Nat.cast_mul, mul_left_comm ε]
    have he := h.2 x hx y hy
    rw [Fintype.card_fin] at he
    exact mul_le_mul_of_nonneg_left he (by positivity)
  · intro g hg
    rw [rank_inverse_sub_one]
    have he : (q : ℝ) * m ≤ 4 * ((diagonalAmplification q (σ g).val - 1).rank : ℝ) := by
      rw [← map_one (diagonalAmplification (k := k) (m := m) q), ← map_sub,
        rank_diagonalAmplification, mul_left_comm (4 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact_mod_cast he

theorem quarterSeparation :
  ∀ (k : Type*) [Field k] (G : Type*) [Group G], B0062.Statements.IsLinearSofic k G →
    ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (θ : G → GL (Fin n) k), 0 < n ∧ θ 1 = 1 ∧
      (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin n) (Fin n) k) -
        (θ g : Matrix (Fin n) (Fin n) k) * (θ h : Matrix (Fin n) (Fin n) k)).rank : ℝ) ≤ ε * n) ∧
      ∀ g ∈ F, g ≠ 1 → (n : ℝ) / 4 ≤ (((θ g : Matrix (Fin n) (Fin n) k) - 1).rank : ℝ) := by
  intro k _ G _ h F ε hε
  obtain ⟨n, θ, hn, h1, hm, hs⟩ :=
    uniformRankSeparation k G h F (min ε (1 / 12)) (lt_min hε (by norm_num))
  refine ⟨n, θ, hn, h1, fun g hg x hx => ?_, fun g hg hne => ?_⟩
  · exact (hm g hg x hx).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  · apply le_trans _ (hs g hg hne)
    rw [div_eq_mul_inv, mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_right ε (1 / 12)]) (by positivity)

theorem exists_matrix_label_models {G : α → Type*} [∀ x, Group (G x)]
    (k : Type*) [Field k] (S : Finset α)
    (hs : ∀ x ∈ S, B0062.Statements.IsLinearSofic k (G x))
    (F : ∀ x, Finset (G x)) (hε : 0 < ε) (d : ℕ) (hd : 0 < d) :
    ∃ (m : ℕ) (σ : ∀ x, G x → GL (Fin m) k), 0 < m ∧ d ∣ m ∧
      (∀ x, IsMatrixApproximation (F x) ε (σ x)) ∧ ∀ x ∈ S, ∀ g ∈ F x, g ≠ 1 →
        m ≤ 4 * (((σ x g)⁻¹).val - 1).rank := by
  classical
  have aux (x) (hx : x ∈ S) :
      ∃ (n : ℕ) (τ : G x → GL (Fin n) k), 0 < n ∧ IsMatrixApproximation (F x) ε τ ∧
        ∀ g ∈ F x, g ≠ 1 → (n : ℝ) / 4 ≤ ((τ g).val - 1).rank := by
    obtain ⟨n, τ, hn, h1, hm, hf⟩ := quarterSeparation k _ (hs x hx) (F x) ε hε
    refine ⟨n, τ, hn, ⟨h1, ?_⟩, hf⟩
    simpa only [Fintype.card_fin, Units.val_mul] using hm
  choose n τ hn ht hf using fun x : S => aux x x.property
  let m := d * ∏ x : S, n x
  have hm : 0 < m := Nat.mul_pos hd (Finset.prod_pos fun i _ => hn i)
  have ex (x : α) : ∃ σ : G x → GL (Fin m) k, IsMatrixApproximation (F x) ε σ ∧
      (x ∈ S → ∀ g ∈ F x, g ≠ 1 → m ≤ 4 * (((σ g)⁻¹).val - 1).rank) := by
    by_cases hx : x ∈ S
    · let i : S := ⟨x, hx⟩
      have hi : n i ∣ m := dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) d
      obtain ⟨σ, hσ, he⟩ := exists_multiple_matrix_approximation (ht i) hi
      exact ⟨σ, hσ, fun _ g hg hg' => he g (hf i g hg hg')⟩
    · refine ⟨fun _ => 1, ⟨rfl, fun _ _ _ _ => ?_⟩, fun h => (hx h).elim⟩
      simp only [one_mul, sub_self, rank_zero, Nat.cast_zero]
      positivity
  choose σ hσ hh using ex
  exact ⟨m, σ, hm, dvd_mul_right _ _, hσ, hh⟩

end

end B0190
