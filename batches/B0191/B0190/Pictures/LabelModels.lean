module

public import B0190.Groups.SoficCombination

@[expose] public section

namespace B0190

noncomputable section

open B0062

variable {H : Type*} [Group H] {F : Finset H} {ε : ℝ} {m n : ℕ}

theorem trivialApproximation (F : Finset H) (hm : 0 < m) :
    IsApproximation F 0 (fun _ => (1 : Equiv.Perm (Fin m))) := by
  refine ⟨hm, rfl, fun _ _ _ _ => ?_⟩
  simp [hammingDist_self]

theorem exists_multiple_approximation {σ : H → Equiv.Perm (Fin m)}
    (h : IsApproximation F ε σ) (hd : m ∣ n) (hn : 0 < n) :
    ∃ τ : H → Equiv.Perm (Fin n), IsApproximation F ε τ ∧
      ∀ g, (fixCount (σ g) : ℝ) ≤ 1 / 2 * m → (fixCount (τ g) : ℝ) ≤ 1 / 2 * n := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  let τ : H → Equiv.Perm (Fin k) := fun _ => 1
  refine ⟨productModel σ τ, by simpa using h.product (trivialApproximation F hk), ?_⟩
  exact fun g hg => fixCount_productModel_le_left σ τ g hg (by norm_num)

theorem fixCount_symm {V : Type*} [Fintype V] [DecidableEq V] (p : Equiv.Perm V) :
    fixCount p.symm = fixCount p := by
  unfold fixCount
  congr 1
  ext x
  simp [p.symm_apply_eq, eq_comm]

theorem exists_label_models {α : Type*} {G : α → Type*} [∀ x, Group (G x)]
    (S : Finset α) (hs : ∀ x ∈ S, B0062.Statements.IsSofic (G x))
    (F : ∀ x, Finset (G x)) (hε : 0 < ε) (d : ℕ) (hd : 0 < d) :
    ∃ (m : ℕ) (σ : ∀ x, G x → Equiv.Perm (Fin m)), 0 < m ∧ d ∣ m ∧
      (∀ x, IsApproximation (F x) ε (σ x)) ∧ ∀ x ∈ S, ∀ g ∈ F x, g ≠ 1 →
        2 * fixCount (σ x g).symm ≤ m := by
  classical
  have aux (x) (hx : x ∈ S) :
      ∃ (n : ℕ) (τ : G x → Equiv.Perm (Fin n)), IsApproximation (F x) ε τ ∧
        ∀ g ∈ F x, g ≠ 1 → (fixCount (τ g) : ℝ) ≤ 1 / 2 * n := by
    obtain ⟨n, τ, hn, h1, hm, hf⟩ := hs x hx (F x) (min ε (1 / 2)) (by positivity)
    refine ⟨n, τ, ⟨hn, h1, fun g hg k hk => ?_⟩, fun g hg he => ?_⟩
    · exact (hm g hg k hk).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    · exact (hf g hg he).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  choose n τ ht hf using fun x : S => aux x x.property
  let m := d * ∏ x : S, n x
  have hm : 0 < m := Nat.mul_pos hd (Finset.prod_pos fun i _ => (ht i).1)
  have ex (x : α) : ∃ σ : G x → Equiv.Perm (Fin m), IsApproximation (F x) ε σ ∧
      (x ∈ S → ∀ g ∈ F x, g ≠ 1 → 2 * fixCount (σ g).symm ≤ m) := by
    by_cases hx : x ∈ S
    · let i : S := ⟨x, hx⟩
      have hi : n i ∣ m := dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) d
      obtain ⟨σ, hσ, he⟩ := exists_multiple_approximation (ht i) hi hm
      refine ⟨σ, hσ, fun _ g hg hg' => ?_⟩
      rw [fixCount_symm]
      have h := he g (hf i g hg hg')
      have h' : (2 : ℝ) * fixCount (σ g) ≤ m := by linarith
      exact_mod_cast h'
    · refine ⟨fun _ => 1, ⟨hm, rfl, fun _ _ _ _ => ?_⟩, fun h => (hx h).elim⟩
      simp only [one_mul, hammingDist_self, Nat.cast_zero]
      positivity
  choose σ hσ hh using ex
  exact ⟨m, σ, hm, dvd_mul_right _ _, hσ, hh⟩

end

end B0190
