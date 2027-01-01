module

public import B0198.RamifiedCharacters.Algebra.SignChanges

public section

namespace B0198.RamifiedCharacters

theorem pow_smul_zero_of_le {V : Type} [AddCommGroup V] {v : V} {n m : ℕ}
    (h : n ≤ m) (hv : (2 ^ n : ℕ) • v = 0) : (2 ^ m : ℕ) • v = 0 := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_smul, hv, smul_zero]

theorem mixed_differences : Statements.MixedDifferences := by
  intro I _ G V _ _ _ _ _ ρ E T j s l c hk hs hcont hc he
  let D := fun (t : Finset I) (g : G) (a : List I) =>
    alternatingSum (twist a (fun u => c u g)) t
  suffices ∀ r ≤ j, ∀ t ⊆ s, r ≤ t.card → ∀ g a, (2 ^ (j-r) : ℕ) • D t g a = 0 by
    intro g t ht
    simpa only [D, twist, show j - min t.card j = j - t.card by omega] using
      this (min t.card j) (min_le_right _ _) t ht (min_le_left _ _) g []
  intro r
  induction r with
  | zero => exact fun _ _ _ _ _ _ => hk _
  | succ r ih =>
    intro hr t ht hrt
    let n := j - (r+1)
    have hnj : j-r = n+1 := by unfold n; omega
    have prev (u : Finset I) (hu : u ⊆ s) (hru : r ≤ u.card) (g : G) (a : List I) :
        (2 : ℕ) • (2 ^ n : ℕ) • D u g a = 0 := by
      rw [← mul_smul, ← pow_succ', ← hnj]
      exact ih (by omega) u hu hru g a
    let z := fun g => (2 ^ n : ℕ) • D t g []
    have hz (g : G) : (2 : ℕ) • z g = 0 := prev t ht (by omega) g []
    have eq (g : G) (a : List I) : (2 ^ n : ℕ) • D t g a = z g := by
      induction a with
      | nil => rfl
      | cons i a h =>
        by_cases hi : i ∈ t
        · have e := alternating_change (fun u => c u g) a (Finset.notMem_erase i t)
          rw [Finset.insert_erase hi] at e
          have p := prev (t.erase i) ((Finset.erase_subset _ _).trans ht)
            (by have := Finset.card_erase_add_one hi; omega) g a
          change D t g (i :: a) = (2 : ℕ) • D (t.erase i) g a - D t g a at e
          rw [e, smul_sub, smul_comm, p, h, zero_sub]
          have b := hz g
          rw [two_smul] at b
          exact neg_eq_of_add_eq_zero_right b
        · unfold D at h ⊢
          rw [alternating_unchanged _ _ hi, h]
    have zc : Continuous z := by
      have hh : Continuous (fun g => D t g []) := by
        simp only [D, twist, alternatingSum]
        apply continuous_finsetSum
        intro u hu
        exact (hcont u ((Finset.mem_powerset.mp hu).trans ht)).zsmul _
      exact hh.nsmul _
    have cross (g h : G) : z (g * h) = z g + ρ g (z h) := by
      have b : D t (g * h) [] = D t g [] + ρ g (D t h (l g)) := by
        simp only [D, twist, alternatingSum, map_sum, map_zsmul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro u hu
        rw [hc u ((Finset.mem_powerset.mp hu).trans ht), smul_add]
      change (2 ^ n : ℕ) • D t (g * h) [] = _
      rw [b, smul_add, ← map_nsmul, eq h]
    have vanish (g : G) (hg : g ∈ E ∪ T) : z g = 0 :=
      pow_smul_zero_of_le (show j - t.card ≤ n by unfold n; omega) (he g hg t ht)
    have zero := hs z ⟨zc, cross, hz, fun g hg => vanish g (.inr hg)⟩
      (fun g hg => vanish g (.inl hg))
    intro g a
    rw [eq, zero]
    rfl

end B0198.RamifiedCharacters
