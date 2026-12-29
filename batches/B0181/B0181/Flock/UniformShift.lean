module

public import B0181.Flock.ExchangeCoefficient
public import B0178.Valuation.Translation

@[expose] public section

open B0178

namespace B0181

variable {α K : Type} [Fintype α] [DecidableEq α] [Field K]
  {V : (α → ℤ) → Submodule K (α → K)} {r : ℕ} {a b : α → ℤ} {B : Finset α}

theorem bijective_restrictTo_shift (hV : IsFlock K r V)
    (hB : Function.Bijective (restrictTo (V a) ↑B)) (m : ℤ) :
    Function.Bijective (restrictTo (V (a + fun _ => m)) ↑B) := by
  refine (bijective_iff_forall_le hV _ B).mpr ⟨⟨a, hB⟩, ?_⟩
  rintro C ⟨c, hc⟩
  have he := ((bijective_iff_forall_le hV _ _).mp hB).2 C ⟨c, hc⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const,
    card_eq_of_bijective hV hc, card_eq_of_bijective hV hB]
  linarith

omit [Fintype α] [DecidableEq α] in
theorem mem_shift_iff (σ : K ≃+* K)
    (hσ : ∀ a w, w ∈ V a ↔ σ ∘ w ∈ V (a + 1)) (a : α → ℤ) (w : α → K) (m : ℤ) :
    w ∈ V a ↔ (σ ^ m) ∘ w ∈ V (a + fun _ => m) := by
  induction m using Int.induction_on with
  | zero =>
    rw [zpow_zero, show (fun _ : α => (0 : ℤ)) = 0 from rfl, add_zero]
    rfl
  | succ n ih =>
    refine ih.trans ((hσ _ _).trans ?_)
    rw [add_assoc, show (σ ^ ((n : ℤ) + 1)) = σ * σ ^ (n : ℤ) by
      rw [add_comm, zpow_one_add]]
    rfl
  | pred n ih =>
    refine ih.trans ?_
    rw [hσ (a + fun _ => -(n : ℤ) - 1) ((σ ^ (-(n : ℤ) - 1)) ∘ w)]
    have he : σ ∘ ((σ ^ (-(n : ℤ) - 1)) ∘ w) = (σ ^ (-(n : ℤ))) ∘ w := by
      funext i
      simp only [Function.comp_apply, ← RingAut.mul_apply, ← zpow_one_add]
      rw [show 1 + (-(n : ℤ) - 1) = -(n : ℤ) by ring]
    have ha : (a + fun _ => -(n : ℤ) - 1) + 1 = a + fun _ => -(n : ℤ) := by
      funext i
      simp
      omega
    rw [he, ha]

theorem normalizedRow_shift (hV : IsFlock K r V) (σ : K ≃+* K)
    (hσ : ∀ a w, w ∈ V a ↔ σ ∘ w ∈ V (a + 1))
    (hB : Function.Bijective (restrictTo (V a) ↑B)) (i : α) (m : ℤ) :
    normalizedRow (bijective_restrictTo_shift hV hB m) i = (σ ^ m) ∘ normalizedRow hB i := by
  symm
  apply normalizedRow_unique _ _ ((mem_shift_iff σ hσ a _ m).mp (normalizedRow_mem hB i))
  intro j hj
  rw [Function.comp_apply, normalizedRow_apply hB i hj]
  split <;> simp

theorem normalizedRow_eq_zpow (hV : IsFlock K r V) (σ : K ≃+* K)
    (hσ : ∀ a w, w ∈ V a ↔ σ ∘ w ∈ V (a + 1))
    (ha : Function.Bijective (restrictTo (V a) ↑B))
    (hb : Function.Bijective (restrictTo (V b) ↑B)) {i j : α}
    (h : a j - a i = b j - b i) :
    normalizedRow hb i j = (σ ^ (b i - a i)) (normalizedRow ha i j) := by
  have he := normalizedRow_eq_of_eq hV hb (bijective_restrictTo_shift hV ha (b i - a i))
    (i := i) (j := j) (by simp) (by simp only [Pi.add_apply]; omega)
  rwa [normalizedRow_shift hV σ hσ, Function.comp_apply] at he

theorem exists_initialBases_exchange {R : Type} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {M : Matroid α} {ν : Finset α → R}
    (hν : IsMatroidValuation M ν) (hB : M.IsBase ↑B) {j : α} (hj : j ∉ B) :
    ∃ a : α → R, B ∈ initialBases M ν a ∧
      ∀ i ∈ B, M.IsBase ↑(insert j (B.erase i)) → insert j (B.erase i) ∈ initialBases M ν a := by
  let d := fun i => -ν (insert j (B.erase i))
  obtain ⟨a, ha, he⟩ := exists_initialBases_of_bounds hν hB d (fun _ => 0)
  exact ⟨a, ha, fun i hi h => he j hj (by simp [d]) i hi h (by simp [d])⟩

end B0181
