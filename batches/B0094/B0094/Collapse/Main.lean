module

public import B0094.Collapse.Levels

@[expose] public section

namespace B0094
open B0053

variable {t N : ℕ}

theorem rounds_one_vanish {k : ℕ} (hk : 4 ≤ k) (ht : 1 ≤ t) (G : CycleUnion N) :
    Vanishes (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 1) := by
  intro U0 s0 hs0
  have hlayer : ∀ ℓ : ℕ, ∀ a : Fin (t + 1), a.val = ℓ → ∀ v x,
      representative t G a v = some x →
      Forces (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 1)
        (baseVar t G x) true := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro a ha v x hx
      obtain rfl : a = 0 := Fin.ext (by simpa using ha)
      exact level_zero hk v x hx
    | succ ℓ ih =>
      intro a ha v x hx
      have hℓ : ℓ < t := by have := a.isLt; omega
      have ha' : a = (⟨ℓ, hℓ⟩ : Fin t).succ := Fin.ext (by simp [ha])
      subst ha'
      exact level_step hk ⟨ℓ, hℓ⟩ (fun v' x' hx' => ih _ (by simp) v' x' hx') v x hx
  let i : Fin t := ⟨t - 1, by omega⟩
  have hi : ∀ v x, representative t G i.castSucc v = some x →
      Forces (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 1)
        (baseVar t G x) true :=
    fun v x hx => hlayer (t - 1) _ (by simp [i]) v x hx
  have hT := rounds_consistent (extend (formula t G) (andFormula (k - 3) t G)) k 1
  have hnil := hT.1 ∅ U0 (Finset.empty_subset U0) s0 hs0
  have hc : (tops (k - 3) G i).card ≤ k := (card_tops_le _ G i).trans (by omega)
  obtain ⟨α, hα, -⟩ := exists_extension hT.2 (Finset.empty_subset _) hc hnil
  obtain ⟨r, -, -, S, hw, hcop⟩ := conditioned_solution hk i hi (Finset.Subset.refl _) hc hα
  have hb := balance hw i (Or.inr hcop) (root G)
  have hlast : i.succ = Fin.last t := Fin.ext (by simp [i]; omega)
  rw [hlast] at hb
  have hu := litMoment_unit hw (l := (.flag (Fin.last t) (root G), false))
    (unit_mem_blocks (C := .clause [(.flag (Fin.last t) (root G), false)])
      (by simp [unitConstraints]))
  have h0 : baseMoment (pullSystem (baseEmb t G)
      (condition r (tops (k - 3) G i) (restrict (Finset.Subset.refl _) α)))
      (.flag (Fin.last t) (root G)) = 0 := by
    simp only [litMoment] at hu
    simp at hu
    omega
  rw [h0] at hb
  simp at hb

end B0094
