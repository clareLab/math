module

public import B0181.Valuation.Relations
public import B0181.Flock.Dilation

@[expose] public section

open B0178

namespace B0181

open scoped Classical

variable {α K : Type} [DecidableEq α] [Field K]
  {M : Matroid α} {ν μ : Finset α → ℤ} {σ : K ≃+* K} {c : Finset α → α → α → K}

theorem exchangeCoefficient_perturbation {a b d : α → ℤ} {q : ℤ}
    (hs : initialBases M (fun B => q * ν B + μ B) a ⊆ initialBases M ν b)
    (hd : ∀ B ∈ initialBases M ν b, ∀ i ∈ B, ∀ j ∉ B, insert j (B.erase i) ∈ initialBases M ν b →
      exchangeDifference μ B i j = d j - d i)
    {B : Finset α} (hb : B ∈ initialBases M (fun B => q * ν B + μ B) a)
    {i : α} (hi : i ∈ B) (j : α) :
    let w := fun k => a k - q * b k - d k
    exchangeCoefficient (initialBases M (fun B => q * ν B + μ B) a) c B i j =
      (if w j = w i then exchangeCoefficient (initialBases M ν b) c B i j else 0) ∧
      (exchangeCoefficient (initialBases M ν b) c B i j ≠ 0 → w j ≤ w i) := by
  dsimp only
  by_cases hj : j ∈ B
  · by_cases he : j = i <;> simp [exchangeCoefficient, hj, he, hi]
  by_cases h : insert j (B.erase i) ∈ initialBases M ν b
  · have he := ((mem_initialBases_iff_of_mem (hs hb)).mp h).2
    rw [sum_insert_erase_of_mem b hi hj] at he
    have hq : q * ν (insert j (B.erase i)) - q * ν B = q * b j - q * b i := by
      rw [← mul_sub, ← mul_sub, show ν (insert j (B.erase i)) - ν B = b j - b i by omega]
    have hm := hd B (hs hb) i hi j hj h
    unfold exchangeDifference at hm
    have hl := exchange_cost_le hb hi hj h.1
    have h₁ : a j - q * b j - d j ≤ a i - q * b i - d i := by omega
    have h₂ : insert j (B.erase i) ∈ initialBases M (fun B => q * ν B + μ B) a ↔
        a j - q * b j - d j = a i - q * b i - d i := by
      rw [mem_initialBases_iff_of_mem hb, and_iff_right h.1, sum_insert_erase_of_mem _ hi hj]
      omega
    simp [exchangeCoefficient, hj, h₂, h, h₁]
  have hn := mt (@hs _) h
  simp [exchangeCoefficient, hj, h, hn]

theorem satisfiesExchangeEquations_add_period {q : ℤ} (hq : σ ^ q = 1)
    {T : Set (Finset α)} (h : SatisfiesExchangeEquations T μ σ c) :
    SatisfiesExchangeEquations T (fun B => q * ν B + μ B) σ c := by
  have he (B : Finset α) (i j : α) :
      σ ^ exchangeDifference (fun B => q * ν B + μ B) B i j =
        σ ^ exchangeDifference μ B i j := by
    have hw : exchangeDifference (fun B => q * ν B + μ B) B i j =
        q * exchangeDifference ν B i j + exchangeDifference μ B i j := by
      simp only [exchangeDifference, mul_sub]
      abel
    rw [hw, zpow_add, zpow_mul, hq, one_zpow, one_mul]
  simpa only [SatisfiesExchangeEquations, he] using h

theorem exists_matrixCriterion_of_relations [Fintype α] [Finite K]
    (hν : IsMatroidValuation M ν) (hμ : μ ∈ relationModule (basisRelations M ν))
    (h : ∀ T ∈ Set.range (initialBases M ν), SatisfiesExchangeEquations T μ σ c) :
    ∃ ρ : Finset α → ℤ, IsMatroidValuation M ρ ∧ SatisfiesMatrixCriterion M ρ σ c := by
  obtain ⟨l, hl⟩ := (Set.finite_range (fun x : Finset α × Finset α => μ x.2 - μ x.1)).bddAbove
  let m := max l 1
  have hm : 0 < m := by unfold m; omega
  have hμ' (B C : Finset α) : μ C - μ B ≤ m :=
    (hl (Set.mem_range_self (f := fun x : Finset α × Finset α => μ x.2 - μ x.1)
      (B, C))).trans (le_max_left _ _)
  have : Finite (K ≃+* K) := Finite.of_injective (fun f : K ≃+* K => (f : K → K))
    (fun _ _ h => RingEquiv.ext (congrFun h))
  let t := (Fintype.card α + 2 : ℤ) * m
  have ht : 2 * m ≤ t := mul_le_mul_of_nonneg_right (by omega) hm.le
  let q := (orderOf σ : ℤ) * t
  have hs : σ ^ q = 1 := by
    rw [show q = (orderOf σ : ℤ) * t from rfl, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
      one_zpow]
  have hq : t ≤ q := by
    have hpos := orderOf_pos σ
    exact le_mul_of_one_le_left (by omega) (by omega)
  have hq' : (Fintype.card α + 1 : ℤ) * m ≤ q :=
    le_trans (mul_le_mul_of_nonneg_right (by omega : (Fintype.card α + 1 : ℤ) ≤
      Fintype.card α + 2) hm.le) hq
  refine ⟨_, IsMatroidValuation.perturb hν hμ hm (ht.trans hq) hμ', ?_⟩
  rw [satisfiesMatrixCriterion_iff, satisfiesMatrixEquations_iff_exchange]
  rintro T ⟨a, rfl⟩
  obtain ⟨b, hb⟩ := exists_initialBases_subset hν hm hq' hμ' a
  obtain ⟨d, hd⟩ := hμ.2 _ ⟨b, rfl⟩
  apply satisfiesExchangeEquations_add_period hs
  exact (h _ ⟨b, rfl⟩).restrict (fun k => a k - q * b k - d k) hb
    (fun _ hB _ hi j => exchangeCoefficient_perturbation hb hd hB hi j)

end B0181
