module

public import B0181.Flock.Transversal
public import B0181.Valuation.LineExchange

@[expose] public section

open B0178

namespace B0181

open GatePoint

variable {K : Type} [Field K] {σ : K ≃+* K}

theorem mul_of_transversal {a b : ℤ} {A B C D u x y z : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hu : u ≠ 0) (hx : x ≠ 0)
    (hu' : (σ ^ (-a)) u * A = -C) (hx' : (σ ^ (-b)) x * B = -C)
    (hy' : (σ ^ (-a)) y * A = -D) (hz' : (σ ^ (-b)) z * B = -D) :
    z / u = x / u * (σ ^ (b - a)) (y / u) := by
  have he : (σ ^ (-b)) (z / x) = (σ ^ (-a)) (y / u) := by
    rw [map_div₀, map_div₀, ← mul_div_mul_right _ _ hB, ← mul_div_mul_right
      ((σ ^ (-a)) y) _ hA, hu', hx', hy', hz']
  have h : z / x = (σ ^ (b - a)) (y / u) := by
    apply (σ ^ (-b)).injective
    rw [he, ← RingAut.mul_apply, ← zpow_add, show -b + (b - a) = -a by omega]
  rw [← h]
  field_simp

variable {Λ A M : Type} [Finite Λ] [Finite A] [Finite M] [Fintype (GatePoint Λ A M)]
  [DecidableEq (GatePoint Λ A M)] {S : GateSystem Λ A M} {hS : S.IsAdmissible}
  {V : (GatePoint Λ A M → ℤ) → Submodule K (GatePoint Λ A M → K)} {r : ℕ}

local notation "P" => GatePoint Λ A M

omit [Fintype P] [DecidableEq P] in
theorem GateSystem.not_indep_triple {a b c : P} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {ℓ : Set P} (hl : ℓ ∈ S.lines) (ha : a ∈ ℓ) (hb : b ∈ ℓ) (hc : c ∈ ℓ) :
    ¬ (S.matroid hS).Indep {a, b, c} := by
  intro hi
  have hcard : ({a, b, c} : Set P).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨_, _, _, hab, hac, hbc, rfl⟩
  rcases matroidOfLines_indep.mp hi with h | h
  · omega
  · exact h.2 ℓ hl (by simp [Set.insert_subset_iff, ha, hb, hc])

theorem GateSystem.slope_product (hV : IsFlock K r V)
    (hM : ∀ B : Set P, (S.matroid hS).IsBase B ↔
      ∃ a, Function.Bijective (restrictTo (V a) B))
    (hσ : ∀ a w, w ∈ V a ↔ σ ∘ w ∈ V (a + 1))
    {d : P} (hd : ¬ IsLinePoint d)
    (ν : Finset P → ℤ) (he : ν = flockValuation V r)
    {f : Λ → K} (hf : ∀ x, IsFlockSlope V σ zero infinity (name x) (lineDifference ν d x)
      (ν {name x, d, infinity} - ν {d, zero, infinity}) (f x)) (g : M) :
    f (S.product g) / f S.one = f (S.factor₁ g) / f S.one *
      (σ ^ (lineDifference ν d S.one - lineDifference ν d (S.factor₁ g)))
        (f (S.factor₂ g) / f S.one) := by
  let m : Fin 5 → P := multiplication g
  let s := fun i => ν {m i, m 0, infinity} - ν {m i, zero, infinity}
  let t := fun j => ν {m j, m 0, zero} - ν {m j, zero, infinity}
  let l := fun i => ν {m i, zero, infinity} - ν {m 0, zero, infinity}
  have hν : IsMatroidValuation (S.matroid hS) ν :=
    he.symm ▸ isMatroidValuation_flockValuation hV hM
  have hl (k : Fin 6) : S.multiplicationLines g k ∈ S.lines := .inr (.inr ⟨g, k, rfl⟩)
  have ho : ¬ IsLinePoint (m 0) := fun h => h
  have hu (i : Fin 5) (hi : i = 1 ∨ i = 2) :
      ∃ x : K, IsFlockSlope V σ (m 0) zero (m i) (s i) (l i) x := by
    apply exists_isFlockSlope hV hM hσ _ (by simp [m])
    rcases hi with rfl | rfl <;>
      apply not_indep_triple (by simp [m]) (by simp [m]) (by simp [m]) (hl 0) <;>
      simp [m, multiplicationLines, mem_multiplicationLine, multiplicationEnd,
        multiplicationIndices]
  have hv (j : Fin 5) (hj : j = 3 ∨ j = 4) :
      ∃ y : K, IsFlockSlope V σ (m 0) infinity (m j) (t j) (l j) y := by
    apply exists_isFlockSlope hV hM hσ _ (by simp [m])
    rcases hj with rfl | rfl <;>
      apply not_indep_triple (by simp [m]) (by simp [m]) (by simp [m]) (hl 1) <;>
      simp [m, multiplicationLines, mem_multiplicationLine, multiplicationEnd,
        multiplicationIndices]
  obtain ⟨a, ha⟩ := hu 1 (.inl rfl)
  obtain ⟨b, hb⟩ := hu 2 (.inr rfl)
  obtain ⟨c, hc⟩ := hv 3 (.inl rfl)
  obtain ⟨e, he'⟩ := hv 4 (.inr rfl)
  have cross {i j : Fin 5} {x y : K}
      (hX : IsFlockSlope V σ (m 0) zero (m i) (s i) (l i) x)
      (hY : IsFlockSlope V σ (m 0) infinity (m j) (t j) (l j) y)
      (k : Fin 6) (p : Λ) (hi : i = 1 ∨ i = 2) (hj : j = 3 ∨ j = 4)
      (hi' : i ∈ multiplicationIndices k) (hj' : j ∈ multiplicationIndices k)
      (hk : 0 ∉ multiplicationIndices k) (hp : name p = multiplicationEnd (A := A) (M := M)
        S.one (S.factor₁ g) (S.factor₂ g) (S.product g) k) :
      (σ ^ (-s i)) (f p) * x = -y ∧ lineDifference ν d p = t j - s i := by
    have H := lineDifference_multiplication hν g i j k p hi hj hi' hj' hk hp
    have hw : lineDifference ν d p = t j - s i := (lineDifference_eq hν hd ho p).trans H
    have hP := hf p
    rw [hw, nameCost_eq hν hd ho p] at hP
    have hi0 : i ≠ 0 := by omega
    have hj0 : j ≠ 0 := by omega
    have hij : i ≠ j := by omega
    refine ⟨?_, hw⟩
    refine slope_transversal hV hM (by simp [m]) (by simp [m]) (by simp)
      (by simp [m, hi0]) (by simp [m]) (by simp [m])
      (by simp [m, hj0]) (by simp) (by simp) (by simp [m]) (by simp) (by simp)
      (by simp [m, hij]) (by simp [m]) (by simp)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ν he rfl rfl H hX hY hP
    · exact isBase_of_not_isLinePoint hS ho trivial trivial (by simp)
    · exact isBase_of_not_isLinePoint hS (fun h => h) trivial trivial (by simp)
    · exact isBase_of_not_isLinePoint hS (fun h => h) trivial trivial (by simp)
    · exact not_isBase_of_mem hS ho (ℓ := commonLine) (.inl rfl) trivial trivial trivial
    · rw [Set.insert_comm, Set.pair_comm, Set.insert_comm]
      rcases hi with rfl | rfl <;> apply isBase_of_notMem hS ho (hl 0) <;>
        simp [m, multiplicationLines, mem_multiplicationLine, multiplicationEnd,
          multiplicationIndices]
    · rw [Set.insert_comm]
      exact isBase_of_not_isLinePoint hS ho trivial trivial (by simp)
    · rcases hj with rfl | rfl <;> apply not_isBase_of_mem hS ho (hl 1) <;>
        simp [m, multiplicationLines, mem_multiplicationLine, multiplicationEnd,
          multiplicationIndices]
    · rw [Set.insert_comm, Set.pair_comm, Set.insert_comm]
      rcases hj with rfl | rfl <;> apply isBase_of_notMem hS ho (hl 1) <;>
        simp [m, multiplicationLines, mem_multiplicationLine, multiplicationEnd,
          multiplicationIndices]
    · rw [Set.insert_comm]
      exact isBase_of_not_isLinePoint hS ho trivial trivial (by simp)
    · rcases hi with rfl | rfl <;> apply not_isBase_of_mem hS ho (hl 0) <;>
        simp [m, multiplicationLines, mem_multiplicationLine, multiplicationEnd,
          multiplicationIndices]
    · apply not_isBase_of_mem hS ho (hl k)
      · exact mem_multiplicationLine.mpr (.inr ⟨i, hi', rfl⟩)
      · exact mem_multiplicationLine.mpr (.inr ⟨j, hj', rfl⟩)
      · exact mem_multiplicationLine.mpr (.inl hp)
  have h1 := cross ha hc 2 S.one (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  have hx := cross hb hc 3 (S.factor₁ g) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl
  have hy := cross ha he' 4 (S.factor₂ g) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl
  have hz := cross hb he' 5 (S.product g) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl
  rw [h1.2, hx.2, show t 3 - s 1 - (t 3 - s 2) = s 2 - s 1 by abel]
  exact mul_of_transversal ha.1 hb.1 (hf _).1 (hf _).1 h1.1 hx.1 hy.1 hz.1

end B0181
