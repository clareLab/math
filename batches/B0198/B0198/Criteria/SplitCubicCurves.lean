module

public import B0198.Criteria.SplitCubic
public import B0198.Corollaries
public import Mathlib.Tactic.NormNum.IsSquare

@[expose] public section

noncomputable section

namespace B0198.Criteria

open B0198.Twists WeierstrassCurve.Affine
open scoped Classical

section Levels

variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F L] [Algebra ℚ L] [CharZero L]
  [IsScalarTower ℚ F L] {a b : ℚ}

theorem torsionHom_eq_pow {k : ℕ} {ρ : Gal(L/ℚ)} {s : Gal(L/F)} {N : ℕ}
    (hs : ∀ x, s x = (ρ ^ N) x) :
    torsionHom L (splitCubic F a b) k s = conjugationAt L a b k ρ ^ N := by
  rw [← map_pow]
  refine AddMonoidHom.ext fun P => Subtype.ext ?_
  change galoisAction L (splitCubic F a b) s P.1 = conjugation L a b (ρ ^ N) P.1
  rw [galoisAction_eq_conjugation,
    show s.restrictScalars ℚ = ρ ^ N from AlgEquiv.ext fun x => hs x]

theorem pow_smul_mem_closure_level {n : ℕ} {ρ : Gal(L/F) → Module.End ℚ_[2] (Space n)}
    {Λ : AddSubgroup (Space n)} {k : ℕ} {π : Λ →+ torsion L (splitCubic F a b) (k + 2)}
    (h : IsReduction ρ Λ (torsionAction L (splitCubic F a b) (k + 2)) π (k + 2))
    {M : Space n ≃ₗ[ℚ_[2]] Space n} (hM : (Λ : Set (Space n)) = M '' integralPoints n)
    {Q₀ Q₁ T₀ T₁ : geometricPoints L (splitCubic F a b)} (h2Q₀ : 2 • Q₀ = T₀)
    (h2Q₁ : 2 • Q₁ = T₁) (h2T₀ : 2 • T₀ = 0) (h2T₁ : 2 • T₁ = 0)
    (hspan : ∀ P : geometricPoints L (splitCubic F a b), 2 • P = 0 →
      ∃ α β : ℕ, P = α • T₀ + β • T₁)
    {τ υ : Gal(L/ℚ)} (hτ₀ : conjugation L a b τ Q₀ = Q₀ + T₁)
    (hτ₁ : conjugation L a b τ Q₁ = Q₁) (hυ₀ : conjugation L a b υ Q₀ = Q₀)
    (hυ₁ : conjugation L a b υ Q₁ = Q₁ + T₀) {σ σ' : Gal(L/F)} {v u w u' : ℕ}
    (hu : Odd u) (hu' : Odd u') (hσ : ∀ x, σ x = (τ ^ (2 ^ v * u)) x)
    (hσ' : ∀ x, σ' x = (υ ^ (2 ^ w * u')) x)
    (f : AddMonoid.End (torsion L (splitCubic F a b) (k + 2))) :
    2 ^ (v + w + 2) • f ∈
      AddSubgroup.closure (Set.range (torsionHom L (splitCubic F a b) (k + 2))) := by
  have mem4 : ∀ P : geometricPoints L (splitCubic F a b), 2 • 2 • P = 0 →
      P ∈ torsion L (splitCubic F a b) (k + 2) := fun P hP => by
    change 2 ^ (k + 2) • P = 0
    rw [pow_succ, pow_succ, mul_smul, mul_smul, hP, smul_zero]
  have mem2 : ∀ P : geometricPoints L (splitCubic F a b), 2 • P = 0 →
      P ∈ torsion L (splitCubic F a b) (k + 2) := fun P hP => mem4 P (by rw [hP, smul_zero])
  have hQ₀m := mem4 Q₀ (by rw [h2Q₀, h2T₀])
  have hQ₁m := mem4 Q₁ (by rw [h2Q₁, h2T₁])
  have hk : 2 ≤ k + 1 + 1 := by omega
  have e2 : k + 1 + 1 - 2 = k := by omega
  obtain ⟨x₀, hx₀⟩ := exists_eq_pow_smul (k := k + 1) h hk ⟨Q₀, hQ₀m⟩
    (Subtype.ext (by
      rw [AddSubgroup.coe_nsmul, pow_two, mul_smul]
      change 2 • 2 • Q₀ = 0
      rw [h2Q₀, h2T₀]))
  obtain ⟨x₁, hx₁⟩ := exists_eq_pow_smul (k := k + 1) h hk ⟨Q₁, hQ₁m⟩
    (Subtype.ext (by
      rw [AddSubgroup.coe_nsmul, pow_two, mul_smul]
      change 2 • 2 • Q₁ = 0
      rw [h2Q₁, h2T₁]))
  rw [e2] at hx₀ hx₁
  have hD1 : ∀ x : torsion L (splitCubic F a b) (k + 2), 2 ^ (k + 1) • x = 0 →
      ∃ y, x = 2 • y := fun x hx => exists_eq_two_smul (k := k + 1) h x hx
  have hD2 : ∀ g : AddMonoid.End (torsion L (splitCubic F a b) (k + 2)),
      (∀ x, 2 ^ (k + 1) • g x = 0) → ∃ g', g = 2 • g' :=
    fun g hg => exists_eq_two_nsmul (k := k + 1) h hM g hg
  have hD3 : ∀ x : torsion L (splitCubic F a b) (k + 2), 2 ^ (k + 1 + 1) • x = 0 :=
    fun x => Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact x.2)
  have hT₀x : 2 ^ (k + 1) • x₀ = ⟨T₀, mem2 T₀ h2T₀⟩ := Subtype.ext (by
    rw [AddSubgroup.coe_nsmul, pow_succ', mul_smul, ← AddSubgroup.coe_nsmul, ← hx₀]
    exact h2Q₀)
  have hT₁x : 2 ^ (k + 1) • x₁ = ⟨T₁, mem2 T₁ h2T₁⟩ := Subtype.ext (by
    rw [AddSubgroup.coe_nsmul, pow_succ', mul_smul, ← AddSubgroup.coe_nsmul, ← hx₁]
    exact h2Q₁)
  have hD4 : ∀ x : torsion L (splitCubic F a b) (k + 2), ∃ α β : ℕ,
      2 ^ (k + 1) • x = α • (2 ^ (k + 1) • x₀) + β • (2 ^ (k + 1) • x₁) := by
    intro x
    obtain ⟨α, β, hαβ⟩ := hspan (2 ^ (k + 1) • x.1) (by
      rw [smul_smul, ← pow_succ']
      exact x.2)
    refine ⟨α, β, Subtype.ext ?_⟩
    rw [hT₀x, hT₁x, AddSubgroup.coe_add, AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul,
      AddSubgroup.coe_nsmul]
    exact hαβ
  have hfix : ∀ (ρ : Gal(L/ℚ)) (x : torsion L (splitCubic F a b) (k + 2)),
      conjugationAt L a b (k + 2) ρ (2 ^ (k + 1) • x) = 2 ^ (k + 1) • x := by
    intro ρ x
    refine Subtype.ext ?_
    rw [conjugationAt_apply]
    refine conjugation_fix ρ _ ?_
    rw [AddSubgroup.coe_nsmul, smul_smul, ← pow_succ']
    exact x.2
  have key : ∀ (ρ : Gal(L/ℚ)) (s : Gal(L/F)) (v u : ℕ), Odd u →
      (∀ x, s x = (ρ ^ (2 ^ v * u)) x) →
      ((conjugationAt L a b (k + 2) ρ (2 ^ k • x₀) - 2 ^ k • x₀ = 2 ^ (k + 1) • x₁ ∧
          conjugationAt L a b (k + 2) ρ (2 ^ k • x₁) - 2 ^ k • x₁ = 0) ∨
        (conjugationAt L a b (k + 2) ρ (2 ^ k • x₀) - 2 ^ k • x₀ = 0 ∧
          conjugationAt L a b (k + 2) ρ (2 ^ k • x₁) - 2 ^ k • x₁ = 2 ^ (k + 1) • x₀)) →
      ∃ B : AddMonoid.End (torsion L (splitCubic F a b) (k + 2)),
        torsionHom L (splitCubic F a b) (k + 2) s - 1 = 2 ^ (v + 1) • B ∧
        2 ^ (k + 1) • B x₀ =
          conjugationAt L a b (k + 2) ρ (2 ^ k • x₀) - 2 ^ k • x₀ ∧
        2 ^ (k + 1) • B x₁ =
          conjugationAt L a b (k + 2) ρ (2 ^ k • x₁) - 2 ^ k • x₁ := by
    intro ρ s v u hu hs hcase
    obtain ⟨A, hA⟩ := hD2 (conjugationAt L a b (k + 2) ρ - 1) fun x => by
      change 2 ^ (k + 1) • (conjugationAt L a b (k + 2) ρ x - x) = 0
      rw [smul_sub, ← map_nsmul, hfix ρ x, sub_self]
    have hAx : ∀ x, 2 ^ (k + 1) • A x =
        conjugationAt L a b (k + 2) ρ (2 ^ k • x) - 2 ^ k • x := by
      intro x
      have e : conjugationAt L a b (k + 2) ρ x - x = 2 • A x :=
        congrArg (fun g : AddMonoid.End _ => g x) hA
      rw [pow_succ, mul_smul, ← e, smul_sub, map_nsmul]
    have hAA : ∀ x, 2 ^ (k + 1) • (A * A) x = 0 := by
      rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact pow_smul_mul_self_lower hD1 hD3 hD4 (by rw [hAx, h0]) (by rw [hAx, h1])
      · exact pow_smul_mul_self_upper hD1 hD3 hD4 (by rw [hAx, h0]) (by rw [hAx, h1])
    obtain ⟨t, ht⟩ := hD2 (A * A) hAA
    have ht' : A * A = 2 * t := by rw [ht, two_nsmul, two_mul]
    obtain ⟨B, d, hB, hd⟩ := pow_two_pow_mul_of_sq ht' hu v
    have hR : conjugationAt L a b (k + 2) ρ = 1 + 2 * A := by
      rw [two_mul, ← two_nsmul, ← hA]
      abel
    have hBx : ∀ x, 2 ^ (k + 1) • B x = 2 ^ (k + 1) • A x := by
      intro x
      have e : B x = A x + 2 • d x := by
        rw [hd, two_mul, two_nsmul]
        rfl
      have h0 : 2 ^ (k + 1 + 1) • d x = 0 := by rw [← map_nsmul, hD3, map_zero]
      rw [e, smul_add, smul_smul, ← pow_succ, h0, add_zero]
    refine ⟨B, ?_, by rw [hBx, hAx], by rw [hBx, hAx]⟩
    rw [torsionHom_eq_pow hs, hR, hB, add_sub_cancel_left, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  have hτ₀' : conjugationAt L a b (k + 2) τ (2 ^ k • x₀) - 2 ^ k • x₀ = 2 ^ (k + 1) • x₁ := by
    rw [← hx₀, hT₁x]
    refine Subtype.ext ?_
    rw [AddSubgroup.coe_sub, conjugationAt_apply]
    change conjugation L a b τ Q₀ - Q₀ = T₁
    rw [hτ₀, add_sub_cancel_left]
  have hτ₁' : conjugationAt L a b (k + 2) τ (2 ^ k • x₁) - 2 ^ k • x₁ = 0 := by
    rw [← hx₁]
    refine Subtype.ext ?_
    rw [AddSubgroup.coe_sub, conjugationAt_apply]
    change conjugation L a b τ Q₁ - Q₁ = 0
    rw [hτ₁, sub_self]
  have hυ₀' : conjugationAt L a b (k + 2) υ (2 ^ k • x₀) - 2 ^ k • x₀ = 0 := by
    rw [← hx₀]
    refine Subtype.ext ?_
    rw [AddSubgroup.coe_sub, conjugationAt_apply]
    change conjugation L a b υ Q₀ - Q₀ = 0
    rw [hυ₀, sub_self]
  have hυ₁' : conjugationAt L a b (k + 2) υ (2 ^ k • x₁) - 2 ^ k • x₁ = 2 ^ (k + 1) • x₀ := by
    rw [← hx₁, hT₀x]
    refine Subtype.ext ?_
    rw [AddSubgroup.coe_sub, conjugationAt_apply]
    change conjugation L a b υ Q₁ - Q₁ = T₀
    rw [hυ₁, add_sub_cancel_left]
  obtain ⟨B, hB, hB₀, hB₁⟩ := key τ σ v u hu hσ (Or.inl ⟨hτ₀', hτ₁'⟩)
  obtain ⟨C, hC, hC₀, hC₁⟩ := key υ σ' w u' hu' hσ' (Or.inr ⟨hυ₀', hυ₁'⟩)
  exact pow_smul_mem_closure _ hD1 hD2 hD3 hD4 hB hC (by rw [hB₀, hτ₀'])
    (by rw [hB₁, hτ₁']) (by rw [hC₀, hυ₀']) (by rw [hC₁, hυ₁']) f

end Levels
section Family

theorem splitCubic_fullSpan {𝒜 : RealizationClass} {w : RootNumbers} (hE : LatticeTheorems 𝒜 w)
    {a b : ℚ} (hab : IndependentSquareClasses ![-1, a, b, b - a]) (F L : Type) [Field F]
    [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L] :
    (splitCubic F a b).IsElliptic ∧ HasFullSpan L (splitCubic F a b) := by
  have hd0 := ne_zero_of_independent hab
  have ha : a ≠ 0 := by simpa using hd0 1
  have hb : b ≠ 0 := by simpa using hd0 2
  have hba : b - a ≠ 0 := by simpa using hd0 3
  have hell : (splitCubic F a b).IsElliptic :=
    isElliptic_splitCubic a b ha hb fun e => hba (by rw [e, sub_self])
  refine ⟨hell, ?_⟩
  let : CharZero L := charZero_of_algebra F L
  let : Algebra ℚ L := DivisionRing.toRatAlgebra
  have : IsScalarTower ℚ F L := isScalarTower_rat
  have : IsAlgClosure ℚ L := isAlgClosure_rat (F := F)
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : IsGalois ℚ L := ⟨⟩
  obtain ⟨Q₀, Q₁, T₀, T₁, τ, υ, h2Q₀, h2Q₁, h2T₀, h2T₁, hspan, hτ₀, hτ₁, hυ₀, hυ₁⟩ :=
    exists_galois_data (F := F) (L := L) hab
  obtain ⟨N, hN, hfixN⟩ := exists_pow_fixes (F := F) τ
  obtain ⟨v, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hN.ne'
  obtain ⟨N', hN', hfixN'⟩ := exists_pow_fixes (F := F) υ
  obtain ⟨w', u', hu', rfl⟩ := Nat.exists_eq_two_pow_mul_odd hN'.ne'
  obtain ⟨A, hA, hR⟩ := hE.weierstrass F L (splitCubic F a b)
  have hT := hE.torsion F L A hA
  obtain ⟨M, hM⟩ := hT.1
  refine ⟨v + w' + 2, fun k f => ?_⟩
  rcases k with _ | _ | k
  · have h0 : 2 ^ (v + w' + 2) • f = 0 := by
      refine AddMonoidHom.ext fun P => ?_
      have hP0 : 2 ^ 0 • P.1 = 0 := P.2
      have hP : P = 0 := Subtype.ext (by rw [pow_zero, one_smul] at hP0; exact hP0)
      rw [hP, map_zero, map_zero]
    rw [h0]
    exact zero_mem _
  · have h0 : 2 ^ (v + w' + 2) • f = 0 := by
      refine AddMonoidHom.ext fun P => ?_
      have hP1 : 2 ^ 1 • (f P).1 = 0 := (f P).2
      rw [pow_one] at hP1
      have hP : 2 • f P = 0 := Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact hP1)
      rw [AddMonoidHom.nsmul_apply, show v + w' + 2 = v + w' + 1 + 1 from rfl, pow_succ, mul_smul,
        hP, smul_zero]
      rfl
    rw [h0]
    exact zero_mem _
  · obtain ⟨π, hπ⟩ := isReduction_of_realizes hR hT (k + 2)
    exact pow_smul_mem_closure_level hπ hM h2Q₀ h2Q₁ h2T₀ h2T₁ hspan hτ₀ hτ₁ hυ₀ hυ₁ hu hu'
      (fixingEquiv_apply _ hfixN) (fixingEquiv_apply _ hfixN') f

theorem splitCubicCurves (hG : B0198.Statements.GeneratingClasses) :
    SplitCubicCurves := by
  intro 𝒜 w hE a b hab F L _ _ _ _ _ U hU
  obtain ⟨hell, hfull⟩ := splitCubic_fullSpan hE hab F L
  have := hell
  exact ⟨hell, hfull, ((ellipticMinimalRank hG 𝒜 w hE F L _ U hU).1 hfull).1,
    fun A hA hR => selmerCoranks hG 𝒜 w hE F L _ U hfull hU A hA hR⟩

theorem independent_three_five : IndependentSquareClasses ![(-1 : ℚ), 3, 5, 5 - 3] := by
  intro J hJ
  have hne : (0 : Fin 4) ∈ J ∨ (1 : Fin 4) ∈ J ∨ (2 : Fin 4) ∈ J ∨ (3 : Fin 4) ∈ J := by
    obtain ⟨i, hi⟩ := hJ
    fin_cases i <;> simp_all
  have e : ∏ i ∈ J, ![(-1 : ℚ), 3, 5, 5 - 3] i =
      ∏ i, if i ∈ J then ![(-1 : ℚ), 3, 5, 5 - 3] i else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [e, Fin.prod_univ_four]
  by_cases h0 : (0 : Fin 4) ∈ J <;> by_cases h1 : (1 : Fin 4) ∈ J <;>
    by_cases h2 : (2 : Fin 4) ∈ J <;> by_cases h3 : (3 : Fin 4) ∈ J <;>
    simp [h0, h1, h2, h3] at hne ⊢ <;> norm_num

theorem curveThreeFive (hG : B0198.Statements.GeneratingClasses) :
    CurveThreeFive := by
  intro 𝒜 w hE F L _ _ _ _ _ U hU
  exact splitCubicCurves hG 𝒜 w hE 3 5 independent_three_five F L U hU

end Family

end B0198.Criteria
