module

public import B0199.Cohomology.SelmerTorsion

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

namespace FiniteGaloisModule

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] {X : FiniteGaloisModule F L}

theorem selmerSubgroup_mono {C D : ∀ v : Place F, AddSubgroup (X.H1 (decomposition L v))}
    (h : ∀ v, C v ≤ D v) {x : X.H1 ⊤} (hx : x ∈ X.selmerSubgroup C) : x ∈ X.selmerSubgroup D :=
  fun u hu v => h v (hx u hu v)

end FiniteGaloisModule

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}
  {σ τ : IntegralRepresentation p Gal(L/F) m} {P : LinearMap.BilinForm ℚ_[p] (SpaceP p m)}
  (hσ : ContinuousIntegral σ) (hτ : ContinuousIntegral τ) (hP : IsPerfectIntegralPairing σ τ P)
  [NumberField F] [IsAlgClosure F L] {S : Finset (PrimeIdeal F)}

def dualConditions (R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v))))
    (n : ℕ) (v : Place F) : AddSubgroup ((levelModule τ hτ n).H1 (decomposition L v)) :=
  (levelModule σ hσ n).orthogonalSubgroup p n (levelModule τ hτ n) (levelPairing hσ hτ hP n)
    (levelPairing_smul hσ hτ hP n) v (levelConditions hσ S R n v)

theorem exists_dual_selmer_bounds (hGW : GreenbergWilesFormula) (hp : p ≠ 2)
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S)
    (hunτ : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F), τ.toFun g = 1)
    (hinf : ∀ v : InfinitePlace F, ∃ c ∈ decomposition L (.inr v), c * c = 1 ∧
      ∀ g ∈ decomposition L (.inr v), g = 1 ∨ g = c)
    (hF6 : ∀ n, ∀ q ∉ S, (levelModule σ hσ n).orthogonalClasses p n (levelModule τ hτ n)
      (levelPairing hσ hτ hP n) (.inl q) ((levelModule σ hσ n).unramifiedClasses q) =
        (levelModule τ hτ n).unramifiedClasses q)
    (R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v))))
    (R' : ∀ v : Place F, Submodule ℚ_[p] (H1P p (τ.restrictTo (decomposition L v))))
    (hdual : ∃ κ : ℕ, ∀ n, ∀ q ∈ S,
      (∀ c ∈ dualConditions hσ hτ hP (S := S) R n (.inl q),
        p ^ κ • c ∈ levelConditions hτ S R' n (.inl q)) ∧
      ∀ c ∈ levelConditions hτ S R' n (.inl q),
        p ^ κ • c ∈ dualConditions hσ hτ hP (S := S) R n (.inl q)) :
    ∃ K : ℕ, ∀ n,
      Nat.card ((levelModule τ hτ n).selmerSubgroup (dualConditions hσ hτ hP (S := S) R n)) ≤
        K * Nat.card (levelSelmer hτ S R' n) ∧
      Nat.card (levelSelmer hτ S R' n) ≤ K *
        Nat.card ((levelModule τ hτ n).selmerSubgroup (dualConditions hσ hτ hP (S := S) R n)) := by
  classical
  obtain ⟨κ, hκ⟩ := hdual
  obtain ⟨K, hK⟩ := exists_card_torsion_le hτ hσ hP.flip hGW hS hunτ κ
  refine ⟨K, fun n => ?_⟩
  have hzero : ∀ (w : InfinitePlace F) (c : (levelModule τ hτ n).H1 (decomposition L (.inr w))),
      c = 0 := by
    intro w c
    obtain ⟨c₀, hc₀, hcc, hHc⟩ := hinf w
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact (QuotientAddGroup.eq_zero_iff u).mpr (cocycle_mem_coboundaries_of_two hτ hp hc₀ hcc hHc u)
  have hτun : ∀ q ∉ S, (levelConditions hτ S R' n (.inl q) : Set _) =
      (levelModule τ hτ n).unramifiedClasses q := fun q hq => levelConditions_unramified hτ hq n
  have hstar : ∀ q ∉ S, (dualConditions hσ hτ hP (S := S) R n (.inl q) : Set _) =
      (levelModule τ hτ n).unramifiedClasses q := by
    intro q hq
    change (levelModule σ hσ n).orthogonalClasses p n _ _ _
      (SetLike.coe (levelConditions hσ S R n (.inl q))) = _
    rw [levelConditions_unramified hσ hq n]
    exact hF6 n q hq
  have h1 : ∀ v, ∀ c ∈ dualConditions hσ hτ hP (S := S) R n v,
      p ^ κ • c ∈ levelConditions hτ S R' n v := by
    intro v c hc
    rcases v with q | w
    · by_cases hq : q ∈ S
      · exact (hκ n q hq).1 c hc
      · have hc' : c ∈ (dualConditions hσ hτ hP (S := S) R n (.inl q) : Set _) := hc
        rw [hstar q hq] at hc'
        have : p ^ κ • c ∈ (levelModule τ hτ n).unramifiedSubgroup q :=
          AddSubgroup.nsmul_mem _ hc' _
        rw [← SetLike.mem_coe, hτun q hq]
        exact this
    · rw [hzero w (p ^ κ • c)]
      exact AddSubgroup.zero_mem _
  have h2 : ∀ v, ∀ c ∈ levelConditions hτ S R' n v,
      p ^ κ • c ∈ dualConditions hσ hτ hP (S := S) R n v := by
    intro v c hc
    rcases v with q | w
    · by_cases hq : q ∈ S
      · exact (hκ n q hq).2 c hc
      · have hc' : c ∈ (levelConditions hτ S R' n (.inl q) : Set _) := hc
        rw [hτun q hq] at hc'
        have : p ^ κ • c ∈ (levelModule τ hτ n).unramifiedSubgroup q :=
          AddSubgroup.nsmul_mem _ hc' _
        rw [← SetLike.mem_coe, hstar q hq]
        exact this
    · rw [hzero w (p ^ κ • c)]
      exact AddSubgroup.zero_mem _
  have hfull1 : ∀ v, dualConditions hσ hτ hP (S := S) R n v ≤ fullConditions hτ S n v := by
    intro v c hc
    rcases v with q | w
    · by_cases hq : q ∈ S
      · simp only [fullConditions, hq, ↓reduceIte]
        exact AddSubgroup.mem_top _
      · simp only [fullConditions, hq, ↓reduceIte]
        have hc' : c ∈ (dualConditions hσ hτ hP (S := S) R n (.inl q) : Set _) := hc
        rw [hstar q hq] at hc'
        exact hc'
    · exact AddSubgroup.mem_top _
  have hfull2 : ∀ v, levelConditions hτ S R' n v ≤ fullConditions hτ S n v := by
    intro v c hc
    rcases v with q | w
    · by_cases hq : q ∈ S
      · simp only [fullConditions, hq, ↓reduceIte]
        exact AddSubgroup.mem_top _
      · simp only [fullConditions, hq, ↓reduceIte]
        have hc' : c ∈ (levelConditions hτ S R' n (.inl q) : Set _) := hc
        rw [hτun q hq] at hc'
        exact hc'
    · exact AddSubgroup.mem_top _
  have hfinZ := finite_unramifiedOutside hτ hσ hP.flip hGW hS hunτ n
  have hfin1 : Finite ((levelModule τ hτ n).selmerSubgroup
      (dualConditions hσ hτ hP (S := S) R n)) :=
    (hfinZ.subset fun x hx => FiniteGaloisModule.selmerSubgroup_mono hfull1 hx).to_subtype
  have hfin2 : Finite ((levelModule τ hτ n).selmerSubgroup (levelConditions hτ S R' n)) :=
    (hfinZ.subset fun x hx => FiniteGaloisModule.selmerSubgroup_mono hfull2 hx).to_subtype
  have htor1 : Nat.card {x : (levelModule τ hτ n).H1 ⊤ // x ∈ (levelModule τ hτ n).selmerSubgroup
      (dualConditions hσ hτ hP (S := S) R n) ∧ p ^ κ • x = 0} ≤ K := by
    refine le_trans ?_ (hK n)
    have : Finite {x : (levelModule τ hτ n).H1 ⊤ //
        x ∈ unramifiedOutside hτ S n ∧ p ^ κ • x = 0} :=
      (hfinZ.subset (t := {x | x ∈ unramifiedOutside hτ S n ∧ p ^ κ • x = 0})
        fun x hx => hx.1).to_subtype
    exact Nat.card_le_card_of_injective (fun x => ⟨x.1,
      FiniteGaloisModule.selmerSubgroup_mono hfull1 x.2.1, x.2.2⟩) fun x x' h => by
        apply Subtype.ext
        have h3 := congrArg Subtype.val h
        exact h3
  have htor2 : Nat.card {x : (levelModule τ hτ n).H1 ⊤ // x ∈ (levelModule τ hτ n).selmerSubgroup
      (levelConditions hτ S R' n) ∧ p ^ κ • x = 0} ≤ K := by
    refine le_trans ?_ (hK n)
    have : Finite {x : (levelModule τ hτ n).H1 ⊤ //
        x ∈ unramifiedOutside hτ S n ∧ p ^ κ • x = 0} :=
      (hfinZ.subset (t := {x | x ∈ unramifiedOutside hτ S n ∧ p ^ κ • x = 0})
        fun x hx => hx.1).to_subtype
    exact Nat.card_le_card_of_injective (fun x => ⟨x.1,
      FiniteGaloisModule.selmerSubgroup_mono hfull2 x.2.1, x.2.2⟩) fun x x' h => by
        apply Subtype.ext
        have h3 := congrArg Subtype.val h
        exact h3
  have e1 := FiniteGaloisModule.card_selmer_le_of_nsmul _ _ (p ^ κ) h1
  have e2 := FiniteGaloisModule.card_selmer_le_of_nsmul _ _ (p ^ κ) h2
  have hY : Nat.card (levelSelmer hτ S R' n) =
      Nat.card ((levelModule τ hτ n).selmerSubgroup (levelConditions hτ S R' n)) := rfl
  rw [hY]
  constructor
  · calc _ ≤ _ := e1
      _ ≤ _ := Nat.mul_le_mul_left _ htor1
      _ = _ := Nat.mul_comm _ _
  · calc _ ≤ _ := e2
      _ ≤ _ := Nat.mul_le_mul_left _ htor2
      _ = _ := Nat.mul_comm _ _

end B0199.Cyclic
