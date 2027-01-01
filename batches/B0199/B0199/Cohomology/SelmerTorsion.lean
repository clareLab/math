module

public import B0199.Cohomology.SelmerComparison

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}

theorem IsPerfectIntegralPairing.flip {σ τ : IntegralRepresentation p Gal(L/F) m}
    {P : LinearMap.BilinForm ℚ_[p] (SpaceP p m)} (hP : IsPerfectIntegralPairing σ τ P) :
    IsPerfectIntegralPairing τ σ P.flip where
  integral x hx y hy := hP.integral y hy x hx
  left_dual x h := hP.right_dual x h
  right_dual y h := hP.left_dual y h
  cyclotomic g x y := hP.cyclotomic g y x

variable {σ τ : IntegralRepresentation p Gal(L/F) m} {P : LinearMap.BilinForm ℚ_[p] (SpaceP p m)}
  (hσ : ContinuousIntegral σ) (hτ : ContinuousIntegral τ) (hP : IsPerfectIntegralPairing σ τ P)
  [NumberField F] [IsAlgClosure F L] {S : Finset (PrimeIdeal F)}

include hτ hP in
theorem finite_unramifiedOutside (hGW : GreenbergWilesFormula)
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S)
    (hun : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F), σ.toFun g = 1) (n : ℕ) :
    (unramifiedOutside hσ S n : Set ((levelModule σ hσ n).H1 ⊤)).Finite := by
  classical
  refine (hGW p F L n (levelModule σ hσ n) (levelModule τ hτ n) (levelPairing hσ hτ hP n) S
    (fullConditions hσ S n) (levelPairing_smul hσ hτ hP n)
    (levelPairing_left_perfect hσ hτ hP n) (levelPairing_right_perfect hσ hτ hP n) hS
    (fun q hq g hg x => ?_) (fun q hq => ?_)).1
  · change σ.levelMatrix n g *ᵥ x = x
    rw [levelMatrix_eq_one_of_eq_one (hun q hq g hg)]
    exact Matrix.one_mulVec _
  · simp only [fullConditions, hq, ↓reduceIte]
    rfl

include hτ hP in
theorem exists_card_torsion_le (hGW : GreenbergWilesFormula)
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S)
    (hun : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F), σ.toFun g = 1) (κ : ℕ) :
    ∃ K : ℕ, ∀ n, Nat.card {x : (levelModule σ hσ n).H1 ⊤ //
      x ∈ unramifiedOutside hσ S n ∧ p ^ κ • x = 0} ≤ K := by
  classical
  have hfin := finite_unramifiedOutside hσ hτ hP hGW hS hun
  refine ⟨max ((Finset.range κ).sup fun n => Nat.card (unramifiedOutside hσ S n))
    (p ^ (κ * m) * Nat.card (unramifiedOutside hσ S κ)), fun n => ?_⟩
  have hsub : Nat.card {x : (levelModule σ hσ n).H1 ⊤ //
      x ∈ unramifiedOutside hσ S n ∧ p ^ κ • x = 0} ≤ Nat.card (unramifiedOutside hσ S n) := by
    have := (hfin n).to_subtype
    exact Nat.card_le_card_of_injective (fun x => ⟨x.1, x.2.1⟩) fun x x' h => by
      apply Subtype.ext
      have h2 := congrArg Subtype.val h
      exact h2
  by_cases hn : n < κ
  · refine hsub.trans (le_max_of_le_left ?_)
    exact Finset.le_sup (f := fun n => Nat.card (unramifiedOutside hσ S n))
      (Finset.mem_range.mpr hn)
  push Not at hn
  refine le_max_of_le_right ?_
  set k := n - κ with hk
  have hkn : k ≤ n := Nat.sub_le n κ
  have hnk : n - k = κ := by omega
  let T : AddSubgroup ((levelModule σ hσ n).H1 ⊤) :=
    unramifiedOutside hσ S n ⊓ (nsmulAddMonoidHom (p ^ κ)).ker
  have hT : Nat.card {x : (levelModule σ hσ n).H1 ⊤ //
      x ∈ unramifiedOutside hσ S n ∧ p ^ κ • x = 0} = Nat.card T := rfl
  rw [hT]
  have : Finite T := ((hfin n).subset fun x hx => (AddSubgroup.mem_inf.mp hx).1).to_subtype
  let φ := (castH1 hσ hkn ⊤).comp T.subtype
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv] at h1
  have hrange : Nat.card φ.range ≤ p ^ (κ * m) := by
    have := (card_ker_mulH1_le hσ hkn).1
    refine (Nat.card_le_card_of_injective (fun y => (⟨y.1, ?_⟩ :
      {y : (levelModule σ hσ k).H1 ⊤ // mulH1 hσ hkn ⊤ y = 0})) fun y y' h => ?_).trans ?_
    · obtain ⟨x, hxy⟩ := y.2
      rw [← hxy]
      change mulH1 hσ hkn ⊤ (castH1 hσ hkn ⊤ x.1) = 0
      rw [mulH1_castH1, hnk]
      exact x.2.2
    · apply Subtype.ext
      have h2 := congrArg Subtype.val h
      exact h2
    · rw [← hnk]
      exact (card_ker_mulH1_le hσ hkn).2
  have hker : Nat.card φ.ker ≤ Nat.card (unramifiedOutside hσ S κ) := by
    have hex : ∀ y : φ.ker, ∃ x : unramifiedOutside hσ S (n - k),
        mulH1 hσ (Nat.sub_le n k) ⊤ x.1 = y.1.1 := by
      intro y
      obtain ⟨x, hx⟩ := exists_mulH1_eq hσ hkn y.1.1 y.2
      exact ⟨⟨x, mem_unramifiedOutside_of_mulH1 hσ hun _ x (hx ▸ y.1.2.1)⟩, hx⟩
    choose ψ hψ using hex
    have := (hfin (n - k)).to_subtype
    have hinj : Function.Injective ψ := fun y y' h => by
      have e := (hψ y).symm.trans ((congrArg (fun x => mulH1 hσ (Nat.sub_le n k) ⊤ x.1) h).trans
        (hψ y'))
      exact Subtype.ext (Subtype.ext e)
    have h3 := Nat.card_le_card_of_injective ψ hinj
    rwa [hnk] at h3
  rw [h1]
  exact Nat.mul_le_mul hrange hker

end B0199.Cyclic
