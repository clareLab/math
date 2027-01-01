module

public import B0199.Cohomology.LevelExactness

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}
  {σ : IntegralRepresentation p Gal(L/F) m} (hσ : ContinuousIntegral σ)

theorem castVec_castVec {k n l : ℕ} (hkn : k ≤ n) (hnl : n ≤ l) (a : Fin m → ZMod (p ^ l)) :
    castVec hkn (castVec hnl a) = castVec (hkn.trans hnl) a := by
  change reduce k (lift (reduce n (lift a))) = reduce k (lift a)
  exact (((CongruentMod.lift_reduce (lift_mem a)).mono hkn)).reduce_eq (lift_mem a)

theorem castH1_castH1 {k n l : ℕ} (hkn : k ≤ n) (hnl : n ≤ l) (H : Subgroup Gal(L/F))
    (c : (levelModule σ hσ l).H1 H) :
    castH1 hσ hkn H (castH1 hσ hnl H c) = castH1 hσ (hkn.trans hnl) H c := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective c
  change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
  congr 1
  exact Subtype.ext (funext fun h => castVec_castVec hkn hnl (u.1 h))

variable [NumberField F]

theorem mulH1_mem_levelSelmer_iff {S : Finset (PrimeIdeal F)}
    {R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))}
    (hun : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F), σ.toFun g = 1) {k n : ℕ}
    (hkn : k ≤ n) (x : (levelModule σ hσ k).H1 ⊤)
    (hx : mulH1 hσ hkn ⊤ x ∈ levelSelmer hσ S R n) : x ∈ levelSelmer hσ S R k := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine (levelModule σ hσ k).mem_finiteSelmer_of_rep _ _ fun v => ?_
  refine mem_levelConditions_of_mulH1 hσ hun hkn v _ ?_
  rw [mulH1, FiniteGaloisModule.mapH1_mk, ← FiniteGaloisModule.restrict_mapCocycles]
  exact hx _ rfl v

theorem card_levelSelmer_le {S : Finset (PrimeIdeal F)}
    {R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))}
    (hun : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F), σ.toFun g = 1)
    (hfin : ∀ n, (levelSelmer hσ S R n).Finite) {j n : ℕ} (hjn : j ≤ n) :
    Nat.card (levelSelmer hσ S R n) ≤
      Nat.card (castH1 hσ hjn ⊤ '' levelSelmer hσ S R n) *
        Nat.card (levelSelmer hσ S R (n - j)) := by
  classical
  let Y := (levelModule σ hσ n).selmerSubgroup (levelConditions hσ S R n)
  have hY : Nat.card Y = Nat.card (levelSelmer hσ S R n) := rfl
  have : Finite Y := (hfin n).to_subtype
  have : Finite (levelSelmer hσ S R (n - j)) := (hfin (n - j)).to_subtype
  let φ := (castH1 hσ hjn ⊤).comp Y.subtype
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv] at h1
  have hrange : (φ.range : Set ((levelModule σ hσ j).H1 ⊤)) =
      castH1 hσ hjn ⊤ '' levelSelmer hσ S R n := by
    ext c
    simp only [SetLike.mem_coe, AddMonoidHom.mem_range, Set.mem_image]
    exact ⟨fun ⟨y, hy⟩ => ⟨y.1, y.2, hy⟩, fun ⟨y, hy, e⟩ => ⟨⟨y, hy⟩, e⟩⟩
  have h2 : Nat.card φ.range = Nat.card (castH1 hσ hjn ⊤ '' levelSelmer hσ S R n) := by
    rw [← hrange]
    rfl
  have hker : ∀ y : φ.ker, ∃ x : levelSelmer hσ S R (n - j),
      mulH1 hσ (Nat.sub_le n j) ⊤ x.1 = y.1.1 := by
    intro y
    obtain ⟨x, hx⟩ := exists_mulH1_eq hσ hjn y.1.1 y.2
    exact ⟨⟨x, mulH1_mem_levelSelmer_iff hσ hun _ x (hx ▸ y.1.2)⟩, hx⟩
  choose ψ hψ using hker
  have hinj : Function.Injective ψ := by
    intro y₁ y₂ h
    have e := (hψ y₁).symm.trans ((congrArg (fun x => mulH1 hσ (Nat.sub_le n j) ⊤ x.1) h).trans
      (hψ y₂))
    exact Subtype.ext (Subtype.ext e)
  have h3 := Nat.card_le_card_of_injective ψ hinj
  rw [← hY, h1, h2]
  exact Nat.mul_le_mul_left _ h3

end B0199.Cyclic
