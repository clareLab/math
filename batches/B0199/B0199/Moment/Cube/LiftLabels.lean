module

public import B0199.Moment.Cube.LabelCount

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField

variable {D : Datum} {T : Set (SpaceP D.p D.n)}

theorem localAllowed_affine {k : ℕ} {χ : PChar D.p D.F D.L} {v : Place D.F}
    {x₁ x₂ x₃ : decomposition D.L v → Residue D T k} (h₁ : x₁ ∈ localAllowed D T k χ v)
    (h₂ : x₂ ∈ localAllowed D T k χ v) (h₃ : x₃ ∈ localAllowed D T k χ v) :
    x₁ - x₂ + x₃ ∈ localAllowed D T k χ v := by
  obtain ⟨u₁, o₁, n₁, l₁, e₁⟩ := h₁
  obtain ⟨u₂, o₂, n₂, l₂, e₂⟩ := h₂
  obtain ⟨u₃, o₃, n₃, l₃, e₃⟩ := h₃
  refine ⟨u₁ - u₂ + u₃, fun hv => ?_, fun hv => ?_, fun g => ?_, fun g => ?_⟩
  · rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub]
    exact add_mem (sub_mem (o₁ hv) (o₂ hv)) (o₃ hv)
  · rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub, n₁ hv, n₂ hv, n₃ hv]
    simp
  · exact add_mem (sub_mem (l₁ g) (l₂ g)) (l₃ g)
  · rw [Pi.add_apply, Pi.sub_apply, e₁ g, e₂ g, e₃ g, ← Submodule.Quotient.mk_sub,
      ← Submodule.Quotient.mk_add]
    rfl

theorem representatives_affine {k : ℕ} {χ : PChar D.p D.F D.L}
    {θ₁ θ₂ θ₃ : Gal(D.L/D.F) → Residue D T k} (h₁ : θ₁ ∈ representatives D T k χ)
    (h₂ : θ₂ ∈ representatives D T k χ) (h₃ : θ₃ ∈ representatives D T k χ) :
    θ₁ - θ₂ + θ₃ ∈ representatives D T k χ := by
  refine ⟨IsLocallyConstant.comp₂ (IsLocallyConstant.comp₂ h₁.1 h₂.1 fun a b => a - b) h₃.1
    fun a b => a + b, fun g h => ?_, fun v => ?_⟩
  · simp only [Pi.add_apply, Pi.sub_apply]
    rw [h₁.2.1, h₂.2.1, h₃.2.1, map_add, map_sub]
    abel
  · exact localAllowed_affine (h₁.2.2 v) (h₂.2.2 v) (h₃.2.2 v)

theorem liftLabelCount_of (hinj : StrictLabelInjective) (hcount : StrictLabelCount) :
    LiftLabelCount := by
  intro D d m fr x hadm i j h hi c hc
  have hj : 1 ≤ j := hi.trans h
  have hstab : ∀ θ ∈ representatives D d.lattice j (fr.twistAt x), ∀ θ' ∈
      representatives D d.lattice j (fr.twistAt x),
      fr.strictLabel j x θ = fr.strictLabel j x θ' → θ = θ' :=
    fun θ hθ θ' hθ' e => hinj D d m fr x j hj hadm θ hθ θ' hθ' e
  let A : Set (Gal(D.L/D.F) → Residue D d.lattice j) :=
    {θ | θ ∈ representatives D d.lattice j (fr.twistAt x) ∧
      ∀ g, residueMap D d.lattice h (θ g) = c g}
  have himg : {ℓ | ∃ θ ∈ representatives D d.lattice j (fr.twistAt x),
      (∀ g, residueMap D d.lattice h (θ g) = c g) ∧ fr.strictLabel j x θ = ℓ} =
      fr.strictLabel j x '' A := by
    ext ℓ
    constructor
    · rintro ⟨θ, hθ, hr, rfl⟩
      exact ⟨θ, ⟨hθ, hr⟩, rfl⟩
    · rintro ⟨θ, ⟨hθ, hr⟩, rfl⟩
      exact ⟨θ, hθ, hr, rfl⟩
  have hinjA : Set.InjOn (fr.strictLabel j x) A :=
    fun θ hθ θ' hθ' e => hstab θ hθ.1 θ' hθ'.1 e
  obtain ⟨C, hC⟩ := hcount D d m j
  have hall := (hC fr x hadm).1
  have hfinImg : (fr.strictLabel j x '' A).Finite :=
    hall.subset fun ℓ ⟨θ, hθ, e⟩ => ⟨θ, hθ.1, e⟩
  have hAfin : A.Finite := Set.Finite.of_finite_image hfinImg hinjA
  dsimp only
  rw [himg]
  refine ⟨hfinImg, ?_⟩
  rw [hinjA.ncard_image]
  by_cases hA : A = ∅
  · left
    rw [hA, Set.ncard_empty]
  right
  obtain ⟨θ₀, hθ₀⟩ := Set.nonempty_iff_ne_empty.mpr hA
  have hmem : ∀ θ₁ ∈ A, ∀ θ₂ ∈ A, ∀ θ₃ ∈ A, θ₁ - θ₂ + θ₃ ∈ A := by
    intro θ₁ h₁ θ₂ h₂ θ₃ h₃
    refine ⟨representatives_affine h₁.1 h₂.1 h₃.1, fun g => ?_⟩
    rw [Pi.add_apply, Pi.sub_apply, map_add, map_sub, h₁.2 g, h₂.2 g, h₃.2 g, sub_self,
      zero_add]
  let G : AddSubgroup (Gal(D.L/D.F) → Residue D d.lattice j) :=
    { carrier := {δ | θ₀ + δ ∈ A}
      add_mem' := fun {a b} ha hb => by
        change θ₀ + (a + b) ∈ A
        have e : θ₀ + (a + b) = (θ₀ + a) - θ₀ + (θ₀ + b) := by abel
        rw [e]
        exact hmem _ ha _ hθ₀ _ hb
      zero_mem' := by
        change θ₀ + 0 ∈ A
        rw [add_zero]
        exact hθ₀
      neg_mem' := fun {a} ha => by
        change θ₀ + -a ∈ A
        have e : θ₀ + -a = θ₀ - (θ₀ + a) + θ₀ := by abel
        rw [e]
        exact hmem _ hθ₀ _ ha _ hθ₀ }
  let e : ↥A ≃ ↥G :=
    { toFun := fun θ => ⟨θ.1 - θ₀, by
        change θ₀ + (θ.1 - θ₀) ∈ A
        have e : θ₀ + (θ.1 - θ₀) = θ.1 := by abel
        rw [e]
        exact θ.2⟩
      invFun := fun δ => ⟨θ₀ + δ.1, δ.2⟩
      left_inv := fun θ => Subtype.ext (by change θ₀ + (θ.1 - θ₀) = θ.1; abel)
      right_inv := fun δ => Subtype.ext (by change θ₀ + δ.1 - θ₀ = δ.1; abel) }
  have : Finite ↥A := hAfin.to_subtype
  have : Finite ↥G := Finite.of_equiv _ e
  have hP : IsAddPGroup D.p ↥G := fun δ =>
    ⟨j, Subtype.ext (funext fun g => residue_pow_nsmul_eq_zero j (δ.1 g))⟩
  obtain ⟨n, hn⟩ := isAddPGroup_iff_card_dvd_pow.mp hP
  obtain ⟨e', -, he'⟩ := (Nat.dvd_prime_pow (Fact.out : D.p.Prime)).mp hn
  exact ⟨e', by rw [← Nat.card_coe_set_eq, Nat.card_congr e, he']⟩

end B0199.Moment.Cube
