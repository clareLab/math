module

public import B0199.Moment.Cube.ResidueLevels
public import B0199.Moment.Cube.Records

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment

variable {D : Datum} {T : Set (SpaceP D.p D.n)}

theorem residueMap_twistedAct {l k : ℕ} (h : l ≤ k) (χ : PChar D.p D.F D.L)
    (g : Gal(D.L/D.F)) (x : Residue D T k) :
    residueMap D T h (twistedAct D T k χ g x) = twistedAct D T l χ g (residueMap D T h x) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem liftLevel_zero (y : Residue D T 1) : liftLevel D T 0 y = y := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [liftLevel_mk, pow_zero]
  rfl

theorem twistedAct_one (χ : PChar D.p D.F D.L) (g : Gal(D.L/D.F)) (y : Residue D T 1) :
    twistedAct D T 1 χ g y = residueAct D T 1 g y := by
  have h := twistedAct_liftLevel D T 0 χ g y
  rwa [liftLevel_zero, liftLevel_zero] at h

theorem representatives_reduce {k : ℕ} (χ : PChar D.p D.F D.L)
    {θ : Gal(D.L/D.F) → Residue D T (k + 1)} (hθ : θ ∈ representatives D T (k + 1) χ) :
    (fun g => residueMap D T (Nat.le_succ k) (θ g)) ∈ representatives D T k χ := by
  obtain ⟨hlc, hcoc, hloc⟩ := hθ
  refine ⟨hlc.comp _, fun g h => ?_, fun v => ?_⟩
  · beta_reduce
    rw [hcoc, map_add, residueMap_twistedAct]
  · obtain ⟨u, hold, hnew, hu, hx⟩ := hloc v
    refine ⟨u, hold, hnew, hu, fun g => ?_⟩
    have e := hx g
    beta_reduce at e ⊢
    rw [e]
    rfl

theorem exists_difference {k : ℕ} (χ : PChar D.p D.F D.L)
    {θ θ' : Gal(D.L/D.F) → Residue D T (k + 1)} (hθ : θ ∈ representatives D T (k + 1) χ)
    (hθ' : θ' ∈ representatives D T (k + 1) χ)
    (hred : ∀ g, residueMap D T (Nat.le_succ k) (θ g) = residueMap D T (Nat.le_succ k) (θ' g)) :
    ∃ w : Gal(D.L/D.F) → Residue D T 1, (∀ g, liftLevel D T k (w g) = θ g - θ' g) ∧
      IsLocallyConstant w ∧ ∀ g h, w (g * h) = w g + residueAct D T 1 g (w h) := by
  have hex : ∀ g, ∃ y, liftLevel D T k y = θ g - θ' g := fun g =>
    exists_liftLevel D T k _ (by rw [map_sub, hred g, sub_self])
  choose w hw using hex
  refine ⟨w, hw, ?_, fun g h => ?_⟩
  · refine IsLocallyConstant.desc w (liftLevel D T k) ?_ (liftLevel_injective D T k)
    have e : (liftLevel D T k ∘ w) = fun g => θ g - θ' g := funext hw
    rw [e]
    exact IsLocallyConstant.comp₂ hθ.1 hθ'.1 fun a b => a - b
  · apply liftLevel_injective D T k
    rw [hw, map_add, ← twistedAct_liftLevel D T k χ, hw, hw, hθ.2.1, hθ'.2.1, map_sub]
    abel

variable {d : LowDatum D} {m : ℕ}

theorem Shape.strictLabel_reduce (fr : Shape D d m) (x : ActiveTuple m D.F) (k : ℕ)
    {θ θ' : Gal(D.L/D.F) → Residue D d.lattice (k + 1)}
    (h : fr.strictLabel (k + 1) x θ = fr.strictLabel (k + 1) x θ') :
    fr.strictLabel k x (fun g => residueMap D d.lattice (Nat.le_succ k) (θ g)) =
      fr.strictLabel k x (fun g => residueMap D d.lattice (Nat.le_succ k) (θ' g)) := by
  simp only [Shape.strictLabel, Prod.mk.injEq] at h ⊢
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨funext fun g => ?_, funext fun v => funext fun g => ?_, funext fun s => ?_⟩
  · rw [congrFun h₁ g]
  · have e := congrFun (congrFun h₂ v) g
    split_ifs at e ⊢
    · rw [e]
    · rfl
  · rw [congrFun h₃ s]

theorem Shape.eq_on_separators (fr : Shape D d m) (x : ActiveTuple m D.F) {k : ℕ}
    {θ θ' : Gal(D.L/D.F) → Residue D d.lattice k}
    (h : fr.strictLabel k x θ = fr.strictLabel k x θ') : ∀ g ∈ fr.separators, θ g = θ' g :=
  fun g hg => congrFun (congrArg Prod.fst h) ⟨g, hg⟩

theorem Shape.eq_at_positions (fr : Shape D d m) (x : ActiveTuple m D.F) {k : ℕ}
    {θ θ' : Gal(D.L/D.F) → Residue D d.lattice k}
    (h : fr.strictLabel k x θ = fr.strictLabel k x θ') (s : Position m) :
    θ (selTau D (x s)) = θ' (selTau D (x s)) :=
  congrFun (congrArg (fun ℓ => ℓ.2.2) h) s

theorem Shape.representatives_eq_of_strictLabel (fr : Shape D d m) (x : ActiveTuple m D.F)
    (hsep : IsSeparatingSet d ↑fr.inactive ↑fr.separators)
    (hout : ∀ (k : ℕ) (θ : Gal(D.L/D.F) → Residue D d.lattice (k + 1)),
      θ ∈ representatives D d.lattice (k + 1) (fr.twistAt x) →
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ∉ fr.inactive → (∀ s, q ≠ x s) →
        ∀ g ∈ inertiaAt D q, θ g = 0)
    (htame : ∀ w : Gal(D.L/D.F) → Residue D d.lattice 1, IsLocallyConstant w →
      (∀ g h, w (g * h) = w g + residueAct D d.lattice 1 g (w h)) →
      ∀ s, w (selTau D (x s)) = 0 → ∀ g ∈ inertiaAt D (x s), w g = 0) :
    ∀ k : ℕ, ∀ θ ∈ representatives D d.lattice (k + 1) (fr.twistAt x),
      ∀ θ' ∈ representatives D d.lattice (k + 1) (fr.twistAt x),
      fr.strictLabel (k + 1) x θ = fr.strictLabel (k + 1) x θ' → θ = θ' := by
  intro k
  induction k with
  | zero =>
    intro θ hθ θ' hθ' hl
    have hred : ∀ g, residueMap D d.lattice (Nat.le_succ 0) (θ g) =
        residueMap D d.lattice (Nat.le_succ 0) (θ' g) := fun g => by
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (θ g)
      obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (θ' g)
      rw [← ha, ← hb]
      change (Submodule.Quotient.mk a : Residue D d.lattice 0) = Submodule.Quotient.mk b
      rw [Submodule.Quotient.eq]
      exact ⟨a - b, by rw [pow_zero]; rfl⟩
    exact difference_eq_zero fr x hsep hout htame 0 hθ hθ' hred hl
  | succ k ih =>
    intro θ hθ θ' hθ' hl
    have hr := ih _ (representatives_reduce _ hθ) _ (representatives_reduce _ hθ')
      (fr.strictLabel_reduce x (k + 1) hl)
    exact difference_eq_zero fr x hsep hout htame (k + 1) hθ hθ' (fun g => congrFun hr g) hl
where
  difference_eq_zero (fr : Shape D d m) (x : ActiveTuple m D.F)
      (hsep : IsSeparatingSet d ↑fr.inactive ↑fr.separators)
      (hout : ∀ (k : ℕ) (θ : Gal(D.L/D.F) → Residue D d.lattice (k + 1)),
        θ ∈ representatives D d.lattice (k + 1) (fr.twistAt x) →
        ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ∉ fr.inactive → (∀ s, q ≠ x s) →
          ∀ g ∈ inertiaAt D q, θ g = 0)
      (htame : ∀ w : Gal(D.L/D.F) → Residue D d.lattice 1, IsLocallyConstant w →
        (∀ g h, w (g * h) = w g + residueAct D d.lattice 1 g (w h)) →
        ∀ s, w (selTau D (x s)) = 0 → ∀ g ∈ inertiaAt D (x s), w g = 0)
      (k : ℕ) {θ θ' : Gal(D.L/D.F) → Residue D d.lattice (k + 1)}
      (hθ : θ ∈ representatives D d.lattice (k + 1) (fr.twistAt x))
      (hθ' : θ' ∈ representatives D d.lattice (k + 1) (fr.twistAt x))
      (hred : ∀ g, residueMap D d.lattice (Nat.le_succ k) (θ g) =
        residueMap D d.lattice (Nat.le_succ k) (θ' g))
      (hl : fr.strictLabel (k + 1) x θ = fr.strictLabel (k + 1) x θ') : θ = θ' := by
    obtain ⟨w, hw, hlc, hcoc⟩ := exists_difference (fr.twistAt x) hθ hθ' hred
    have hzero : ∀ g, liftLevel D d.lattice k (w g) = 0 → w g = 0 := fun g h0 =>
      liftLevel_injective D d.lattice k (h0.trans (map_zero _).symm)
    have hpos : ∀ s, w (selTau D (x s)) = 0 := fun s =>
      hzero _ (by rw [hw, fr.eq_at_positions x hl s, sub_self])
    have hw0 : w = 0 := by
      refine hsep.1 w hlc hcoc ?_ fun g hg => hzero g (by
        rw [hw, fr.eq_on_separators x hl g (Finset.mem_coe.mp hg), sub_self])
      intro q hq hqZ g hg
      by_cases hqx : ∃ s, q = x s
      · obtain ⟨s, rfl⟩ := hqx
        exact htame w hlc hcoc s (hpos s) g hg
      · push Not at hqx
        exact hzero g (by rw [hw, hout k θ hθ q hq hqZ hqx g hg,
          hout k θ' hθ' q hq hqZ hqx g hg, sub_self])
    funext g
    have e := hw g
    rw [hw0, Pi.zero_apply, map_zero] at e
    exact (sub_eq_zero.mp e.symm)

end B0199.Moment.Cube
