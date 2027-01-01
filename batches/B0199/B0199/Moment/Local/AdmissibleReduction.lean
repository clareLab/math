module

public import B0199.Moment.Local.PhaseConditions
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment

variable {D : Datum}

theorem lam_injective : Function.Injective (lam D) := by
  have hp : D.p.Prime := Fact.out
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  by_contra hx0
  have hZ : D.Z x = x := by
    have e : (D.Z - 1) x = 0 := hx
    rwa [LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at e
  have hev : Module.End.HasEigenvector D.Z 1 x :=
    ⟨Module.End.mem_eigenspace_iff.mpr (by rw [one_smul]; exact hZ), hx0⟩
  have h0 := congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f x) D.cyclotomic
  simp only [LinearMap.zero_apply] at h0
  rw [Module.End.aeval_apply_of_hasEigenvector hev, Polynomial.eval_one_cyclotomic_prime] at h0
  have hpne : (D.p : ℚ_[D.p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  exact hx0 ((smul_eq_zero.mp h0).resolve_left hpne)

theorem latLam_pow_injective (T : Set (SpaceP D.p D.n)) (j : ℕ) :
    Function.Injective (latLam D T ^ j) := by
  induction j with
  | zero => exact fun x y h => h
  | succ j ih =>
    intro x y h
    rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp] at h
    have h1 := ih h
    apply Subtype.ext
    exact lam_injective (congrArg Subtype.val h1)

theorem residueLam_mk (T : Set (SpaceP D.p D.n)) (k : ℕ) (x : Lat D T) :
    residueLam D T k (Submodule.Quotient.mk x) = Submodule.Quotient.mk (latLam D T x) :=
  rfl

theorem residueLam_iterate_mk (T : Set (SpaceP D.p D.n)) (k j : ℕ) (x : Lat D T) :
    (residueLam D T k)^[j] (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((latLam D T ^ j) x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, residueLam_mk, ih, pow_succ, mul_apply_eq_comp]

theorem pairingLP_lam_iterate (d : LowDatum D) (χ : PChar D.p D.F D.L) (m : ℕ)
    (h : PairingLawsP d χ m) (j : ℕ) (x : Residue D d.lattice (m + 1)) :
    (pairingLP d χ m h).lam^[j] x = (residueLam D d.lattice (m + 1))^[j] x :=
  rfl

theorem residue_exact (T : Set (SpaceP D.p D.n)) (m : ℕ) (hm : 2 ≤ m)
    (x : Residue D T (m + 1)) :
    (residueLam D T (m + 1))^[m - 1] x = 0 ↔ ∃ y, x = (residueLam D T (m + 1))^[2] y := by
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [residueLam_iterate_mk]
  constructor
  · intro hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨y₁, hy⟩ := hx
    refine ⟨Submodule.Quotient.mk y₁, ?_⟩
    rw [residueLam_iterate_mk]
    congr 1
    apply latLam_pow_injective T (m - 1)
    rw [← hy, ← mul_apply_eq_comp, ← pow_add]
    congr 2
    omega
  · rintro ⟨y, hy⟩
    obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [residueLam_iterate_mk, Submodule.Quotient.eq] at hy
    rw [Submodule.Quotient.mk_eq_zero]
    have e : (latLam D T ^ (m - 1)) x₁ = (latLam D T ^ (m - 1))
        (x₁ - (latLam D T ^ 2) y₁) + (latLam D T ^ (m + 1)) y₁ := by
      rw [map_sub, ← mul_apply_eq_comp, ← pow_add, show m - 1 + 2 = m + 1 by omega]
      abel
    rw [e]
    refine add_mem ?_ ⟨y₁, rfl⟩
    obtain ⟨w, hw⟩ := hy
    refine ⟨(latLam D T ^ (m - 1)) w, ?_⟩
    rw [← hw, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_add, ← pow_add, add_comm]

theorem isExactLamLevel_pairingLP (d : LowDatum D) (χ : PChar D.p D.F D.L) (m : ℕ)
    (h : PairingLawsP d χ m) (hm : 2 ≤ m) : IsExactLamLevel (pairingLP d χ m h) (m - 1) :=
  fun x => residue_exact d.lattice m hm x

theorem embedP_mk (T : Set (SpaceP D.p D.n)) (m : ℕ) (x : Lat D T) :
    embedP D T m (Submodule.Quotient.mk x) = Submodule.Quotient.mk ((latLam D T ^ (m - 1)) x) :=
  rfl

theorem residueMap_mk (T : Set (SpaceP D.p D.n)) {l k : ℕ} (h : l ≤ k) (x : Lat D T) :
    residueMap D T h (Submodule.Quotient.mk x) = Submodule.Quotient.mk x :=
  rfl

theorem exists_fullLift (d : LowDatum D) (χ : PChar D.p D.F D.L) (m : ℕ)
    (h : PairingLawsP d χ m) (h' : ConditionLawsP d χ m h)
    (τ : Gal(D.L/D.F) → Residue D d.lattice 2) (hL : HasLift D d.lattice 2 (m + 1) χ τ) :
    ∃ b : LamLift (conditionsLP d χ m h h') (m - 1) (fun g => embedP D d.lattice m (τ g)),
      (pairingLP d χ m h).differential b.u = 0 ∧
        ∀ v g, b.u ((localL D.F D.L v).res g) = b.y v g := by
  obtain ⟨hle, c', hc', hcτ⟩ := hL
  have hcoc : (pairingLP d χ m h).differential c' = 0 := by
    funext g k
    exact sub_eq_zero.mpr (hc'.2.1 g k).symm
  refine ⟨⟨c', hc'.1, fun g => ?_, fun g k => ?_, fun v g => c' g.1,
    fun v => AddSubgroup.subset_closure (hc'.2.2 v), fun v g => ?_⟩, hcoc, fun v g => rfl⟩
  · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (c' g)
    rw [← hcτ g, ← hx, pairingLP_lam_iterate, residueLam_iterate_mk, residueMap_mk, embedP_mk]
  · rw [hcoc]
    exact Function.iterate_fixed (map_zero _) 2
  · change (pairingLP d χ m h).lam^[2] (c' g.1 - c' g.1) = 0
    rw [sub_self]
    exact Function.iterate_fixed (map_zero _) 2

theorem admissiblePhase_of_laws (hLRP : LamRelativePhase)
    (hlaws : ∀ (D : Datum) (d : LowDatum D) (χ : PChar D.p D.F D.L) (m : ℕ), 3 ≤ m →
      (-1 : ℤˣ) ^ m = levelSign D d.lattice →
      ∃ h : PairingLawsP d χ m, ∃ _ : ConditionLawsP d χ m h,
        ∃ μ : (pairingLP d χ m h).D →+ (pairingLP d χ m h).D,
          (∀ x y, (pairingLP d χ m h).form ((pairingLP d χ m h).lam x) y =
            (pairingLP d χ m h).form x (μ y)) ∧
          (∀ x y, (pairingLP d χ m h).form x ((pairingLP d χ m h).lam y) =
            (pairingLP d χ m h).form (μ x) y) ∧
          ∀ x, (pairingLP d χ m h).lam^[2] x = 0 → μ^[2] x = 0) :
    AdmissiblePhaseP := by
  intro D d χ m hm hs
  obtain ⟨h, h', hμ⟩ := hlaws D d χ m hm hs
  have he := isExactLamLevel_pairingLP d χ m h (by omega)
  refine ⟨h, h', he, fun τ _ F₀ a => ?_, fun τ _ hL F₀ => ?_⟩
  · obtain ⟨z, hz, -, hF, -, -⟩ := hLRP _ _ _ (localL D.F D.L) (pairingLP d χ m h)
      (conditionsLP d χ m h h') F₀ (m - 1) (by omega) he hμ _ a
    refine ⟨z, hz, ?_⟩
    rw [hF]
    unfold phaseValueP
    split_ifs
    · rfl
  · obtain ⟨b, hb0, hbr⟩ := exists_fullLift d χ m h h' τ hL
    obtain ⟨z, -, -, -, -, h0⟩ := hLRP _ _ _ (localL D.F D.L) (pairingLP d χ m h)
      (conditionsLP d χ m h h') F₀ (m - 1) (by omega) he hμ _ b
    unfold phaseValueP
    split_ifs
    · exact h0 ⟨b, hb0, hbr⟩

end B0199.Moment.Local
