module

public import B0198.Moment.Local.HighComponents
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters

variable {D : Datum} {T : Set (Space D.n)} {k : ℕ}

noncomputable def fourHom : ℤ_[2] →+* R :=
  (ZMod.castHom (show 4 ∣ 2 ^ 2 by norm_num) R).comp (PadicInt.toZModPow 2)

theorem fourHom_apply (t : ℤ_[2]) : fourHom t = ((PadicInt.toZModPow 2 t).val : R) := by
  simp only [fourHom, RingHom.coe_comp, Function.comp_apply, ZMod.castHom_apply,
    ZMod.cast_eq_val]

theorem latticeValue_symm (hT : IsStableLattice D.ρ T) (x y : Lat D T) :
    latticeValue hT x y = latticeValue hT y x := by
  apply PadicInt.ext
  rw [latticeValue_coe, latticeValue_coe, D.symm]

theorem betaFour_mk (hT : IsStableLattice D.ρ T) (x y : Lat D T) :
    betaFour D T (toResidue D T 2 x) (toResidue D T 2 y) = fourHom (latticeValue hT x y) := by
  let p := fun b : R => ∃ x₁ y₁ : Lat D T, toResidue D T 2 x = toResidue D T 2 x₁ ∧
    toResidue D T 2 y = toResidue D T 2 y₁ ∧
    ∃ t : ℤ_[2], (t : ℚ_[2]) = normalScale D T * D.β x₁ y₁ ∧
      b = ((PadicInt.toZModPow 2 t).val : R)
  obtain ⟨x₁, y₁, hx, hy, t, ht, hb⟩ := Classical.epsilon_spec (p := p)
    ⟨_, x, y, rfl, rfl, latticeValue hT x y, rfl, rfl⟩
  change Classical.epsilon p = _
  rw [hb, fourHom_apply]
  have e : t = latticeValue hT x₁ y₁ := PadicInt.ext ht
  rw [toResidue_eq_iff] at hx hy
  rw [e, latticeValue_scaled_left hT x x₁ y₁ hx, latticeValue_scaled_right hT x y y₁ hy]

theorem betaFour_add_left (hT : IsStableLattice D.ρ T) (x x' y : Residue D T 2) :
    betaFour D T (x + x') y = betaFour D T x y + betaFour D T x' y := by
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective x'
  obtain ⟨y₁, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_add]
  change betaFour D T (toResidue D T 2 (x₁ + x₂)) (toResidue D T 2 y₁) =
    betaFour D T (toResidue D T 2 x₁) (toResidue D T 2 y₁) +
      betaFour D T (toResidue D T 2 x₂) (toResidue D T 2 y₁)
  rw [betaFour_mk hT, betaFour_mk hT, betaFour_mk hT, latticeValue_add_left, map_add]

theorem betaFour_symm (hT : IsStableLattice D.ρ T) (x y : Residue D T 2) :
    betaFour D T x y = betaFour D T y x := by
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y₁, rfl⟩ := QuotientAddGroup.mk_surjective y
  change betaFour D T (toResidue D T 2 x₁) (toResidue D T 2 y₁) =
    betaFour D T (toResidue D T 2 y₁) (toResidue D T 2 x₁)
  rw [betaFour_mk hT, betaFour_mk hT, latticeValue_symm]

theorem betaFour_add_right (hT : IsStableLattice D.ρ T) (x y y' : Residue D T 2) :
    betaFour D T x (y + y') = betaFour D T x y + betaFour D T x y' := by
  rw [betaFour_symm hT, betaFour_add_left hT, betaFour_symm hT y, betaFour_symm hT y']

theorem betaFour_twist (hT : IsStableLattice D.ρ T) (a : SquareClass D.F) (g : Gal(D.L/D.F))
    (x y : Residue D T 2) :
    betaFour D T (twistedAction D T 2 a g x) (twistedAction D T 2 a g y) =
      fourHom (B0198.Twists.cyclotomic D.L g) * betaFour D T x y := by
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y₁, rfl⟩ := QuotientAddGroup.mk_surjective y
  change betaFour D T (twistedAction D T 2 a g (toResidue D T 2 x₁))
      (twistedAction D T 2 a g (toResidue D T 2 y₁)) =
    _ * betaFour D T (toResidue D T 2 x₁) (toResidue D T 2 y₁)
  rw [twistedAction_mk hT, twistedAction_mk hT, betaFour_mk hT, betaFour_mk hT,
    latticeValue_twist hT, map_mul]

theorem sum_translate_filter {M : Type} [AddCommMonoid M] (h : 0 < k) (c : ZMod 2)
    (w : Fin k → ZMod 2) (F : (Fin k → ZMod 2) → M) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin k → ZMod 2 => e ⟨0, h⟩ = c), F (e + w) =
      ∑ e ∈ Finset.univ.filter (fun e : Fin k → ZMod 2 => e ⟨0, h⟩ = c + w ⟨0, h⟩), F e := by
  refine Finset.sum_nbij' (· + w) (· + w) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [Pi.add_apply, he]
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [Pi.add_apply, he, add_assoc, zmod_two_add_self, add_zero]
  · intro e _
    simp only [add_assoc, fun_add_self, add_zero]
  · intro e _
    simp only [add_assoc, fun_add_self, add_zero]
  · intro e _
    rfl

theorem sum_split_filter {M : Type} [AddCommMonoid M] (h : 0 < k) (F : (Fin k → ZMod 2) → M) :
    ∑ e, F e = ∑ e ∈ Finset.univ.filter (fun e : Fin k → ZMod 2 => e ⟨0, h⟩ = 0), F e +
      ∑ e ∈ Finset.univ.filter (fun e : Fin k → ZMod 2 => e ⟨0, h⟩ = 1), F e := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : Fin k → ZMod 2 => e ⟨0, h⟩ = 0)]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun e _ => ?_) fun _ _ => rfl
  rcases zmod_two_cases (e ⟨0, h⟩) with he | he <;> simp [he]

theorem sum_half {M : Type} [AddCommMonoid M] (h : 0 < k) (F : (Fin k → ZMod 2) → M)
    (hF : ∀ e, F (e + 1) = F e) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin k → ZMod 2 => e ⟨0, h⟩ = 1), F e =
      ∑ e ∈ Finset.univ.filter (fun e : Fin k → ZMod 2 => e ⟨0, h⟩ = 0), F e := by
  have e1 := sum_translate_filter h 0 1 F
  simp only [hF, zero_add, Pi.one_apply] at e1
  exact e1.symm

theorem sum_half_translate {M : Type} [AddCommMonoid M] (h : 0 < k) (F : (Fin k → ZMod 2) → M)
    (hF : ∀ e, F (e + 1) = F e) (w : Fin k → ZMod 2) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin k → ZMod 2 => e ⟨0, h⟩ = 0), F (e + w) =
      ∑ e ∈ Finset.univ.filter (fun e : Fin k → ZMod 2 => e ⟨0, h⟩ = 0), F e := by
  rw [sum_translate_filter h 0 w F, zero_add]
  rcases zmod_two_cases (w ⟨0, h⟩) with hw | hw
  · rw [hw]
  · rw [hw, sum_half h F hF]

theorem sum_double {M : Type} [AddCommMonoid M] (h : 0 < k) (F : (Fin k → ZMod 2) → M)
    (hF : ∀ e, F (e + 1) = F e) :
    ∑ e, F e = 2 • ∑ e ∈ Finset.univ.filter (fun e : Fin k → ZMod 2 => e ⟨0, h⟩ = 0), F e := by
  rw [sum_split_filter h, sum_half h F hF, two_nsmul]

theorem levelPairing_symm (hT : IsStableLattice D.ρ T) (x y : LevelModule D T k) :
    levelPairing D T x y = levelPairing D T y x := by
  unfold levelPairing
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin k → ZMod 2))]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Equiv.coe_addRight, add_assoc, fun_add_self, add_zero]
  exact betaFour_symm hT _ _

theorem levelPairing_add_left (hT : IsStableLattice D.ρ T) (x y z : LevelModule D T k) :
    levelPairing D T (x + y) z = levelPairing D T x z + levelPairing D T y z := by
  simp only [levelPairing, Pi.add_apply, betaFour_add_left hT, Finset.sum_add_distrib]

theorem levelPairing_self (hT : IsStableLattice D.ρ T) (h : 0 < k) (x : LevelModule D T k) :
    levelPairing D T x x = 2 * levelQuadratic D T x := by
  unfold levelPairing levelQuadratic
  simp only [h, ↓reduceDIte]
  rw [sum_double h _ fun e => by rw [add_assoc, fun_add_self, add_zero, betaFour_symm hT],
    two_nsmul, two_mul]

theorem levelQuadratic_add (hT : IsStableLattice D.ρ T) (h : 0 < k) (x y : LevelModule D T k) :
    levelQuadratic D T (x + y) =
      levelQuadratic D T x + levelQuadratic D T y + levelPairing D T x y := by
  unfold levelQuadratic levelPairing
  simp only [h, ↓reduceDIte]
  rw [sum_split_filter h]
  have e1 := sum_translate_filter h 0 1 (fun e => betaFour D T (x e) (y (e + 1)))
  simp only [zero_add, Pi.one_apply, add_assoc, fun_add_self, add_zero] at e1
  rw [← e1]
  simp only [Pi.add_apply, betaFour_add_left hT, betaFour_add_right hT, Finset.sum_add_distrib]
  have e2 : ∀ e : Fin k → ZMod 2, betaFour D T (y e) (x (e + 1)) =
      betaFour D T (x (e + 1)) (y e) := fun e => betaFour_symm hT _ _
  simp only [e2]
  abel

noncomputable def levelRefinement (hT : IsStableLattice D.ρ T) (h : 0 < k) :
    Refinement (LevelModule D T k) where
  B := levelPairing D T
  Q := levelQuadratic D T
  symm := levelPairing_symm hT
  add := levelPairing_add_left hT
  diagonal := levelPairing_self hT h
  polar := levelQuadratic_add hT h

theorem levelQuadratic_levelMap (hT : IsStableLattice D.ρ T) (h : 0 < k) (a₀ : SquareClass D.F)
    (w : Fin k → ZMod 2) (g : Gal(D.L/D.F)) (t : LevelModule D T k) :
    levelQuadratic D T (levelMap hT a₀ w g t) =
      fourHom (B0198.Twists.cyclotomic D.L g) * levelQuadratic D T t := by
  unfold levelQuadratic
  simp only [h, ↓reduceDIte, Finset.mul_sum, levelMap_apply, betaFour_twist hT]
  have := sum_half_translate h (fun e => fourHom (B0198.Twists.cyclotomic D.L g) *
    betaFour D T (t e) (t (e + 1))) (fun e => by
      rw [add_assoc, fun_add_self, add_zero, betaFour_symm hT]) w
  simp only [add_right_comm _ (1 : Fin k → ZMod 2) w] at this ⊢
  exact this

noncomputable def cyclotomicFour (g : Gal(D.L/D.F)) : R := fourHom (B0198.Twists.cyclotomic D.L g)

theorem two_mul_cyclotomicFour (g : Gal(D.L/D.F)) : 2 * cyclotomicFour (D := D) g = 2 := by
  obtain ⟨u, hu⟩ : IsUnit (B0198.Twists.cyclotomic D.L g) := Units.isUnit _
  have e : cyclotomicFour (D := D) g * fourHom (u⁻¹ : ℤ_[2]ˣ) = 1 := by
    rw [cyclotomicFour, ← hu, ← map_mul, Units.mul_inv, map_one]
  have key : ∀ x y : R, x * y = 1 → 2 * x = 2 := by decide
  exact key _ _ e

theorem cyclotomicFour_mul (g h : Gal(D.L/D.F)) :
    cyclotomicFour (D := D) (g * h) = cyclotomicFour g * cyclotomicFour h := by
  unfold cyclotomicFour B0198.Twists.cyclotomic
  rw [← map_mul]
  congr 1
  rw [← Units.val_mul, ← map_mul]
  rfl

theorem cyclotomicFour_root (g : Gal(D.L/D.F)) :
    g • rootSystem D.L 2 = rootSystem D.L 2 ^ (cyclotomicFour (D := D) g).val := by
  rw [cyclotomic_root, cyclotomicFour, fourHom_apply, ZMod.val_natCast]
  congr 1
  exact (Nat.mod_eq_of_lt (lt_of_lt_of_eq (ZMod.val_lt _) (by norm_num))).symm

theorem levelMap_high (hT : IsStableLattice D.ρ T) (a₀ : SquareClass D.F) (w : Fin k → ZMod 2)
    (g : Gal(D.L/D.F)) {s : LevelModule D T k} (hs : s ∈ highSubgroup D T k) :
    levelMap hT a₀ w g s ∈ highSubgroup D T k := by
  obtain ⟨t, ht, hc⟩ := hs
  have hT2 : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T := hT.2
  let χ : ℤ := ((quadraticCharacter D.L a₀ g : ℤˣ) : ℤ)
  refine ⟨fun e => χ • latticeMap hT2 g (t (e + w)), fun e => ?_, fun ε => ?_⟩
  · rw [levelMap_apply, ht, twistedAction_mk hT]
    rfl
  · have e1 : latticeCorner ε (fun e => χ • latticeMap hT2 g (t (e + w))) =
        χ • latticeMap hT2 g (prefixSign ε w • latticeCorner ε t) := by
      unfold latticeCorner
      simp only [map_zsmul, map_sum, Finset.smul_sum, smul_smul]
      conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight w)]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [Equiv.coe_addRight]
      congr 1
      rw [prefixSign_add]
      linear_combination (-(χ * prefixSign ε e)) * prefixSign_mul_self ε w
    rw [e1, AddSubgroup.coe_zsmul]
    refine scaled_zsmul _ ?_
    change D.ρ g ((prefixSign ε w • latticeCorner ε t : Lat D T) : Space D.n) ∈ _
    rw [AddSubgroup.coe_zsmul, map_zsmul]
    exact scaled_zsmul _ (scaled_stable hT2 g (hc ε))

noncomputable def latticeLeft (hT : IsStableLattice D.ρ T) (y : Lat D T) : Lat D T →+ ℤ_[2] :=
  AddMonoidHom.mk' (fun x => latticeValue hT x y) fun a b => latticeValue_add_left hT a b y

noncomputable def latticeRight (hT : IsStableLattice D.ρ T) (x : Lat D T) : Lat D T →+ ℤ_[2] :=
  AddMonoidHom.mk' (fun y => latticeValue hT x y) fun a b => latticeValue_add_right hT x a b

theorem parseval (hT : IsStableLattice D.ρ T) (t : (Fin k → ZMod 2) → Lat D T) :
    (2 ^ k : ℤ_[2]) * ∑ e, latticeValue hT (t e) (t (e + 1)) =
      ∑ ε, (prefixSign ε 1 : ℤ_[2]) *
        latticeValue hT (latticeCorner ε t) (latticeCorner ε t) := by
  have expand : ∀ ε, latticeValue hT (latticeCorner ε t) (latticeCorner ε t) =
      ∑ a, ∑ b, ((prefixSign ε a * prefixSign ε b : ℤ) : ℤ_[2]) *
        latticeValue hT (t a) (t b) := by
    intro ε
    change latticeLeft hT _ (latticeCorner ε t) = _
    unfold latticeCorner
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_zsmul]
    change prefixSign ε a • latticeRight hT (t a) (∑ b, prefixSign ε b • t b) = _
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_zsmul, smul_smul, zsmul_eq_mul]
    rfl
  simp only [expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have orth : ∀ b, ∑ ε : Fin k → Bool, (prefixSign ε 1 : ℤ_[2]) *
      (((prefixSign ε a * prefixSign ε b : ℤ) : ℤ_[2]) * latticeValue hT (t a) (t b)) =
      ((if 1 + a + b = 0 then 2 ^ k else 0 : ℤ) : ℤ_[2]) * latticeValue hT (t a) (t b) := by
    intro b
    rw [← prefixSign_sum, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [prefixSign_add, prefixSign_add]
    push_cast
    ring
  simp only [orth]
  rw [Finset.sum_eq_single (a + 1)]
  · have h1 : (1 : Fin k → ZMod 2) + a + (a + 1) = 0 := by
      rw [show (1 : Fin k → ZMod 2) + a + (a + 1) = (a + a) + (1 + 1) by abel, fun_add_self,
        fun_add_self, add_zero]
    simp only [h1, ↓reduceIte]
    push_cast
    ring
  · intro b _ hb
    have h1 : ¬ ((1 : Fin k → ZMod 2) + a + b = 0) := by
      intro h
      apply hb
      have := eq_of_add_eq_zero (show (1 + a) + b = 0 from h)
      rw [this, add_comm]
    simp only [h1, ↓reduceIte, Int.cast_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem highSubgroup_isotropic (hT : IsStableLattice D.ρ T) (hk : 5 ≤ k) :
    Isotropic (levelRefinement hT (by omega : 0 < k)) (highSubgroup D T k) := by
  rintro s ⟨t, ht, hc⟩
  have h0 : 0 < k := by omega
  change levelQuadratic D T s = 0
  have hs : s = fun e => toResidue D T 2 (t e) := funext ht
  subst hs
  unfold levelQuadratic
  simp only [h0, ↓reduceDIte]
  simp only [betaFour_mk hT, ← map_sum]
  set S := ∑ e ∈ Finset.univ.filter (fun e : Fin k → ZMod 2 => e ⟨0, h0⟩ = 0),
    latticeValue hT (t e) (t (e + 1))
  have hdouble : ∑ e, latticeValue hT (t e) (t (e + 1)) = 2 * S := by
    rw [sum_double h0 _ fun e => by rw [add_assoc, fun_add_self, add_zero, latticeValue_symm],
      two_nsmul, two_mul]
  choose w hw using fun ε => (AddSubgroup.mem_map.mp (hc ε))
  have hcw : ∀ ε, latticeCorner ε t = (2 ^ (k - 1) : ℕ) • (⟨w ε, (hw ε).1⟩ : Lat D T) :=
    fun ε => Subtype.ext ((hw ε).2.symm.trans (by rfl))
  have hpar := parseval hT t
  simp only [hcw] at hpar
  have sq : ∀ ε, latticeValue hT ((2 ^ (k - 1) : ℕ) • (⟨w ε, (hw ε).1⟩ : Lat D T))
      ((2 ^ (k - 1) : ℕ) • (⟨w ε, (hw ε).1⟩ : Lat D T)) =
      2 ^ (k - 1) * (2 ^ (k - 1) * latticeValue hT ⟨w ε, (hw ε).1⟩ ⟨w ε, (hw ε).1⟩) := by
    intro ε
    change latticeLeft hT _ _ = _
    rw [map_nsmul, nsmul_eq_mul]
    change _ * latticeRight hT _ _ = _
    rw [map_nsmul, nsmul_eq_mul]
    push_cast
    rfl
  simp only [sq] at hpar
  set X := ∑ ε : Fin k → Bool, (prefixSign ε 1 : ℤ_[2]) *
    latticeValue hT ⟨w ε, (hw ε).1⟩ ⟨w ε, (hw ε).1⟩
  have hX : (2 : ℤ_[2]) ^ (k + 1) * S = 2 ^ (k + 1) * (2 ^ (k - 3) * X) := by
    have e1 : (2 : ℤ_[2]) ^ k * (2 * S) = 2 ^ (k - 1) * (2 ^ (k - 1) * X) := by
      rw [← hdouble, hpar, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      ring
    have e2 : (2 : ℤ_[2]) ^ (k - 1) * 2 ^ (k - 1) = 2 ^ (k + 1) * 2 ^ (k - 3) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    calc (2 : ℤ_[2]) ^ (k + 1) * S = 2 ^ k * (2 * S) := by ring
      _ = 2 ^ (k - 1) * (2 ^ (k - 1) * X) := e1
      _ = 2 ^ (k + 1) * (2 ^ (k - 3) * X) := by rw [← mul_assoc, e2, mul_assoc]
  have hS : S = 2 ^ (k - 3) * X := mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) hX
  rw [hS, map_mul, map_pow, map_ofNat]
  obtain ⟨m, hm⟩ : ∃ m, k - 3 = m + 2 := ⟨k - 5, by omega⟩
  rw [hm, pow_add, show (2 : R) ^ 2 = 0 by decide, mul_zero, zero_mul]

end B0198.Moment.Local
