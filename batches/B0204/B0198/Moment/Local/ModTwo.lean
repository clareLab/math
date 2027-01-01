module

public import B0198.Moment.Local.CornerComponents
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters

variable {D : Datum} {T : Set (Space D.n)} {k : ℕ}

theorem toZMod_congr {a b : ℤ_[2]} (h : PadicInt.toZModPow 1 a = PadicInt.toZModPow 1 b) :
    PadicInt.toZMod a = PadicInt.toZMod b := by
  have h1 : a - b ∈ RingHom.ker (PadicInt.toZModPow 1 : ℤ_[2] →+* ZMod (2 ^ 1)) := by
    rw [RingHom.mem_ker, map_sub, h, sub_self]
  rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, sub_eq_zero] at h1
  exact h1

theorem betaResidue_mk (hT : IsStableLattice D.ρ T) (x y : Lat D T) :
    betaResidue D T (toResidue D T 1 x) (toResidue D T 1 y) =
      PadicInt.toZMod (latticeValue hT x y) := by
  let p := fun b : ZMod 2 => ∃ x₁ y₁ : Lat D T, toResidue D T 1 x = toResidue D T 1 x₁ ∧
    toResidue D T 1 y = toResidue D T 1 y₁ ∧
    ∃ t : ℤ_[2], (t : ℚ_[2]) = normalScale D T * D.β x₁ y₁ ∧ b = PadicInt.toZMod t
  obtain ⟨x₁, y₁, hx, hy, t, ht, hb⟩ := Classical.epsilon_spec (p := p)
    ⟨_, x, y, rfl, rfl, latticeValue hT x y, rfl, rfl⟩
  change Classical.epsilon p = _
  rw [hb]
  have e : t = latticeValue hT x₁ y₁ := PadicInt.ext ht
  rw [toResidue_eq_iff] at hx hy
  rw [e]
  apply toZMod_congr
  rw [latticeValue_scaled_left hT x x₁ y₁ hx, latticeValue_scaled_right hT x y y₁ hy]

theorem betaResidue_add_right (hT : IsStableLattice D.ρ T) (x y y' : Residue D T 1) :
    betaResidue D T x (y + y') = betaResidue D T x y + betaResidue D T x y' := by
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y₁, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨y₂, rfl⟩ := QuotientAddGroup.mk_surjective y'
  rw [← QuotientAddGroup.mk_add]
  change betaResidue D T (toResidue D T 1 x₁) (toResidue D T 1 (y₁ + y₂)) =
    betaResidue D T (toResidue D T 1 x₁) (toResidue D T 1 y₁) +
      betaResidue D T (toResidue D T 1 x₁) (toResidue D T 1 y₂)
  rw [betaResidue_mk hT, betaResidue_mk hT, betaResidue_mk hT, latticeValue_add_right, map_add]

theorem two_fourHom (t : ℤ_[2]) : 2 * fourHom t = 2 * ((PadicInt.toZMod t).val : R) := by
  obtain ⟨n, hn, hmem⟩ := PadicInt.exists_mem_range t
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hmem
  obtain ⟨s, hs⟩ := hmem
  have ht : t = n + s * ((2 : ℕ) : ℤ_[2]) := by rw [hs]; ring
  rw [ht, map_add, map_add, map_mul, map_mul, map_natCast, map_natCast, map_natCast,
    map_natCast]
  generalize fourHom s = x
  generalize PadicInt.toZMod s = y
  interval_cases n <;> revert x y <;> decide

theorem two_betaFour (hT : IsStableLattice D.ρ T) (x y : Residue D T 2) :
    2 * betaFour D T x y =
      2 * ((betaResidue D T (residueMap D T 2 1 x) (residueMap D T 2 1 y)).val : R) := by
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y₁, rfl⟩ := QuotientAddGroup.mk_surjective y
  change 2 * betaFour D T (toResidue D T 2 x₁) (toResidue D T 2 y₁) =
    2 * ((betaResidue D T (residueMap D T 2 1 (toResidue D T 2 x₁))
      (residueMap D T 2 1 (toResidue D T 2 y₁))).val : R)
  rw [betaFour_mk hT, residueMap_mk (by omega), residueMap_mk (by omega), betaResidue_mk hT,
    two_fourHom]

def twice (x : ZMod 2) : R := 2 * (x.val : R)

theorem twice_add (x y : ZMod 2) : twice (x + y) = twice x + twice y := by
  revert x y; decide

theorem twice_neg (x : ZMod 2) : -twice x = twice x := by
  revert x; decide

theorem twice_mul (x y : ZMod 2) : twice (x * y) = (x.val : R) * twice y := by
  revert x y; decide

theorem twice_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    twice (∑ i ∈ s, f i) = ∑ i ∈ s, twice (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [twice]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, twice_add, ih]

noncomputable def residueLevel (s : LevelModule D T k) : PrefixRing D T k :=
  fun e => residueMap D T 2 1 (s e)

theorem two_levelPairing (hT : IsStableLattice D.ρ T) (s t : LevelModule D T k) :
    2 * levelPairing D T s t = twice (prefixPairing D T (residueLevel s) (residueLevel t)) := by
  unfold levelPairing prefixPairing
  rw [Finset.mul_sum, twice_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [two_betaFour hT]
  rfl

theorem two_levelQuadratic (hT : IsStableLattice D.ρ T) (hk : 0 < k) (s : LevelModule D T k) :
    2 * levelQuadratic D T s = twice (prefixQuadratic D T (residueLevel s)) := by
  unfold levelQuadratic prefixQuadratic
  simp only [hk, ↓reduceDIte]
  rw [Finset.mul_sum, twice_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [two_betaFour hT]
  rfl

theorem residue_one_add_self (x : Residue D T 1) : x + x = 0 := by
  rw [← two_nsmul]
  exact residue_pow_smul 1 x

theorem residue_one_unit_smul (z : ℤˣ) (x : Residue D T 1) : ((z : ℤˣ) : ℤ) • x = x := by
  rcases Int.units_eq_one_or z with rfl | rfl
  · simp
  · rw [Units.val_neg, Units.val_one, neg_smul, one_smul, neg_eq_iff_add_eq_zero,
      residue_one_add_self]

theorem residue_levelMap (hT : IsStableLattice D.ρ T) (a₀ : SquareClass D.F)
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (g : Gal(D.L/D.F)) (t : LevelModule D T k) :
    residueLevel (levelMap hT a₀ (fun i => η i g) g t) =
      prefixAction D T η g (residueLevel t) := by
  funext e
  unfold residueLevel prefixAction
  rw [levelMap_apply, residueMap_twisted hT (by omega)]
  unfold twistedAction
  exact residue_one_unit_smul _ _

theorem residueLevel_add (s t : LevelModule D T k) :
    residueLevel (s + t) = residueLevel s + residueLevel t := by
  funext e
  exact residueMap_add (by omega) _ _

theorem residueLevel_sub (s t : LevelModule D T k) :
    residueLevel (s - t) = residueLevel s - residueLevel t := by
  funext e
  exact residueMap_sub (by omega) _ _

theorem prefixAction_add (hT : IsStableLattice D.ρ T) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (g : Gal(D.L/D.F)) (s t : PrefixRing D T k) :
    prefixAction D T η g (s + t) = prefixAction D T η g s + prefixAction D T η g t := by
  funext e
  unfold prefixAction
  rw [residueAction_eq hT.2, Pi.add_apply, Pi.add_apply, map_add]

theorem prefix_zero_smul (s : PrefixRing D T k) : (0 : ZMod 2) • s = 0 :=
  funext fun e => zero_nsmul (s e)

theorem prefix_one_smul (s : PrefixRing D T k) : (1 : ZMod 2) • s = s :=
  funext fun e => one_nsmul (s e)

theorem prefix_add_self (s : PrefixRing D T k) : s + s = 0 :=
  funext fun e => residue_one_add_self (s e)

theorem prefix_neg (s : PrefixRing D T k) : -s = s :=
  neg_eq_of_add_eq_zero_left (prefix_add_self s)

theorem prefix_eq_of_add {s t : PrefixRing D T k} (h : s + t = 0) : s = t := by
  rw [← prefix_neg t]
  exact eq_neg_of_add_eq_zero_left h

theorem prefix_two_zsmul (s : PrefixRing D T k) : (2 : ℤ) • s = 0 := by
  rw [two_zsmul, prefix_add_self]

theorem prefixPairing_add_right (hT : IsStableLattice D.ρ T) (s t t' : PrefixRing D T k) :
    prefixPairing D T s (t + t') = prefixPairing D T s t + prefixPairing D T s t' := by
  unfold prefixPairing
  simp only [Pi.add_apply, betaResidue_add_right hT, Finset.sum_add_distrib]

theorem prefixPairing_zero_right (hT : IsStableLattice D.ρ T) (s : PrefixRing D T k) :
    prefixPairing D T s 0 = 0 := by
  have := prefixPairing_add_right hT s 0 0
  rw [add_zero] at this
  have h2 : ∀ x : ZMod 2, x = x + x → x = 0 := by decide
  exact h2 _ this

theorem prefixAction_zero (hT : IsStableLattice D.ρ T) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (g : Gal(D.L/D.F)) : prefixAction D T η g 0 = 0 := by
  funext e
  unfold prefixAction
  rw [residueAction_eq hT.2]
  exact map_zero _

theorem coefficient_defect (hT : IsStableLattice D.ρ T) (d : LowDatum D) (hd : d.lattice = T)
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (Z : Gal(D.L/D.F) → Extension (PrefixRing D d.lattice k)) (g h : Gal(D.L/D.F))
    (hf : f (g * h) = f g + prefixAction D d.lattice η g (f h))
    (hZ : Z (g * h) = Z g + extensionAction d η f g (Z h)) :
    ((Z g).2.1 + (Z g).2.2 • f g) +
      (if (Z g).2.2 = 1 then prefixAction D d.lattice η g (f h) -
          prefixAction D d.lattice η g ((Z h).2.1 + (Z h).2.2 • f h)
        else prefixAction D d.lattice η g ((Z h).2.1 + (Z h).2.2 • f h)) -
      ((Z (g * h)).2.1 + (Z (g * h)).2.2 • f (g * h)) = 0 := by
  subst hd
  have h1 : (Z (g * h)).2.1 = (Z g).2.1 + (prefixAction D d.lattice η g (Z h).2.1 +
      (Z h).2.2 • f g) := by rw [hZ]; rfl
  have h2 : (Z (g * h)).2.2 = (Z g).2.2 + (Z h).2.2 := by rw [hZ]; rfl
  rw [h1, h2, hf]
  have o : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod_two_cases (Z g).2.2 with hg | hg <;> rcases zmod_two_cases (Z h).2.2 with hh | hh <;>
  · simp only [hg, hh, o, add_zero, zero_add, prefix_zero_smul, prefix_one_smul,
      prefixAction_add hT, ↓reduceIte, zero_ne_one, sub_eq_add_neg,
      neg_add_rev, prefix_neg]
    abel_nf
    simp only [two_zsmul, prefix_add_self, add_zero]

theorem coefficient_pairing (hT : IsStableLattice D.ρ T) (s t t' : PrefixRing D T k) (u : ZMod 2) :
    prefixPairing D T s (t + u • t') =
      prefixPairing D T s t + u * prefixPairing D T s t' := by
  rcases zmod_two_cases u with rfl | rfl
  · rw [prefix_zero_smul, add_zero, zero_mul, add_zero]
  · rw [prefix_one_smul, one_mul, prefixPairing_add_right hT]

theorem coefficient_centre (d : LowDatum D) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (Z : Gal(D.L/D.F) → Extension (PrefixRing D d.lattice k)) (g h : Gal(D.L/D.F))
    (hZ : Z (g * h) = Z g + extensionAction d η f g (Z h)) :
    (Z (g * h)).1 = (Z g).1 + (Z h).1 + prefixPairing D d.lattice (f g)
      (prefixAction D d.lattice η g (Z h).2.1) +
        (Z h).2.2 * prefixQuadratic D d.lattice (f g) := by
  rw [hZ]
  change (Z g).1 + ((Z h).1 + _ + _) = _
  ring

end B0198.Moment.Local
