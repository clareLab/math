module

public import B0198.Moment.Local.InvolutionInterpolant
public import B0198.RamifiedCharacters.Algebra.InvolutionPrimitive
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters

variable {D : Datum} {T : Set (Space D.n)} {k n : ℕ}

theorem cyclotomic_of_trivial (hT : IsStableLattice D.ρ T) {K : ℕ} {g : Gal(D.L/D.F)}
    (hg : ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T K) :
    PadicInt.toZModPow K (B0198.Twists.cyclotomic D.L g) = 1 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := (normalScale_property hT).2.2.1
  let x₀ : Lat D T := ⟨x, AddSubgroup.subset_closure hx⟩
  let y₀ : Lat D T := ⟨y, AddSubgroup.subset_closure hy⟩
  let x₁ : Lat D T := ⟨D.ρ g x, lat_stable hT.2 g x₀.2⟩
  let y₁ : Lat D T := ⟨D.ρ g y, lat_stable hT.2 g y₀.2⟩
  have h1 : latticeValue hT x₀ y₀ = 1 := PadicInt.ext (by
    rw [latticeValue_coe, PadicInt.coe_one]
    exact hxy)
  have h2 : latticeValue hT x₁ y₁ = B0198.Twists.cyclotomic D.L g * latticeValue hT x₀ y₀ := by
    apply PadicInt.ext
    push_cast [latticeValue_coe]
    change normalScale D T * D.β (D.ρ g x) (D.ρ g y) = _
    rw [D.cyc]
    ring
  have e1 := latticeValue_scaled_left hT x₀ x₁ y₁ (hg x x₀.2)
  have e2 := latticeValue_scaled_right hT x₀ y₀ y₁ (hg y y₀.2)
  rw [h2, h1, mul_one] at e1
  rw [e1, e2, h1, map_one]

theorem cyclotomicFour_of_trivial (hT : IsStableLattice D.ρ T) {K : ℕ} (hK : 2 ≤ K)
    {g : Gal(D.L/D.F)} (hg : ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T K) :
    cyclotomicFour (D := D) g = 1 := by
  have e : PadicInt.toZModPow 2 (B0198.Twists.cyclotomic D.L g) = 1 := by
    rw [← PadicInt.zmod_cast_comp_toZModPow 2 K hK, RingHom.comp_apply,
      cyclotomic_of_trivial hT hg, map_one]
  calc cyclotomicFour (D := D) g
        = ((PadicInt.toZModPow 2 (B0198.Twists.cyclotomic D.L g)).val : R) := fourHom_apply _
    _ = ((1 : ZMod (2 ^ 2)).val : R) := by rw [e]
    _ = 1 := by decide

noncomputable def levelShift (w : Fin k → ZMod 2) : LevelModule D T k →+ LevelModule D T k where
  toFun t e := t (e + w)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem levelShift_apply (w : Fin k → ZMod 2) (t : LevelModule D T k) (e : Fin k → ZMod 2) :
    levelShift w t e = t (e + w) := rfl

theorem levelShift_twice (w : Fin k → ZMod 2) (t : LevelModule D T k) :
    levelShift w (levelShift w t) = t := by
  funext e
  rw [levelShift_apply, levelShift_apply, add_assoc, fun_add_self, add_zero]

theorem betaFour_neg_left (hT : IsStableLattice D.ρ T) (x y : Residue D T 2) :
    betaFour D T (-x) y = -betaFour D T x y := by
  have h0 : betaFour D T 0 y = 0 := by
    have h := betaFour_add_left hT 0 0 y
    rw [add_zero] at h
    exact eq_zero_of_self_add h
  have h := betaFour_add_left hT (-x) x y
  rw [neg_add_cancel, h0] at h
  linear_combination -h

theorem betaFour_neg (hT : IsStableLattice D.ρ T) (x y : Residue D T 2) :
    betaFour D T (-x) (-y) = betaFour D T x y := by
  rw [betaFour_neg_left hT, betaFour_symm hT x (-y), betaFour_neg_left hT, neg_neg,
    betaFour_symm hT]

theorem levelPairing_shift (w : Fin k → ZMod 2) (x y : LevelModule D T k) :
    levelPairing D T (levelShift w x) (levelShift w y) = levelPairing D T x y := by
  unfold levelPairing
  rw [← Equiv.sum_comp (Equiv.addRight w) (fun e => betaFour D T (x e) (y (e + 1)))]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Equiv.coe_addRight, levelShift_apply]
  rw [add_right_comm]

theorem levelPairing_involution (hT : IsStableLattice D.ρ T) (b : Bool) (w : Fin k → ZMod 2)
    (x y : LevelModule D T k) :
    levelPairing D T (signMap (M := LevelModule D T k) b (levelShift w x))
      (signMap (M := LevelModule D T k) b (levelShift w y)) =
      levelPairing D T x y := by
  cases b
  · exact levelPairing_shift w x y
  · change levelPairing D T (-levelShift w x) (-levelShift w y) = _
    rw [← levelPairing_shift w x y]
    unfold levelPairing
    refine Finset.sum_congr rfl fun e _ => ?_
    exact betaFour_neg hT _ _

def prefixVector (i₀ : Fin k) : CubeGroup k := (Pi.single i₀ 1, 0, 0)

def flipAt (i₀ : Fin k) (ε : Corner k) : Corner k := (Function.update ε.1 i₀ (!ε.1 i₀), ε.2)

theorem flipAt_pos (i₀ : Fin k) (ε : Corner k) : (flipAt i₀ ε).1 i₀ = !ε.1 i₀ :=
  Function.update_self _ _ _

theorem prefixSign_single (ε : Fin k → Bool) (i₀ : Fin k) :
    prefixSign ε (Pi.single i₀ 1) = if ε i₀ then -1 else 1 := by
  classical
  rw [prefixSign_eq, Finset.sum_eq_single i₀]
  · rw [Pi.single_eq_same]
    cases ε i₀ <;> rfl
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb]
    cases ε b <;> rfl
  · intro h
    exact absurd (Finset.mem_univ i₀) h

theorem cornerSign_prefixVector (i₀ : Fin k) (ε : Corner k) :
    cornerSign ε (prefixVector i₀) = if ε.1 i₀ then -1 else 1 := by
  rw [cornerSign_split]
  change prefixSign ε.1 (Pi.single i₀ 1) * zmodSign (if ε.2.1 then 0 else 0) *
    zmodSign (if ε.2.2 then 0 else 0) = _
  rw [prefixSign_single, ite_self, ite_self, zmodSign_zero, mul_one, mul_one]

theorem cornerSign_flipAt (i₀ : Fin k) (ε : Corner k) (e : CubeGroup k) :
    cornerSign (flipAt i₀ ε) e = cornerSign ε e * zmodSign (e.1 i₀) := by
  classical
  have hp : prefixSign (Function.update ε.1 i₀ (!ε.1 i₀)) e.1 =
      prefixSign ε.1 e.1 * zmodSign (e.1 i₀) := by
    unfold prefixSign
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∏ i ∈ Finset.univ.erase i₀,
        zmodSign (if Function.update ε.1 i₀ (!ε.1 i₀) i then e.1 i else 0) =
        ∏ i ∈ Finset.univ.erase i₀, zmodSign (if ε.1 i then e.1 i else 0) :=
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest, Function.update_self]
    cases ε.1 i₀
    · change zmodSign (e.1 i₀) * _ = zmodSign 0 * _ * zmodSign (e.1 i₀)
      rw [zmodSign_zero]
      ring
    · change zmodSign 0 * _ = zmodSign (e.1 i₀) * _ * zmodSign (e.1 i₀)
      rw [zmodSign_zero]
      linear_combination (-(∏ i ∈ Finset.univ.erase i₀, zmodSign (if ε.1 i then e.1 i else 0))) *
        zmodSign_mul_self (e.1 i₀)
  have e1 := cornerSign_split (flipAt i₀ ε) e
  change cornerSign (flipAt i₀ ε) e = prefixSign (Function.update ε.1 i₀ (!ε.1 i₀)) e.1 *
    zmodSign (if ε.2.1 then e.2.1 else 0) * zmodSign (if ε.2.2 then e.2.2 else 0) at e1
  rw [e1, cornerSign_split ε e, hp]
  ring

theorem components_ringShift_prefix (w : Fin k → ZMod 2) (x : GroupRing D T k n) :
    components (ringShift (w, 0, 0) x) =
      diagonalAction (levelShift (D := D) (T := T) w) (components x) := by
  refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_)
    (Prod.ext (funext fun e => ?_) (funext fun e => ?_))) <;> rfl

theorem components_signMap (hn : 2 ≤ n) (b : Bool) (x : GroupRing D T k n) :
    components (signMap b x) = signMap b (components x) := by
  cases b
  · rfl
  · exact map_neg (componentsHom hn) x

theorem diagonalAction_signMap {V : Type} [AddCommGroup V] (b : Bool) (f : V →+ V)
    (x : Coefficients V) :
    diagonalAction ((signMap b).comp f) x = signMap b (diagonalAction f x) := by
  cases b <;> rfl

theorem components_cyclicSum (hn : 2 ≤ n) (t : Bool) (u v : GroupRing D T k n)
    (g : InertiaProduct (k + 4)) :
    components (cyclicSum t u v g) = cyclicSum t (components u) (components v) g := by
  unfold cyclicSum
  rw [components_add hn, components_nsmul hn, components_nsmul hn]

theorem translate_zero_bits {V : Type} [AddCommGroup V] (x : Coefficients V) :
    translate ⟨false, false⟩ x = x := by
  obtain ⟨f, y, z, e⟩ := x
  rfl

theorem lowerPart_prefix (hn : 2 ≤ n) (i₀ : Fin k) (x : GroupRing D T k n) :
    components (lowerPart (fun e : CubeGroup k => e.1 i₀) x) =
      (fun e => if e i₀ = 0 then (components x).1 e else 0,
        fun e => if e i₀ = 0 then (components x).2.1 e else 0,
        fun e => if e i₀ = 0 then (components x).2.2.1 e else 0,
        fun e => if e i₀ = 0 then (components x).2.2.2 e else 0) := by
  refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_)
    (Prod.ext (funext fun e => ?_) (funext fun e => ?_))) <;>
  by_cases h : e i₀ = 0 <;> simp [components, lowerPart, h, residueMap_zero hn]

theorem residue_cyclicSum {T' : Set (Space D.n)} (t : Bool)
    (A B : Coefficients (LevelModule D T' k)) (x : InertiaProduct (k + 4))
    (sel : Coefficients (LevelModule D T' k) →+ LevelModule D T' k) (e : Fin k → ZMod 2) :
    residueMap D T' 2 1 (sel (cyclicSum t A B x) e) =
      inertiaMultiplicity x • residueMap D T' 2 1 (sel A e) +
        frobeniusMultiplicity t x • residueMap D T' 2 1 (sel B e) := by
  unfold cyclicSum
  rw [map_add, map_nsmul, map_nsmul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    residueMap_eq (by omega), map_add, map_nsmul, map_nsmul]

def secondCoordinate {V : Type} [AddCommGroup V] : Coefficients V →+ V where
  toFun x := x.2.1
  map_zero' := rfl
  map_add' _ _ := rfl

def thirdCoordinate {V : Type} [AddCommGroup V] : Coefficients V →+ V where
  toFun x := x.2.2.1
  map_zero' := rfl
  map_add' _ _ := rfl

theorem prefix_place_entry_lift (hcol : Main.LocalColumnLaws) :
    PrefixPlaceEntryFrobenius := by
  intro D d k hk p odd hS hρ τ φ hτ hφ i₀ lam t a₀ η f Z₁ Z₂ a c C hL hη hητ hηφ hχτ hχφ hZ hev
    hsel hcφ
  classical
  have hT := lowDatum_stable d
  obtain ⟨w, hw⟩ := hsel
  have hL' := hL
  obtain ⟨-, -, -, -, hηadd, -, -, -, -, -, hClc, hCc, -, hY1, hY2⟩ := hL'
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
  have hx : τ.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) := by
    rw [hτ]
    exact (selTau_spec p odd).1
  have mx : ∃ c : D.F, ∃ z : D.L, z ^ 2 = algebraMap D.F D.L c ∧ τ.1 z ≠ z := by
    rw [hτ]
    exact (selTau_spec p odd).2
  have hy := frobenius_lift_spec odd hφ
  obtain ⟨π, hπ, -, πτ, πφ, -⟩ := quadratic_inertia_product D.F D.L p (primeAbove D.L p) odd
    over.1 over.2 τ φ hx mx hy (k + 4) (by omega)
  have hvec : ∀ g : decomposition D.L (.inl p),
      localVector η Z₁ Z₂ g.1 = ((fun i => η i g.1), 0, 0) := by
    intro g
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change (Z₁ g.1).2.2 = 0
      simp [(hZ g).1]
    · change (Z₂ g.1).2.2 = 0
      simp [(hZ g).2]
  have hητ' : (fun i => η i τ.1) = Pi.single i₀ 1 := funext fun i => by
    show η i τ.1 = (Pi.single i₀ (1 : ZMod 2) : Fin k → ZMod 2) i
    by_cases hi : i = i₀
    · subst hi
      rw [Pi.single_eq_same, hητ]
    · rw [Pi.single_eq_of_ne hi, hη τ i hi]
  have hwτ : localVector η Z₁ Z₂ τ.1 = prefixVector i₀ := by
    rw [hvec]
    exact congrArg (fun v => (v, (0 : ZMod 2), (0 : ZMod 2))) hητ'
  have hwφ : localVector η Z₁ Z₂ φ.1 = if t then prefixVector i₀ else 0 := by
    rw [hvec]
    cases t
    · refine Prod.ext (funext fun i => ?_) rfl
      change η i φ.1 = 0
      by_cases hi : i = i₀
      · subst hi
        simp [hηφ]
      · exact hη φ i hi
    · refine Prod.ext (funext fun i => ?_) rfl
      change η i φ.1 = (Pi.single i₀ (1 : ZMod 2) : Fin k → ZMod 2) i
      by_cases hi : i = i₀
      · subst hi
        rw [Pi.single_eq_same]
        simp [hηφ]
      · rw [Pi.single_eq_of_ne hi, hη φ i hi]
  obtain ⟨Cl, hCl, hform⟩ := involution_interpolant hcol hk odd hS hρ hτ hy hL (prefixVector i₀)
    (fun ε => ε.1 i₀) (fun ε => cornerSign_prefixVector i₀ ε) (fun e => e.1 i₀) (flipAt i₀)
    (fun ε => flipAt_pos i₀ ε) (fun ε e => cornerSign_flipAt i₀ ε e) lam t hwτ hwφ hχτ hχφ
    (fun ε h => hev ε h) w (fun ε h => hw ε h) hcφ π hπ πτ πφ
  refine ⟨Cl, hCl, fun q Tm hq => ⟨level_cocycle hk hL hCl hq, ?_⟩⟩
  obtain ⟨iso, -, hQ, hΛ⟩ := level_laws (by omega) hηadd hq
  have cyc1 : ∀ g : decomposition D.L (.inl p), cyclotomicFour (D := D) g.1 = 1 :=
    fun g => cyclotomicFour_of_trivial hT (by omega) (hρ g)
  have hTB : ∀ g x y, q.B (Tm g x) (Tm g y) = q.B x y := fun g x y => by
    rw [refinement_similitude q (Tm g) _ (hQ g) x y, cyc1, one_mul]
  let σ' : LevelModule D d.lattice k →+ LevelModule D d.lattice k :=
    (signMap lam).comp (levelShift (Pi.single i₀ 1))
  have hσ' : Function.Involutive σ' := fun x => by
    change signMap lam (levelShift _ (signMap lam (levelShift _ x))) = x
    cases lam
    · exact levelShift_twice _ x
    · change -levelShift _ (-levelShift _ x) = x
      rw [map_neg, neg_neg, levelShift_twice]
  have hσB : ∀ x y, q.B (σ' x) (σ' y) = q.B x y := fun x y => by
    rw [hq.1, hq.1]
    exact levelPairing_involution hT lam _ x y
  have hcomp : ∀ z : GroupRing D d.lattice k (k + 4),
      components (signMap (M := GroupRing D d.lattice k (k + 4)) lam
        (ringShift (prefixVector i₀) z)) =
        diagonalAction σ' (components z) := fun z => by
    rw [components_signMap (by omega), prefixVector, components_ringShift_prefix]
    exact (diagonalAction_signMap lam _ _).symm
  let Tτ : GroupRing D d.lattice k (k + 4) := Pi.single 0 (toResidue D d.lattice (k + 4) w)
  let Tφ : GroupRing D d.lattice k (k + 4) := lowerPart (fun e : CubeGroup k => e.1 i₀) (C φ)
  let U : Coefficients (LevelModule D d.lattice k) := ((components Tτ).1, 0, 0, 0)
  let V := components Tφ
  have hA : components (Tτ + signMap lam (ringShift (prefixVector i₀) Tτ)) =
      U + diagonalAction σ' U :=
    (components_add (by omega) _ _).trans (by
      rw [hcomp]
      exact congrArg (fun x => x + diagonalAction σ' x) (components_single (by omega) _))
  have hB : components (Tφ - signMap lam (ringShift (prefixVector i₀) Tφ)) =
      V - diagonalAction σ' V :=
    (components_sub (by omega) _ _).trans (congrArg (V - ·) (hcomp Tφ))
  have hc' : ∀ g, components (Cl g) =
      cyclicSum t (U + diagonalAction σ' U) (V - diagonalAction σ' V) (π g) := by
    intro g
    rw [hform g, components_cyclicSum (by omega)]
    exact congrArg₂ (fun x y => cyclicSum t x y (π g)) hA hB
  have hbits : ∀ g : decomposition D.L (.inl p),
      cubeBits (localVector η Z₁ Z₂ g.1) = ⟨false, false⟩ := fun g => by
    rw [hvec]
    rfl
  have hcr : ∀ g h : decomposition D.L (.inl p),
      (cyclicSum t (U + diagonalAction σ' U) (V - diagonalAction σ' V) ∘ π) (g * h) =
      (cyclicSum t (U + diagonalAction σ' U) (V - diagonalAction σ' V) ∘ π) g +
        diagonalAction (Tm g)
          ((cyclicSum t (U + diagonalAction σ' U) (V - diagonalAction σ' V) ∘ π) h) := by
    intro g h
    have e := interpolant_components hCl hq g h
    rw [hbits, translate_zero_bits, hc', hc', hc'] at e
    exact e
  have hV : ∀ (sel : Coefficients (LevelModule D d.lattice k) →+ LevelModule D d.lattice k),
      (∀ x, sel (diagonalAction σ' x) = σ' (sel x)) → sel U = 0 →
      (∀ x : GroupRing D d.lattice k (k + 4), ∀ e,
        sel (components (lowerPart (fun e : CubeGroup k => e.1 i₀) x)) e =
          if e i₀ = 0 then sel (components x) e else 0) →
      (∀ g : decomposition D.L (.inl p),
        residueMap D d.lattice 2 1 (sel (components (C g)) 0) = 0) →
      ∀ g : decomposition D.L (.inl p), residueMap D d.lattice 2 1
        (sel (components (C g) - cyclicSum t (U + diagonalAction σ' U)
          (V - diagonalAction σ' V) (π g)) 0) = 0 := by
    intro sel hselσ hselU hsel hC g
    have hA0 : sel (U + diagonalAction σ' U) 0 = 0 := by
      simp only [map_add, hselσ, hselU, map_zero, add_zero, Pi.zero_apply]
    have h1 : levelShift (Pi.single i₀ 1) (sel V) 0 = 0 := by
      rw [levelShift_apply, zero_add]
      change sel (components (lowerPart (fun e : CubeGroup k => e.1 i₀) (C φ)))
        (Pi.single i₀ 1) = 0
      rw [hsel, Pi.single_eq_same]
      simp
    have h2 : signMap lam (levelShift (Pi.single i₀ 1) (sel V)) 0 = 0 := by
      cases lam
      · exact h1
      · change -(levelShift (Pi.single i₀ 1) (sel V) 0) = 0
        rw [h1, neg_zero]
    have hB0 : sel (V - diagonalAction σ' V) 0 = sel (components (C φ)) 0 := by
      rw [map_sub, hselσ, Pi.sub_apply]
      change sel V 0 - signMap lam (levelShift (Pi.single i₀ 1) (sel V)) 0 = _
      rw [h2, sub_zero]
      change sel (components (lowerPart (fun e : CubeGroup k => e.1 i₀) (C φ))) 0 = _
      rw [hsel]
      simp
    rw [map_sub, Pi.sub_apply, residueMap_sub (by omega), residue_cyclicSum t _ _ (π g) sel 0,
      hA0, hB0, hC g, hC φ, residueMap_zero (by omega), smul_zero, smul_zero, add_zero,
      sub_zero]
  have hZC : ∀ g : decomposition D.L (.inl p),
      residueMap D d.lattice 2 1 ((components (C g)).2.1 0) = 0 ∧
        residueMap D d.lattice 2 1 ((components (C g)).2.2.1 0) = 0 := by
    intro g
    rw [hY1, hY2, (hZ g).1, (hZ g).2]
    change (0 : Residue D d.lattice 1) + (0 : ZMod 2) • f g.1 0 = 0 ∧
      (0 : Residue D d.lattice 1) + (0 : ZMod 2) • f g.1 0 = 0
    rw [show (0 : ZMod 2) • f g.1 0 = 0 from zero_nsmul _, add_zero]
    exact ⟨rfl, rfl⟩
  have hdef : ∀ g, Defect (highSubgroup D d.lattice k) (components (C g) -
      (cyclicSum t (U + diagonalAction σ' U) (V - diagonalAction σ' V) ∘ π) g) := by
    intro g
    change Defect _ (components (C g) -
      cyclicSum t (U + diagonalAction σ' U) (V - diagonalAction σ' V) (π g))
    rw [← hc', ← components_sub (by omega)]
    refine defect_of_corners (by omega) (by omega) _ (fun ε => ?_) ?_ ?_
    · rw [specialization_sub, residueMap_sub (by omega), hCc, (hCl.2.2 ε).2, sub_self]
    · rw [components_sub (by omega), hc']
      exact hV secondCoordinate (fun x => rfl) rfl
        (fun x e => congrFun (congrArg (fun y => y.2.1) (lowerPart_prefix (by omega) i₀ x)) e)
        (fun g => (hZC g).1) g
    · rw [components_sub (by omega), hc']
      exact hV thirdCoordinate (fun x => rfl) rfl
        (fun x e => congrFun (congrArg (fun y => y.2.2.1) (lowerPart_prefix (by omega) i₀ x)) e)
        (fun g => (hZC g).2) g
  have key := involution_primitive q (highSubgroup D d.lattice k) iso Tm
    (fun g v hv => hΛ g v hv) hTB σ' hσ' hσB (n := k + 4) (by omega) π t U.1 V
    (fun g => components (C g)) (fun g => ((Z₁ g.1).1.val : R)) hcr hdef
  let F : GroupRing D d.lattice k (k + 4) × InertiaProduct (k + 4) → R := fun x =>
    (frobeniusMultiplicity true x.2 : R) * contraction q V (V - diagonalAction σ' V) -
      pair q (components x.1) (components x.1 -
        cyclicSum t (U + diagonalAction σ' U) (V - diagonalAction σ' V) x.2)
  have hF : IsLocallyConstant fun g : decomposition D.L (.inl p) => F (C g, π g) :=
    (hClc.prodMk hπ).comp F
  refine unit_boundary (.inl p) _ (fun g => F (C g, π g)) hF fun g h => ?_
  have e1 : (fun g : decomposition D.L (.inl p) => cubeBits (localVector η Z₁ Z₂ g.1)) =
      fun _ => ⟨false, false⟩ := funext hbits
  have e2 : (fun g => components (Cl g)) =
      cyclicSum t (U + diagonalAction σ' U) (V - diagonalAction σ' V) ∘ π := funext hc'
  have hJ : levelCochain q Tm (fun g => (Z₁ g.1).2.2) (fun g => (Z₂ g.1).2.2)
      (fun g => (Z₁ g.1).1) C Cl g h = transportedCochain q Tm (fun _ => ⟨false, false⟩)
        (fun g => components (C g))
        (cyclicSum t (U + diagonalAction σ' U) (V - diagonalAction σ' V) ∘ π)
        (fun g => ((Z₁ g.1).1.val : R)) g h := by
    rw [levelCochain_eq (η := η), e1, e2]
    rfl
  rw [cyc1, one_mul, hJ]
  exact key g h

theorem prefix_place_entry (hcol : Main.LocalColumnLaws) : PrefixPlaceEntry :=
  fun D d k hk p odd hS hρ τ φ hτ hφ =>
    prefix_place_entry_lift hcol D d k hk p odd hS hρ τ φ hτ (Or.inl hφ)

end B0198.Moment.Local
