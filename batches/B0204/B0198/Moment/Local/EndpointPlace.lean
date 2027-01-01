module

public import B0198.Moment.Local.EndpointAlgebra
public import B0198.RamifiedCharacters.Arithmetic.LocalComparison
public import B0198.RamifiedCharacters.Arithmetic.DoubleCoordinateTest
public import B0198.Cohomology.GlobalParity
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters

variable {D : Datum} {T : Set (Space D.n)} {k n : ℕ}

theorem cyclicSum_inertiaBasis {M : Type} [AddCommGroup M] (t : Bool) (u v : M) :
    cyclicSum t u v (inertiaBasis n) = u := by
  have h1 : inertiaMultiplicity (inertiaBasis n) = 1 := rfl
  have h2 : (inertiaBasis n).2.toAdd.val = 0 := ZMod.val_zero
  unfold cyclicSum frobeniusMultiplicity
  rw [h1, h2]
  cases t <;> simp

theorem frobenius_val (hn : 0 < n) : (frobeniusBasis n).2.toAdd.val = 1 := by
  have : Fact (1 < 2 ^ n) := ⟨Nat.one_lt_two_pow hn.ne'⟩
  exact ZMod.val_one (2 ^ n)

theorem cyclicSum_frobeniusBasis (hn : 0 < n) {M : Type} [AddCommGroup M] (t : Bool) (u v : M) :
    cyclicSum t u v (frobeniusBasis n) = v := by
  have h1 : inertiaMultiplicity (frobeniusBasis n) = 0 := rfl
  unfold cyclicSum frobeniusMultiplicity
  rw [h1, frobenius_val hn]
  cases t <;> simp

theorem levelQuadratic_const (hk : 3 ≤ k) (y : Residue D T 2) :
    levelQuadratic D T (fun _ : Fin k → ZMod 2 => y) = 0 := by
  have h0 : 0 < k := by omega
  unfold levelQuadratic
  simp only [h0, ↓reduceDIte]
  rw [Finset.sum_const]
  have hc := sum_double h0 (fun _ : Fin k → ZMod 2 => (1 : ℕ)) (fun _ => rfl)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin] at hc
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have hcard : (Finset.univ.filter (fun e : Fin (m + 3) → ZMod 2 => e ⟨0, h0⟩ = 0)).card =
      4 * 2 ^ m := by
    apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
    rw [← hc, pow_add]
    ring
  rw [hcard, nsmul_eq_mul, Nat.cast_mul, show ((4 : ℕ) : R) = 0 by decide, zero_mul, zero_mul]

theorem transverse_nsmul {V : Type} [AddCommGroup V] (b : Bool) (m : ℕ) (v : V) :
    transverse b (m • v) = m • transverse b v := by
  cases b <;> simp [transverse, interchange]

theorem transverse_add {V : Type} [AddCommGroup V] (b : Bool) (v w : V) :
    transverse b (v + w) = transverse b v + transverse b w := by
  cases b <;> simp [transverse, interchange]

theorem transverse_fst {V : Type} [AddCommGroup V] (b : Bool) (v : V) :
    (transverse b v).1 = 0 := by
  cases b <;> rfl

theorem transverse_zero {V : Type} [AddCommGroup V] (b : Bool) :
    transverse b (0 : V) = 0 := by
  cases b <;> rfl

theorem interchange_fst {V : Type} [AddCommGroup V] (b : Bool) (P : Coefficients V) :
    (interchange b P).1 = P.1 := by
  cases b <;> rfl

theorem interchange_interchange {V : Type} [AddCommGroup V] (b : Bool) (P : Coefficients V) :
    interchange b (interchange b P) = P := by
  cases b <;> rfl

theorem interchange_sub {V : Type} [AddCommGroup V] (b : Bool) (P Q : Coefficients V) :
    interchange b (P - Q) = interchange b P - interchange b Q := by
  cases b <;> rfl

theorem interchange_add_transverse {V : Type} [AddCommGroup V] (b : Bool) (a y z d v : V) :
    interchange b (a, y, z, d) + transverse b v = interchange b (a, y, z + v, d) := by
  cases b <;> simp [interchange, transverse]

theorem double_interchange {V : Type} [AddCommGroup V] (b : Bool) (Y : Coefficients V)
    (h : doubleCoordinates (interchange b Y) = 0) : doubleCoordinates Y = 0 := by
  cases b
  · exact h
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => x.2.2) h
    have h3 := congrArg (fun x => x.2.1) h
    exact Prod.ext h1 (Prod.ext h2 h3)

theorem sign_apply_fun {ι V : Type} [AddCommGroup V] (lam : Bool) (x : ι → V) (e : ι) :
    (sign lam x) e = sign lam (x e) := by
  cases lam <;> rfl

theorem diagonal_sign {V : Type} [AddCommGroup V] (f : V →+ V) (s : Bool)
    (hf : ∀ x, f x = sign s x) (y : Coefficients V) : diagonalAction f y = sign s y := by
  obtain ⟨x1, x2, x3, x4⟩ := y
  change (f x1, f x2, f x3, f x4) = _
  rw [hf, hf, hf, hf]
  cases s <;> rfl

theorem residue_sign (lam : Bool) {T' : Set (Space D.n)} (x : Residue D T' 2) :
    residueMap D T' 2 1 (sign lam x) = residueMap D T' 2 1 x := by
  cases lam
  · rfl
  · change residueMap D T' 2 1 (-x) = _
    rw [residueMap_neg (by omega)]
    exact neg_eq_of_add_eq_zero_right (residue_one_add_self _)

theorem residue_sign_sub (lam : Bool) {T' : Set (Space D.n)} (x : Residue D T' 2) :
    residueMap D T' 2 1 (x - sign lam x) = 0 := by
  rw [residueMap_sub (by omega), residue_sign, sub_self]

theorem residue_sub_sign_sub (lam : Bool) {T' : Set (Space D.n)} (P x : Residue D T' 2) :
    residueMap D T' 2 1 (P - (x - sign lam x)) = residueMap D T' 2 1 P := by
  rw [residueMap_sub (by omega), residue_sign_sub, sub_zero]

theorem residue_add_sign (lam : Bool) {T' : Set (Space D.n)} (x : Residue D T' 2) :
    residueMap D T' 2 1 (x + sign lam x) = 0 := by
  rw [residueMap_add (by omega), residue_sign, residue_one_add_self]

theorem residue_single (y : Residue D T 2) (e : Fin k → ZMod 2) :
    residueMap D T 2 1 ((Pi.single 0 y : LevelModule D T k) e) =
      (Pi.single 0 (residueMap D T 2 1 y) : PrefixRing D T k) e := by
  by_cases he : e = 0
  · subst he
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne he, residueMap_zero (by omega)]

theorem residue_eq_of_add {x y : Residue D T 1} (h : x + y = 0) : x = y := by
  have e := congrArg (· + y) h
  simp only [zero_add] at e
  rw [add_assoc, residue_one_add_self, add_zero] at e
  exact e

theorem lowerPart_fst_add (hn : 2 ≤ n) (b : Bool) (x : GroupRing D T k n)
    (e : Fin k → ZMod 2) :
    (components (lowerPart (endCoord b) x)).1 e + (interchange b (components x)).2.1 e =
      (components x).1 e := by
  have ra := residueMap_add (T := T) hn
  cases b <;> simp [components, lowerPart, endCoord, interchange, ra, residueMap_zero hn] <;> abel

theorem endpoint_entry_lift (hcol : Main.LocalColumnLaws) : EndpointEntryFrobenius := by
  intro D d k hk p odd hS hρ τ φ hτ hφ b lam t s a₀ η f Z₁ Z₂ a c C hL Z Z' sel hvan hZτ hZφ
    hZ'τ hZs hfτ hfφ hχτ hχφ hev hsel hcφ
  classical
  have hT := lowDatum_stable d
  obtain ⟨w, hws, hw⟩ := hsel
  have hL' := hL
  obtain ⟨-, -, -, -, hηadd, hfcr, hZ1, -, -, -, hClc, hCc, hY0, hY1, hY2⟩ := hL'
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
  have hx : τ.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) := by
    rw [hτ]
    exact (selTau_spec p odd).1
  have mx : ∃ c : D.F, ∃ z : D.L, z ^ 2 = algebraMap D.F D.L c ∧ τ.1 z ≠ z := by
    rw [hτ]
    exact (selTau_spec p odd).2
  have hy := frobenius_lift_spec odd hφ
  obtain ⟨π, hπ, πτ, πφ⟩ : ∃ π : decomposition D.L (.inl p) →* InertiaProduct (k + 4),
      IsLocallyConstant π ∧ π τ = inertiaBasis (k + 4) ∧ π φ = frobeniusBasis (k + 4) := by
    obtain ⟨π, hπ, -, πτ, πφ, -⟩ := quadratic_inertia_product D.F D.L p (primeAbove D.L p) odd
      over.1 over.2 τ φ hx mx hy (k + 4) (by omega)
    exact ⟨π, hπ, πτ, πφ⟩
  have hres : ∀ (g : decomposition D.L (.inl p)) (x : Residue D d.lattice 1),
      residueAction D d.lattice 1 g.1 x = x :=
    fun g x => residueAction_of_trivial hT (by omega) (hρ g) x
  have hη0 : ∀ g : decomposition D.L (.inl p), (fun i => η i g.1) = 0 :=
    fun g => funext (hvan g).1
  have hpa : ∀ (g : decomposition D.L (.inl p)) (t' : PrefixRing D d.lattice k),
      prefixAction D d.lattice η g.1 t' = t' := by
    intro g t'
    funext e
    unfold prefixAction
    rw [hη0 g, add_zero, hres]
  have hfadd : ∀ g h : decomposition D.L (.inl p), f (g * h).1 = f g.1 + f h.1 :=
    fun g h => by rw [hfcr g h, hpa]
  have hf0 : ∀ g : decomposition D.L (.inl p), f g.1 = 0 := by
    have e := decomposition_add_ext odd hτ hy (n := 1) (by omega)
      (M := PrefixRing D d.lattice k) (fun x => by rw [pow_one, two_nsmul, prefix_add_self])
      (fun g => f g.1) (fun _ => 0) hfadd (fun _ _ => (add_zero 0).symm) (prefix_add_self _)
      hfτ hfφ
    exact fun g => congrFun e g
  have hext : ∀ (g : decomposition D.L (.inl p)) (x : Extension (PrefixRing D d.lattice k)),
      extensionAction d η f g.1 x = x := by
    intro g x
    obtain ⟨x1, x2, x3⟩ := x
    have h0 : x3 • (0 : PrefixRing D d.lattice k) = 0 := by
      rcases zmod_two_cases x3 with rfl | rfl
      · exact prefix_zero_smul 0
      · exact prefix_one_smul 0
    simp only [extensionAction, hf0 g, hpa g, prefixPairing_zero_left hT,
      prefixQuadratic_zero hT, h0, mul_zero, add_zero]
  have hZ1v : ∀ g h : decomposition D.L (.inl p), Z₁ (g * h).1 = Z₁ g.1 + Z₁ h.1 :=
    fun g h => by rw [hZ1 g h, hext]
  have cyc1 : ∀ g : decomposition D.L (.inl p), cyclotomicFour (D := D) g.1 = 1 :=
    fun g => cyclotomicFour_of_trivial hT (by omega) (hρ g)
  have hwτ : localVector η Z₁ Z₂ τ.1 = endVector b := by
    refine Prod.ext (hη0 τ) (Prod.ext ?_ ?_)
    · cases b
      · exact hZτ
      · exact (hvan τ).2
    · cases b
      · exact (hvan τ).2
      · exact hZτ
  have hwφ : localVector η Z₁ Z₂ φ.1 = if t then endVector b else 0 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · cases t <;> exact hη0 φ
    · cases b <;> cases t
      · exact hZφ
      · exact hZφ
      · exact (hvan φ).2
      · exact (hvan φ).2
    · cases b <;> cases t
      · exact (hvan φ).2
      · exact (hvan φ).2
      · exact hZφ
      · exact hZφ
  obtain ⟨Cl, hCl, hform⟩ := involution_interpolant hcol hk odd hS hρ hτ hy hL (endVector b)
    (endPos b) (cornerSign_endVector b) (endCoord b) (endFlip b) (endFlip_pos b)
    (cornerSign_endFlip b) lam t hwτ hwφ hχτ hχφ (fun ε h => hev ε (decide_eq_false h)) w
    (fun ε h => hw ε (decide_eq_true h)) (fun ε h => hcφ ε (decide_eq_true h)) π hπ πτ πφ
  refine ⟨Cl, hCl, fun q Tm hq => ?_⟩
  intro z
  refine ⟨level_cocycle hk hL hCl hq, ?_⟩
  obtain ⟨iso, -, -, -⟩ := level_laws (by omega) hηadd hq
  let sg : decomposition D.L (.inl p) → Bool :=
    fun g => decide (quadraticCharacter D.L a₀ g.1 = -1)
  have sg_mul : ∀ g h, sg (g * h) = (sg g ^^ sg h) := by
    intro g h
    change decide (quadraticCharacter D.L a₀ (g.1 * h.1) = -1) =
      (decide (quadraticCharacter D.L a₀ g.1 = -1) ^^
        decide (quadraticCharacter D.L a₀ h.1 = -1))
    rw [map_mul]
    rcases Int.units_eq_one_or (quadraticCharacter D.L a₀ g.1) with e1 | e1 <;>
    rcases Int.units_eq_one_or (quadraticCharacter D.L a₀ h.1) with e2 | e2 <;>
    rw [e1, e2] <;> decide
  let A : SignedTranslation (decomposition D.L (.inl p)) :=
    { s := sg
      i := fun g => cubeBits (localVector η Z₁ Z₂ g.1)
      sign_mul := sg_mul
      bits_mul := fun g h =>
        (congrArg cubeBits (localVector_mul hL g h)).trans (cubeBits_add _ _) }
  have hTms : ∀ g x, Tm g x = sign (A.s g) x := by
    intro g x
    rw [hq.2.2 g x]
    funext e
    change twistedAction D d.lattice 2 a₀ g.1 (x (e + fun i => η i g.1)) = _
    rw [hη0 g, add_zero, twistedAction_of_trivial hT (by omega) (hρ g)]
    change _ = sign (decide (quadraticCharacter D.L a₀ g.1 = -1)) x e
    rcases Int.units_eq_one_or (quadraticCharacter D.L a₀ g.1) with e1 | e1
    · rw [e1, show decide ((1 : ℤˣ) = -1) = false by decide, Units.val_one, one_smul]
      rfl
    · rw [e1, show decide ((-1 : ℤˣ) = -1) = true by decide, Units.val_neg, Units.val_one,
        neg_smul, one_smul]
      rfl
  let X : decomposition D.L (.inl p) → Coefficients (LevelModule D d.lattice k) :=
    fun g => components (C g)
  let c' : decomposition D.L (.inl p) → Coefficients (LevelModule D d.lattice k) :=
    fun g => components (Cl g)
  let α' : decomposition D.L (.inl p) → R := fun g => ((Z₁ g.1).1.val : R)
  have hJloc : ∀ g h, levelCochain q Tm (fun g => (Z₁ g.1).2.2) (fun g => (Z₂ g.1).2.2)
      (fun g => (Z₁ g.1).1) C Cl g h = localCochain q A X c' α' g h :=
    fun g h => transported_eq_local q A Tm hTms X c' α' g h
  have hc'cr : ∀ g h, c' (g * h) = c' g + A.act g (c' h) := by
    intro g h
    have e := interpolant_components hCl hq g h
    rw [diagonal_sign (Tm g) (A.s g) (hTms g)] at e
    exact e
  have hdX : ∀ g h, Defect (highSubgroup D d.lattice k) (A.diff X g h) := by
    intro g h
    have e := defect_high (by omega) hL hq g h
    rw [diagonal_sign (Tm g) (A.s g) (hTms g)] at e
    exact e
  have hV4 : ∀ x : LevelModule D d.lattice k, x + x + (x + x) = 0 := fun x => funext fun e => by
    show x e + x e + (x e + x e) = 0
    have h := residue_pow_smul 2 (x e)
    norm_num at h
    rw [← h]
    abel
  have h4kill : ∀ x : LevelModule D d.lattice k, (2 ^ (k + 4) : ℕ) • x = 0 := fun x =>
    funext fun e => by
      show (2 ^ (k + 4) : ℕ) • x e = 0
      rw [show 2 ^ (k + 4) = 2 ^ 2 * 2 ^ (k + 2) by ring, mul_nsmul, residue_pow_smul,
        nsmul_zero]
  have : NeZero (2 ^ (k + 4)) := ⟨by positivity⟩
  obtain ⟨h₀, hh₀⟩ := QuotientAddGroup.mk_surjective ((Z' φ.1).2.1 0)
  let nn : LevelModule D d.lattice k := fun _ => toResidue D d.lattice 2 h₀
  let J₀ : decomposition D.L (.inl p) → LevelModule D d.lattice k :=
    fun g => (π g).2.toAdd.val • nn
  have hJ0add : ∀ g h, J₀ (g * h) = J₀ g + J₀ h := by
    intro g h
    change (π (g * h)).2.toAdd.val • nn = (π g).2.toAdd.val • nn + (π h).2.toAdd.val • nn
    rw [map_mul]
    change ((π g).2.toAdd + (π h).2.toAdd).val • nn = _
    rw [ZMod.val_add, mod_nsmul (h4kill nn), add_nsmul]
  set Jφ : GroupRing D d.lattice k (k + 4) :=
    ringShift (endVector (!b)) (baseElement (toResidue D d.lattice (k + 4) h₀)) -
      baseElement (toResidue D d.lattice (k + 4) h₀) with hJφdef
  have hJφc : components Jφ = transverse b nn := by
    rw [hJφdef, components_transverseElement (by omega)]
    congr 1
    funext e
    exact residueMap_mk (by omega) h₀
  have hJcorner : ∀ (m : ℕ) ε, residueMap D d.lattice (k + 4) (k + 1)
      (specialization ε (m • Jφ)) = 0 := by
    intro m ε
    have h0 := transverseElement_corner (D := D) (T := d.lattice) (k := k) b ε
      (toResidue D d.lattice (k + 4) h₀)
    rw [← hJφdef] at h0
    rw [specialization_nsmul, residueMap_eq (by omega), map_nsmul]
    rw [residueMap_eq (by omega)] at h0
    rw [h0, nsmul_zero]
  let Tv : decomposition D.L (.inl p) → Coefficients (LevelModule D d.lattice k) :=
    fun g => transverse b (J₀ g)
  let E : decomposition D.L (.inl p) → Coefficients (LevelModule D d.lattice k) :=
    fun g => X g - (c' g + Tv g)
  have hEc : ∀ g, E g = components (C g - (Cl g + (π g).2.toAdd.val • Jφ)) := fun g =>
    (show components (C g - (Cl g + (π g).2.toAdd.val • Jφ)) =
      components (C g) - (components (Cl g) + transverse b ((π g).2.toAdd.val • nn)) by
      rw [components_sub (by omega), components_add (by omega), components_nsmul (by omega),
        hJφc, ← transverse_nsmul]).symm
  have hcorner : ∀ g ε, residueMap D d.lattice (k + 4) (k + 1)
      (specialization ε (C g - (Cl g + (π g).2.toAdd.val • Jφ))) = 0 := by
    intro g ε
    rw [specialization_sub, specialization_add, residueMap_sub (by omega),
      residueMap_add (by omega), hJcorner, hCc, (hCl.2.2 ε).2, add_zero, sub_self]
  have hTadd : ∀ g h, Tv (g * h) = Tv g + Tv h := fun g h => by
    change transverse b (J₀ (g * h)) = transverse b (J₀ g) + transverse b (J₀ h)
    rw [hJ0add, transverse_add]
  have hdiff : ∀ g h, doubleCoordinates (A.diff E g h) = 0 := by
    intro g h
    have e : A.diff E g h = A.diff X g h - (A.act g (Tv h) - Tv h) := by
      change X g - (c' g + Tv g) + A.act g (X h - (c' h + Tv h)) -
        (X (g * h) - (c' (g * h) + Tv (g * h))) = X g + A.act g (X h) - X (g * h) - _
      rw [A.act_sub, A.act_add, hc'cr g h, hTadd g h]
      abel
    obtain ⟨-, -, -, -, d1, d2, d3⟩ := hdX g h
    rw [e, double_coordinates_sub, double_act_sub hV4 A g (Tv h) (transverse_fst b _),
      sub_zero]
    exact Prod.ext d1 (Prod.ext d2 d3)
  let pv : LevelModule D d.lattice k :=
    (components (Pi.single 0 (toResidue D d.lattice (k + 4) w) :
      GroupRing D d.lattice k (k + 4))).1
  let mv : LevelModule D d.lattice k := (components (lowerPart (endCoord b) (C φ))).1
  let lv : LevelModule D d.lattice k :=
    if b then (components (lowerPart (endCoord b) (C φ))).2.1
    else (components (lowerPart (endCoord b) (C φ))).2.2.1
  have hpres_tau : components (Cl τ) = interchange b (pv + sign lam pv, sign lam pv, 0, 0) := by
    rw [hform τ, πτ, cyclicSum_inertiaBasis, components_add (by omega),
      components_signMap (by omega), components_ringShift_end (by omega),
      components_single (by omega)]
    exact prescribed_tau b lam _
  have hpres_phi : components (Cl φ) =
      interchange b (mv - sign lam mv, -sign lam mv, lv - sign lam lv, -sign lam lv) := by
    rw [hform φ, πφ, cyclicSum_frobeniusBasis (by omega), components_sub (by omega),
      components_signMap (by omega), components_ringShift_end (by omega),
      lowerPart_end (by omega)]
    exact prescribed_phi b lam _ _
  have hJ0τ : J₀ τ = 0 := by
    change (π τ).2.toAdd.val • nn = 0
    rw [πτ, show (inertiaBasis (k + 4)).2.toAdd.val = 0 from ZMod.val_zero, zero_nsmul]
  have hJ0φ : J₀ φ = nn := by
    change (π φ).2.toAdd.val • nn = nn
    rw [πφ, frobenius_val (by omega), one_nsmul]
  have hR0 : ∀ (g : decomposition D.L (.inl p)) e,
      residueMap D d.lattice 2 1 ((components (C g)).1 e) = 0 := by
    intro g e
    rw [hY0, hf0 g, Pi.zero_apply]
  have hRZ : ∀ (g : decomposition D.L (.inl p)) e,
      residueMap D d.lattice 2 1 ((interchange b (components (C g))).2.1 e) = (Z g.1).2.1 e := by
    intro g e
    cases b
    · change residueMap D d.lattice 2 1 ((components (C g)).2.1 e) = (Z₁ g.1).2.1 e
      rw [hY1, hf0 g, Pi.zero_apply, smul_zero, add_zero]
    · change residueMap D d.lattice 2 1 ((components (C g)).2.2.1 e) = (Z₂ g.1).2.1 e
      rw [hY2, hf0 g, Pi.zero_apply, smul_zero, add_zero]
  have hRZ' : ∀ (g : decomposition D.L (.inl p)) e,
      residueMap D d.lattice 2 1 ((interchange b (components (C g))).2.2.1 e) =
        (Z' g.1).2.1 e := by
    intro g e
    cases b
    · change residueMap D d.lattice 2 1 ((components (C g)).2.2.1 e) = (Z₂ g.1).2.1 e
      rw [hY2, hf0 g, Pi.zero_apply, smul_zero, add_zero]
    · change residueMap D d.lattice 2 1 ((components (C g)).2.1 e) = (Z₁ g.1).2.1 e
      rw [hY1, hf0 g, Pi.zero_apply, smul_zero, add_zero]
  have hsingle : ∀ e, residueMap D d.lattice 2 1 (pv e) =
      (Pi.single 0 s : PrefixRing D d.lattice k) e := by
    intro e
    show residueMap D d.lattice 2 1 ((components (Pi.single 0 (toResidue D d.lattice (k + 4) w) :
      GroupRing D d.lattice k (k + 4))).1 e) = _
    rw [components_single_fst (by omega), residueMap_mk (by omega), residue_single,
      residueMap_mk (by omega), hws]
  have hhigh := corners_high (by omega) (by omega) (C φ - Cl φ)
    (fun ε => by rw [specialization_sub, residueMap_sub (by omega), hCc, (hCl.2.2 ε).2,
      sub_self])
  have hconst : ∀ e, (Z' φ.1).2.1 e = (Z' φ.1).2.1 0 := by
    obtain ⟨-, -, hpy, hpz⟩ := hhigh
    have hpar : ∀ e, residueMap D d.lattice 2 1
        ((interchange b (components (C φ - Cl φ))).2.2.1 e) =
        residueMap D d.lattice 2 1 ((interchange b (components (C φ - Cl φ))).2.2.1 0) := by
      cases b
      · exact hpz
      · exact hpy
    intro e
    have h1 := hpar e
    rw [components_sub (by omega), hpres_phi, interchange_sub, interchange_interchange] at h1
    change residueMap D d.lattice 2 1 ((interchange b (components (C φ))).2.2.1 e -
        (lv e - (sign lam lv) e)) =
      residueMap D d.lattice 2 1 ((interchange b (components (C φ))).2.2.1 0 -
        (lv 0 - (sign lam lv) 0)) at h1
    rw [sign_apply_fun, sign_apply_fun, residue_sub_sign_sub, residue_sub_sign_sub, hRZ',
      hRZ'] at h1
    exact h1
  have hnn : ∀ e, residueMap D d.lattice 2 1 (nn e) = (Z' φ.1).2.1 e := by
    intro e
    rw [hconst e]
    change residueMap D d.lattice 2 1 (toResidue D d.lattice 2 h₀) = _
    rw [residueMap_mk (by omega)]
    exact hh₀
  have hhalf : ∀ e, residueMap D d.lattice 2 1 (mv e) = (Z φ.1).2.1 e := by
    intro e
    have h := congrArg (residueMap D d.lattice 2 1) (lowerPart_fst_add (by omega) b (C φ) e)
    rw [residueMap_add (by omega), hRZ φ e, hR0] at h
    exact residue_eq_of_add h
  have dbl : ∀ Y : Coefficients (LevelModule D d.lattice k),
      (∀ e, residueMap D d.lattice 2 1 (Y.1 e) = 0) →
      (∀ e, residueMap D d.lattice 2 1 (Y.2.1 e) = 0) →
      (∀ e, residueMap D d.lattice 2 1 (Y.2.2.1 e) = 0) → doubleCoordinates Y = 0 :=
    fun Y h1 h2 h3 => Prod.ext (funext fun e => add_self_of_residue (h1 e))
      (Prod.ext (funext fun e => add_self_of_residue (h2 e))
        (funext fun e => add_self_of_residue (h3 e)))
  have hEτ : doubleCoordinates (E τ) = 0 := by
    have e0 : E τ = components (C τ) - interchange b (pv + sign lam pv, sign lam pv, 0, 0) := by
      change components (C τ) - (components (Cl τ) + transverse b (J₀ τ)) = _
      rw [hJ0τ, transverse_zero, add_zero, hpres_tau]
    rw [e0]
    apply double_interchange b
    rw [interchange_sub, interchange_interchange]
    have hZ'0 : Z' τ.1 = 0 := hZ'τ
    refine dbl _ (fun e => ?_) (fun e => ?_) (fun e => ?_)
    · change residueMap D d.lattice 2 1 ((interchange b (components (C τ))).1 e -
        (pv e + (sign lam pv) e)) = 0
      rw [interchange_fst, sign_apply_fun, residueMap_sub (by omega), hR0, residue_add_sign,
        sub_zero]
    · change residueMap D d.lattice 2 1 ((interchange b (components (C τ))).2.1 e -
        (sign lam pv) e) = 0
      rw [sign_apply_fun, residueMap_sub (by omega), residue_sign, hRZ τ e, hsingle, hZs,
        sub_self]
    · change residueMap D d.lattice 2 1 ((interchange b (components (C τ))).2.2.1 e -
        (0 : LevelModule D d.lattice k) e) = 0
      rw [Pi.zero_apply, sub_zero, hRZ' τ e]
      simp [hZ'0]
  have hEφ : doubleCoordinates (E φ) = 0 := by
    have e0 : E φ = components (C φ) -
        interchange b (mv - sign lam mv, -sign lam mv, lv - sign lam lv + nn, -sign lam lv) := by
      change components (C φ) - (components (Cl φ) + transverse b (J₀ φ)) = _
      rw [hJ0φ, hpres_phi, interchange_add_transverse]
    rw [e0]
    apply double_interchange b
    rw [interchange_sub, interchange_interchange]
    refine dbl _ (fun e => ?_) (fun e => ?_) (fun e => ?_)
    · change residueMap D d.lattice 2 1 ((interchange b (components (C φ))).1 e -
        (mv e - (sign lam mv) e)) = 0
      rw [interchange_fst, sign_apply_fun, residueMap_sub (by omega), hR0, residue_sign_sub,
        sub_zero]
    · change residueMap D d.lattice 2 1 ((interchange b (components (C φ))).2.1 e -
        -(sign lam mv) e) = 0
      rw [sign_apply_fun, residueMap_sub (by omega), residueMap_neg (by omega), residue_sign,
        hRZ φ e, hhalf e, sub_neg_eq_add, residue_one_add_self]
    · change residueMap D d.lattice 2 1 ((interchange b (components (C φ))).2.2.1 e -
        (lv e - (sign lam lv) e + nn e)) = 0
      rw [sign_apply_fun, residueMap_sub (by omega), residueMap_add (by omega),
        residue_sign_sub, zero_add, hRZ' φ e, hnn e, sub_self]
  have hEdbl : ∀ g, doubleCoordinates (E g) = 0 :=
    (double_coordinate_test D.F D.L p (primeAbove D.L p) odd over.1 over.2 τ φ hx mx hy hV4 A E
      hdiff).mpr ⟨hEτ, hEφ⟩
  have hEdef : ∀ g, Defect (highSubgroup D d.lattice k) (E g) := by
    intro g
    have hc := (corners_high (by omega) (by omega) _ (hcorner g)).1
    rw [← hEc] at hc
    have hd := hEdbl g
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, congrArg Prod.fst hd,
      congrArg (fun x => x.2.1) hd, congrArg (fun x => x.2.2) hd⟩
  have hδ : b = true → 2 * ((Z₁ τ.1).1.val : R) = 0 := by
    intro hb
    subst hb
    simp [show Z₁ τ.1 = 0 from hZ'τ]
  obtain ⟨v, ⟨hpres, hvJ, hvx, hvy⟩, -⟩ := prescribed_local_values (k + 4) (by omega) hV4 b lam t
    pv mv lv nn ((Z₁ τ.1).1.val : R) ((Z₁ φ.1).1.val : R) hδ
  have sτ : A.s τ = !lam := by
    change decide (quadraticCharacter D.L a₀ τ.1 = -1) = !lam
    rw [hχτ]
    cases lam <;> decide
  have sφ : A.s φ = (lam && t) := by
    change decide (quadraticCharacter D.L a₀ φ.1 = -1) = (lam && t)
    rw [hχφ]
    cases lam <;> cases t <;> decide
  have iτ : A.i τ = ⟨!b, b⟩ := by
    change cubeBits (localVector η Z₁ Z₂ τ.1) = _
    rw [hwτ]
    cases b <;> rfl
  have iφ : A.i φ = ⟨!b && t, b && t⟩ := by
    change cubeBits (localVector η Z₁ Z₂ φ.1) = _
    rw [hwφ]
    cases b <;> cases t <;> rfl
  have hvcr : ∀ g h : decomposition D.L (.inl p),
      (v.c ∘ π) (g * h) = (v.c ∘ π) g + (v.a.pull π).act g ((v.c ∘ π) h) := by
    intro g h
    change v.c (π (g * h)) = v.c (π g) + v.a.act (π g) (v.c (π h))
    rw [map_mul]
    exact v.crossed _ _
  have hvJadd : ∀ g h : decomposition D.L (.inl p),
      (v.J ∘ π) (g * h) = (v.J ∘ π) g + (v.J ∘ π) h := by
    intro g h
    change v.J (π (g * h)) = v.J (π g) + v.J (π h)
    rw [map_mul]
    exact v.additive _ _
  have hαadd : ∀ g h : decomposition D.L (.inl p), 2 * α' (g * h) = 2 * (α' g + α' h) := by
    intro g h
    change 2 * (((Z₁ (g * h).1).1).val : R) = 2 * (((Z₁ g.1).1.val : R) + ((Z₁ h.1).1.val : R))
    rw [hZ1v g h, mul_add]
    exact twice_add _ _
  have hvα : ∀ g h : decomposition D.L (.inl p),
      2 * (v.α ∘ π) (g * h) = 2 * ((v.α ∘ π) g + (v.α ∘ π) h) := by
    intro g h
    change 2 * v.α (π (g * h)) = 2 * (v.α (π g) + v.α (π h))
    rw [map_mul]
    exact v.central_add _ _
  have hcomp := local_comparison D.F D.L p (primeAbove D.L p) odd over.1 over.2 τ φ hx mx hy hV4
    A (v.a.pull π) c' (v.c ∘ π) J₀ (v.J ∘ π) α' (v.α ∘ π) hc'cr hvcr hJ0add hvJadd hαadd hvα
    ⟨by
      change A.s τ = v.a.s (π τ)
      rw [πτ, hpres.1, sτ],
    by
      change A.i τ = v.a.i (π τ)
      rw [πτ, hpres.2.2.1, iτ],
    by
      change components (Cl τ) = v.c (π τ)
      rw [πτ, hpres.2.2.2.2.1]
      exact hpres_tau,
    by
      change J₀ τ = v.J (π τ)
      rw [πτ, hJ0τ, v.unramified],
    by
      change 2 * ((Z₁ τ.1).1.val : R) = 2 * v.α (π τ)
      rw [πτ, hvx]⟩
    ⟨by
      change A.s φ = v.a.s (π φ)
      rw [πφ, hpres.2.1, sφ],
    by
      change A.i φ = v.a.i (π φ)
      rw [πφ, hpres.2.2.2.1, iφ],
    by
      change components (Cl φ) = v.c (π φ)
      rw [πφ, hpres.2.2.2.2.2.1]
      exact hpres_phi,
    by
      change J₀ φ = v.J (π φ)
      rw [πφ, hJ0φ, hvJ],
    by
      change 2 * ((Z₁ φ.1).1.val : R) = 2 * v.α (π φ)
      rw [πφ, hvy]⟩
  obtain ⟨hagree, hloc⟩ := hcomp
  have hXE : (X - E) = v.lift b ∘ π := by
    funext g
    change X g - (X g - (c' g + transverse b (J₀ g))) = v.c (π g) + transverse b (v.J (π g))
    rw [sub_sub_cancel]
    exact congrArg₂ (· + ·) (hagree g).2.2.1 (congrArg (transverse b) (hagree g).2.2.2.1)
  have hrep := local_replacement q A (highSubgroup D d.lattice k) iso X c' E α'
    (difference_high (by omega) hL hCl) hdX hEdef
  have hsplit : ∀ g h, levelCochain q Tm (fun g => (Z₁ g.1).2.2) (fun g => (Z₂ g.1).2.2)
      (fun g => (Z₁ g.1).1) C Cl g h =
      (pair q (X (g * h)) (E (g * h)) - pair q (X g) (E g) - pair q (X h) (E h)) +
        v.value q b (π g) (π h) := by
    intro g h
    have hloc' : localCochain q A (X - E) c' α' g h =
        localCochain q (v.a.pull π) (X - E) (v.c ∘ π) (v.α ∘ π) g h :=
      congrFun (congrFun (hloc q (X - E)) g) h
    rw [hJloc, show v.value q b (π g) (π h) =
      localCochain q v.a (v.lift b) v.c v.α (π g) (π h) from rfl,
      ← local_pull q v.a π (v.lift b) v.c v.α g h, ← hXE, ← hloc']
    linear_combination hrep g h
  have hPlc : IsLocallyConstant fun g => -pair q (X g) (E g) := by
    have h1 : IsLocallyConstant fun g : decomposition D.L (.inl p) => (C g, Cl g, π g) :=
      hClc.prodMk (hCl.1.prodMk hπ)
    exact h1.comp fun x => -pair q (components x.1) (components x.1 -
      (components x.2.1 + transverse b (x.2.2.2.toAdd.val • nn)))
  have hcob : B0198.Cohomology.IsBoundary (unitCochain D (.inl p) fun g h =>
      pair q (X (g * h)) (E (g * h)) - pair q (X g) (E g) - pair q (X h) (E h)) :=
    unit_boundary (.inl p) _ (fun g => -pair q (X g) (E g)) hPlc fun g h => by
      rw [cyc1]
      ring
  have hz : z = (unitCochain D (.inl p) fun g h =>
      pair q (X (g * h)) (E (g * h)) - pair q (X g) (E g) - pair q (X h) (E h)) +
      unitCochain D (.inl p) (fun g h => v.value q b (π g) (π h)) := by
    rw [← unitCochain_add]
    change unitCochain D (.inl p) (levelCochain q Tm (fun g => (Z₁ g.1).2.2)
      (fun g => (Z₂ g.1).2.2) (fun g => (Z₁ g.1).1) C Cl) = _
    congr 1
    funext g h
    exact hsplit g h
  obtain ⟨d₀, hcard⟩ := card_of_trivial hT odd (K := k + 4) (by omega) hρ
  have hQn : q.Q (v.J (frobeniusBasis (k + 4))) = 0 := by
    rw [hvJ, hq.2.1]
    exact levelQuadratic_const (by omega) _
  have hclass := endpoint_local_class D.F D.L p (primeAbove D.L p) odd over.1 over.2 d₀ hcard
    τ φ hx mx hy (k + 4) (by omega) π hπ πτ πφ hV4 q v b lam t pv mv lv hpres hQn
    (rootSystem D.L 2) root_primitive
  have h1 : B0198.Cohomology.IsBoundary z ↔
      B0198.Cohomology.IsBoundary (1 • unitCochain D (.inl p)
        (fun g h => v.value q b (π g) (π h))) := by
    rw [one_smul, hz]
    exact hcob.add_iff
  have h2 : B0198.Cohomology.IsBoundary (2 • z) ↔
      B0198.Cohomology.IsBoundary (2 • unitCochain D (.inl p)
        (fun g h => v.value q b (π g) (π h))) := by
    rw [hz, smul_add]
    exact (hcob.nsmul 2).add_iff
  refine ⟨h2.mpr ((isBoundary_unit_iff (.inl p) 2 _).mpr hclass.1), ?_⟩
  rw [h1, isBoundary_unit_iff (.inl p) 1 _]
  refine hclass.2.trans ?_
  cases b
  · exact iff_of_true (Or.inl rfl) (Or.inl rfl)
  · refine or_congr_right ?_
    have hZ1c : ∀ e, (Z₁ φ.1).2.1 e = (Z₁ φ.1).2.1 0 := hconst
    have hp : residueLevel pv = Pi.single 0 s := funext hsingle
    have hn : residueLevel nn = fun _ => (Z₁ φ.1).2.1 0 := funext fun e => (hnn e).trans
      (hZ1c e)
    rw [hvJ, hq.1, mul_add, two_levelPairing hT, hp, hn, prefixPairing_single_left hT, hvy,
      prefixPairing_single_right hT _ hZ1c, betaResidue_symm hT]
    change twice _ + twice _ = 0 ↔ _
    rw [← twice_add, twice_eq_zero, add_comm]

theorem endpoint_entry (hcol : Main.LocalColumnLaws) : EndpointEntry :=
  fun D d k hk p odd hS hρ τ φ hτ hφ =>
    endpoint_entry_lift hcol D d k hk p odd hS hρ τ φ hτ (Or.inl hφ)

end B0198.Moment.Local
