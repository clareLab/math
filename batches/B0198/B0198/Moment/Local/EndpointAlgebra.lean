module

public import B0198.Moment.Local.EndpointSupport
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters

variable {D : Datum} {T : Set (Space D.n)} {k n : ℕ}

def endVector (b : Bool) : CubeGroup k := (0, if b then 0 else 1, if b then 1 else 0)

def endPos (b : Bool) (ε : Corner k) : Bool := if b then ε.2.2 else ε.2.1

def endCoord (b : Bool) (e : CubeGroup k) : ZMod 2 := if b then e.2.2 else e.2.1

def endFlip (b : Bool) (ε : Corner k) : Corner k :=
  if b then (ε.1, ε.2.1, !ε.2.2) else (ε.1, !ε.2.1, ε.2.2)

theorem zmodSign_not (c : Bool) (x : ZMod 2) :
    zmodSign (if !c then x else 0) = zmodSign (if c then x else 0) * zmodSign x := by
  cases c <;> simp [zmodSign_zero, zmodSign_mul_self]

theorem cornerSign_endVector (b : Bool) (ε : Corner k) :
    cornerSign ε (endVector b) = if endPos b ε then -1 else 1 := by
  obtain ⟨ε₁, εa, εb⟩ := ε
  rw [cornerSign_split]
  cases b <;> cases εa <;> cases εb <;>
    simp [endVector, endPos, prefixSign_zero, zmodSign_zero, zmodSign_one]

theorem endFlip_pos (b : Bool) (ε : Corner k) : endPos b (endFlip b ε) = !endPos b ε := by
  cases b <;> rfl

theorem cornerSign_endFlip (b : Bool) (ε : Corner k) (e : CubeGroup k) :
    cornerSign (endFlip b ε) e = cornerSign ε e * zmodSign (endCoord b e) := by
  obtain ⟨ε₁, εa, εb⟩ := ε
  cases b
  · change cornerSign (ε₁, !εa, εb) e = _ * zmodSign e.2.1
    rw [cornerSign_split, cornerSign_split]
    dsimp only
    rw [zmodSign_not]
    ring
  · change cornerSign (ε₁, εa, !εb) e = _ * zmodSign e.2.2
    rw [cornerSign_split, cornerSign_split]
    dsimp only
    rw [zmodSign_not]
    ring

theorem components_ringShift_end (hn : 2 ≤ n) (b : Bool) (x : GroupRing D T k n) :
    components (ringShift (endVector b) x) = translate ⟨!b, b⟩ (components x) := by
  have one : (1 : ZMod 2) + 1 = 0 := by decide
  have ra := residueMap_add (T := T) hn
  cases b <;>
  · refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_)
      (Prod.ext (funext fun e => ?_) (funext fun e => ?_))) <;>
    simp [components, ringShift_apply, endVector, translate, one, ra] <;>
    abel

theorem lowerPart_end (hn : 2 ≤ n) (b : Bool) (x : GroupRing D T k n) :
    components (lowerPart (endCoord b) x) =
      interchange b ((components (lowerPart (endCoord b) x)).1, 0,
        if b then (components (lowerPart (endCoord b) x)).2.1
        else (components (lowerPart (endCoord b) x)).2.2.1, 0) := by
  cases b <;>
  refine Prod.ext rfl (Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_)
    (funext fun e => ?_))) <;>
  simp [components, lowerPart, endCoord, interchange, residueMap_zero hn]

noncomputable def baseElement (h : Residue D T n) : GroupRing D T k n :=
  fun e => if e.2.1 = 0 ∧ e.2.2 = 0 then h else 0

theorem components_baseElement (hn : 2 ≤ n) (h : Residue D T n) :
    components (baseElement h : GroupRing D T k n) =
      ((fun _ => residueMap D T n 2 h), 0, 0, 0) := by
  refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_)
    (Prod.ext (funext fun e => ?_) (funext fun e => ?_))) <;>
  simp [components, baseElement, residueMap_zero hn]

theorem components_transverseElement (hn : 2 ≤ n) (b : Bool) (h : Residue D T n) :
    components (ringShift (endVector (!b)) (baseElement h) - baseElement h :
      GroupRing D T k n) = transverse b (fun _ => residueMap D T n 2 h) := by
  rw [components_sub hn, components_ringShift_end hn, components_baseElement hn]
  cases b <;> ext <;> simp [translate, transverse, interchange]

theorem prefixSign_sum_left (ε : Fin k → Bool) : ∃ c : ℤ, ∑ e, prefixSign ε e = 2 ^ k * c := by
  classical
  unfold prefixSign
  rw [← Fintype.prod_sum (fun i x => zmodSign (if ε i then x else 0))]
  by_cases h : ∃ i, ε i = true
  · obtain ⟨i, hi⟩ := h
    refine ⟨0, ?_⟩
    rw [mul_zero]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [sum_zmod_two, hi]
    rfl
  · refine ⟨1, ?_⟩
    have e : ∀ i, ∑ x : ZMod 2, zmodSign (if ε i then x else 0) = 2 := by
      intro i
      have hi : ε i = false := by
        cases h' : ε i
        · rfl
        · exact absurd ⟨i, h'⟩ h
      rw [sum_zmod_two, hi]
      rfl
    simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one]

theorem sum_zsmul_left {ι M : Type} [Fintype ι] [AddCommGroup M] (s : ι → ℤ) (h : M) :
    (∑ e, s e) • h = ∑ e, s e • h :=
  map_sum (zmultiplesHom M h) s Finset.univ

theorem specialization_baseElement (ε : Corner k) (h : Residue D T n) :
    specialization ε (baseElement h : GroupRing D T k n) = (∑ e, prefixSign ε.1 e) • h := by
  unfold specialization baseElement
  rw [Fintype.sum_prod_type, sum_zsmul_left]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type, sum_zmod_two, sum_zmod_two, sum_zmod_two]
  simp [cornerSign_split, zmodSign_zero]

theorem transverseElement_corner (b : Bool) (ε : Corner k) (h : Residue D T (k + 4)) :
    residueMap D T (k + 4) (k + 1) (specialization ε
      (ringShift (endVector (!b)) (baseElement h) - baseElement h :
        GroupRing D T k (k + 4))) = 0 := by
  rw [specialization_sub, specialization_shift, specialization_baseElement,
    cornerSign_endVector]
  obtain ⟨c, hc⟩ := prefixSign_sum_left (k := k) ε.1
  rw [hc]
  split_ifs
  · have e : (-1 : ℤ) • ((2 ^ k * c) • h) - (2 ^ k * c) • h = (-c) • ((2 : ℤ) ^ (k + 1) • h) := by
      rw [smul_smul, smul_smul, ← sub_smul]
      congr 1
      ring
    rw [e, residueMap_eq (by omega), map_zsmul, map_zsmul, residue_pow_zsmul, smul_zero]
  · rw [one_smul, sub_self, residueMap_zero (by omega)]

theorem prescribed_tau {V : Type} [AddCommGroup V] (b lam : Bool) (p : V) :
    ((p, 0, 0, 0) : Coefficients V) + sign lam (translate ⟨!b, b⟩ (p, 0, 0, 0)) =
      interchange b (p + sign lam p, sign lam p, 0, 0) := by
  cases b <;> cases lam <;> ext <;> simp [translate, interchange, sign]

theorem prescribed_phi {V : Type} [AddCommGroup V] (b lam : Bool) (m l : V) :
    interchange b ((m, 0, l, 0) : Coefficients V) -
        sign lam (translate ⟨!b, b⟩ (interchange b ((m, 0, l, 0) : Coefficients V))) =
      interchange b (m - sign lam m, -sign lam m, l - sign lam l, -sign lam l) := by
  cases b <;> cases lam <;> ext <;> simp [translate, interchange, sign]

theorem double_act_sub {G V : Type} [Group G] [AddCommGroup V]
    (h4 : ∀ w : V, w + w + (w + w) = 0) (a : SignedTranslation G) (g : G) (x : Coefficients V)
    (hx : x.1 = 0) : doubleCoordinates (a.act g x - x) = 0 := by
  rw [double_coordinates_sub, double_coordinates_action h4]
  have h1 : (doubleCoordinates x).1 = 0 := by
    change x.1 + x.1 = 0
    rw [hx, add_zero]
  ext <;> simp [h1]

theorem unitCochain_add (v : Place D.F) (x y : decomposition D.L v → decomposition D.L v → R) :
    unitCochain D v (fun g h => x g h + y g h) = unitCochain D v x + unitCochain D v y := by
  funext g h
  change Additive.ofMul (rootSystem D.L 2 ^ (x g h + y g h).val) =
    Additive.ofMul (rootSystem D.L 2 ^ (x g h).val) +
      Additive.ofMul (rootSystem D.L 2 ^ (y g h).val)
  rw [root_pow_add, ofMul_mul]

theorem isBoundary_unit_iff (v : Place D.F) (r : ℕ)
    (w : decomposition D.L v → decomposition D.L v → R) :
    B0198.Cohomology.IsBoundary (r • unitCochain D v w) ↔
      ∃ c : decomposition D.L v → D.Lˣ, IsLocallyConstant c ∧
        ∀ g h, (rootSystem D.L 2 ^ (w g h).val) ^ r = c g * (g.1 • c h) / c (g * h) := by
  constructor
  · rintro ⟨b, hb, hbw⟩
    exact ⟨fun g => Additive.toMul (b g), hb.comp _, fun g h =>
      (congrArg Additive.toMul (hbw g h)).symm⟩
  · rintro ⟨c, hc, e⟩
    have key : ∀ g h : decomposition D.L v, Additive.ofMul (c g) + Additive.ofMul (g.1 • c h) -
        Additive.ofMul (c (g * h)) = r • Additive.ofMul (rootSystem D.L 2 ^ (w g h).val) := by
      intro g h
      rw [← ofMul_pow, e g h, ← ofMul_mul, ← ofMul_div]
    exact ⟨fun g => Additive.ofMul (c g), hc.comp _, key⟩

theorem transported_eq_local {G V : Type} [Group G] [AddCommGroup V] (q : Refinement V)
    (a : SignedTranslation G) (T' : G → V →+ V) (hT : ∀ g x, T' g x = sign (a.s g) x)
    (X c : G → Coefficients V) (α : G → R) (g h : G) :
    transportedCochain q T' a.i X c α g h = localCochain q a X c α g h := by
  have hd : diagonalAction (T' g) (X h) = sign (a.s g) (X h) := by
    obtain ⟨x1, x2, x3, x4⟩ := X h
    change (T' g x1, T' g x2, T' g x3, T' g x4) = _
    rw [hT, hT, hT, hT]
    cases a.s g <;> rfl
  simp only [transportedCochain, localCochain, SignedTranslation.diff, SignedTranslation.act, hd]

theorem local_pull {G H V : Type} [Group G] [Group H] [AddCommGroup V] (q : Refinement V)
    (a : SignedTranslation H) (π : G →* H) (X c : H → Coefficients V) (α : H → R) (g h : G) :
    localCochain q (a.pull π) (X ∘ π) (c ∘ π) (α ∘ π) g h =
      localCochain q a X c α (π g) (π h) := by
  simp only [localCochain, SignedTranslation.diff, SignedTranslation.act, SignedTranslation.pull,
    Function.comp_apply, map_mul]

theorem components_single_fst (hn : 2 ≤ n) (x : Residue D T n) :
    (components (Pi.single 0 x : GroupRing D T k n)).1 = Pi.single 0 (residueMap D T n 2 x) := by
  funext e
  by_cases he : e = 0 <;> simp [components, Pi.single_apply, he, residueMap_zero hn]

theorem betaResidue_zero_right (hT : IsStableLattice D.ρ T) (x : Residue D T 1) :
    betaResidue D T x 0 = 0 := by
  rw [betaResidue_symm hT, betaResidue_zero_left hT]

theorem prefixPairing_single_left (hT : IsStableLattice D.ρ T) (s y : Residue D T 1) :
    prefixPairing D T (Pi.single 0 s : PrefixRing D T k) (fun _ => y) = betaResidue D T s y := by
  classical
  unfold prefixPairing
  rw [Finset.sum_eq_single 0]
  · rw [Pi.single_eq_same]
  · intro e _ he
    rw [Pi.single_eq_of_ne he, betaResidue_zero_left hT]
  · intro h
    exact absurd (Finset.mem_univ 0) h

theorem prefixPairing_single_right (hT : IsStableLattice D.ρ T) (Y : PrefixRing D T k)
    (hY : ∀ e, Y e = Y 0) (s : Residue D T 1) :
    prefixPairing D T Y (Pi.single 0 s) = betaResidue D T (Y 0) s := by
  classical
  unfold prefixPairing
  rw [Finset.sum_eq_single 1]
  · rw [fun_add_self, Pi.single_eq_same, hY]
  · intro e _ he
    have hne : e + 1 ≠ 0 := fun h => he (eq_of_add_eq_zero h).symm
    rw [Pi.single_eq_of_ne hne, betaResidue_zero_right hT]
  · intro h
    exact absurd (Finset.mem_univ 1) h

theorem twice_eq_zero (x : ZMod 2) : twice x = 0 ↔ x = 0 := by
  revert x
  decide

end B0198.Moment.Local
