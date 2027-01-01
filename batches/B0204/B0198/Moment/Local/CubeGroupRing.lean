module

public import B0198.Moment.Local.ResidueReduction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters

variable {D : Datum} {T : Set (Space D.n)}

def zmodSign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

theorem zmodSign_add (x y : ZMod 2) : zmodSign (x + y) = zmodSign x * zmodSign y := by
  fin_cases x <;> fin_cases y <;> decide

theorem zmodSign_mul_self (x : ZMod 2) : zmodSign x * zmodSign x = 1 := by
  fin_cases x <;> decide

theorem zmodSign_cases (x : ZMod 2) : zmodSign x = 1 ∨ zmodSign x = -1 := by
  fin_cases x <;> decide

theorem zmodSign_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    zmodSign (∑ i ∈ s, f i) = ∏ i ∈ s, zmodSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zmodSign_add, ih]

theorem zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

theorem cube_add_self {k : ℕ} (w : CubeGroup k) : w + w = 0 := by
  obtain ⟨w₁, wa, wb⟩ := w
  simp only [Prod.mk_add_mk, Prod.mk_eq_zero, zmod_two_add_self, and_true]
  funext i
  exact zmod_two_add_self (w₁ i)

def cornerSum {k : ℕ} (ε : Corner k) (e : CubeGroup k) : ZMod 2 :=
  (∑ i, if ε.1 i then e.1 i else 0) + (if ε.2.1 then e.2.1 else 0) +
    (if ε.2.2 then e.2.2 else 0)

theorem cornerSign_eq {k : ℕ} (ε : Corner k) (e : CubeGroup k) :
    cornerSign ε e = zmodSign (cornerSum ε e) := rfl

theorem cornerSum_add {k : ℕ} (ε : Corner k) (e e' : CubeGroup k) :
    cornerSum ε (e + e') = cornerSum ε e + cornerSum ε e' := by
  unfold cornerSum
  have h : ∀ (b : Bool) (x y : ZMod 2),
      (if b then x + y else 0) = (if b then x else 0) + (if b then y else 0) := by
    intro b x y
    cases b <;> simp
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, h, Finset.sum_add_distrib]
  abel

theorem cornerSign_add {k : ℕ} (ε : Corner k) (e e' : CubeGroup k) :
    cornerSign ε (e + e') = cornerSign ε e * cornerSign ε e' := by
  rw [cornerSign_eq, cornerSign_eq, cornerSign_eq, cornerSum_add, zmodSign_add]

theorem cornerSign_mul_self {k : ℕ} (ε : Corner k) (e : CubeGroup k) :
    cornerSign ε e * cornerSign ε e = 1 :=
  zmodSign_mul_self _

theorem cornerSign_zero {k : ℕ} (ε : Corner k) : cornerSign ε 0 = 1 := by
  rw [cornerSign_eq]
  unfold cornerSum
  simp [zmodSign]

noncomputable def twistHom (hT : IsStableLattice D.ρ T) (n : ℕ) (a : SquareClass D.F)
    (g : Gal(D.L/D.F)) : Residue D T n →+ Residue D T n :=
  AddMonoidHom.mk' (twistedAction D T n a g) ((actionLaws hT.2 n a).2.2.2 g)

theorem twistHom_apply (hT : IsStableLattice D.ρ T) (n : ℕ) (a : SquareClass D.F)
    (g : Gal(D.L/D.F)) (x : Residue D T n) : twistHom hT n a g x = twistedAction D T n a g x :=
  rfl

theorem twistedAction_add (hT : IsStableLattice D.ρ T) (n : ℕ) (a : SquareClass D.F)
    (g : Gal(D.L/D.F)) (x y : Residue D T n) :
    twistedAction D T n a g (x + y) = twistedAction D T n a g x + twistedAction D T n a g y :=
  (actionLaws hT.2 n a).2.2.2 g x y

theorem twistedAction_zsmul (hT : IsStableLattice D.ρ T) (n : ℕ) (a : SquareClass D.F)
    (g : Gal(D.L/D.F)) (z : ℤ) (x : Residue D T n) :
    twistedAction D T n a g (z • x) = z • twistedAction D T n a g x :=
  map_zsmul (twistHom hT n a g) z x

theorem twistedAction_mul (hT : IsStableLattice D.ρ T) (n : ℕ) (a : SquareClass D.F)
    (g h : Gal(D.L/D.F)) (x : Residue D T n) :
    twistedAction D T n a (g * h) x = twistedAction D T n a g (twistedAction D T n a h x) :=
  (actionLaws hT.2 n a).2.1 g h x

noncomputable def specializationHom {k n : ℕ} (ε : Corner k) :
    GroupRing D T k n →+ Residue D T n where
  toFun := specialization ε
  map_zero' := by simp [specialization]
  map_add' x y := by
    simp only [specialization, Pi.add_apply, zsmul_add, Finset.sum_add_distrib]

theorem specialization_add {k n : ℕ} (ε : Corner k) (x y : GroupRing D T k n) :
    specialization ε (x + y) = specialization ε x + specialization ε y :=
  map_add (specializationHom ε) x y

theorem specialization_sub {k n : ℕ} (ε : Corner k) (x y : GroupRing D T k n) :
    specialization ε (x - y) = specialization ε x - specialization ε y :=
  map_sub (specializationHom ε) x y

theorem specialization_zero {k n : ℕ} (ε : Corner k) :
    specialization ε (0 : GroupRing D T k n) = 0 :=
  map_zero (specializationHom ε)

theorem specialization_nsmul {k n : ℕ} (ε : Corner k) (m : ℕ) (x : GroupRing D T k n) :
    specialization ε (m • x) = m • specialization ε x :=
  map_nsmul (specializationHom ε) m x

theorem residueMap_specialization {k n l : ℕ} (hl : l ≤ n) (ε : Corner k)
    (x : GroupRing D T k n) :
    residueMap D T n l (specialization ε x) =
      specialization ε (fun e => residueMap D T n l (x e)) := by
  simp only [specialization, residueMap_eq hl, map_sum, map_zsmul]

theorem specialization_action (hT : IsStableLattice D.ρ T) {k n : ℕ} (ε : Corner k)
    (a₀ : SquareClass D.F) (w : CubeGroup k) (g : Gal(D.L/D.F)) (x : GroupRing D T k n) :
    specialization ε (groupRingAction a₀ w g x) =
      cornerSign ε w • twistedAction D T n a₀ g (specialization ε x) := by
  unfold specialization groupRingAction
  rw [← twistHom_apply hT, map_sum, Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight w)]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Equiv.coe_addRight, map_zsmul, twistHom_apply, smul_smul]
  congr 1
  rw [cornerSign_add, mul_comm (cornerSign ε e), ← mul_assoc, cornerSign_mul_self, one_mul]

theorem specialization_corner (hT : IsStableLattice D.ρ T) {k n : ℕ} (ε : Corner k)
    (a₀ a : SquareClass D.F) (w : CubeGroup k) (g : Gal(D.L/D.F))
    (h : ((quadraticCharacter D.L a g : ℤˣ) : ℤ) =
      ((quadraticCharacter D.L a₀ g : ℤˣ) : ℤ) * cornerSign ε w)
    (x : GroupRing D T k n) :
    specialization ε (groupRingAction a₀ w g x) =
      twistedAction D T n a g (specialization ε x) := by
  rw [specialization_action hT]
  unfold twistedAction
  rw [smul_smul, h, mul_comm]

theorem groupRingAction_add {k n : ℕ} (hT : IsStableLattice D.ρ T) (a₀ : SquareClass D.F)
    (w : CubeGroup k) (g : Gal(D.L/D.F)) (x y : GroupRing D T k n) :
    groupRingAction a₀ w g (x + y) = groupRingAction a₀ w g x + groupRingAction a₀ w g y := by
  funext e
  exact twistedAction_add hT n a₀ g _ _

theorem groupRingAction_mul {k n : ℕ} (hT : IsStableLattice D.ρ T) (a₀ : SquareClass D.F)
    (w w' : CubeGroup k) (g h : Gal(D.L/D.F)) (x : GroupRing D T k n) :
    groupRingAction a₀ (w + w') (g * h) x =
      groupRingAction a₀ w g (groupRingAction a₀ w' h x) := by
  funext e
  unfold groupRingAction
  rw [twistedAction_mul hT, add_assoc]

theorem groupRingAction_zero {k n : ℕ} (hT : IsStableLattice D.ρ T) (a₀ : SquareClass D.F)
    (x : GroupRing D T k n) : groupRingAction a₀ (0 : CubeGroup k) 1 x = x := by
  funext e
  unfold groupRingAction
  rw [add_zero]
  exact (actionLaws hT.2 n a₀).1 _

noncomputable def groupRingHom {k n : ℕ} (hT : IsStableLattice D.ρ T) (a₀ : SquareClass D.F)
    (w : CubeGroup k) (g : Gal(D.L/D.F)) : GroupRing D T k n →+ GroupRing D T k n :=
  AddMonoidHom.mk' (groupRingAction a₀ w g) (groupRingAction_add hT a₀ w g)

noncomputable def componentsHom {k n : ℕ} (hn : 2 ≤ n) :
    GroupRing D T k n →+ Coefficients (LevelModule D T k) where
  toFun := components
  map_zero' := by
    simp only [components, Pi.zero_apply, add_zero, residueMap_eq hn, map_zero]
    rfl
  map_add' x y := by
    simp only [components, Pi.add_apply, residueMap_eq hn, map_add]
    refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_)
      (Prod.ext (funext fun e => ?_) (funext fun e => ?_)))
    all_goals simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    all_goals abel

theorem components_add {k n : ℕ} (hn : 2 ≤ n) (x y : GroupRing D T k n) :
    components (x + y) = components x + components y :=
  map_add (componentsHom hn) x y

theorem components_sub {k n : ℕ} (hn : 2 ≤ n) (x y : GroupRing D T k n) :
    components (x - y) = components x - components y :=
  map_sub (componentsHom hn) x y

theorem components_zero {k n : ℕ} (hn : 2 ≤ n) :
    components (0 : GroupRing D T k n) = 0 :=
  map_zero (componentsHom hn)

theorem components_nsmul {k n : ℕ} (hn : 2 ≤ n) (m : ℕ) (x : GroupRing D T k n) :
    components (m • x) = m • components x :=
  map_nsmul (componentsHom hn) m x

noncomputable def levelMap (hT : IsStableLattice D.ρ T) {k : ℕ} (a₀ : SquareClass D.F)
    (w : Fin k → ZMod 2) (g : Gal(D.L/D.F)) : LevelModule D T k →+ LevelModule D T k where
  toFun t e := twistedAction D T 2 a₀ g (t (e + w))
  map_zero' := by
    funext e
    exact (actionLaws hT.2 2 a₀).2.2.1 g
  map_add' t t' := by
    funext e
    exact twistedAction_add hT 2 a₀ g _ _

theorem levelMap_apply (hT : IsStableLattice D.ρ T) {k : ℕ} (a₀ : SquareClass D.F)
    (w : Fin k → ZMod 2) (g : Gal(D.L/D.F)) (t : LevelModule D T k) (e : Fin k → ZMod 2) :
    levelMap hT a₀ w g t e = twistedAction D T 2 a₀ g (t (e + w)) := rfl

theorem levelAction_eq (hT : IsStableLattice D.ρ T) {k : ℕ} (a₀ : SquareClass D.F)
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (g : Gal(D.L/D.F)) (t : LevelModule D T k) :
    levelAction D T a₀ η g t = levelMap hT a₀ (fun i => η i g) g t := rfl

def cubeBits {k : ℕ} (w : CubeGroup k) : Bits := ⟨decide (w.2.1 = 1), decide (w.2.2 = 1)⟩

theorem zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

theorem components_action (hT : IsStableLattice D.ρ T) {k n : ℕ} (hn : 2 ≤ n)
    (a₀ : SquareClass D.F) (w : CubeGroup k) (g : Gal(D.L/D.F)) (x : GroupRing D T k n) :
    components (groupRingAction a₀ w g x) =
      translate (cubeBits w) (diagonalAction (levelMap hT a₀ w.1 g) (components x)) := by
  obtain ⟨w₁, wa, wb⟩ := w
  have r : ∀ z : Residue D T n, residueMap D T n 2 (twistedAction D T n a₀ g z) =
      twistedAction D T 2 a₀ g (residueMap D T n 2 z) := residueMap_twisted hT hn a₀ g
  have one : (1 : ZMod 2) + 1 = 0 := by decide
  have ra := residueMap_add (T := T) hn
  have ta := twistedAction_add hT 2 a₀ g
  rcases zmod_two_cases wa with rfl | rfl <;> rcases zmod_two_cases wb with rfl | rfl <;>
  · refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_)
      (Prod.ext (funext fun e => ?_) (funext fun e => ?_))) <;>
    simp [components, groupRingAction, diagonalAction, cubeBits, levelMap_apply, translate,
      one, ra, r, ta] <;>
    abel

end B0198.Moment.Local
