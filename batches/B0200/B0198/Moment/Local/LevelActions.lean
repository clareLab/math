module

public import B0198.Moment.Local.ModTwo
public import B0198.Moment.Local.TwistedLocal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters
open Topology Filter

variable {D : Datum} {T : Set (Space D.n)} {k : ℕ}

noncomputable def localVector (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D T k)) : Gal(D.L/D.F) → CubeGroup k :=
  differenceVector η (fun g => (Z₁ g).2.2) (fun g => (Z₂ g).2.2)

theorem extension_third {d : LowDatum D} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (Z : Gal(D.L/D.F) → Extension (PrefixRing D d.lattice k)) {g h : Gal(D.L/D.F)}
    (hZ : Z (g * h) = Z g + extensionAction d η f g (Z h)) :
    (Z (g * h)).2.2 = (Z g).2.2 + (Z h).2.2 := by
  rw [hZ]
  rfl

theorem localVector_mul {d : LowDatum D} {v : Place D.F} {a₀ : SquareClass D.F}
    {η : Fin k → Gal(D.L/D.F) → ZMod 2} {f : Gal(D.L/D.F) → PrefixRing D d.lattice k}
    {Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D d.lattice k)} {a : Corner k → SquareClass D.F}
    {c : Corner k → decomposition D.L v → Residue D d.lattice (k + 1)}
    {C : decomposition D.L v → GroupRing D d.lattice k (k + 4)}
    (hL : IsLocalData d k v a₀ η f Z₁ Z₂ a c C) (g h : decomposition D.L v) :
    localVector η Z₁ Z₂ (g * h).1 = localVector η Z₁ Z₂ g.1 + localVector η Z₁ Z₂ h.1 := by
  obtain ⟨-, -, -, -, hηadd, -, hZ1, hZ2, -⟩ := hL
  refine Prod.ext (funext fun i => hηadd g h i) (Prod.ext ?_ ?_)
  · exact extension_third η f Z₁ (hZ1 g h)
  · exact extension_third η f Z₂ (hZ2 g h)

theorem cubeBits_add (w w' : CubeGroup k) :
    cubeBits (w + w') = compose (cubeBits w) (cubeBits w') := by
  obtain ⟨w₁, wa, wb⟩ := w
  obtain ⟨w₁', wa', wb'⟩ := w'
  have h : ∀ x y : ZMod 2, decide (x + y = 1) = (decide (x = 1) ^^ decide (y = 1)) := by decide
  simp only [cubeBits, compose, Prod.mk_add_mk, h]

theorem levelMap_mul (hT : IsStableLattice D.ρ T) (a₀ : SquareClass D.F) (w w' : Fin k → ZMod 2)
    (g h : Gal(D.L/D.F)) (t : LevelModule D T k) :
    levelMap hT a₀ (w + w') (g * h) t = levelMap hT a₀ w g (levelMap hT a₀ w' h t) := by
  funext e
  simp only [levelMap_apply]
  rw [twistedAction_mul hT, add_assoc]

theorem levelStructure_eq {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) {v : Place D.F}
    {a₀ : SquareClass D.F} {η : Fin k → Gal(D.L/D.F) → ZMod 2} {q : Refinement (LevelModule D T k)}
    {Tm : decomposition D.L v → LevelModule D T k →+ LevelModule D T k}
    (hq : IsLevelStructure T v a₀ η q Tm) (g : decomposition D.L v) :
    Tm g = levelMap hT a₀ (fun i => η i g.1) g.1 :=
  AddMonoidHom.ext fun t => hq.2.2 g t

theorem root_four : rootSystem D.L 2 ^ 4 = 1 := by
  have h := rootSystem_pow_one (D := D) 2
  norm_num at h
  exact h

theorem root_primitive : IsPrimitiveRoot (rootSystem D.L 2 : D.L) 4 := by
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed (R := D.F)
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  have h := (rootSystem_spec D.L 2).1
  rw [IsPrimitiveRoot.coe_units_iff]
  norm_num at h
  exact h

theorem root_pow_add (r s : R) :
    rootSystem D.L 2 ^ (r + s).val = rootSystem D.L 2 ^ r.val * rootSystem D.L 2 ^ s.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ root_four, pow_add]

theorem root_pow_mul (r s : R) :
    rootSystem D.L 2 ^ (r.val * s.val) = rootSystem D.L 2 ^ (r * s).val := by
  rw [ZMod.val_mul, ← pow_eq_pow_mod _ root_four]

theorem unit_cocycle (v : Place D.F) (z : decomposition D.L v → decomposition D.L v → R)
    (hlc : IsLocallyConstant (Function.uncurry z))
    (hz : ∀ g h l, cyclotomicFour (D := D) g.1 * z h l - z (g * h) l + z g (h * l) - z g h = 0) :
    B0198.Cohomology.IsTwoCocycle (unitCochain D v z) := by
  refine ⟨hlc.comp fun r : R => Additive.ofMul (rootSystem D.L 2 ^ r.val), ?_⟩
  intro g h l
  have key : ∀ g h l : decomposition D.L v,
      Additive.ofMul (rootSystem D.L 2 ^ (z g h).val) +
        Additive.ofMul (rootSystem D.L 2 ^ (z (g * h) l).val) =
      Additive.ofMul (g.1 • rootSystem D.L 2 ^ (z h l).val) +
        Additive.ofMul (rootSystem D.L 2 ^ (z g (h * l)).val) := by
    intro g h l
    rw [smul_pow', cyclotomicFour_root, ← pow_mul, root_pow_mul, ← ofMul_mul, ← ofMul_mul,
      ← root_pow_add, ← root_pow_add]
    apply congrArg Additive.ofMul
    apply congrArg (rootSystem D.L 2 ^ ·)
    apply congrArg ZMod.val
    linear_combination -hz g h l
  exact key g h l

theorem unit_boundary (v : Place D.F) (z : decomposition D.L v → decomposition D.L v → R)
    (b : decomposition D.L v → R) (hb : IsLocallyConstant b)
    (hz : ∀ g h, z g h = b g + cyclotomicFour (D := D) g.1 * b h - b (g * h)) :
    B0198.Cohomology.IsBoundary (unitCochain D v z) := by
  obtain ⟨c, hc, e⟩ := unit_class_of_coboundary D.F D.L (decomposition D.L v) (rootSystem D.L 2)
    root_primitive (fun g => cyclotomicFour g.1)
    (fun g => cyclotomicFour_root g.1) z b hb hz
  have key : ∀ g h : decomposition D.L v,
      Additive.ofMul (c g) + Additive.ofMul (g.1 • c h) - Additive.ofMul (c (g * h)) =
        Additive.ofMul (rootSystem D.L 2 ^ (z g h).val) := by
    intro g h
    rw [e g h, ← ofMul_mul, ← ofMul_div]
  exact ⟨fun g : decomposition D.L v => Additive.ofMul (c g), hc.comp _, key⟩

end B0198.Moment.Local
