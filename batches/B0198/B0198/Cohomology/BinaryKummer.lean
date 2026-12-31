module

public import B0198.Cohomology.Kummer
public import B0198.Cohomology.KummerRepresentatives
public import B0198.Cohomology.Support

@[expose] public section

namespace B0198.Cohomology

noncomputable section

variable {K : Type} [Field K]

def binaryRoots (K : Type) [Field K] : AddSubgroup (absoluteUnits K).A where
  carrier := {x | x + x = 0}
  zero_mem' := zero_add _
  add_mem' := by
    intro x y hx hy
    change x + x = 0 at hx
    change y + y = 0 at hy
    change x + y + (x + y) = 0
    rw [add_add_add_comm, hx, hy, zero_add]
  neg_mem' := by
    intro x hx
    change -x + -x = 0
    rw [← neg_add, show x + x = 0 from hx, neg_zero]

def negativeUnit (K : Type) [Field K] : binaryRoots K :=
  ⟨Additive.ofMul (-1 : (AlgebraicClosure K)ˣ), by
    change (-1 : (AlgebraicClosure K)ˣ) * (-1) = 1
    simp⟩

theorem binaryRoots_double (x : binaryRoots K) : x + x = 0 := Subtype.ext x.property

def asUnit (x : (absoluteUnits K).A) : (AlgebraicClosure K)ˣ := x

theorem binaryRoots_cases (x : binaryRoots K) : x = 0 ∨ x = negativeUnit K := by
  have e : asUnit x.val * asUnit x.val = 1 := x.property
  have h : (asUnit x.val).val ^ 2 = 1 := by rw [sq, ← Units.val_mul, e, Units.val_one]
  rcases sq_eq_one_iff.mp h with h | h
  · exact Or.inl (Subtype.ext (show asUnit x.val = 1 from Units.ext h))
  · exact Or.inr (Subtype.ext (show asUnit x.val = -1 from Units.ext h))

theorem negativeUnit_ne_zero [CharZero K] : negativeUnit K ≠ 0 := by
  intro h
  have e : (-1 : AlgebraicClosure K) = 1 := congrArg (fun x : binaryRoots K =>
    (asUnit x.val).val) h
  exact two_ne_zero (show (2 : AlgebraicClosure K) = 0 by
    rw [← one_add_one_eq_two]
    exact neg_eq_iff_add_eq_zero.mp e)

theorem binaryRoots_fixed (g : (absoluteUnits K).G) (x : binaryRoots K) :
    g • x.val = x.val := by
  rcases binaryRoots_cases x with rfl | rfl
  · exact smul_zero g
  · let σ : Gal(AlgebraicClosure K/K) := g
    change σ • (-1 : (AlgebraicClosure K)ˣ) = -1
    apply Units.ext
    change σ (-1) = -1
    rw [map_neg, map_one]

def rootCochain (c : (absoluteUnits K).G → (absoluteUnits K).G → binaryRoots K) :
    (absoluteUnits K).Two := fun g h => (c g h).val

theorem rootCochain_closed {c : (absoluteUnits K).G → (absoluteUnits K).G → binaryRoots K}
    (hc : CentralCocycle c) : IsTwoCocycle (rootCochain c) := by
  refine ⟨hc.1.comp Subtype.val, fun g h k => ?_⟩
  unfold rootCochain
  rw [binaryRoots_fixed]
  exact congrArg Subtype.val (hc.2 g h k)

theorem rootCochain_boundary (c : (absoluteUnits K).G → (absoluteUnits K).G → binaryRoots K) :
    IsBoundary (rootCochain c) ↔ CentralBoundary c := by
  constructor
  · rintro ⟨b, hb, db⟩
    have e (g h : (absoluteUnits K).G) : asUnit (c g h).val ^ 2 = 1 := by
      rw [sq]
      exact (c g h).property
    obtain ⟨a, ha, pa, da⟩ := kummerInjection K (AlgebraicClosure K) 2 (by decide)
      (fun g h => asUnit (c g h).val) e
      ⟨fun g => asUnit (b g), hb.comp asUnit, funext fun g =>
        funext fun h => congrArg asUnit (db g h)⟩
    let t (g : (absoluteUnits K).G) : binaryRoots K :=
      ⟨Additive.ofMul (a g), (sq (a g)).symm.trans (pa g)⟩
    refine ⟨t, ?_, fun g h => ?_⟩
    · apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro g
      filter_upwards [ha.eventually_eq g] with h e
      exact Subtype.ext (congrArg Additive.ofMul e)
    · apply Subtype.ext
      change (t g).val + (t h).val - (t (g * h)).val = (c g h).val
      rw [← binaryRoots_fixed g (t h)]
      exact congrArg Additive.ofMul (congrFun (congrFun da g) h)
  · rintro ⟨b, hb, db⟩
    refine ⟨fun g => (b g).val, hb.comp Subtype.val, fun g h => ?_⟩
    rw [binaryRoots_fixed]
    exact congrArg Subtype.val (db g h)

theorem binary_representative {c : (absoluteUnits K).Two} (hc : IsTwoCocycle c)
    (h2 : IsBoundary (c + c)) :
    ∃ d : (absoluteUnits K).G → (absoluteUnits K).G → binaryRoots K,
      CentralCocycle d ∧ IsBoundary (c - rootCochain d) := by
  have h : IsBoundary ((2 : ℕ) • c) := by rw [two_smul]; exact h2
  obtain ⟨a, ha, e, hb⟩ := (kummerRepresentatives K (AlgebraicClosure K) 2
    (by decide) c hc).mp h
  rw [two_smul] at e
  let d (g h : (absoluteUnits K).G) : binaryRoots K :=
    ⟨a g h, congrFun (congrFun e g) h⟩
  refine ⟨d, ⟨?_, ?_⟩, hb⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro p
    filter_upwards [ha.1.eventually_eq p] with r hr
    exact Subtype.ext hr
  · intro g l k
    apply Subtype.ext
    change a g l + a (g * l) k = (d l k).val + a g (l * k)
    rw [← binaryRoots_fixed g (d l k)]
    exact ha.2 g l k

end

end B0198.Cohomology
