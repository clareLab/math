module

public import B0177.Discrete.Primary
public import Mathlib.Tactic.DeriveCountable

@[expose] public noncomputable section

namespace B0177

universe u

inductive RingTerm (R : Type u) : Type u
  | const : R → RingTerm R
  | neg : RingTerm R → RingTerm R
  | add : RingTerm R → RingTerm R → RingTerm R
  | mul : RingTerm R → RingTerm R → RingTerm R
  | inv : RingTerm R → RingTerm R
  deriving Countable

namespace RingTerm

variable {R U : Type u} [Ring R] [Ring U] (f : R →+* U) (b : U → U)

def eval : RingTerm R → U
  | const x => f x
  | neg x => -eval x
  | add x y => eval x + eval y
  | mul x y => eval x * eval y
  | inv x => b (eval x)

def subring : Subring U where
  carrier := Set.range (eval f b)
  zero_mem' := ⟨const 0, map_zero f⟩
  one_mem' := ⟨const 1, map_one f⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨neg x, rfl⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨add x y, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨mul x y, rfl⟩

theorem regular (h : ∀ x, x * b x * x = x) : IsVonNeumannRegular (subring f b) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨⟨_, inv x, rfl⟩, Subtype.ext (h _)⟩

theorem countable [Countable R] : Countable (subring f b) :=
  Set.countable_range (eval f b)

end RingTerm

theorem faithfulRegularRealization : Criteria.FaithfulRegularRealization.{u} := by
  intro R _ r hr
  obtain ⟨V, _, t, g, hV, hg, hd⟩ := hr.hasDiscreteRealization
  let f := (nullCon t).mk'.comp g
  let s := nullRank t
  have hs : IsVonNeumannRegular (NullQuotient t) := by
    intro x
    obtain ⟨b, hb⟩ := hV (nullLift t x)
    refine ⟨(nullCon t).mk' b, ?_⟩
    simpa only [map_mul, mk_nullLift] using congrArg (nullCon t).mk' hb
  choose b hb using hs
  let U := RingTerm.subring f b
  let φ : R →+* U := f.codRestrict U fun x => ⟨RingTerm.const x, rfl⟩
  refine ⟨U, inferInstance, s.comap U.subtype, φ, RingTerm.regular f b hb, ?_, ?_,
    fun _ => RingTerm.countable f b, ?_⟩
  · intro m n A hA
    have H := nullRank_isFaithful t (A.map U.subtype) hA
    ext i j
    exact congrArg (fun M => M i j) H
  · intro m n A
    exact RankedAlgebra.inducedBy_comp hg (nullRank_inducedBy t) A
  · intro d _ h m n A
    exact SylvesterRank.HasDenominator.nullRank (hd d (fun X => h _ _ X)) (A.map U.subtype)

end B0177
