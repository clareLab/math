module

public import B0194.Groups.Indicable
public import Mathlib.GroupTheory.Schreier

@[expose] public noncomputable section

namespace B0194

open Filter

universe u

variable {A I : Type*} [CommGroup A] {B : I → Type*} [∀ i, CommGroup (B i)]
  (p : ∀ i, A →* B i) (l : Filter I)

def eventualKernel : Subgroup A where
  carrier := {x | ∀ᶠ i in l, p i x = 1}
  one_mem' := Eventually.of_forall fun _ => map_one _
  mul_mem' := fun {x y} hx hy => (Eventually.and hx hy).mono fun i hi => by
    rw [map_mul, hi.1, hi.2, one_mul]
  inv_mem' := fun {x} hx => Eventually.mono hx fun i hi => by rw [map_inv, hi, inv_one]

theorem eventually_le_ker {N : Subgroup A} (hn : N.FG) (he : N ≤ eventualKernel p l) :
    ∀ᶠ i in l, N ≤ (p i).ker := by
  obtain ⟨S, hs⟩ := Subgroup.isMulFG_iff.mp hn
  have hh : ∀ᶠ i in l, ∀ x ∈ S, p i x = 1 :=
    (eventually_all_finset _).mpr fun x hx => he (by rw [← hs]; exact Subgroup.subset_closure hx)
  filter_upwards [hh] with i hi
  rw [← hs, Subgroup.closure_le]
  exact fun x hx => hi x hx

theorem infinite_quotient_eventualKernel [Group.FG A] [∀ i, Finite (B i)] [l.NeBot]
    (hp : ∀ i, Function.Surjective (p i)) (ht : Tendsto (fun i => Nat.card (B i)) l atTop) :
    Infinite (A ⧸ eventualKernel p l) := by
  let N := eventualKernel p l
  by_contra hf
  rw [not_infinite_iff_finite] at hf
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hg : N.FG := (Group.fg_iff_subgroup_fg N).mp inferInstance
  obtain ⟨i, hi, hlt⟩ := ((eventually_le_ker p l hg le_rfl).and
    (ht.eventually_gt_atTop (Nat.card (A ⧸ N)))).exists
  have hs := QuotientGroup.lift_surjective_of_surjective N (p i) (hp i) hi
  exact hlt.not_ge (Nat.card_le_card_of_surjective _ hs)

theorem eventually_eq_quotient (ω : Ultrafilter I) (x y : A) :
    ∀ᶠ i in (ω : Filter I), p i x = p i y ↔
      QuotientGroup.mk' (eventualKernel p ω) x = QuotientGroup.mk' (eventualKernel p ω) y := by
  have h : QuotientGroup.mk' (eventualKernel p ω) x = QuotientGroup.mk' (eventualKernel p ω) y ↔
      ∀ᶠ i in (ω : Filter I), p i x = p i y := by
    change (x : A ⧸ eventualKernel p ω) = (y : A ⧸ eventualKernel p ω) ↔ _
    rw [QuotientGroup.eq]
    change (∀ᶠ i in (ω : Filter I), p i (x⁻¹ * y) = 1) ↔ _
    simp only [map_mul, map_inv, inv_mul_eq_one]
  rw [show (fun i => p i x = p i y ↔ QuotientGroup.mk' (eventualKernel p ω) x =
      QuotientGroup.mk' (eventualKernel p ω) y) =
      (fun i => p i x = p i y ↔ ∀ᶠ j in (ω : Filter I), p j x = p j y) by simp only [h]]
  by_cases he : ∀ᶠ i in (ω : Filter I), p i x = p i y
  · exact he.mono fun _ hi => iff_of_true hi he
  · have hn : ∀ᶠ i in (ω : Filter I), ¬p i x = p i y :=
      Ultrafilter.eventually_not.mpr he
    exact hn.mono fun _ hi => iff_of_false hi he

theorem abelianQuotientLimit : Statements.AbelianQuotientLimit.{u} := by
  intro H I _ _ B _ _ p hp ω ht
  let A := Group.Abelianization H
  have : Group.FG A := Group.fg_of_surjective (Group.Abelianization.surjective_of H)
  let f : ∀ i, A →* B i := fun i => Group.Abelianization.lift (p i)
  have hf (i : I) : Function.Surjective (f i) := by
    intro y
    obtain ⟨x, rfl⟩ := hp i y
    exact ⟨Group.Abelianization.of x, rfl⟩
  let N := eventualKernel f ω
  have : Infinite (A ⧸ N) := infinite_quotient_eventualKernel f ω hf ht
  obtain ⟨χ, hχ⟩ := exists_surjective_int_of_infinite (A ⧸ N)
  let q := (QuotientGroup.mk' N).comp Group.Abelianization.of
  refine ⟨A ⧸ N, inferInstance, inferInstance, inferInstance, q, χ,
    (QuotientGroup.mk'_surjective N).comp (Group.Abelianization.surjective_of H), hχ, ?_⟩
  intro S
  exact (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun y _ =>
    eventually_eq_quotient f ω (Group.Abelianization.of x) (Group.Abelianization.of y)

end B0194
