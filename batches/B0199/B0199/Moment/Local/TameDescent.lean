module

public import B0199.Moment.Local.TameCoordinates
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology NumberField B0199.Moment Topology

section Descent

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (N : Subgroup D)
  [N.Normal]

noncomputable def descendOne {A : Type} (f : D → A) : D ⧸ N → A := fun x => f x.out

noncomputable def descendTwo {A : Type} (c : D → D → A) : D ⧸ N → D ⧸ N → A :=
  fun x y => c x.out y.out

variable {N}

omit [TopologicalSpace D] [IsTopologicalGroup D] [N.Normal] in
theorem descendOne_mk {A : Type} {f : D → A} (hf : ∀ g k, k ∈ N → f (g * k) = f g) (g : D) :
    descendOne N f g = f g := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul N g
  change f (Quotient.out (g : D ⧸ N)) = f g
  rw [e]
  exact hf g h h.2

omit [TopologicalSpace D] [IsTopologicalGroup D] [N.Normal] in
theorem descendTwo_mk {A : Type} {c : D → D → A}
    (hc : ∀ g h k k', k ∈ N → k' ∈ N → c (g * k) (h * k') = c g h) (g h : D) :
    descendTwo N c g h = c g h := by
  obtain ⟨a, ea⟩ := QuotientGroup.mk_out_eq_mul N g
  obtain ⟨b, eb⟩ := QuotientGroup.mk_out_eq_mul N h
  change c (Quotient.out (g : D ⧸ N)) (Quotient.out (h : D ⧸ N)) = c g h
  rw [ea, eb]
  exact hc g h a b a.2 b.2

omit [N.Normal] in
theorem descendOne_locallyConstant {A : Type} {f : D → A}
    (hf : ∀ g k, k ∈ N → f (g * k) = f g) (hlc : IsLocallyConstant f) :
    IsLocallyConstant (descendOne N f) := by
  apply locallyConstant_of_comp_mk
  convert hlc using 1
  funext g
  exact descendOne_mk hf g

omit [N.Normal] in
theorem descendTwo_locallyConstant {A : Type} {c : D → D → A}
    (hc : ∀ g h k k', k ∈ N → k' ∈ N → c (g * k) (h * k') = c g h)
    (hlc : IsLocallyConstant (Function.uncurry c)) :
    IsLocallyConstant (Function.uncurry (descendTwo N c)) := by
  have hq : IsQuotientMap (Prod.map ((↑) : D → D ⧸ N) ((↑) : D → D ⧸ N)) :=
    (QuotientGroup.isOpenMap_coe.prodMap QuotientGroup.isOpenMap_coe).isQuotientMap
      (QuotientGroup.continuous_mk.prodMap QuotientGroup.continuous_mk)
      (QuotientGroup.mk_surjective.prodMap QuotientGroup.mk_surjective)
  rw [IsLocallyConstant.iff_isOpen_fiber] at hlc ⊢
  intro a
  rw [← hq.isOpen_preimage]
  convert hlc a using 1
  ext ⟨g, h⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.map_apply, Function.uncurry_apply_pair]
  rw [descendTwo_mk hc]

theorem descendTwo_centralCocycle {A : Type} [AddCommGroup A] {c : D → D → A}
    (hc : ∀ g h k k', k ∈ N → k' ∈ N → c (g * k) (h * k') = c g h)
    (hlc : IsLocallyConstant (Function.uncurry c))
    (hcoc : ∀ g h k, c g h + c (g * h) k = c h k + c g (h * k)) :
    CentralCocycle (descendTwo N c) := by
  refine ⟨descendTwo_locallyConstant hc hlc, fun x y z => ?_⟩
  induction x using QuotientGroup.induction_on with | H g => ?_
  induction y using QuotientGroup.induction_on with | H h => ?_
  induction z using QuotientGroup.induction_on with | H k => ?_
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, descendTwo_mk hc, descendTwo_mk hc,
    descendTwo_mk hc, descendTwo_mk hc]
  exact hcoc g h k

end Descent

section Relation

theorem relationError_map {G A B : Type} [Group G] [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (φ τ : G) (q : ℕ) (c : G → G → A) :
    relationError φ τ q (fun g h => f (c g h)) = f (relationError φ τ q c) := by
  simp only [relationError, map_add, map_sub, map_sum]

theorem relationError_comp {G H A : Type} [Group G] [Group H] [AddCommGroup A] (π : G →* H)
    (φ τ : G) (q : ℕ) (c : H → H → A) :
    relationError (π φ) (π τ) q c = relationError φ τ q (fun g h => c (π g) (π h)) := by
  simp only [relationError, map_pow, map_one]

end Relation

section Logarithm

variable {p : ℕ} [NeZero p] {L : Type} [Field L] {ζ : Lˣ}

noncomputable def rootLog (hζ : IsPrimitiveRoot ζ p) : Additive (rootsOfUnity p L) ≃+ ZMod p :=
  (hζ.zmodEquivZPowers.trans (MulEquiv.subgroupCongr hζ.zpowers_eq).toAdditive).symm

theorem rootLog_symm_apply (hζ : IsPrimitiveRoot ζ p) (i : ZMod p) :
    ((Additive.toMul ((rootLog hζ).symm i) : rootsOfUnity p L) : Lˣ) = ζ ^ i.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val i]
  simp only [rootLog, AddEquiv.symm_symm, AddEquiv.trans_apply,
    IsPrimitiveRoot.zmodEquivZPowers_apply_natCast]
  rfl

theorem rootLog_spec (hζ : IsPrimitiveRoot ζ p) (a : Additive (rootsOfUnity p L)) :
    ζ ^ (rootLog hζ a).val = ((Additive.toMul a : rootsOfUnity p L) : Lˣ) := by
  rw [← rootLog_symm_apply hζ, AddEquiv.symm_apply_apply]

theorem rootLog_eq_iff (hζ : IsPrimitiveRoot ζ p) (a : Additive (rootsOfUnity p L))
    (i : ZMod p) :
    rootLog hζ a = i ↔ ((Additive.toMul a : rootsOfUnity p L) : Lˣ) = ζ ^ i.val := by
  constructor
  · rintro rfl
    exact (rootLog_spec hζ a).symm
  · intro h
    rw [← (rootLog hζ).apply_symm_apply i]
    congr 1
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [h, rootLog_symm_apply]

end Logarithm

end B0199.Moment.Local
