module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace B0163

variable {G : Type*} [Group G] (N S : Subgroup G) [N.Normal]

abbrev imageSubgroup : Subgroup (G ⧸ N) := S.map (QuotientGroup.mk' N)

theorem mk_mem_imageSubgroup {g : G} (hg : g ∈ S) : (g : G ⧸ N) ∈ imageSubgroup N S :=
  Subgroup.mem_map_of_mem _ hg

theorem exists_lift_of_mem {q : G ⧸ N} (hq : q ∈ imageSubgroup N S) :
    ∃ g ∈ S, (g : G ⧸ N) = q := by
  obtain ⟨g, hg, h⟩ := Subgroup.mem_map.1 hq
  exact ⟨g, hg, h⟩

open Classical in
noncomputable def quotientLift (q : G ⧸ N) : G :=
  if q = 1 then 1 else
    if hq : q ∈ imageSubgroup N S then Classical.choose (exists_lift_of_mem N S hq) else 1

theorem quotientLift_one : quotientLift N S 1 = 1 := by
  simp [quotientLift]

theorem quotientLift_mem {q : G ⧸ N} (hq : q ∈ imageSubgroup N S) : quotientLift N S q ∈ S := by
  unfold quotientLift
  split_ifs with h1
  · exact S.one_mem
  · exact (Classical.choose_spec (exists_lift_of_mem N S hq)).1

theorem mk_quotientLift {q : G ⧸ N} (hq : q ∈ imageSubgroup N S) :
    ((quotientLift N S q : G) : G ⧸ N) = q := by
  unfold quotientLift
  split_ifs with h1
  · rw [h1]
    rfl
  · exact (Classical.choose_spec (exists_lift_of_mem N S hq)).2

noncomputable def quotientRemainder (g : G) : G := (quotientLift N S (g : G ⧸ N))⁻¹ * g

theorem quotientLift_mul_quotientRemainder (g : G) :
    quotientLift N S (g : G ⧸ N) * quotientRemainder N S g = g :=
  mul_inv_cancel_left _ _

theorem quotientRemainder_mem {g : G} (hg : g ∈ S) : quotientRemainder N S g ∈ N :=
  QuotientGroup.eq.1 (mk_quotientLift N S (mk_mem_imageSubgroup N S hg))

theorem mk_mul_of_mem {g n : G} (hn : n ∈ N) : ((g * n : G) : G ⧸ N) = g := by
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 hn, mul_one]

theorem quotientRemainder_mul {g n : G} (hn : n ∈ N) :
    quotientRemainder N S (g * n) = quotientRemainder N S g * n := by
  rw [quotientRemainder, quotientRemainder, mk_mul_of_mem N hn, mul_assoc]

theorem quotientRemainder_of_mem {n : G} (hn : n ∈ N) : quotientRemainder N S n = n := by
  rw [quotientRemainder, (QuotientGroup.eq_one_iff n).2 hn, quotientLift_one, inv_one, one_mul]

theorem quotientRemainder_quotientLift_mul {q : G ⧸ N} (hq : q ∈ imageSubgroup N S) {n : G}
    (hn : n ∈ N) : quotientRemainder N S (quotientLift N S q * n) = n := by
  rw [quotientRemainder, mk_mul_of_mem N hn, mk_quotientLift N S hq, inv_mul_cancel_left]

theorem quotientLift_mul_mem {a b : G ⧸ N} (ha : a ∈ imageSubgroup N S)
    (hb : b ∈ imageSubgroup N S) :
    (quotientLift N S a * quotientLift N S b)⁻¹ * quotientLift N S (a * b) ∈ N := by
  apply QuotientGroup.eq.1
  rw [QuotientGroup.mk_mul, mk_quotientLift N S ha, mk_quotientLift N S hb,
    mk_quotientLift N S (Subgroup.mul_mem _ ha hb)]

variable {N S}

noncomputable def stabiliserEquiv (hNS : N ≤ S) : S ≃ imageSubgroup N S × N where
  toFun g := (⟨g, mk_mem_imageSubgroup N S g.2⟩, ⟨quotientRemainder N S g,
    quotientRemainder_mem N S g.2⟩)
  invFun p := ⟨quotientLift N S p.1 * p.2,
    S.mul_mem (quotientLift_mem N S p.1.2) (hNS p.2.2)⟩
  left_inv g := Subtype.ext (quotientLift_mul_quotientRemainder N S g)
  right_inv p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change ((quotientLift N S p.1 * p.2 : G) : G ⧸ N) = p.1
      rw [mk_mul_of_mem N p.2.2, mk_quotientLift N S p.1.2]
    · exact quotientRemainder_quotientLift_mul N S p.1.2 p.2.2

theorem sum_stabiliser_eq [Fintype S] [Fintype N] [Fintype (imageSubgroup N S)]
    (hNS : N ≤ S) {M : Type*} [AddCommMonoid M] (φ : imageSubgroup N S → M) :
    ∑ g : S, φ ⟨g, mk_mem_imageSubgroup N S g.2⟩ = Fintype.card N • ∑ a, φ a := by
  rw [← Fintype.sum_equiv (stabiliserEquiv hNS).symm (fun p => φ p.1) _ (fun p => ?_),
    Fintype.sum_prod_type]
  · simp only [Finset.sum_const, Finset.card_univ, Finset.sum_nsmul]
  · change φ p.1 = φ ⟨((quotientLift N S p.1 * p.2 : G) : G ⧸ N), _⟩
    congr 1
    exact Subtype.ext (by
      change p.1.1 = ((quotientLift N S p.1 * p.2 : G) : G ⧸ N)
      rw [mk_mul_of_mem N p.2.2, mk_quotientLift N S p.1.2])

theorem card_stabiliser_eq [Fintype S] [Fintype N] [Fintype (imageSubgroup N S)] (hNS : N ≤ S) :
    Fintype.card S = Fintype.card (imageSubgroup N S) * Fintype.card N := by
  rw [Fintype.card_congr (stabiliserEquiv hNS), Fintype.card_prod]

end B0163
