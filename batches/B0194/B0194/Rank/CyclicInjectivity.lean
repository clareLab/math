module

public import B0194.Rank.HughesFreeClosure

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra
open scoped Classical

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  (φ : MonoidAlgebra E G →+* U) (p : SylvesterRank U)

theorem LaurentEvaluation.sum_monomial {H : Subgroup G} (χ : H →* Multiplicative ℤ)
    (r : G → H) (c : G → E) (T : Finset G) :
    LaurentEvaluation φ χ (∑ g ∈ T, φ (single (r g).val (c g)))
      (fun d => ∑ g ∈ T, if d = (χ (r g)).toAdd then φ (single (r g).val (c g)) else 0) := by
  induction T using Finset.induction_on with
  | empty =>
    simpa using (LaurentEvaluation.monomial (φ := φ) (χ := χ) 1 0)
  | @insert g T hg ih =>
    simp only [Finset.sum_insert hg]
    exact (LaurentEvaluation.monomial (r g) (c g)).add ih

theorem injective_of_cyclicInvariant
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    (hc : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ CyclicInvariant (p.comap φ) χ) :
    Function.Injective φ := by
  have hn : Nontrivial U := ⟨0, 1, fun h =>
    zero_ne_one (p.scalarRank_zero.symm.trans ((congrArg p.scalarRank h).trans
      p.scalarRank_one))⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra he
  let c : G → E := x.coeff
  have hne : x.coeff.support.Nonempty := by
    by_contra ht
    have hh := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp ht)
    exact he (by ext g; simp [hh])
  have hs : ∑ g ∈ x.coeff.support, φ (single g (c g)) = 0 := by
    rw [← map_sum, show ∑ g ∈ x.coeff.support, single g (c g) = x from sum_coeff_single x, hx]
  suffices ∀ T : Finset G, T.Nonempty → (∀ g ∈ T, c g ≠ 0) →
      ∑ g ∈ T, φ (single g (c g)) ≠ 0 from
    this _ hne (fun _ hg => Finsupp.mem_support_iff.mp hg) hs
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rintro ⟨a, ha⟩ ht hzero
    let F := T.image (· * a⁻¹)
    let H := Subgroup.closure (F : Set G)
    have hm : ∀ g ∈ T, g * a⁻¹ ∈ H :=
      fun g hg => Subgroup.subset_closure (Finset.mem_image_of_mem _ hg)
    by_cases h : H = ⊥
    · have hT : T = {a} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨ha, fun g hg => mul_inv_eq_one.mp (show g * a⁻¹ = 1 from h.le (hm g hg))⟩
      rw [hT, Finset.sum_singleton] at hzero
      have hh : homogeneousUnit φ (a, Units.mk0 _ (ht a ha)) = 0 := hzero
      exact ((Group.isUnit _).map (homogeneousUnit φ)).ne_zero hh
    have hfg : H.FG := (Subgroup.fg_iff _).mpr ⟨F, rfl, F.finite_toSet⟩
    obtain ⟨χ, hp, hw⟩ := hc H h hfg
    let r (g : G) : H := if hg : g ∈ T then ⟨g * a⁻¹, hm g hg⟩ else 1
    have hr (g : G) (hg : g ∈ T) : (r g).val = g * a⁻¹ := by simp [r, hg]
    have htr (S : Finset G) (hS : S ⊆ T) :
        ∑ g ∈ S, φ (single (r g).val (c g)) =
          (∑ g ∈ S, φ (single g (c g))) * φ (single a⁻¹ 1) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun g hg => by
        rw [hr g (hS hg), ← map_mul, single_mul_single, mul_one]
    have hx' := LaurentEvaluation.sum_monomial φ χ r c T
    have hh := (hx'.zero_iff p hz hu (fun _ _ _ => rfl) hw).mp
      (by rw [htr T (Finset.Subset.refl _), hzero, zero_mul])
    let S := T.filter fun g => (0 : ℤ) = (χ (r g)).toAdd
    have hs' : S ⊂ T := by
      refine ⟨Finset.filter_subset _ _, fun h' => ?_⟩
      have hl : H ≤ χ.ker.map H.subtype := by
        unfold H
        rw [Subgroup.closure_le]
        intro g hg
        obtain ⟨t, ht', rfl⟩ := Finset.mem_image.mp hg
        exact ⟨r t, Multiplicative.toAdd.injective (Finset.mem_filter.mp (h' ht')).2.symm,
          hr t ht'⟩
      obtain ⟨t, ht'⟩ := hp (Multiplicative.ofAdd 1)
      obtain ⟨v, hv, he'⟩ := hl t.property
      have hh' : χ t = 1 := (show v = t from Subtype.ext he') ▸ (show χ v = 1 from hv)
      rw [ht'] at hh'
      exact one_ne_zero (show (1 : ℤ) = 0 from congrArg Multiplicative.toAdd hh')
    have ha' : r a = 1 := Subtype.ext ((hr a ha).trans (mul_inv_cancel a))
    have hne' : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, by simp [ha']⟩⟩
    apply ih S hs' hne' (fun g hg => ht g (hs'.1 hg))
    have hz' : ∑ g ∈ S, φ (single (r g).val (c g)) = 0 := by
      unfold S
      rw [Finset.sum_filter]
      exact congrFun hh 0
    rw [htr S hs'.1] at hz'
    have hmul := congrArg (· * φ (single a 1)) hz'
    rwa [mul_assoc, ← map_mul, single_mul_single, inv_mul_cancel, one_mul,
      ← MonoidAlgebra.one_def, map_one, mul_one, zero_mul] at hmul

end B0194
