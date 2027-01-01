module

public import B0205.Crossed.HughesFreeClosure

@[expose] public noncomputable section

namespace B0205

open B0194 Matrix
open scoped Classical

variable {E : Type*} {G : Type*} {R : Type*} {U : Type*} [DivisionRing E] [Group G] [Ring R]
  [Ring U]

namespace CrossedProduct

variable (C : CrossedProduct E G R) (φ : R →+* U)

theorem LaurentEvaluation.sum_monomial {H : Subgroup G} (χ : H →* Multiplicative ℤ)
    (r : G → H) (c : G → E) (T : Finset G) :
    C.LaurentEvaluation φ χ (∑ g ∈ T, φ (C.ι (c g) * C.u (r g)))
      (fun d => ∑ g ∈ T, if d = (χ (r g)).toAdd then φ (C.ι (c g) * C.u (r g)) else 0) := by
  induction T using Finset.induction_on with
  | empty =>
    simpa using (LaurentEvaluation.monomial (C := C) (φ := φ) (χ := χ) 1 0)
  | @insert g T hg ih =>
    simp only [Finset.sum_insert hg]
    exact (LaurentEvaluation.monomial (r g) (c g)).add ih

theorem mul_u_inv (c : E) (g a : G) :
    C.ι c * C.u g * ((C.u a)⁻¹ : Rˣ).val =
      C.ι (c * C.conj g (C.cocycle a⁻¹ a)⁻¹ * C.cocycle g a⁻¹) * C.u (g * a⁻¹) := by
  rw [val_u_inv, homogeneous_mul]

theorem injective_of_locallyCyclicInvariant (p : SylvesterRank U)
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    (hc : C.LocallyCyclicInvariant (p.comap φ)) : Function.Injective φ := by
  have hn : Nontrivial U := ⟨0, 1, fun h =>
    zero_ne_one (p.scalarRank_zero.symm.trans ((congrArg p.scalarRank h).trans
      p.scalarRank_one))⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra he
  let c : G → E := C.coeff x
  have hne : (C.coeff x).support.Nonempty := by
    by_contra ht
    have hh := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp ht)
    apply he
    rw [← C.sum_coeff x, hh, Finsupp.sum_zero_index]
  have hs : ∑ g ∈ (C.coeff x).support, φ (C.ι (c g) * C.u g) = 0 := by
    rw [← map_sum, ← hx]
    congr 1
    exact C.sum_coeff x
  suffices ∀ T : Finset G, T.Nonempty → (∀ g ∈ T, c g ≠ 0) →
      ∑ g ∈ T, φ (C.ι (c g) * C.u g) ≠ 0 from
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
      exact ((C.isUnit_homogeneous (ht a ha) a).map φ).ne_zero hzero
    have hfg : H.FG := (Subgroup.fg_iff _).mpr ⟨F, rfl, F.finite_toSet⟩
    obtain ⟨χ, hp, hw⟩ := hc H h hfg
    let r (g : G) : H := if hg : g ∈ T then ⟨g * a⁻¹, hm g hg⟩ else 1
    have hr (g : G) (hg : g ∈ T) : (r g).val = g * a⁻¹ := by simp [r, hg]
    let c' (g : G) : E := c g * C.conj g (C.cocycle a⁻¹ a)⁻¹ * C.cocycle g a⁻¹
    have htr (S : Finset G) (hS : S ⊆ T) :
        ∑ g ∈ S, φ (C.ι (c' g) * C.u (r g)) =
          (∑ g ∈ S, φ (C.ι (c g) * C.u g)) * φ ((C.u a)⁻¹ : Rˣ).val := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun g hg => by
        rw [hr g (hS hg), ← map_mul, C.mul_u_inv]
    have hx' := LaurentEvaluation.sum_monomial C φ χ r c' T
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
    have hz' : ∑ g ∈ S, φ (C.ι (c' g) * C.u (r g)) = 0 := by
      unfold S
      rw [Finset.sum_filter]
      exact congrFun hh 0
    rw [htr S hs'.1] at hz'
    have hmul := congrArg (· * φ (C.u a)) hz'
    rwa [mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one, zero_mul] at hmul

end CrossedProduct

end B0205
