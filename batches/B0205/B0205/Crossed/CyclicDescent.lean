module

public import B0205.Crossed.LaurentWeight

@[expose] public noncomputable section

namespace B0205

open B0194 (Weight laurentMonomial divisionClosure SylvesterRank Mat)
open Multiset (mem_add)

variable {E : Type*} {G : Type*} {R : Type*} {U : Type*} [DivisionRing E] [Group G] [Ring R]
  [Ring U]

namespace CrossedProduct

variable {C : CrossedProduct E G R} {φ : R →+* U} {H : Subgroup G} {χ : H →* Multiplicative ℤ}
  {k : Bool} {g : G} {S : Set G} {a : Weight} {x : U} {o : Ordinal.{0}}

section Expansion

variable (p : SylvesterRank U)
  (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
  (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
  {r : SylvesterRank R}
  (hr : ∀ m n (A : Mat R m n), r.rank A = p.rank (A.map φ))
  (hc : C.CyclicInvariant r χ)

include hz hu hr hc in
theorem RationalExpression.expansion
    (f : G → ℤ) (hf : ∀ t : H, f t = (χ t).toAdd)
    (hi : ∀ b y, B0194.Weight.degree b < o → C.RationalSum φ b y → y ≠ 0 → IsUnit y)
    (he : C.RationalExpression φ k g S a x)
    (hs : S ⊆ H) (hg : g ∈ H) (ha : B0194.Weight.degree a ≤ o) :
    ∃ X, C.LaurentEvaluation φ χ x X ∧ C.CoefficientBound φ f k g S a x X := by
  have hf1 : f 1 = 0 := by simpa using hf 1
  induction he with
  | monomial t =>
    refine ⟨_, ?_, CoefficientBound.monomial t⟩
    obtain ⟨b, _, hb⟩ := C.exists_eq_degree t
    rw [show f (C.degree t) = (χ ⟨C.degree t, hg⟩).toAdd from hf ⟨C.degree t, hg⟩,
      homogeneousValue_apply, hb]
    exact .monomial ⟨C.degree t, hg⟩ b
  | @inverse S T c w g x y z ex hxy hyx ez ih ij =>
    have hlt : B0194.Weight.degree c < o :=
      lt_of_lt_of_le (B0194.Weight.lt_degree_of_mem (mem_add.mpr (.inl (by simp)))) ha
    have hw : B0194.Weight.degree w ≤ o := by
      rw [add_comm] at ha
      exact (B0194.Weight.lt_degree_add _ (by simp)).le.trans ha
    obtain ⟨X, lx, hx⟩ := ih (fun _ ht => hs (.inl ht)) H.one_mem hlt.le
    obtain ⟨Z, lz, hz'⟩ := ij (fun _ ht => hs (.inr ht)) hg hw
    have hn : X ≠ 0 := by
      intro h
      have hh := (lx.rank p hz hu hr hc).1 h
      rw [hh, zero_mul] at hxy
      exact zero_ne_one (p.scalarRank_zero.symm.trans ((congrArg p.scalarRank hxy).trans
        p.scalarRank_one))
    refine hx.inverse hf1 ⟨_, _, ex⟩ hxy hyx lx hn ?_ hz' ⟨_, _, ez⟩ lz
    rintro d ⟨b, hb, hh | hh⟩ hd
    · exact (hd hh.1).elim
    exact hi b _ ((B0194.Weight.degree_lt hb).trans hlt) hh hd
  | term _ ih =>
    obtain ⟨X, lx, hx⟩ := ih (fun _ ht => hs (Set.mem_insert_of_mem _ ht)) hg
      ((B0194.Weight.lt_degree_singleton _).le.trans ha)
    exact ⟨X, lx, hx.term⟩
  | @add S T a b g h x y ex ey ih ij =>
    have ht : T ⊆ H := fun _ h => hs (.inr h)
    obtain ⟨X, lx, hx⟩ := ih (fun _ h => hs (.inl h)) hg
      ((B0194.Weight.lt_degree_add _ (ey.nonempty rfl)).le.trans ha)
    rw [add_comm] at ha
    obtain ⟨Y, ly, hy⟩ := ij ht (ht (ey.head_mem rfl))
      ((B0194.Weight.lt_degree_add _ (ex.nonempty rfl)).le.trans ha)
    exact ⟨_, lx.add ly, hx.add hy ⟨_, _, ex⟩ ⟨_, _, ey⟩⟩

end Expansion

theorem RationalExpression.scalar [Nontrivial U] {g : G} {k : Bool}
    (h : C.RationalExpression φ k g S a x) (hs : S ⊆ (⊥ : Subgroup G)) (hg : g = 1) :
    ∃ t : E, x = φ (C.ι t) := by
  induction h with
  | monomial t =>
    obtain ⟨b, _, hb⟩ := C.exists_eq_degree t
    exact ⟨b, by rw [homogeneousValue_apply, hb, hg, C.u_one, Units.val_one, mul_one]⟩
  | @inverse S T c w g x y z _ hxy hyx _ ih ij =>
    obtain ⟨s, rfl⟩ := ih (fun _ ht => hs (.inl ht)) rfl
    obtain ⟨t, rfl⟩ := ij (fun _ ht => hs (.inr ht)) hg
    have hn : s ≠ 0 := by
      intro he
      simp [he] at hxy
    have hi : φ (C.ι s) * φ (C.ι s⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hn, map_one, map_one]
    have he : y = φ (C.ι s⁻¹) := by rw [← one_mul (φ _), ← hyx, mul_assoc, hi, mul_one]
    exact ⟨s⁻¹ * t, by rw [he, map_mul C.ι, map_mul φ]⟩
  | term _ ih => exact ih (fun _ ht => hs (Set.mem_insert_of_mem _ ht)) hg
  | add _ ey ih ij =>
    obtain ⟨s, rfl⟩ := ih (fun _ ht => hs (.inl ht)) hg
    obtain ⟨t, rfl⟩ := ij (fun _ ht => hs (.inr ht)) (hs (.inr (ey.head_mem rfl)))
    exact ⟨s + t, by rw [map_add, map_add]⟩

section Descent

variable (p : SylvesterRank U)
  (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
  (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
  {r : SylvesterRank R}
  (hr : ∀ m n (A : Mat R m n), r.rank A = p.rank (A.map φ))
  (hc : C.LocallyCyclicInvariant r)

include hz hu hr hc in
theorem RationalExpression.isUnit_of_lower (h : C.RationalExpression φ true 1 S a x)
    (hi : ∀ b y, B0194.Weight.degree b < B0194.Weight.degree a → C.RationalSum φ b y →
      y ≠ 0 → IsUnit y)
    (hn : x ≠ 0) : IsUnit x := by
  classical
  let H := Subgroup.closure S
  by_cases he : H = ⊥
  · have : Nontrivial U := ⟨x, 0, hn⟩
    have hs : S ⊆ (⊥ : Subgroup G) := fun _ ht => he.le (Subgroup.subset_closure ht)
    obtain ⟨t, rfl⟩ := h.scalar hs rfl
    have ht : t ≠ 0 := by
      intro ht
      simp [ht] at hn
    exact ((Ne.isUnit ht).map C.ι).map φ
  have hfg : H.FG := (Subgroup.fg_iff _).mpr ⟨S, rfl, h.finite⟩
  obtain ⟨χ, hp, hw⟩ := hc H he hfg
  let f := fun t : G => if ht : t ∈ H then (χ ⟨t, ht⟩).toAdd else 0
  have hf (t : H) : f t = (χ t).toAdd := by simp [f, t.property]
  obtain ⟨X, lx, hx⟩ := h.expansion p hz hu hr hw f hf hi Subgroup.subset_closure H.one_mem
    le_rfl
  by_contra hnu
  obtain ⟨d, hd, hu', _⟩ := lx.exists_nonunit_coefficient p hz hu hr hw hn hnu
  rcases hx d with hl | ⟨hd', _, hs⟩
  · have hh : C.LowerSum φ a (X d) := hl
    obtain ⟨b, hb, hz' | hh⟩ := hh
    · exact hd hz'.1
    exact hu' (hi b _ (B0194.Weight.degree_lt hb) hh hd)
  have hf1 : f 1 = 0 := by simpa using hf 1
  have hl : H ≤ χ.ker.map H.subtype := by
    unfold H
    rw [Subgroup.closure_le]
    intro t ht
    let u : H := ⟨t, Subgroup.subset_closure ht⟩
    exact ⟨u, Multiplicative.toAdd.injective
      ((hf u).symm.trans (hs (hd'.symm.trans hf1) t ht)), rfl⟩
  obtain ⟨t, ht⟩ := hp (Multiplicative.ofAdd 1)
  obtain ⟨u, hu', he'⟩ := hl t.property
  have hh : χ t = 1 := (show u = t from Subtype.ext he') ▸ (show χ u = 1 from hu')
  rw [ht] at hh
  exact one_ne_zero (show (1 : ℤ) = 0 from congrArg Multiplicative.toAdd hh)

include hz hu hr hc in
theorem RationalSum.isUnit (h : C.RationalSum φ a x) (hn : x ≠ 0) : IsUnit x := by
  suffices ∀ o : Ordinal.{0}, ∀ b y, B0194.Weight.degree b = o → C.RationalSum φ b y →
      y ≠ 0 → IsUnit y from this _ a x rfl h hn
  intro o
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    rintro b y rfl ⟨g, S, he⟩ hy
    obtain ⟨T, ht⟩ := he.normalize
    have hv : IsUnit (C.homogeneousValue φ (C.unitOfDegree g)⁻¹) := (Group.isUnit _).map _
    have hw := ht.isUnit_of_lower p hz hu hr hc (fun c z hc' => ih _ hc' c z rfl)
      (fun he => hy (hv.mul_left_eq_zero.mp he))
    have hi : IsUnit (C.homogeneousValue φ (C.unitOfDegree g)) := (Group.isUnit _).map _
    have hm := hw.mul hi
    rwa [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at hm

include hz hu hr hc in
theorem isUnit_of_locallyCyclicInvariant (hx : x ∈ divisionClosure φ.range) (hn : x ≠ 0) :
    IsUnit x := by
  obtain ⟨_, h⟩ := C.exists_rationalSum_of_mem_divisionClosure φ hx hn
  exact h.isUnit p hz hu hr hc hn

end Descent

end CrossedProduct

end B0205
