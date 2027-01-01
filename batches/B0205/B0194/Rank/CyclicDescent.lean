module

public import B0194.Rank.LaurentExpansion
public import B0194.Rank.IntegralClosureRank

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  {φ : MonoidAlgebra E G →+* U} {S : Set G} {a : Weight} {x : U}

theorem RationalExpression.scalar [Nontrivial U] {g : G} {k : Bool}
    (h : RationalExpression φ k g S a x) (hs : S ⊆ (⊥ : Subgroup G)) (hg : g = 1) :
    ∃ t : E, x = φ (single 1 t) := by
  induction h with
  | monomial t => exact ⟨t.2.val, by simp [homogeneousUnit, hg]⟩
  | @inverse S T c w g x y z _ hxy hyx _ ih ij =>
    obtain ⟨s, rfl⟩ := ih (fun _ ht => hs (.inl ht)) rfl
    obtain ⟨t, rfl⟩ := ij (fun _ ht => hs (.inr ht)) hg
    have hn : s ≠ 0 := by
      intro he
      simp [he] at hxy
    have hi : φ (single 1 s) * φ (single 1 s⁻¹) = 1 := by
      rw [← map_mul, single_mul_single, mul_inv_cancel₀ hn, one_mul,
        ← MonoidAlgebra.one_def, map_one]
    have he : y = φ (single 1 s⁻¹) := by rw [← one_mul (φ _), ← hyx, mul_assoc, hi, mul_one]
    exact ⟨s⁻¹ * t, by rw [he, ← map_mul, single_mul_single, one_mul]⟩
  | term _ ih => exact ih (fun _ ht => hs (Set.mem_insert_of_mem _ ht)) hg
  | add _ ey ih ij =>
    obtain ⟨s, rfl⟩ := ih (fun _ ht => hs (.inl ht)) hg
    obtain ⟨t, rfl⟩ := ij (fun _ ht => hs (.inr ht)) (hs (.inr (ey.head_mem rfl)))
    exact ⟨s + t, by rw [single_add, map_add]⟩

variable (p : SylvesterRank U)
  (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
  (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
  {r : SylvesterRank (MonoidAlgebra E G)}
  (hr : ∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = p.rank (A.map φ))
  (hc : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
    ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ CyclicInvariant r χ)

include hz hu hr hc in
theorem RationalExpression.isUnit_of_lower (h : RationalExpression φ true 1 S a x)
    (hi : ∀ b y, Weight.degree b < Weight.degree a → RationalSum φ b y → y ≠ 0 → IsUnit y)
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
    exact (isUnit_iff_exists.mpr ⟨single (1 : G) t⁻¹,
      by rw [single_mul_single, mul_inv_cancel₀ ht, one_mul, ← MonoidAlgebra.one_def],
      by rw [single_mul_single, inv_mul_cancel₀ ht, one_mul, ← MonoidAlgebra.one_def]⟩).map φ
  have hfg : H.FG := (Subgroup.fg_iff _).mpr ⟨S, rfl, h.finite⟩
  obtain ⟨χ, hp, hw⟩ := hc H he hfg
  let f := fun t : G => if ht : t ∈ H then (χ ⟨t, ht⟩).toAdd else 0
  have hf (t : H) : f t = (χ t).toAdd := by simp [f, t.property]
  obtain ⟨X, lx, hx⟩ := h.expansion p hz hu hr hw f hf hi Subgroup.subset_closure H.one_mem le_rfl
  by_contra hnu
  obtain ⟨d, hd, hu', _⟩ := lx.exists_nonunit_coefficient p hz hu hr hw hn hnu
  rcases hx d with hl | ⟨hd', _, hs⟩
  · have hh : LowerSum φ a (X d) := hl
    obtain ⟨b, hb, hz' | hh⟩ := hh
    · exact hd hz'.1
    exact hu' (hi b _ (Weight.degree_lt hb) hh hd)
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
theorem RationalSum.isUnit (h : RationalSum φ a x) (hn : x ≠ 0) : IsUnit x := by
  suffices ∀ o : Ordinal.{0}, ∀ b y, Weight.degree b = o → RationalSum φ b y →
      y ≠ 0 → IsUnit y from this _ a x rfl h hn
  intro o
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    rintro b y rfl ⟨g, S, he⟩ hy
    obtain ⟨T, ht⟩ := he.normalize
    have hv : IsUnit (homogeneousUnit φ (g⁻¹, 1)) := Group.isUnit _ |>.map _
    have hw := ht.isUnit_of_lower p hz hu hr hc (fun c z hc' => ih _ hc' c z rfl)
      (fun he => hy (hv.mul_left_eq_zero.mp he))
    have hi : IsUnit (homogeneousUnit φ (g, 1)) := Group.isUnit _ |>.map _
    have hm := hw.mul hi
    rwa [mul_assoc, ← map_mul, show (g⁻¹, (1 : Eˣ)) * (g, 1) = 1 by ext <;> simp,
      map_one, mul_one] at hm

include hz hu hr hc in
theorem isUnit_of_cyclicInvariant (hx : x ∈ divisionClosure φ.range) (hn : x ≠ 0) :
    IsUnit x := by
  obtain ⟨_, h⟩ := exists_rationalSum_of_mem_divisionClosure φ hx hn
  exact h.isUnit p hz hu hr hc hn

end B0194
