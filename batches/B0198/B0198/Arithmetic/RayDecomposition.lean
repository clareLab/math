module

public import B0198.Arithmetic.RaySectors

public section

namespace B0198.Arithmetic

open NumberField NumberField.Units
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {m J L : IntegralIdeal K}
variable {w : 𝓞 K} {Y : ℝ}

theorem raySector_unique (hj : IsCoprime J.val m.val) (hl : IsCoprime L.val m.val)
    (hw : (J * L).val = Ideal.span {w}) (u v : UnitResidue m) {x : 𝓞 K}
    (hu : x ∈ raySector L w Y u) (hv : x ∈ raySector L w Y v) : u = v := by
  have hn : w ≠ 0 := fun h =>
    nonZeroDivisors.coe_ne_zero (J * L) (hw.trans (Ideal.span_singleton_eq_bot.mpr h))
  have hc : IsCoprime (Ideal.span {w}) m.val := hw ▸
    (show IsCoprime (J * L).val m.val from hj.mul_left hl)
  have ha : w ∈ L.val := by
    rw [← Ideal.dvd_span_singleton, ← hw, Submonoid.coe_mul]
    exact dvd_mul_left _ _
  apply rayData_unique hn hc
  exact ((mem_raySector hl ha u x).mp hu).2.2.2.symm.trans
    ((mem_raySector hl ha v x).mp hv).2.2.2

noncomputable def raySectorEquiv (hj : IsCoprime J.val m.val) (hl : IsCoprime L.val m.val)
    (hw : (J * L).val = Ideal.span {w}) (hy : 0 ≤ Y) :
    (Σ u : UnitResidue m, ↥(raySector L w Y u)) ≃ coneGenerators m J L Y := by
  let f (z : Σ u : UnitResidue m, ↥(raySector L w Y u)) : coneGenerators m J L Y :=
    ⟨z.2.val, (mem_coneGenerators_iff hj hl hw hy _).mpr ⟨z.1, z.2.property⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨u, x, hx⟩ ⟨v, y, hy'⟩ h
    have he : x = y := congrArg (fun z : coneGenerators m J L Y => z.val) h
    subst y
    have := raySector_unique hj hl hw u v hx hy'
    subst v
    rfl
  · rintro ⟨x, hx⟩
    obtain ⟨u, hu⟩ := (mem_coneGenerators_iff hj hl hw hy x).mp hx
    exact ⟨⟨u, x, hu⟩, rfl⟩

theorem rayCount_eq_sum [Fintype (UnitResidue m)] (hj : IsCoprime J.val m.val)
    (hl : IsCoprime L.val m.val) (hw : (J * L).val = Ideal.span {w}) (hy : 0 ≤ Y) :
    rayCount m J (fun _ => True) Y * torsionOrder K =
      ∑ u : UnitResidue m, (Nat.card (raySector L w Y u) : ℝ) := by
  have hL : ClassGroup.mk0 J * ClassGroup.mk0 L = 1 := by
    rw [← map_mul]
    exact (ClassGroup.mk0_eq_one_iff (J * L).property).mpr ⟨w, hw⟩
  let e := (generatorEquiv hL m Y).trans (raySectorEquiv hj hl hw hy).symm
  have h : ∀ u : UnitResidue m, Finite (raySector L w Y u) := fun u =>
    Finite.of_injective (fun x => e.symm ⟨u, x⟩)
      (fun x y he => by simpa using e.symm.injective he)
  have he := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ↥(rayIdealSublevel m J Y)),
    Fintype.card_coe, Nat.card_sigma] at he
  rw [← Nat.cast_sum, ← he, Nat.cast_mul]
  have hr : rayCount m J (fun _ => True) Y = ((rayIdealSublevel m J Y).card : ℝ) := by
    unfold rayCount rayIdealSublevel
    congr 2
    ext
    simp
  rw [hr, torsionOrder]

end B0198.Arithmetic
