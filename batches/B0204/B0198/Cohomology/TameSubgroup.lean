module

public import B0198.Cohomology.TameTwoTorsion

public section

namespace B0198.Cohomology

theorem HasTameQuotient.subgroup {K : Type} [Field K] [CharZero K] (h : HasTameQuotient K) :
    UniqueTwoTorsion (absoluteUnits K) ∧
    ∃ H : Subgroup (absoluteUnits K).G, IsOpen (H : Set (absoluteUnits K).G) ∧ H.index = 2 ∧
      ∀ c : (absoluteUnits K).Two, IsTwoCocycle c → IsBoundary (c + c) → SplitsOver H c := by
  obtain ⟨Q, _, _, _, _, _, _, π, hp, hs, ho, φ, τ, q, hq, eq, coords⟩ := h
  obtain ⟨u, v, huv⟩ := tame_parity coords
  have uv : TameParity φ τ u v := huv
  have ht := tameTwoTorsion K Q π hp hs ho φ τ q hq eq coords u v uv
  let z := negativeUnit K
  let f (g : (absoluteUnits K).G) := u (π g) • z
  have add (g l : (absoluteUnits K).G) : f (g * l) = f g + f l := by
    unfold f
    rw [map_mul]
    exact (uv.smul_mul hq eq coords binaryRoots_double z _ _).1
  have one : f 1 = 0 := by
    have e : u 1 = 0 := by simpa using (uv.2.2 0 0).1
    simp [f, e]
  let H : Subgroup (absoluteUnits K).G := {
    carrier := {g | f g = 0}
    one_mem' := one
    mul_mem' := by
      intro g l hg hl
      change f (g * l) = 0
      rw [add, show f g = 0 from hg, show f l = 0 from hl, zero_add]
    inv_mem' := by
      intro g hg
      have e := add g⁻¹ g
      rw [inv_mul_cancel, one, show f g = 0 from hg, add_zero] at e
      exact e.symm }
  have lc : IsLocallyConstant f := (uv.1.comp_continuous hp).comp (fun n => n • z)
  refine ⟨ht.1, H, lc.isOpen_fiber 0, ?_, ?_⟩
  · obtain ⟨t, et⟩ := hs φ
    have e : u φ = 1 := by simpa using (uv.2.2 0 1).1
    have ft : f t = z := by rw [show f t = u (π t) • z from rfl, et, e, one_smul]
    refine Subgroup.index_eq_two_iff_exists_notMem_and.mpr
      ⟨t, fun ht => negativeUnit_ne_zero (ft.symm.trans ht), fun g => ?_⟩
    rcases binaryRoots_cases (f g) with h | h
    · exact Or.inr h
    left
    change f (g * t) = 0
    rw [add, ft, h]
    exact binaryRoots_double z
  · intro c hc hb
    apply (ht.2.2.2.2 c hc hb).2 H
    intro g hg
    have hm : u (π g) % 2 = u (π g) := by
      refine tame_ext coords (uv.1.comp (fun n => n % 2)) uv.1 (fun a b => ?_) (π g)
      rw [Function.comp_apply, (uv.2.2 a b).1, Nat.mod_mod]
    have hn := Nat.mod_lt (u (π g)) (by decide : 0 < 2)
    rw [hm] at hn
    by_contra he
    have h1 : u (π g) = 1 := by omega
    have h : u (π g) • z = 0 := hg
    rw [h1, one_smul] at h
    exact negativeUnit_ne_zero h

end B0198.Cohomology
