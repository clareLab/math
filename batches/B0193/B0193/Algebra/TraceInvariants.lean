module

public import B0193.Statements.Main

public section

namespace B0193

open Submodule

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem scalar_eq_on_kernel {u v q : R} (h : u ∣ v - q) (x : M) (hx : u • x = 0) :
    v • x = q • x := by
  obtain ⟨r, hr⟩ := h
  rw [← sub_eq_zero, ← sub_smul, hr, mul_comm, mul_smul, hx, smul_zero]

theorem mem_scalar_image {s : R} {L : Submodule R M} {x : M} :
    x ∈ Ideal.span {s} • L ↔ ∃ z ∈ L, s • z = x := by
  rw [ideal_span_singleton_smul, mem_smul_pointwise_iff_exists]

theorem trace_invariants : Statements.TraceInvariants := by
  intro R M _ _ _ _ u v q hu hv hq A E
  let L := Ideal.span {u * v} • (⊤ : Submodule R M)
  let D := scalarKernel M u ⊔ scalarKernel M v
  let W := Ring.jacobson R • (⊤ : Submodule R M)
  have he (r s : R) (hrs : r * s = u * v) (x : M) (hx : r • L.mkQ x = 0) :
      ∃ z : M, x - s • z ∈ scalarKernel M r := by
    rw [← map_smul] at hx
    have hm := (Submodule.Quotient.mk_eq_zero L).mp hx
    unfold L at hm
    rw [ideal_span_singleton_smul, mem_smul_pointwise_iff_exists] at hm
    obtain ⟨z, _, hz⟩ := hm
    refine ⟨z, ?_⟩
    change r • (x - s • z) = 0
    rw [smul_sub, ← mul_smul, hrs, hz, sub_self]
  have h₁ : E → D = ⊤ := by
    intro ht
    apply top_unique
    apply le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (le_refl (Ring.jacobson R))
    intro x _
    have hx : v • L.mkQ x ∈ Ideal.span {v} • (⊤ : Submodule R A) :=
      smul_mem_smul (Ideal.mem_span_singleton_self _) mem_top
    rw [ht, mem_scalar_image] at hx
    obtain ⟨a, ha, ha'⟩ := hx
    obtain ⟨y, rfl⟩ := L.mkQ_surjective a
    change u • L.mkQ y = 0 at ha
    rw [← scalar_eq_on_kernel hq _ ha] at ha'
    obtain ⟨z, hz⟩ := he u v rfl y ha
    obtain ⟨w, hw⟩ := he v u (mul_comm _ _) (x - y) (by
      rw [map_sub, smul_sub, ha', sub_self])
    have hd : (y - v • z) + (x - y - u • w) ∈ D := add_mem (mem_sup_left hz) (mem_sup_right hw)
    have hm : v • z + u • w ∈ W := add_mem (smul_mem_smul hv mem_top)
      (smul_mem_smul hu mem_top)
    exact mem_sup.mpr ⟨_, hd, _, hm, by abel⟩
  have h₂ : D = ⊤ → E := by
    intro ht
    apply le_antisymm
    · intro a ha
      rw [mem_scalar_image] at ha ⊢
      obtain ⟨x, _, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := L.mkQ_surjective x
      obtain ⟨z, hz, w, hw, rfl⟩ := mem_sup.mp (show y ∈ D by rw [ht]; exact mem_top)
      change u • z = 0 at hz
      change v • w = 0 at hw
      have hk : u • L.mkQ z = 0 := by rw [← map_smul, hz, map_zero]
      refine ⟨L.mkQ z, hk, ?_⟩
      rw [← scalar_eq_on_kernel hq _ hk, map_add, smul_add, ← map_smul L.mkQ v w, hw,
        map_zero, add_zero]
    · intro a ha
      rw [mem_scalar_image] at ha ⊢
      obtain ⟨x, hx, rfl⟩ := ha
      exact ⟨x, mem_top, scalar_eq_on_kernel hq x hx⟩
  refine ⟨⟨h₁, h₂⟩, fun h x => ?_⟩
  obtain ⟨z, hz, w, hw, rfl⟩ := mem_sup.mp (show x ∈ D by rw [h₁ h]; exact mem_top)
  change u • z = 0 at hz
  change v • w = 0 at hw
  rw [smul_add, mul_smul, mul_smul, smul_comm u v z, hz, hw, smul_zero, smul_zero, add_zero]

end B0193
