module

public import B0193.Algebra.CyclotomicImage
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Ring.GeomSum

public section

namespace B0193

theorem cyclotomic_rank : Statements.CyclotomicRank := by
  intro p m hp
  induction m with
  | zero =>
    intro R M _ _ _ _ _ _ _ h U _
    rw [pow_zero]
    refine ⟨Nat.zero_le _, fun hi => ?_⟩
    have : Infinite M := Infinite.of_surjective _
      (Submodule.mkQ_surjective (Ideal.span {h - 1} • U))
    exact positive_rank p
  | succ m ih =>
    intro R M _ _ _ _ _ _ _ h U hq
    let Z := PadicInt p
    let v := cyclotomicValue p m h
    let N := Ideal.span {v} • U
    have : Module.Finite Z N :=
      Module.Finite.of_injective (N.subtype.restrictScalars Z) N.subtype_injective
    have : Module.Finite Z (M ⧸ N) :=
      Module.Finite.of_surjective (N.mkQ.restrictScalars Z) N.mkQ_surjective
    have : Infinite (M ⧸ N) := hq m (Nat.lt_succ_self _)
    have hkill (y : M ⧸ N) : v • y = 0 := by
      obtain ⟨x, rfl⟩ := N.mkQ_surjective y
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero N).mpr
        (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self v) Submodule.mem_top)
    have hprim : p ^ m * (p - 1) ≤ Module.finrank Z (M ⧸ N) :=
      primitive_rank p m h hkill
    have htotal : p ^ m * (p - 1) + Module.finrank Z N ≤ Module.finrank Z M := by
      have hh := Module.finrank_quotient_add_finrank_le (N.restrictScalars Z)
      rw [(Submodule.Quotient.restrictScalarsEquiv Z N).finrank_eq] at hh
      exact (Nat.add_le_add_right hprim _).trans hh
    have hlow := ih R N h (fun j hj => infinite_cokernel_on_image p v _
      (cyclotomic_congruent p m (cyclotomic_dvd p h hj)) (hq j (by omega)))
    have he : p ^ m * (p - 1) + p ^ m = p ^ (m + 1) := by
      rw [← mul_add_one, Nat.sub_add_cancel (show 1 ≤ p from hp.out.pos), pow_succ]
    constructor
    · have h₁ := hlow.1
      change p ^ m - 1 ≤ Module.finrank Z N at h₁
      change _ ≤ Module.finrank Z M
      omega
    · intro hi
      have hl := hlow.2 (infinite_cokernel_on_image p v _
        (cyclotomic_congruent p m (sub_one_dvd_pow_sub_one h _)) hi)
      rw [← he]
      exact (Nat.add_le_add_left hl _).trans htotal

end B0193
