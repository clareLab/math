module

public import B0198.RamifiedCharacters.Arithmetic.RadicalPeriod
import B0198.RamifiedCharacters.Algebra.ProcyclicLifting
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField

theorem inertia_on_radicals : Statements.InertiaOnRadicals := by
  intro F L _ _ _ _ _ p P odd prime lies u hu
  obtain ⟨τ, ht, prim⟩ := primitive_radical prime lies hu
  rw [Ideal.mem_of_liesOver P p.asIdeal, map_ofNat] at odd
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have per (n : ℕ) (y : L) (hy : y ^ (2 ^ n) = algebraMap F L u.val) (k : ℕ) :
      (τ ^ k) y = y ↔ 2 ^ n ∣ k := by
    rw [inertia_power prime odd ht hy, ← (prim n y hy).pow_eq_one_iff_dvd k]
    exact ⟨fun h => mul_right_cancel₀ (radical_ne_zero hy) (h.trans (one_mul y).symm),
      fun h => by rw [h, one_mul]⟩
  refine ⟨τ, ht, ?_, per, ?_⟩
  · intro n
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F L u.val)
      (by positivity : 0 < 2 ^ n)
    exact ⟨_, stabilizer_isOpen_of_isIntegral (K := F) y, Subgroup.one_mem _,
      fun k h => (per n y hy k).mp (MulAction.mem_stabilizer_iff.mp h)⟩
  intro g hg
  let C (n : ℕ) := (procyclicSubgroup τ : Set Gal(L/F)) ∩
    ⋂ y : L, ⋂ (_ : y ^ (2 ^ n) = algebraMap F L u.val),
      {t : Gal(L/F) | t y = g y}
  have closed (n : ℕ) : IsClosed (C n) := by
    refine IsClosed.inter (by rw [procyclic_closure]; exact isClosed_closure)
      (isClosed_iInter fun y => isClosed_iInter fun _ => ?_)
    have e : {t : Gal(L/F) | t y = g y} =
        (fun t => g⁻¹ * t) ⁻¹' (MulAction.stabilizer Gal(L/F) y : Set Gal(L/F)) := by
      ext t
      change t y = g y ↔ g⁻¹ * t ∈ MulAction.stabilizer Gal(L/F) y
      rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
      rfl
    rw [e]
    exact (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral y)).preimage
      (continuous_const.mul continuous_id)
  have dec : Antitone C := by
    apply antitone_nat_of_succ_le
    intro n t h
    refine ⟨h.1, Set.mem_iInter₂.mpr fun y hy => ?_⟩
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y zero_lt_two
    have e : z ^ (2 ^ (n + 1)) = algebraMap F L u.val := by
      rw [pow_succ', pow_mul, hz, hy]
    have eq : t z = g z := Set.mem_iInter₂.mp h.2 z e
    change t y = g y
    rw [← hz, map_pow, map_pow, eq]
  have ne (n : ℕ) : (C n).Nonempty := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F L u.val)
      (by positivity : 0 < 2 ^ n)
    obtain ⟨k, _, hk⟩ := (prim n y hy).eq_pow_of_pow_eq_one
      (radical_quotient hy (radical_image hy g))
    have val : (τ ^ k) y = g y := by
      rw [inertia_power prime odd ht hy, hk, div_mul_cancel₀ _ (radical_ne_zero hy)]
    refine ⟨τ ^ k, ?_, Set.mem_iInter₂.mpr fun z hz => ?_⟩
    · rw [procyclic_closure]
      exact subset_closure ⟨k, rfl⟩
    have h := radical_quotient hy hz
    have e := (inertia_root prime odd ((P.inertia Gal(L/F)).pow_mem ht k) h).trans
      (inertia_root prime odd hg h).symm
    rw [map_div₀, map_div₀, val] at e
    exact (div_left_inj₀ ((map_ne_zero _).mpr (radical_ne_zero hy))).mp e
  obtain ⟨t, h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C (fun i j => ⟨max i j, dec (le_max_left _ _), dec (le_max_right _ _)⟩)
    ne (fun i => (closed i).isCompact) closed
  exact ⟨t, (Set.mem_iInter.mp h 0).1, fun n =>
    Set.mem_iInter₂.mp (Set.mem_iInter.mp h n).2⟩

end B0198.RamifiedCharacters
