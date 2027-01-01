module

public import B0198.RamifiedCharacters.Arithmetic.RadicalKernel
public import B0198.RamifiedCharacters.Algebra.ProcyclicQuotient
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  {p : PrimeIdeal F} {P : Ideal (𝓞 L)} {u : Fˣ}

local notation "D" => MulAction.stabilizer Gal(L/F) P

theorem radical_product (odd : (2 : 𝓞 F) ∉ p.asIdeal) (prime : P.IsPrime)
    (lies : P.LiesOver p.asIdeal) (x y : D) (hx : x ∈ P.inertia D)
    (act : ∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P)
    (gen : ∀ g ∈ P.inertia Gal(L/F), ∃ t ∈ procyclicSubgroup x.val,
      ∀ n : ℕ, ∀ z : L, z ^ (2 ^ n) = algebraMap F L u.val → t z = g z)
    (r : ℕ → L) (hr : ∀ n, r n ^ (2 ^ n) = algebraMap F L u.val)
    (fix : ∀ n, y.val (r n) = r n) :
    let N := radicalKernel P u
    let π := QuotientGroup.mk' N
    Function.Bijective (fun z : procyclicSubgroup (π x) × procyclicSubgroup (π y) =>
      (z.1 : D ⧸ N) * (z.2 : D ⧸ N)) := by
  intro N π
  have : CompactSpace D := isCompact_iff_compactSpace.mp
    (decomposition_closed (F := F) P).isCompact
  have : IsClosed (N : Set D) := radicalKernel_closed P u
  have xi : procyclicSubgroup x ≤ P.inertia D :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr hx) (inertia_closed P)
  have lift (z : D) (g : Gal(L/F)) (h : g ∈ procyclicSubgroup z.val) :
      ∃ a ∈ procyclicSubgroup z, a.val = g := by
    have e := procyclic_image (D).subtype continuous_subtype_val z
    exact show g ∈ (D).subtype '' (procyclicSubgroup z : Set D) from e.symm ▸ h
  apply procyclic_product π continuous_quotient_mk' (QuotientGroup.mk'_surjective N)
  · intro g
    obtain ⟨s, hs, t, ht, eq⟩ :=
      (decomposition_by_frobenius F L p P prime lies y.val act g.val).mp g.property
    obtain ⟨b, hb, eb⟩ := lift y t ht
    obtain ⟨v, hv, ev⟩ := gen s hs
    obtain ⟨a, ha, ea⟩ := lift x v hv
    let c : D := ⟨s, Ideal.inertia_le_stabilizer _ hs⟩
    have ac : π a = π c := by
      apply QuotientGroup.eq.mpr
      refine ⟨(P.inertia D).mul_mem ((P.inertia D).inv_mem (xi ha)) hs, ?_⟩
      intro n z hz
      change a.val.symm (s z) = z
      rw [a.val.symm_apply_eq, ea, ev n z hz]
    have cb : c * b = g := Subtype.ext (show s * b.val = g.val by rw [eb, eq])
    exact ⟨a, ha, b, hb, by rw [map_mul, ac, ← map_mul, cb]⟩
  intro a ha b hb eq
  have mem : a⁻¹ * b ∈ N := QuotientGroup.eq.mp eq
  have hi : b ∈ P.inertia D :=
    ((P.inertia D).mul_mem_cancel_left ((P.inertia D).inv_mem (xi ha))).mp mem.1
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨hi, fun n z hz => ?_⟩
  let S := (MulAction.stabilizer Gal(L/F) (r n)).comap (D).subtype
  have sy : y ∈ S := MulAction.mem_stabilizer_iff.mpr (fix n)
  have le : procyclicSubgroup y ≤ S := Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.mpr sy) (Subgroup.isClosed_of_isOpen _
      ((stabilizer_isOpen_of_isIntegral (K := F) (r n)).preimage continuous_subtype_val))
  have be : b.val (r n) = r n := MulAction.mem_stabilizer_iff.mp
    (show b.val ∈ MulAction.stabilizer Gal(L/F) (r n) from le hb)
  rw [Ideal.mem_of_liesOver P p.asIdeal, map_ofNat] at odd
  have e := inertia_root prime odd (τ := b.val) hi (radical_quotient (hr n) hz)
  rw [map_div₀, be] at e
  exact (div_left_inj₀ (radical_ne_zero (hr n))).mp e

end B0198.RamifiedCharacters
