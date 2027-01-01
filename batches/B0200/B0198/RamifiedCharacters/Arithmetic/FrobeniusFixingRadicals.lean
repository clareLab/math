module

public import B0198.RamifiedCharacters.Arithmetic.AbsoluteFrobenius
public import B0198.RamifiedCharacters.Arithmetic.RadicalPeriod
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField

theorem frobenius_fixing_radicals : Statements.FrobeniusFixingRadicals := by
  intro F L _ _ _ _ _ p P odd prime lies u hu y first step
  obtain ⟨φ, act⟩ := absolute_frobenius F L p P prime lies
  obtain ⟨τ, ht, prim⟩ := primitive_radical prime lies hu
  rw [Ideal.mem_of_liesOver P p.asIdeal, map_ofNat] at odd
  let q := Nat.card (𝓞 F ⧸ p.asIdeal)
  let C (n : ℕ) := (MulAction.stabilizer Gal(L/F) (y n) : Set Gal(L/F)) ∩
    ⋂ x : 𝓞 L, {g : Gal(L/F) | g • x - x ^ q ∈ P}
  have cl (n) : IsClosed (C n) :=
    (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (y n))).inter
      (isClosed_iInter fun x => frobenius_closed P q x)
  have dec : Antitone C := by
    apply antitone_nat_of_succ_le
    intro n g h
    refine ⟨MulAction.mem_stabilizer_iff.mpr ?_, h.2⟩
    have e : g (y (n + 1)) = y (n + 1) := MulAction.mem_stabilizer_iff.mp h.1
    change g (y n) = y n
    rw [← step, map_pow, e]
  have hy (n : ℕ) : y n ^ (2 ^ n) = algebraMap F L u.val := by
    induction n with
    | zero => simpa using first
    | succ n ih => rw [pow_succ', pow_mul, step, ih]
  have ne (n) : (C n).Nonempty := by
    have h := radical_image (hy n) φ
    obtain ⟨k, _, hk⟩ := (prim n _ h).eq_pow_of_pow_eq_one (radical_quotient h (hy n))
    refine ⟨τ ^ k * φ, MulAction.mem_stabilizer_iff.mpr ?_, Set.mem_iInter.mpr fun x => ?_⟩
    · change (τ ^ k) (φ (y n)) = y n
      rw [inertia_power prime odd ht h, hk, div_mul_cancel₀ _ (radical_ne_zero h)]
    · have a := (P.inertia Gal(L/F)).pow_mem ht k
      change (τ ^ k * φ) • x - x ^ q ∈ P
      rw [mul_smul, ← sub_add_sub_cancel _ (φ • x)]
      exact P.add_mem (a (φ • x)) (act x)
  obtain ⟨g, h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C (fun i j => ⟨max i j, dec (le_max_left _ _), dec (le_max_right _ _)⟩)
    ne (fun i => (cl i).isCompact) cl
  exact ⟨g, fun x => Set.mem_iInter.mp (Set.mem_iInter.mp h 0).2 x,
    fun n => MulAction.mem_stabilizer_iff.mp (Set.mem_iInter.mp h n).1⟩

end B0198.RamifiedCharacters
