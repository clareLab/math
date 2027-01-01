module

public import B0198.RamifiedCharacters.Arithmetic.InertiaPairing
public import B0198.RamifiedCharacters.Arithmetic.RadicalQuotient
public import B0198.RamifiedCharacters.Algebra.QuotientAction
import B0198.Arithmetic.Valuations
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField WithZero
open scoped Pointwise

theorem decomposition_cup : Statements.DecompositionCup := by
  classical
  intro F L _ _ _ _ _ p P odd prime lies D q x y hx mx hy M N _ _ _ _ _ _ um un B inv
    c d cc cd hc hd
  obtain ⟨v, hv⟩ := p.valuation_exists_uniformizer F
  have nv : v ≠ 0 := by
    intro h
    rw [h, map_zero] at hv
    exact exp_ne_zero hv.symm
  let u := Units.mk0 v nv
  have hu : ord p u = 1 := by
    have e := ord_valuation p u
    change p.valuation F v = _ at e
    rwa [hv, exp_inj, neg_inj, eq_comm] at e
  have ou : ¬ (2 : ℤ) ∣ ord p u := by rw [hu]; norm_num
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  choose f hf using fun z : L => IsAlgClosed.exists_pow_nat_eq z zero_lt_two
  let r : ℕ → L := Nat.rec (algebraMap F L u.val) (fun _ z => f z)
  have step (n : ℕ) : r (n + 1) ^ 2 = r n := hf _
  obtain ⟨K, normal, mem, cl, ho, zd, t, s, ht, moved, act, _, it, ip, fac, rel⟩ :=
    inertia_radical_quotient F L p P odd prime lies u ou r rfl step
  have mt : ∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ t.val z ≠ z :=
    ⟨u.val, r 1, step 0, moved⟩
  have : CompactSpace D := isCompact_iff_compactSpace.mp
    (decomposition_closed (F := F) P).isCompact
  have oq : Odd q := by
    rw [Ideal.mem_of_liesOver P p.asIdeal, map_ofNat] at odd
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
    apply Nat.not_even_iff_odd.mp
    intro ev
    have e := frobenius_root prime odd y.val q hy
      (n := 1) (ζ := -1) (by norm_num)
    rw [map_neg, map_one, ev.neg_one_pow] at e
    norm_num at e
  have eq := inertia_pairing odd prime lies x y t s hx ht mx mt
    (frobenius_difference y s hy act) um un B c d cc cd hc hd ((q - 1) / 2)
  rw [eq]
  apply quotient_cup K cl ho zd t s ((q - 1) / 2)
    (fun g hg => um g ((mem g).mp hg).1) (fun g hg => un g ((mem g).mp hg).1)
    (um t ht) (un t ht) B inv c d cc cd hc hd it ip fac
  have e : 2 * ((q - 1) / 2) + 1 = q := by obtain ⟨n, hn⟩ := oq; omega
  rw [e]
  exact rel

end B0198.RamifiedCharacters
