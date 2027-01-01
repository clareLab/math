module

public import B0198.RamifiedCharacters.Arithmetic.CompletionOrderTest
public import B0198.RamifiedCharacters.Arithmetic.DecompositionImage
public import B0198.RamifiedCharacters.Arithmetic.RadicalQuotient
public import B0198.RamifiedCharacters.Algebra.CommutatorOrder
import B0198.Arithmetic.Valuations
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField WithZero
open scoped Pointwise

theorem prescribed_local_order : Statements.PrescribedLocalOrder := by
  classical
  intro F L _ _ _ _ _ p P odd prime lies m d hm card K D x y hx mx hy M _ _ _
    j σ base cs act k Q _ hk ρ cρ dx w hw ζ hz r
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
  let a : ℕ → L := Nat.rec (algebraMap F L u.val) (fun _ z => f z)
  have step (n : ℕ) : a (n + 1) ^ 2 = a n := hf _
  obtain ⟨N, normal, _, cl, ho, zd, t, s, ht, moved, hs, _, it, ip, fac, rel⟩ :=
    inertia_radical_quotient F L p P odd prime lies u ou a rfl step
  have mt : ∃ b : F, ∃ z : L, z ^ 2 = algebraMap F L b ∧ t.val z ≠ z :=
    ⟨u.val, a 1, step 0, moved⟩
  have gen := (decomposition_image F L p P odd prime lies x y hx mx hy k hk ρ cρ).1
  obtain ⟨i, hi⟩ := gen t ht
  obtain ⟨l, hl⟩ := gen (y * s⁻¹) (frobenius_difference y s hy hs)
  rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul] at hl
  obtain ⟨n, hn⟩ :=
    (decomposition_image F L p P odd prime lies t s ht mt hs k hk ρ cρ).1 x hx
  have dt : ρ t ^ d = 1 := by
    rw [hi, ← pow_mul, Nat.mul_comm, pow_mul, dx, one_pow]
  let π := QuotientGroup.mk' N
  have cp : Continuous π := continuous_quotient_mk'
  have sp : Function.Surjective π := QuotientGroup.mk'_surjective N
  have ok : oddFiniteQuotients π.ker := by
    unfold π
    rw [QuotientGroup.ker_mk']
    exact ho
  have : CompactSpace D := isCompact_iff_compactSpace.mp
    (decomposition_closed (F := F) P).isCompact
  have : CompactSpace N := isCompact_iff_compactSpace.mp cl.isCompact
  rw [card] at rel
  have comm : Commute (ρ t) (ρ s) := by
    have e := rel
    change π s * π t = π t ^ (2 ^ m * d + 1) * π s at e
    rw [← map_mul, ← map_pow, ← map_mul] at e
    have z := QuotientGroup.eq.mp e
    have h : ρ ((s * t)⁻¹ * (t ^ (2 ^ m * d + 1) * s)) = 1 :=
      odd_image_trivial ho k hk (ρ.comp N.subtype)
        (cρ.comp_continuous continuous_subtype_val) ⟨_, z⟩
    rw [map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, map_pow, pow_succ,
      Nat.mul_comm (2 ^ m) d, pow_mul, dt, one_pow, one_mul] at h
    exact h.symm
  have xy : Commute (ρ x) (ρ y) := by
    rw [hl]
    apply ((Commute.refl _).pow_right l).mul_right
    rw [hn]
    exact comm.pow_left n
  have fix := decomposition_roots odd prime lies card
  have hz' : ζ ^ (2 ^ m : ℕ) = 1 :=
    Units.ext ((Units.val_pow_eq_pow_val _ _).trans hz.pow_eq_one)
  let W (g h : D) := ζ ^ (w (ρ g) (ρ h)).val
  have cW : IsLocallyConstant (Function.uncurry W) :=
    ((cρ.comp_continuous (continuous_fst (Y := D))).prodMk
      (cρ.comp_continuous (continuous_snd (X := D)))).comp
        (fun b => ζ ^ (w b.1 b.2).val)
  have hW (g h b : D) : W g h * W (g * h) b = (g.val • W h b) * W g (h * b) := by
    unfold W
    rw [smul_pow', fix ζ hz', ← pow_add, ← pow_add, root_exponents hz, Nat.cast_add,
      Nat.cast_add]
    simp only [ZMod.natCast_zmod_val, map_mul, hw]
  have test (b : ℕ) :
      (∃ c : D → Lˣ, IsLocallyConstant c ∧
        ∀ g h : D, W g h ^ b = c g * (g.val • c h) / c (g * h)) ↔
      b • (w (ρ s) (ρ t) - w (ρ t) (ρ s)) = 0 := by
    let z (g h : Q) := b • w g h
    have hc (g h l : Q) : z g h + z (g * h) l = z h l + z g (h * l) := by
      unfold z
      rw [← smul_add, hw, smul_add]
    have e := (cyclic_kummer_comparison D (2 ^ m) ζ hz (fix ζ hz')
      (fun g h => z (ρ g) (ρ h))).trans
        (tame_pullback π cp sp ok t s m d hm it ip fac rel k hk ρ cρ dt z hc)
    simpa only [W, z, root_smul hz, smul_sub] using e
  have ann := (test (2 ^ m)).mpr (by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  exact (adic_multiplicative_order F L p P odd prime lies M j base σ cs act W cW hW
    ⟨m, ann⟩ r).trans ((test r).trans
      (commutator_order w hw _ _ _ _ xy ⟨i, hi⟩ ⟨n, hn⟩ ⟨l, hl⟩ r).symm)

end B0198.RamifiedCharacters
