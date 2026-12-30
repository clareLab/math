module

public import B0193.Algebra.ExteriorSequence
public import B0193.Algebra.ClosedCoinvariants
public import B0193.Algebra.ExactRank
import Mathlib.NumberTheory.Padics.RingHoms

public section

namespace B0193

theorem linear_of_continuous (p : ℕ) [Fact p.Prime] {M W : Type}
    [AddCommGroup M] [Module (PadicInt p) M] [TopologicalSpace M] [ContinuousSMul (PadicInt p) M]
    [AddCommGroup W] [Module (PadicInt p) W] [TopologicalSpace W] [T2Space W]
    [ContinuousSMul (PadicInt p) W] (a : Multiplicative M →* Multiplicative W)
    (hc : Continuous a) :
    ∃ f : M →ₗ[PadicInt p] W, Continuous f ∧ ∀ x, f x = (a (.ofAdd x)).toAdd := by
  let g : M →+ W := a.toAdditive
  have cg : Continuous g := continuous_toAdd.comp (hc.comp continuous_ofAdd)
  have hl (c : PadicInt p) (x : M) : g (c • x) = c • g x := by
    refine DenseRange.induction_on PadicInt.denseRange_natCast c ?_ ?_
    · exact isClosed_eq (cg.comp (continuous_id.smul continuous_const))
        (continuous_id.smul continuous_const)
    · intro n
      simp only [Nat.cast_smul_eq_nsmul, map_nsmul]
  exact ⟨{ g with map_smul' := hl }, cg, fun _ => rfl⟩

theorem coinvariant_rank : Statements.CoinvariantRank := by
  intro p hp G V X W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ρ hρ hs e he w hw D M R
  obtain ⟨ht, k, hk, hc, hsurj, hker⟩ := closed_coinvariants p G X ρ.ker e he
  obtain ⟨f, a, b, _, ha, _, ca, cb, ea, eb, sb⟩ :=
    exterior_sequence p G V M ρ hρ hs k hc hsurj hker
  let : T2Space (Multiplicative W) := ‹T2Space W›
  have hw' : Continuous w.symm := by
    apply (hw.isClosedMap.isQuotientMap hw w.surjective).continuous_iff.mpr
    simp [Function.comp_def]
    exact continuous_id
  obtain ⟨A, cA, hA⟩ := linear_of_continuous p (w.toMonoidHom.comp a) (hw.comp ca)
  obtain ⟨B, _, hB⟩ := linear_of_continuous p (b.comp w.symm.toMonoidHom) (cb.comp hw')
  have hA' (x : M) : A x = (w (a (.ofAdd x))).toAdd := hA _
  have hB' (y : W) : B y = (b (w.symm (.ofAdd y))).toAdd := hB _
  have eA : LinearMap.ker A = LinearMap.range f := by
    ext x
    rw [LinearMap.mem_ker, hA', ← ea]
    change w (a (.ofAdd x)) = 1 ↔ _
    exact map_eq_one_iff w w.injective
  have eB : LinearMap.ker B = LinearMap.range A := by
    ext y
    rw [LinearMap.mem_ker, hB']
    change b (w.symm (.ofAdd y)) = 1 ↔ _
    rw [eb]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x.toAdd, (hA' _).trans ?_⟩
      exact congrArg Multiplicative.toAdd ((congrArg w hx).trans (w.apply_symm_apply _))
    · rintro ⟨x, rfl⟩
      rw [hA']
      exact ⟨.ofAdd x, (w.symm_apply_apply _).symm⟩
  have sB : Function.Surjective B := by
    intro v
    obtain ⟨z, hz⟩ := sb (.ofAdd v)
    refine ⟨(w z).toAdd, (hB' _).trans ?_⟩
    rw [ofAdd_toAdd, w.symm_apply_apply, hz]
    rfl
  obtain ⟨h, hf, hr, hq, hd⟩ := exact_rank f A B eA eB sB
  refine ⟨h, A, cA, ?_, hf, hr, hq, hd⟩
  intro x
  rw [hA', ← hk, ha]

end B0193
