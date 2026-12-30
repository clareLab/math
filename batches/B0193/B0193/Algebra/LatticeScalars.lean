module

public import B0193.Algebra.IntegralAction
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.Ring.Compact

public section

namespace B0193

open MvPowerSeries.WithPiTopology

theorem lattice_scalars : Statements.LatticeScalars := by
  intro p d hp M _ _ _ _ _ _ _ ρ hc he
  let V := Fin d → PadicInt p
  let R := Series p d
  have : CompactSpace (Series p d) :=
    inferInstanceAs (CompactSpace ((Fin d →₀ ℕ) → PadicInt p))
  let G : Set (V × R) := {z | MvPowerSeries.constantCoeff z.2 = 1 ∧
    ∀ x : M, ρ (.ofAdd z.1) x = z.2 • x}
  have hg : IsClosed G := by
    have h₁ : IsClosed {z : V × R | MvPowerSeries.constantCoeff z.2 = 1} :=
      isClosed_eq ((continuous_constantCoeff (PadicInt p)).comp continuous_snd) continuous_const
    have h₂ : IsClosed {z : V × R | ∀ x : M, ρ (.ofAdd z.1) x = z.2 • x} := by
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro x
      exact isClosed_eq (hc.comp (continuous_fst.prodMk continuous_const))
        (continuous_snd.smul continuous_const)
    exact h₁.inter h₂
  let S := Prod.fst '' G
  have hs : IsClosed S := isClosedMap_fst_of_compactSpace G hg
  have hm (v : V) : v ∈ S ↔
      ∃ r : R, MvPowerSeries.constantCoeff r = 1 ∧ ∀ x, ρ (.ofAdd v) x = r • x := by
    constructor
    · rintro ⟨⟨w, r⟩, h, rfl⟩
      exact ⟨r, h⟩
    · rintro ⟨r, h⟩
      exact ⟨(v, r), h, rfl⟩
  have ha (u v : V) (hu : u ∈ S) (hv : v ∈ S) : u + v ∈ S := by
    obtain ⟨r, hr, h⟩ := (hm u).mp hu
    obtain ⟨t, ht, k⟩ := (hm v).mp hv
    refine (hm _).mpr ⟨r * t, by rw [map_mul, hr, ht, one_mul], fun x => ?_⟩
    rw [ofAdd_add, map_mul, mul_apply_eq_comp, h, k, mul_smul]
  intro v
  apply (hm v).mp
  have hv : v ∈ Submodule.span (PadicInt p) (Set.range (Pi.basisFun (PadicInt p) (Fin d))) :=
    by rw [Module.Basis.span_eq]; exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    rw [Pi.basisFun_apply]
    exact (hm _).mpr ⟨1 + MvPowerSeries.X i, by simp, he i⟩
  | zero => exact (hm _).mpr ⟨1, by simp, by simp⟩
  | add u w _ _ hu hw => exact ha _ _ hu hw
  | smul a u _ hu =>
    refine PadicInt.denseRange_natCast.induction_on a
      (hs.preimage (continuous_id.smul continuous_const)) ?_
    intro n
    obtain ⟨r, hr, h⟩ := (hm u).mp hu
    rw [Nat.cast_smul_eq_nsmul]
    exact (hm _).mpr ⟨r ^ n, by rw [map_pow, hr, one_pow], scalar_action_power ρ u r h n⟩

end B0193
