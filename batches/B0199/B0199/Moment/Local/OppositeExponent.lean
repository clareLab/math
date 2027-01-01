module

public import B0199.Moment.Local.OppositeSums
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.KrullTopology

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset
open scoped Pointwise

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem natCast_mod_pow (b k : ℕ) (hk : 1 ≤ k) : ((b % D.p ^ k : ℕ) : ZMod D.p) = b := by
  rw [ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd b (dvd_pow_self D.p (by omega))

theorem opp_exponent (Q : Cube.CubeData D d m) (s : Cube.Position m) (ν : Bool) :
    ∃ e : Gal(D.L/D.F) → ℕ, IsLocallyConstant e ∧ (∀ g, e g < D.p ^ (m + 1)) ∧
      e (selPhi D (Q.cand s ν)) = 1 ∧
      (∀ k ∈ Cube.inertiaAt D (Q.cand s ν), e k = 0) ∧
      (∀ g n, n ∈ Cube.inertiaAt D (Q.cand s ν) → e (g * n) = e g) ∧
      (∀ g ∈ decomposition D.L (.inl (Q.cand s ν)), ∀ h ∈ decomposition D.L (.inl (Q.cand s ν)),
        e (g * h) = (e g + e h) % D.p ^ (m + 1)) ∧
      ∀ ε, ε s ≠ ν → ∀ g ∈ decomposition D.L (.inl (Q.cand s ν)), ∀ y ∈ Lat D d.lattice,
        twistP D.p D.ρ D.Z (Q.χ ε).1 g y -
          ((D.Z ^ (Multiplicative.toAdd ((Q.χ ε).1 (selPhi D (Q.cand s ν)))).val) ^ e g) y ∈
          latPow D d.lattice (m + 3) := by
  have hm := Q.three_le
  set q := Q.cand s ν with hqdef
  set φ := selPhi D q with hφdef
  obtain ⟨hφF, hφD⟩ := selPhi_spec D q
  have h2 : 2 ≤ D.p ^ (m + 1) := by
    have := (Fact.out : D.p.Prime).two_le
    have : D.p ≤ D.p ^ (m + 1) := Nat.le_self_pow (by omega) _
    omega
  obtain ⟨ξ, e, he_lc, he_lt, he_pow, he_add, he_inv, hSo, hSI, -⟩ :=
    frobenius_exponent φ hφD hφF (D.p ^ (m + 1)) h2
  set Uo : Subgroup Gal(D.L/D.F) := MulAction.stabilizer Gal(D.L/D.F) ξ ⊓
    ⨅ ε : {ε : Algebra.Cube (Cube.Position m) // ε s ≠ ν}, (Q.χ ε.1).1.ker with hUodef
  have hUo : IsOpen (Uo : Set Gal(D.L/D.F)) := by
    refine hSo.inter (open_subgroup_iInf _ fun ε => ?_)
    rw [MonoidHom.coe_ker]
    exact (Q.χ ε.1).2.isOpen_fiber 1
  have hUI : Cube.inertiaAt D q ≤ Uo := fun k hk =>
    ⟨hSI hk, Subgroup.mem_iInf.mpr fun ε => opp_unramified Q s ν ε.2 k hk⟩
  have he0 : ∀ k ∈ Cube.inertiaAt D q, e k = 0 := by
    intro k hk
    have h1 := he_inv 1 k (hSI hk)
    rw [one_mul] at h1
    rw [h1, show (1 : Gal(D.L/D.F)) = φ ^ 0 from (pow_zero φ).symm, he_pow, Nat.zero_mod]
  refine ⟨e, he_lc, he_lt, ?_, he0, fun g n hn => he_inv g n (hSI hn), he_add, ?_⟩
  · rw [show φ = φ ^ 1 from (pow_one φ).symm, he_pow, Nat.mod_eq_of_lt (by omega)]
  · intro ε hε g hg y hy
    obtain ⟨b, u, hu, rfl⟩ := frobenius_decomposition φ hφD hφF Uo hUo hUI hg
    have heg : e (φ ^ b * u) = b % D.p ^ (m + 1) := by rw [he_inv _ _ hu.1, he_pow]
    have hχu : (Q.χ ε).1 u = 1 := (Subgroup.mem_iInf.mp hu.2 ⟨ε, hε⟩)
    have hχg : Multiplicative.toAdd ((Q.χ ε).1 (φ ^ b * u)) =
        b • Multiplicative.toAdd ((Q.χ ε).1 φ) := by
      rw [map_mul, map_pow, hχu, mul_one, toAdd_pow]
    have hZ : D.Z ^ (Multiplicative.toAdd ((Q.χ ε).1 (φ ^ b * u))).val =
        (D.Z ^ (Multiplicative.toAdd ((Q.χ ε).1 φ)).val) ^ e (φ ^ b * u) := by
      rw [← pow_mul, heg]
      apply Z_pow_congr
      rw [ZMod.natCast_zmod_val, hχg, Nat.cast_mul, ZMod.natCast_zmod_val,
        natCast_mod_pow b (m + 1) (by omega), nsmul_eq_mul, mul_comm]
    have e1 : twistP D.p D.ρ D.Z (Q.χ ε).1 (φ ^ b * u) y -
        ((D.Z ^ (Multiplicative.toAdd ((Q.χ ε).1 φ)).val) ^ e (φ ^ b * u)) y =
        ((D.Z ^ (Multiplicative.toAdd ((Q.χ ε).1 φ)).val) ^ e (φ ^ b * u))
          (D.ρ (φ ^ b * u) y - y) := by
      rw [twistP, mul_apply_eq_comp, hZ, map_sub]
    rw [e1]
    have hg' : φ ^ b * u ∈ (Kprime d m).fixingSubgroup := cand_decomposition Q s ν hg
    refine latPow_map D d.lattice (fun z hz => ?_) ?_ _ _ (kprime_rho hg' hy)
    · induction e (φ ^ b * u) with
      | zero => simpa using hz
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp]
        exact lat_Z_pow D d.lattice _ _ ih
    · exact (((Commute.refl D.Z).sub_right (Commute.one_right D.Z)).pow_left _).pow_left _

end B0199.Moment.Local
