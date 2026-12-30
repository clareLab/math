module

public import B0193.Arithmetic.TameInertia
public import B0193.Arithmetic.InertiaRestriction
public import B0193.Algebra.UniformDifference
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Ideal.GoingUp

public section

open NumberField

namespace B0193

private theorem maximal_contraction {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal] :
    (P.comap (integerEmbedding K Ω)).IsMaximal := by
  let A := integralClosure ℤ Ω
  let : Algebra (𝓞 K) A := (integerEmbedding K Ω).toAlgebra
  let : Algebra.IsIntegral (𝓞 K) A := ⟨fun x =>
    IsIntegral.tower_top (R := ℤ) (Algebra.IsIntegral.isIntegral x)⟩
  exact Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := 𝓞 K) P

theorem lattice_ramification : Statements.LatticeRamification := by
  intro p d hp K Ω _ _ _ _ _ π cπ P _ hP
  let M := Fin d → PadicInt p
  let D := Multiplicative M
  let G := Ω ≃ₐ[K] Ω
  let : T2Space D := inferInstanceAs (T2Space M)
  let : CompactSpace D := inferInstanceAs (CompactSpace M)
  let : TotallyDisconnectedSpace D := inferInstanceAs (TotallyDisconnectedSpace M)
  let v := P.comap (integerEmbedding K Ω)
  have : v.IsMaximal := maximal_contraction P
  have : Finite (𝓞 K ⧸ v) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.IsMaximal.ne_bot_of_isIntegral_int v)
  let q := Nat.card (𝓞 K ⧸ v)
  have hq : 1 < q := by
    let := Fintype.ofFinite (𝓞 K ⧸ v)
    rw [show q = Fintype.card (𝓞 K ⧸ v) from Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  apply eq_bot_iff.mpr
  rintro _ ⟨σ, hs, rfl⟩
  apply (pow_eq_one_iff_left (Nat.sub_pos_of_lt hq).ne').mp
  let B : ClosedSubgroup D := ⟨⊥, isClosed_singleton⟩
  change π σ ^ (q - 1) ∈ B.toSubgroup
  rw [ProfiniteGrp.closedSubgroup_eq_sInf_open B, Subgroup.mem_sInf]
  rintro V ⟨ho, _⟩
  let H := V.comap π
  have hop : IsOpen (H : Set G) := ho.preimage cπ
  let U : ClosedSubgroup G := ⟨H, H.isClosed_of_isOpen hop⟩
  let E := IntermediateField.fixedField U.toSubgroup
  have he : E.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField U
  have hk : π.ker ≤ H := by
    intro x hx
    change π x ∈ V
    rw [MonoidHom.mem_ker.mp hx]
    exact V.one_mem
  have hc := (Group.Abelianization.commutator_le_ker π).trans hk
  obtain ⟨hE, hgal⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois E).mp
    (by rw [he]; exact ⟨hop, Subgroup.Normal.of_commutator_le G hc⟩)
  let f : G →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom E
  have hker : f.ker = H := E.restrictNormalHom_ker.trans he
  have hf : Function.Surjective f := AlgEquiv.restrictNormalHom_surjective Ω
  have : IsMulCommutative (E ≃ₐ[K] E) := by
    apply isMulCommutative_iff.mpr
    intro x y
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    rw [← map_mul, ← map_mul, ← mul_inv_eq_one, ← map_inv, ← map_mul,
      ← MonoidHom.mem_ker, hker]
    apply hk
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, mul_comm (π a), mul_inv_cancel]
  have hpg : IsPGroup p (E ≃ₐ[K] E) := by
    obtain ⟨n, hn⟩ := uniform_padic_exponent (p := p) (M := M) V.toAddSubgroup ho
    intro x
    obtain ⟨a, rfl⟩ := hf x
    refine ⟨n, ?_⟩
    rw [← map_pow, ← MonoidHom.mem_ker, hker, Subgroup.mem_comap, map_pow]
    exact hn (π a).toAdd
  let : NumberField E := NumberField.of_module_finite K E
  let Q := P.comap (integerEmbedding E Ω)
  have : Q.IsMaximal := maximal_contraction P
  have hQ : (p : 𝓞 E) ∉ Q := by
    change integerEmbedding E Ω (p : 𝓞 E) ∉ P
    rwa [map_natCast]
  have hi : f σ ∈ Q.inertia (E ≃ₐ[K] E) := by
    rw [← (inertia_restriction K Ω E P).2]
    exact ⟨σ, hs, rfl⟩
  have h := tame_inertia p K E hpg Q hQ (f σ) hi
  have hv : Q.under (𝓞 K) = v := SetLike.ext fun _ => Iff.rfl
  rw [hv, ← map_pow, ← MonoidHom.mem_ker, hker, Subgroup.mem_comap, map_pow] at h
  exact h

end B0193
