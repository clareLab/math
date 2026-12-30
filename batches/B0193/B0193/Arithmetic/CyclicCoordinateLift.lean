module

public import B0193.Algebra.CoinvariantRank
public import B0193.Algebra.PadicScalars
public import B0193.Arithmetic.PlaneReduction
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Pi

public section

namespace B0193

open Submodule IsLocalRing

private theorem lift_coordinate (p d n : ℕ) [Fact p.Prime] [NeZero (p ^ n)]
    [TopologicalSpace (Multiplicative (ZMod (p ^ n)))]
    [DiscreteTopology (Multiplicative (ZMod (p ^ n)))]
    (a : Multiplicative (Fin d → PadicInt p) →* Multiplicative (ZMod (p ^ n)))
    (ca : Continuous a) :
    ∃ b : (Fin d → PadicInt p) →ₗ[PadicInt p] PadicInt p, Continuous b ∧
      ∀ x, PadicInt.toZModPow n (b x) = (a (.ofAdd x)).toAdd := by
  let R := PadicInt p
  let V := Fin d → R
  let δ : V →+ ZMod (p ^ n) := a.toAdditive
  let z := fun i : Fin d => ((δ (Pi.single i 1)).val : R)
  let b : (Fin d → PadicInt p) →ₗ[PadicInt p] PadicInt p :=
    { toFun := fun x => ∑ i, x i * z i
      map_add' := by intros; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intros
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have cb : Continuous b :=
    continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).mul continuous_const
  have he (i : Fin d) : PadicInt.toZModPow n (b (Pi.single i 1)) = δ (Pi.single i 1) := by
    change PadicInt.toZModPow n (∑ j, (Pi.single i (1 : R) : V) j * z j) = _
    rw [Finset.sum_eq_single i, Pi.single_eq_same, one_mul]
    · unfold z
      rw [map_natCast, ZMod.natCast_zmod_val]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_mul]
    · simp
  have hs (i : Fin d) (t : R) :
      Multiplicative.ofAdd (PadicInt.toZModPow n (b (t • (Pi.single i 1 : V)))) =
        a (.ofAdd (t • (Pi.single i 1 : V))) := by
    refine DenseRange.induction_on PadicInt.denseRange_natCast t ?_ ?_
    · have ct : Continuous (fun s : R => s • (Pi.single i 1 : V)) :=
        continuous_id.smul continuous_const
      have cr := continuous_reduction (p := p) n
        (Multiplicative.ofAdd : ZMod (p ^ n) → Multiplicative (ZMod (p ^ n)))
      exact isClosed_eq (cr.comp (cb.comp ct))
        (ca.comp (continuous_ofAdd.comp ct))
    · intro k
      apply Multiplicative.toAdd.injective
      change PadicInt.toZModPow n (b ((k : R) • (Pi.single i 1 : V))) =
        δ ((k : R) • (Pi.single i 1 : V))
      rw [Nat.cast_smul_eq_nsmul, map_nsmul, map_nsmul, map_nsmul, he]
  refine ⟨b, cb, fun x => ?_⟩
  change PadicInt.toZModPow n (b x) = δ x
  rw [← Finset.univ_sum_single x, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : Pi.single i (x i) = x i • (Pi.single i (1 : R) : V) := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [hi]
  exact congrArg Multiplicative.toAdd (hs i (x i))

private theorem unit_of_reduction_one {p : ℕ} [Fact p.Prime] (m : ℕ) (x : PadicInt p)
    (hx : PadicInt.toZModPow (m + 1) x = 1) : IsUnit x := by
  have hd : (p : PadicInt p) ^ (m + 1) ∣ x - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      hx, map_one, sub_self]
  obtain ⟨y, hy⟩ := hd
  let I := maximalIdeal (PadicInt p)
  have he : x - 1 ∈ I := by
    rw [hy, pow_succ', mul_assoc]
    exact I.mul_mem_right _ PadicInt.p_nonunit
  by_contra hn
  have h : (1 : PadicInt p) ∈ I := by
    simpa only [sub_sub_cancel] using I.sub_mem (show x ∈ I from hn) he
  exact (show ¬ IsUnit (1 : PadicInt p) from h) isUnit_one

private theorem reduction_kernel {p d : ℕ} [Fact p.Prime] (n : ℕ)
    (f : (Fin d → PadicInt p) →ₗ[PadicInt p] PadicInt p × PadicInt p)
    (h : Fin d → PadicInt p) (hh : f h = (0, 1)) (x : Fin d → PadicInt p) :
    ((f x).1 = 0 ∧ (p : PadicInt p) ^ n ∣ (f x).2) ↔
      x ∈ LinearMap.ker f ⊔ span (PadicInt p) {(p ^ n) • h} := by
  let R := PadicInt p
  let t := (p ^ n : ℕ) • h
  have ht (a : R) : f (a • t) = (0, (p : R) ^ n * a) := by
    unfold t
    rw [map_smul, map_nsmul, hh]
    apply Prod.ext
    · simp
    · simp [nsmul_eq_mul, mul_comm]
  constructor
  · rintro ⟨hx, a, ha⟩
    have hz : x - a • t ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, ht, sub_eq_zero]
      exact Prod.ext hx ha
    exact mem_sup.mpr ⟨_, hz, _, mem_span_singleton.mpr ⟨a, rfl⟩, sub_add_cancel _ _⟩
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hz
    rw [map_add, LinearMap.mem_ker.mp hy, zero_add, ht]
    exact ⟨rfl, a, rfl⟩

theorem cyclic_coordinate_lift : Statements.CyclicCoordinateLift := by
  intro p d m hp G _ _ _ _ V D _ _ π q cπ sπ cq sq hk
  let R := PadicInt p
  let n := m + 1
  let : T2Space (Multiplicative V) := inferInstanceAs (T2Space V)
  let a := π.liftOfSurjective sπ ⟨q, hk⟩
  have ha (g : G) : a (π g) = q g :=
    π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv sπ) _ g
  have ca : Continuous a := by
    apply (cπ.isClosedMap.isQuotientMap cπ sπ).continuous_iff.mpr
    simp only [Function.comp_def, ha]
    exact cq
  let c := (MonoidHom.fst (Multiplicative R) D).comp a
  let t := (MonoidHom.snd (Multiplicative R) D).comp a
  obtain ⟨ℓ, cℓ, hℓ⟩ := linear_of_continuous p c (continuous_fst.comp ca)
  obtain ⟨b, cb, hb⟩ := lift_coordinate p (d + 2) n t (continuous_snd.comp ca)
  let f := ℓ.prod b
  have hf (g : G) : q g = planeReduction p n
      (.ofAdd (f (π g).toAdd).1, .ofAdd (f (π g).toAdd).2) := by
    change q g = (.ofAdd (ℓ (π g).toAdd), .ofAdd (PadicInt.toZModPow n (b (π g).toAdd)))
    simp only [hℓ, hb, ofAdd_toAdd]
    exact (ha g).symm
  have lift (x : R) (y : ZMod (p ^ n)) : ∃ v, ℓ v = x ∧ PadicInt.toZModPow n (b v) = y := by
    obtain ⟨g, hg⟩ := sq (.ofAdd x, .ofAdd y)
    have he := (hf g).symm.trans hg
    exact ⟨(π g).toAdd, congrArg (fun w => w.1.toAdd) he, congrArg (fun w => w.2.toAdd) he⟩
  obtain ⟨v, hv, hv'⟩ := lift 0 1
  obtain ⟨u, hu⟩ := unit_of_reduction_one m (b v) hv'
  let h := (↑(u⁻¹) : R) • v
  have hh : f h = (0, 1) := by
    apply Prod.ext
    · change ℓ ((↑(u⁻¹) : R) • v) = 0
      rw [map_smul, hv, smul_zero]
    · change b ((↑(u⁻¹) : R) • v) = 1
      rw [map_smul, smul_eq_mul, ← hu, Units.inv_mul]
  have sf : Function.Surjective f := by
    rintro ⟨x, y⟩
    obtain ⟨w, hw, _⟩ := lift x 0
    refine ⟨w + (y - b w) • h, ?_⟩
    rw [map_add, map_smul, hh]
    change (ℓ w, b w) + (y - b w) • ((0, 1) : R × R) = (x, y)
    apply Prod.ext
    · simp [hw]
    · change b w + (y - b w) • (1 : R) = y
      rw [smul_eq_mul, mul_one, add_comm, sub_add_cancel]
  have hr := (LinearMap.ker f).finrank_quotient_add_finrank
  rw [f.quotKerEquivRange.finrank_eq, LinearMap.range_eq_top_of_surjective f sf,
    finrank_top, Module.finrank_prod, Module.finrank_self, Module.finrank_pi,
    Fintype.card_fin] at hr
  change 1 + 1 + Module.finrank R (LinearMap.ker f) = d + 2 at hr
  have hd : Module.finrank R (LinearMap.ker f) = d := by omega
  let e := Module.finBasisOfFinrankEq R (LinearMap.ker f) hd
  let w := (LinearMap.ker f).subtype ∘ e
  have hw : LinearMap.ker f = span R (Set.range w) := by
    unfold w
    rw [Set.range_comp, ← Submodule.map_span, e.span_eq, Submodule.map_top, range_subtype]
  refine ⟨f, h, w, cℓ.prodMk cb, sf, hh, hf, hw, ?_⟩
  rw [Submodule.span_union, ← hw]
  ext g
  rw [MonoidHom.mem_ker, hf, ← MonoidHom.mem_ker, (plane_reduction p n).2.2]
  exact reduction_kernel n f h hh (π g).toAdd

end B0193
