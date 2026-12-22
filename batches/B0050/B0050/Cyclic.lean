module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

namespace B0050

open Polynomial Module

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

noncomputable def cyclicMap (A : Module.End F V) (v : V) : F[X] →ₗ[F] V :=
  (LinearMap.applyₗ v).comp (aeval A).toLinearMap

theorem cyclicMap_apply (A : Module.End F V) (v : V) (w : F[X]) : cyclicMap A v w = aeval A w v :=
  rfl

noncomputable def cyclicSubspace (A : Module.End F V) (v : V) : Submodule F V :=
  LinearMap.range (cyclicMap A v)

variable {A : Module.End F V}

theorem mem_cyclicSubspace {v x : V} : x ∈ cyclicSubspace A v ↔ ∃ w : F[X], aeval A w v = x :=
  Iff.rfl

theorem aeval_mem_cyclicSubspace (v : V) (w : F[X]) : aeval A w v ∈ cyclicSubspace A v :=
  ⟨w, rfl⟩

theorem mem_cyclicSubspace_self (v : V) : v ∈ cyclicSubspace A v :=
  ⟨1, by simp [cyclicMap_apply]⟩

theorem aeval_aeval_comm (u w : F[X]) (v : V) :
    aeval A u (aeval A w v) = aeval A w (aeval A u v) := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]

theorem aeval_mem_of_mem {v x : V} (hx : x ∈ cyclicSubspace A v) (u : F[X]) :
    aeval A u x ∈ cyclicSubspace A v := by
  obtain ⟨w, rfl⟩ := hx
  exact ⟨u * w, by rw [cyclicMap_apply, cyclicMap_apply, map_mul, mul_apply_eq_comp]⟩

theorem apply_mem_of_mem {v x : V} (hx : x ∈ cyclicSubspace A v) : A x ∈ cyclicSubspace A v := by
  simpa using aeval_mem_of_mem hx X

theorem cyclicSubspace_le_of_mem {v x : V} (hx : x ∈ cyclicSubspace A v) :
    cyclicSubspace A x ≤ cyclicSubspace A v := by
  rintro _ ⟨w, rfl⟩
  exact aeval_mem_of_mem hx w

theorem pow_apply_mem (W : Submodule F V) (hW : ∀ x ∈ W, A x ∈ W) {x : V} (hx : x ∈ W) (i : ℕ) :
    (A ^ i) x ∈ W := by
  induction i with
  | zero => simpa using hx
  | succ i ih => rw [pow_succ', mul_apply_eq_comp]; exact hW _ ih

theorem aeval_apply_mem (W : Submodule F V) (hW : ∀ x ∈ W, A x ∈ W) {x : V} (hx : x ∈ W)
    (w : F[X]) : aeval A w x ∈ W := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ => by
    rw [LinearMap.smul_apply]
    exact W.smul_mem _ (pow_apply_mem W hW hx i)

theorem cyclicSubspace_le (W : Submodule F V) (hW : ∀ x ∈ W, A x ∈ W) {v : V} (hv : v ∈ W) :
    cyclicSubspace A v ≤ W := by
  rintro _ ⟨w, rfl⟩
  exact aeval_apply_mem W hW hv w

theorem map_aeval_of_commute_on (W : Submodule F V) (hW : ∀ x ∈ W, A x ∈ W) (T : V →ₗ[F] V)
    (hT : ∀ x ∈ W, T (A x) = A (T x)) {x : V} (hx : x ∈ W) (w : F[X]) :
    T (aeval A w x) = aeval A w (T x) := by
  have hpow : ∀ i : ℕ, T ((A ^ i) x) = (A ^ i) (T x) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, hT _ (pow_apply_mem W hW hx i), ih,
        mul_apply_eq_comp]
  rw [aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.smul_apply, LinearMap.smul_apply,
    map_smul, hpow]

theorem map_cyclicSubspace (T : V →ₗ[F] V) {x : V}
    (hT : ∀ w : F[X], T (aeval A w x) = aeval A w (T x)) :
    (cyclicSubspace A x).map T = cyclicSubspace A (T x) := by
  ext y
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, (hT w).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨w, rfl⟩, hT w⟩

theorem eq_zero_of_isCoprime {f g : F[X]} (h : IsCoprime f g) {v : V} (hf : aeval A f v = 0)
    (hg : aeval A g v = 0) : v = 0 := by
  obtain ⟨a, b, hab⟩ := h
  have := congrArg (fun p => aeval A p v) hab
  simp only [map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp, hf, hg, map_zero,
    add_zero, map_one, one_apply_eq_self] at this
  exact this.symm

theorem dvd_of_aeval_eq_zero {p : F[X]} (hp : Irreducible p) {v : V} (hpv : aeval A p v = 0)
    (hv : v ≠ 0) {w : F[X]} (hw : aeval A w v = 0) : p ∣ w := by
  by_contra h
  exact hv (eq_zero_of_isCoprime ((hp.coprime_iff_not_dvd).mpr h) hpv hw)

theorem aeval_eq_zero_of_mem {f : F[X]} {v x : V} (hv : aeval A f v = 0)
    (hx : x ∈ cyclicSubspace A v) : aeval A f x = 0 := by
  obtain ⟨w, rfl⟩ := hx
  rw [cyclicMap_apply, aeval_aeval_comm, hv, map_zero]

theorem finrank_cyclicSubspace_le {f : F[X]} (hf : f.Monic) {v : V} (hv : aeval A f v = 0) :
    finrank F (cyclicSubspace A v) ≤ f.natDegree := by
  have : FiniteDimensional F (degreeLT F f.natDegree) :=
    (degreeLTEquiv F f.natDegree).symm.finiteDimensional
  have hfin : finrank F (degreeLT F f.natDegree) = f.natDegree :=
    (degreeLTEquiv F f.natDegree).finrank_eq.trans (Module.finrank_fin_fun F)
  refine (Submodule.finrank_mono ?_).trans
    ((Submodule.finrank_map_le (cyclicMap A v) (degreeLT F f.natDegree)).trans hfin.le)
  rintro _ ⟨w, rfl⟩
  refine ⟨w %ₘ f, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_degreeLT, ← degree_eq_natDegree hf.ne_zero]
    exact degree_modByMonic_lt w hf
  · rw [cyclicMap_apply]
    conv_rhs => rw [← modByMonic_add_div w f]
    rw [map_add, cyclicMap_apply, cyclicMap_apply, map_mul, mul_apply_eq_comp, aeval_aeval_comm,
      hv, map_zero, add_zero]

variable [FiniteDimensional F V]

theorem finrank_cyclicSubspace_eq {p : F[X]} (hpm : p.Monic) (hp : Irreducible p) {v : V}
    (hpv : aeval A p v = 0) (hv : v ≠ 0) : finrank F (cyclicSubspace A v) = p.natDegree := by
  refine le_antisymm (finrank_cyclicSubspace_le hpm hpv) ?_
  have hfin : finrank F (degreeLT F p.natDegree) = p.natDegree :=
    (degreeLTEquiv F p.natDegree).finrank_eq.trans (Module.finrank_fin_fun F)
  have hinj : Function.Injective ((cyclicMap A v).comp (degreeLT F p.natDegree).subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    by_contra hne
    have hw0 : (w : F[X]) ≠ 0 := fun h => hne (Subtype.ext h)
    have hdeg : (w : F[X]).degree < p.degree := by
      rw [degree_eq_natDegree hpm.ne_zero]
      exact mem_degreeLT.mp w.2
    exact hw0 (Polynomial.eq_zero_of_dvd_of_degree_lt
      (dvd_of_aeval_eq_zero hp hpv hv hw) hdeg)
  rw [← hfin, ← LinearMap.finrank_range_of_inj hinj]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨w, rfl⟩
  exact ⟨w, rfl⟩

theorem cyclicSubspace_eq_of_mem {p : F[X]} (hpm : p.Monic) (hp : Irreducible p) {v x : V}
    (hpv : aeval A p v = 0) (hx : x ∈ cyclicSubspace A v) (hx0 : x ≠ 0) :
    cyclicSubspace A x = cyclicSubspace A v := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    obtain ⟨w, rfl⟩ := hx
    exact hx0 (by simp [cyclicMap_apply])
  refine Submodule.eq_of_le_of_finrank_eq (cyclicSubspace_le_of_mem hx) ?_
  rw [finrank_cyclicSubspace_eq hpm hp hpv hv0,
    finrank_cyclicSubspace_eq hpm hp (aeval_eq_zero_of_mem hpv hx) hx0]

theorem cyclicSubspace_le_of_not_disjoint {p : F[X]} (hpm : p.Monic) (hp : Irreducible p) {v : V}
    (hpv : aeval A p v = 0) (W : Submodule F V) (hW : ∀ x ∈ W, A x ∈ W)
    (h : ¬Disjoint W (cyclicSubspace A v)) : cyclicSubspace A v ≤ W := by
  obtain ⟨x, hxW, hxv, hx0⟩ : ∃ x ∈ W, x ∈ cyclicSubspace A v ∧ x ≠ 0 := by
    by_contra hc
    exact h (Submodule.disjoint_def.mpr fun x hx hx' => by
      by_contra h0
      exact hc ⟨x, hx, hx', h0⟩)
  rw [← cyclicSubspace_eq_of_mem hpm hp hpv hxv hx0]
  exact cyclicSubspace_le W hW hxW

end B0050
