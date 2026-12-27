module

public import B0050.Cyclic
public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.FieldTheory.Minpoly.Field

@[expose] public section

namespace B0050

open Polynomial Module

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

structure CyclicDecomposition (A : Module.End F V) (ι : Type*) [Fintype ι] where
  gen : ι → V
  prime : ι → F[X]
  exponent : ι → ℕ
  monic : ∀ i, (prime i).Monic
  irreducible : ∀ i, Irreducible (prime i)
  exponent_pos : ∀ i, 0 < exponent i
  exists_sum : ∀ v, ∃ a : ι → F[X], ∑ i, aeval A (a i) (gen i) = v
  sum_eq_zero_iff : ∀ a : ι → F[X],
    ∑ i, aeval A (a i) (gen i) = 0 ↔ ∀ i, prime i ^ exponent i ∣ a i

theorem sum_aeval_single {A : Module.End F V} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → V) (i : ι) (d : F[X]) :
    ∑ k, aeval A ((Pi.single i d : ι → F[X]) k) (g k) = aeval A d (g i) := by
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero,
    LinearMap.zero_apply]) (by simp), Pi.single_eq_same]

theorem aeval_C_mul_apply (A : Module.End F V) (c : F) (w : F[X]) (x : V) :
    aeval A (C c * w) x = c • aeval A w x := by
  rw [map_mul, aeval_C, mul_apply_eq_comp, Module.algebraMap_end_apply]

theorem aeval_X_mul_apply (A : Module.End F V) (w : F[X]) (x : V) :
    aeval A (X * w) x = A (aeval A w x) := by
  rw [map_mul, aeval_X, mul_apply_eq_comp]

theorem aeval_dvd_eq_zero {A : Module.End F V} {f w : F[X]} {x : V} (hx : aeval A f x = 0)
    (h : f ∣ w) : aeval A w x = 0 := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, map_mul, mul_apply_eq_comp, hx, map_zero]

theorem finrank_biSup_le [FiniteDimensional F V] {ι : Type*} (W : ι → Submodule F V)
    (L : Finset ι) : finrank F ↥(⨆ k ∈ L, W k) ≤ ∑ k ∈ L, finrank F (W k) := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by omega)

namespace CyclicDecomposition

variable {A : Module.End F V} {ι : Type*} [Fintype ι] (D : CyclicDecomposition A ι)

theorem aeval_gen_eq_zero_iff (i : ι) (w : F[X]) :
    aeval A w (D.gen i) = 0 ↔ D.prime i ^ D.exponent i ∣ w := by
  classical
  have h := D.sum_eq_zero_iff (Pi.single i w)
  rw [sum_aeval_single] at h
  rw [h]
  constructor
  · intro hk
    simpa using hk i
  · intro hw k
    by_cases hk : k = i
    · subst hk
      simpa using hw
    · simp [Pi.single_eq_of_ne hk]

theorem aeval_gen (i : ι) : aeval A (D.prime i ^ D.exponent i) (D.gen i) = 0 :=
  (D.aeval_gen_eq_zero_iff i _).mpr dvd_rfl

theorem dvd_of_aeval_eq_zero (f : F[X]) (hf : aeval A f = 0) (i : ι) :
    D.prime i ^ D.exponent i ∣ f :=
  (D.aeval_gen_eq_zero_iff i f).mp (by rw [hf, LinearMap.zero_apply])

theorem sum_eq_sum_of (y : ι → V) (hy : ∀ i, aeval A (D.prime i ^ D.exponent i) (y i) = 0)
    (a b : ι → F[X]) (h : ∑ i, aeval A (a i) (D.gen i) = ∑ i, aeval A (b i) (D.gen i)) :
    ∑ i, aeval A (a i) (y i) = ∑ i, aeval A (b i) (y i) := by
  have h0 : ∑ i, aeval A (a i - b i) (D.gen i) = 0 := by
    simp only [map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib, h, sub_self]
  rw [D.sum_eq_zero_iff] at h0
  have h1 : ∑ i, aeval A (a i - b i) (y i) = 0 :=
    Finset.sum_eq_zero fun i _ => aeval_dvd_eq_zero (hy i) (h0 i)
  simp only [map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib] at h1
  exact sub_eq_zero.mp h1

noncomputable def lift (y : ι → V) (hy : ∀ i, aeval A (D.prime i ^ D.exponent i) (y i) = 0) :
    V →ₗ[F] V where
  toFun v := ∑ i, aeval A (Classical.choose (D.exists_sum v) i) (y i)
  map_add' v w := by
    have h := D.sum_eq_sum_of y hy (Classical.choose (D.exists_sum (v + w)))
      (fun i => Classical.choose (D.exists_sum v) i + Classical.choose (D.exists_sum w) i)
      (by
        simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib,
          Classical.choose_spec (D.exists_sum v), Classical.choose_spec (D.exists_sum w),
          Classical.choose_spec (D.exists_sum (v + w))])
    simpa only [map_add, LinearMap.add_apply, Finset.sum_add_distrib] using h
  map_smul' c v := by
    have h := D.sum_eq_sum_of y hy (Classical.choose (D.exists_sum (c • v)))
      (fun i => C c * Classical.choose (D.exists_sum v) i)
      (by
        simp only [aeval_C_mul_apply, ← Finset.smul_sum,
          Classical.choose_spec (D.exists_sum v), Classical.choose_spec (D.exists_sum (c • v))])
    simpa only [aeval_C_mul_apply, ← Finset.smul_sum, RingHom.id_apply] using h

theorem lift_sum (y : ι → V) (hy : ∀ i, aeval A (D.prime i ^ D.exponent i) (y i) = 0)
    (a : ι → F[X]) : D.lift y hy (∑ i, aeval A (a i) (D.gen i)) = ∑ i, aeval A (a i) (y i) :=
  D.sum_eq_sum_of y hy _ _ (Classical.choose_spec (D.exists_sum _))

theorem lift_aeval_gen (y : ι → V) (hy : ∀ i, aeval A (D.prime i ^ D.exponent i) (y i) = 0)
    (i : ι) (w : F[X]) : D.lift y hy (aeval A w (D.gen i)) = aeval A w (y i) := by
  classical
  have h := D.lift_sum y hy (Pi.single i w)
  rwa [sum_aeval_single, sum_aeval_single] at h

theorem lift_commute (y : ι → V) (hy : ∀ i, aeval A (D.prime i ^ D.exponent i) (y i) = 0)
    (v : V) : D.lift y hy (A v) = A (D.lift y hy v) := by
  obtain ⟨a, rfl⟩ := D.exists_sum v
  have h : A (∑ i, aeval A (a i) (D.gen i)) = ∑ i, aeval A (X * a i) (D.gen i) := by
    simp only [map_sum, aeval_X_mul_apply]
  rw [h, lift_sum, lift_sum, map_sum]
  simp only [aeval_X_mul_apply]

theorem eq_zero_of_sum_eq_zero (J : Finset ι) (w : ι → V)
    (hw : ∀ k ∈ J, w k ∈ cyclicSubspace A (D.gen k)) (hs : ∑ k ∈ J, w k = 0) :
    ∀ k ∈ J, w k = 0 := by
  classical
  choose b hb using fun k (hk : k ∈ J) => (mem_cyclicSubspace).mp (hw k hk)
  let a : ι → F[X] := fun k => if hk : k ∈ J then b k hk else 0
  have ha : ∀ k ∈ J, aeval A (a k) (D.gen k) = w k := fun k hk => by
    simp [a, hk, hb]
  have hsum : ∑ k, aeval A (a k) (D.gen k) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ J) (fun k _ hk => by
      simp [a, hk]), ← hs]
    exact Finset.sum_congr rfl ha
  rw [D.sum_eq_zero_iff] at hsum
  intro k hk
  rw [← ha k hk]
  exact (D.aeval_gen_eq_zero_iff k _).mpr (hsum k)

theorem finrank_cyclicSubspace_gen_le [FiniteDimensional F V] (i : ι) :
    finrank F (cyclicSubspace A (D.gen i)) ≤ (D.prime i ^ D.exponent i).natDegree :=
  finrank_cyclicSubspace_le ((D.monic i).pow _) (D.aeval_gen i)

theorem finrank_range_le [FiniteDimensional F V] (X : V →ₗ[F] V) (L : Finset ι)
    (hX : ∀ k ∉ L, ∀ w : F[X], X (aeval A w (D.gen k)) = 0) :
    finrank F (LinearMap.range X) ≤ ∑ k ∈ L, (D.prime k ^ D.exponent k).natDegree := by
  classical
  refine (Submodule.finrank_mono ?_).trans ((Submodule.finrank_map_le X _).trans
    ((finrank_biSup_le _ L).trans (Finset.sum_le_sum fun k _ =>
      D.finrank_cyclicSubspace_gen_le k)))
  rintro _ ⟨v, rfl⟩
  obtain ⟨a, rfl⟩ := D.exists_sum v
  refine ⟨∑ k ∈ L, aeval A (a k) (D.gen k),
    Submodule.sum_mem_biSup fun k _ => aeval_mem_cyclicSubspace _ _, ?_⟩
  rw [map_sum, map_sum, ← Finset.sum_subset (Finset.subset_univ L)
    (fun k _ hk => hX k hk (a k))]

theorem sum_update_sub [DecidableEq ι] (g : ι → V) (i j : ι) (c : F[X]) (a : ι → F[X]) :
    ∑ k, aeval A (a k) (Function.update g j (g j - aeval A c (g i)) k) =
      ∑ k, aeval A (a k - (Pi.single i (a j * c) : ι → F[X]) k) (g k) := by
  have h1 : ∀ k, aeval A (a k) (Function.update g j (g j - aeval A c (g i)) k) =
      aeval A (a k) (g k) - (Pi.single j (aeval A (a j * c) (g i)) : ι → V) k := by
    intro k
    by_cases hk : k = j
    · subst hk
      simp [map_mul, mul_apply_eq_comp]
    · simp [hk, Function.update_of_ne]
  simp only [h1, Finset.sum_sub_distrib, map_sub, LinearMap.sub_apply, Finset.sum_pi_single',
    Finset.mem_univ, ite_true, sum_aeval_single]

noncomputable def shear (i j : ι) (hij : i ≠ j) (hp : D.prime i = D.prime j)
    (he : D.exponent i = D.exponent j) (c : F[X]) : CyclicDecomposition A ι := by
  classical
  exact
  { gen := Function.update D.gen j (D.gen j - aeval A c (D.gen i))
    prime := D.prime
    exponent := D.exponent
    monic := D.monic
    irreducible := D.irreducible
    exponent_pos := D.exponent_pos
    exists_sum := fun v => by
      obtain ⟨b, hb⟩ := D.exists_sum v
      refine ⟨b + Pi.single i (b j * c), ?_⟩
      rw [sum_update_sub]
      simp only [Pi.add_apply, Pi.single_eq_of_ne hij.symm, add_zero, add_sub_cancel_right, hb]
    sum_eq_zero_iff := fun a => by
      rw [sum_update_sub, D.sum_eq_zero_iff]
      have hf : D.prime i ^ D.exponent i = D.prime j ^ D.exponent j := by rw [hp, he]
      constructor
      · intro h k
        have hj := h j
        rw [Pi.single_eq_of_ne hij.symm, sub_zero] at hj
        by_cases hk : k = i
        · subst hk
          have hi := h k
          rw [Pi.single_eq_same] at hi
          have := dvd_add hi (dvd_mul_of_dvd_left (hf ▸ hj) c)
          rwa [sub_add_cancel] at this
        · simpa [Pi.single_eq_of_ne hk] using h k
      · intro h k
        by_cases hk : k = i
        · subst hk
          rw [Pi.single_eq_same]
          exact dvd_sub (h k) (dvd_mul_of_dvd_left (hf ▸ h j) c)
        · simpa [Pi.single_eq_of_ne hk] using h k }

theorem shear_gen_of_ne {i j : ι} (hij : i ≠ j) (hp : D.prime i = D.prime j)
    (he : D.exponent i = D.exponent j) (c : F[X]) {k : ι} (hk : k ≠ j) :
    (D.shear i j hij hp he c).gen k = D.gen k := by
  classical
  simp [shear, Function.update_of_ne hk]

theorem shear_gen_self {i j : ι} (hij : i ≠ j) (hp : D.prime i = D.prime j)
    (he : D.exponent i = D.exponent j) (c : F[X]) :
    (D.shear i j hij hp he c).gen j = D.gen j - aeval A c (D.gen i) := by
  classical
  simp [shear]

end CyclicDecomposition

end B0050
