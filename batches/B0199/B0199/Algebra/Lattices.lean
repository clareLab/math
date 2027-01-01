module

public import B0199.Cohomology.Maps
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.NumberTheory.Padics.PadicIntegers

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable (p : ℕ) [Fact p.Prime]

def integralCube (n : ℕ) : Set (SpaceP p n) := {x | ∀ i, ‖x i‖ ≤ 1}

theorem norm_p_pow (k : ℕ) : ‖(p : ℚ_[p]) ^ k‖ = ((p : ℝ)⁻¹) ^ k := by
  rw [norm_pow, Padic.norm_p]

theorem exists_pow_norm_mul_le {ι : Type} (s : Finset ι) (c : ι → ℚ_[p]) :
    ∃ k : ℕ, ∀ i ∈ s, ‖(p : ℚ_[p]) ^ k * c i‖ ≤ 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∑ i ∈ s, ‖c i‖ ≤ (p : ℝ) ^ k :=
    pow_unbounded_of_one_lt _ hp |>.imp fun _ h => h.le
  refine ⟨k, fun i hi => ?_⟩
  rw [norm_mul, norm_p_pow]
  have h1 : ‖c i‖ ≤ (p : ℝ) ^ k :=
    le_trans (Finset.single_le_sum (fun j _ => norm_nonneg (c j)) hi) hk
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := by positivity
  calc ((p : ℝ)⁻¹) ^ k * ‖c i‖ ≤ ((p : ℝ)⁻¹) ^ k * (p : ℝ) ^ k := by gcongr
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]

theorem mem_integralCube_iff {n : ℕ} (x : SpaceP p n) :
    x ∈ integralCube p n ↔ ∃ z : Fin n → ℤ_[p], ∀ i, x i = z i :=
  ⟨fun h => ⟨fun i => ⟨x i, h i⟩, fun i => rfl⟩, fun ⟨z, hz⟩ i => by
    rw [hz]
    exact PadicInt.norm_le_one (z i)⟩

def integralCoordinates (n : ℕ) : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] SpaceP p n :=
  LinearMap.pi fun i => (Algebra.linearMap ℤ_[p] ℚ_[p]) ∘ₗ LinearMap.proj i

theorem integralCoordinates_apply {n : ℕ} (z : Fin n → ℤ_[p]) (i : Fin n) :
    integralCoordinates p n z i = z i := rfl

theorem range_integralCoordinates (n : ℕ) :
    (Set.range (integralCoordinates p n)) = integralCube p n := by
  ext x
  rw [mem_integralCube_iff]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, fun i => by rw [← hz]; rfl⟩,
    fun ⟨z, hz⟩ => ⟨z, funext fun i => (hz i).symm⟩⟩

theorem smul_padicInt_eq {n : ℕ} (z : ℤ_[p]) (x : SpaceP p n) :
    z • x = (z : ℚ_[p]) • x := by
  funext i
  rfl

theorem image_integralCube {N m : ℕ} (M₀ : SpaceP p N ≃ₗ[ℚ_[p]] SpaceP p N)
    (r : SpaceP p N →ₗ[ℚ_[p]] SpaceP p m) (hr : Function.Surjective r) :
    ∃ M : SpaceP p m ≃ₗ[ℚ_[p]] SpaceP p m,
      r '' (M₀ '' integralCube p N) = M '' integralCube p m := by
  let Φ : (Fin N → ℤ_[p]) →ₗ[ℤ_[p]] SpaceP p m :=
    ((r ∘ₗ M₀.toLinearMap).restrictScalars ℤ_[p]) ∘ₗ integralCoordinates p N
  have hΦ : (Set.range Φ) = r '' (M₀ '' integralCube p N) := by
    rw [← range_integralCoordinates, Set.image_image, ← Set.range_comp]
    rfl
  have : Module.IsTorsionFree ℤ_[p] (SpaceP p m) :=
    .trans_faithfulSMul ℤ_[p] ℚ_[p] (SpaceP p m)
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ_[p]) (M := LinearMap.range Φ)
  let M : SpaceP p n →ₗ[ℚ_[p]] SpaceP p m := Fintype.linearCombination ℚ_[p]
    (fun i => ((b i : LinearMap.range Φ) : SpaceP p m))
  have hM : ∀ x, M x = ∑ i, x i • ((b i : LinearMap.range Φ) : SpaceP p m) := fun x =>
    Fintype.linearCombination_apply ℚ_[p] _ x
  have hint : ∀ z : Fin n → ℤ_[p], M (integralCoordinates p n z) =
      ((∑ i, z i • b i : LinearMap.range Φ) : SpaceP p m) := by
    intro z
    rw [hM, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, smul_padicInt_eq, integralCoordinates_apply]
  have himage : M '' integralCube p n = Set.range Φ := by
    rw [← range_integralCoordinates, ← Set.range_comp]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact (∑ i, z i • b i : LinearMap.range Φ).2 |>.imp fun w hw => by
        rw [Function.comp_apply, hint, hw]
    · rintro ⟨w, rfl⟩
      refine ⟨b.repr ⟨Φ w, w, rfl⟩, ?_⟩
      rw [Function.comp_apply, hint, b.sum_repr]
  have hinj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨k, hk⟩ := exists_pow_norm_mul_le p Finset.univ x
    let z : Fin n → ℤ_[p] := fun i => ⟨(p : ℚ_[p]) ^ k * x i, hk i (Finset.mem_univ i)⟩
    have hz : M (integralCoordinates p n z) = (p : ℚ_[p]) ^ k • M x := by
      rw [← map_smul]
      congr 1
    rw [hx, smul_zero, hint] at hz
    have hz0 : ∑ i, z i • b i = 0 := Subtype.ext hz
    have := (Fintype.linearIndependent_iff.mp b.linearIndependent) z hz0
    funext i
    have hi := congrArg Subtype.val (this i)
    have hpk : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast
      (Fact.out : p.Prime).ne_zero)
    exact (mul_eq_zero.mp hi).resolve_left hpk
  have hsurj : Function.Surjective M := by
    intro y
    obtain ⟨x, rfl⟩ := hr y
    obtain ⟨u, rfl⟩ := M₀.surjective x
    have hu : u = ∑ j, u j • Pi.single j (1 : ℚ_[p]) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    have hgen : ∀ j, ∃ w, M w = r (M₀ (Pi.single j 1)) := by
      intro j
      have hmem : r (M₀ (Pi.single j 1)) ∈ M '' integralCube p n := by
        rw [himage, hΦ]
        refine ⟨M₀ (Pi.single j 1), ⟨Pi.single j 1, fun i => ?_, rfl⟩, rfl⟩
        by_cases h : i = j
        · subst h
          simp
        · simp [Pi.single_eq_of_ne h]
      obtain ⟨w, -, hw⟩ := hmem
      exact ⟨w, hw⟩
    choose w hw using hgen
    refine ⟨∑ j, u j • w j, ?_⟩
    calc M (∑ j, u j • w j) = ∑ j, u j • M (w j) := by rw [map_sum]; simp only [map_smul]
      _ = ∑ j, u j • r (M₀ (Pi.single j 1)) := by simp only [hw]
      _ = r (M₀ (∑ j, u j • Pi.single j 1)) := by simp only [map_sum, map_smul]
      _ = r (M₀ u) := by rw [← hu]
  have hnm : n = m := by
    have := LinearMap.finrank_range_of_inj hinj
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at this
    exact this.symm
  subst hnm
  exact ⟨LinearEquiv.ofBijective M ⟨hinj, hsurj⟩, by rw [← hΦ, ← himage]; rfl⟩

end B0199.Cyclic
