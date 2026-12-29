module

public import B0183.Valuation.DominatingValuation
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.Noetherian

@[expose] public section

noncomputable section

namespace B0183

open IsLocalRing Submodule.IsPrincipal

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsHausdorff (maximalIdeal A) A]

theorem exists_eq_pow_mul_unit {π : A} (hπ : maximalIdeal A = Ideal.span {π})
    {x : A} (hx : x ≠ 0) : ∃ (n : ℕ) (u : A), IsUnit u ∧ x = π ^ n * u := by
  classical
  have he : ∃ n : ℕ, ¬π ^ (n + 1) ∣ x := by
    by_contra! h
    apply hx
    refine IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal A) A) x fun n =>
      SModEq.zero.mpr ?_
    change x ∈ maximalIdeal A ^ n * (⊤ : Ideal A)
    rw [Ideal.mul_top, hπ, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact (pow_dvd_pow π (Nat.le_succ n)).trans (h n)
  let n := Nat.find he
  have hd : π ^ n ∣ x := by
    by_cases hn : n = 0
    · simp [hn]
    exact of_not_not fun h => (Nat.find_min he (show n - 1 < n by omega))
      (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)])
  obtain ⟨u, hu⟩ := hd
  refine ⟨n, u, ?_, hu⟩
  by_contra hnu
  have hmem := (mem_maximalIdeal u).mpr hnu
  rw [hπ, Ideal.mem_span_singleton] at hmem
  apply Nat.find_spec he
  change π ^ (n + 1) ∣ x
  rw [hu, pow_succ]
  exact mul_dvd_mul_left _ hmem

theorem principal_of_maximalIdeal_eq_span {π : A} (hπ : maximalIdeal A = Ideal.span {π}) :
    IsPrincipalIdealRing A := by
  classical
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · rw [hI]
    infer_instance
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hm : ∀ y ∈ I, y ≠ 0 → ∃ n : ℕ, π ^ n ∈ I ∧ π ^ n ∣ y := by
    intro y hy hy0
    obtain ⟨n, u, hu, he⟩ := exists_eq_pow_mul_unit hπ hy0
    refine ⟨n, ?_, u, he⟩
    rw [he] at hy
    exact (Ideal.mul_unit_mem_iff_mem I hu).mp hy
  obtain ⟨n, hn, -⟩ := hm x hx hx0
  have ha : ∃ i : ℕ, π ^ i ∈ I := ⟨n, hn⟩
  refine ⟨⟨π ^ Nat.find ha, le_antisymm ?_
    ((Ideal.span_singleton_le_iff_mem I).mpr (Nat.find_spec ha))⟩⟩
  intro y hy
  rw [Ideal.mem_span_singleton]
  by_cases hy0 : y = 0
  · simp [hy0]
  obtain ⟨l, hl, hly⟩ := hm y hy hy0
  exact (pow_dvd_pow π (Nat.find_min' ha hl)).trans hly

theorem domain_of_maximalIdeal_eq_span {π : A} (hπ : maximalIdeal A = Ideal.span {π})
    (hn : ∀ n : ℕ, π ^ n ≠ 0) : IsDomain A := by
  have : NoZeroDivisors A := by
    refine ⟨fun {x y} h => ?_⟩
    by_contra! hxy
    obtain ⟨n, a, ha, rfl⟩ := exists_eq_pow_mul_unit hπ hxy.1
    obtain ⟨m, b, hb, rfl⟩ := exists_eq_pow_mul_unit hπ hxy.2
    rw [mul_mul_mul_comm, ← pow_add] at h
    exact hn (n + m) ((ha.mul hb).mul_right_cancel (h.trans (zero_mul _).symm))
  exact NoZeroDivisors.to_isDomain _

theorem exists_complete_principal_extension {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] {x : R} (hx : x ≠ 0) (hxu : ¬IsUnit x) :
    ∃ (O : Type u) (_ : CommRing O) (_ : IsDomain O) (_ : IsPrincipalIdealRing O)
      (_ : IsLocalRing O) (_ : IsAdicComplete (maximalIdeal O) O) (ι : R →+* O),
      Function.Injective ι ∧ ι x ∈ maximalIdeal O := by
  obtain ⟨T, _, _, _, _, f, hf, hfx⟩ := exists_principalIdealRing_extension hx hxu
  let O := AdicCompletion (maximalIdeal T) T
  let ρ := algebraMap T O
  let π := generator (maximalIdeal T)
  have he : maximalIdeal T = Ideal.span {π} := (Ideal.span_singleton_generator _).symm
  have hπ : π ≠ 0 := by
    intro hz
    rw [he, hz, Ideal.span_singleton_zero, Ideal.mem_bot] at hfx
    exact hx (hf (hfx.trans (map_zero f).symm))
  have hρ : Function.Injective ρ := by
    have := IsHausdorff.of_isDomain (maximalIdeal T) (maximalIdeal.isMaximal T).ne_top
    exact AdicCompletion.of_injective (maximalIdeal T) T
  have hO : maximalIdeal O = Ideal.span {ρ π} := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    change (maximalIdeal T).map ρ = _
    refine (congrArg (Ideal.map ρ) he).trans ?_
    rw [Ideal.map_span, Set.image_singleton]
  have := principal_of_maximalIdeal_eq_span hO
  have := domain_of_maximalIdeal_eq_span hO (fun n => by
    rw [← map_pow]
    exact (map_ne_zero_iff ρ hρ).mpr (pow_ne_zero n hπ))
  refine ⟨O, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ρ.comp f, hρ.comp hf, ?_⟩
  rw [AdicCompletion.maximalIdeal_eq_map]
  exact Ideal.mem_map_of_mem ρ hfx

end B0183
