module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.Nakayama
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Powerset
import Mathlib.RingTheory.Jacobson.Ideal

@[expose] public section

namespace B0198.RamifiedCharacters

open Pointwise

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
  [IsScalarTower ℤ_[p] ℚ_[p] V]

def IsInvariantLattice {G : Type} [Group G] (ρ : G →* V →ₗ[ℚ_[p]] V) (W : Submodule ℚ_[p] V)
    (L : Submodule ℤ_[p] V) : Prop :=
  L.FG ∧ Submodule.span ℚ_[p] (L : Set V) = W ∧ ∀ g, ∀ x ∈ L, ρ g x ∈ L

def IsEquivariantOn {G : Type} [Group G] (ρ : G →* V →ₗ[ℚ_[p]] V) (W : Submodule ℚ_[p] V)
    (f f' : V →ₗ[ℚ_[p]] V) : Prop :=
  (∀ g, ∀ x ∈ W, f (ρ g x) = ρ g (f x)) ∧ (∀ x ∈ W, f x ∈ W) ∧ (∀ x ∈ W, f' x ∈ W) ∧
    ∀ x ∈ W, f (f' x) = x ∧ f' (f x) = x

theorem padicInt_smul_eq (r : ℤ_[p]) (x : V) : r • x = (r : ℚ_[p]) • x := by
  rw [← IsScalarTower.algebraMap_smul ℚ_[p] r x, PadicInt.algebraMap_apply]

theorem exists_pow_mul_norm_le_one (c : ℚ_[p]) : ∃ a : ℕ, ‖(p : ℚ_[p]) ^ a * c‖ ≤ 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt ‖c‖ hp
  refine ⟨a, ?_⟩
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
  exact ha.le

theorem exists_pow_smul_mem {L : Submodule ℤ_[p] V} {y : V}
    (hy : y ∈ Submodule.span ℚ_[p] (L : Set V)) : ∃ a : ℕ, (p : ℤ_[p]) ^ a • y ∈ L := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact ⟨0, by rwa [pow_zero, one_smul]⟩
  | zero => exact ⟨0, by rw [smul_zero]; exact L.zero_mem⟩
  | add x z _ _ hx hz =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hz
    refine ⟨a + b, ?_⟩
    rw [smul_add, pow_add]
    refine L.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]
      exact L.smul_mem _ ha
    · rw [mul_smul]
      exact L.smul_mem _ hb
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := exists_pow_mul_norm_le_one c
    refine ⟨b + a, ?_⟩
    obtain ⟨r, hr⟩ : ∃ r : ℤ_[p], (r : ℚ_[p]) = (p : ℚ_[p]) ^ b * c :=
      ⟨⟨(p : ℚ_[p]) ^ b * c, hb⟩, rfl⟩
    have e : (p : ℤ_[p]) ^ (b + a) • c • x = r • ((p : ℤ_[p]) ^ a • x) := by
      rw [padicInt_smul_eq, padicInt_smul_eq, padicInt_smul_eq, smul_smul, smul_smul, hr]
      congr 1
      push_cast
      ring
    rw [e]
    exact L.smul_mem _ ha

theorem exists_pow_smul_le {N L : Submodule ℤ_[p] V} (hN : N.FG)
    (h : ∀ y ∈ N, y ∈ Submodule.span ℚ_[p] (L : Set V)) :
    ∃ a : ℕ, ∀ y ∈ N, (p : ℤ_[p]) ^ a • y ∈ L := by
  classical
  obtain ⟨s, rfl⟩ := hN
  have ex : ∀ y ∈ s, ∃ a : ℕ, (p : ℤ_[p]) ^ a • y ∈ L :=
    fun y hy => exists_pow_smul_mem (h y (Submodule.subset_span hy))
  choose! f hf using ex
  refine ⟨s.sup f, fun y hy => ?_⟩
  induction hy using Submodule.span_induction with
  | mem x hx =>
    have hle : f x ≤ s.sup f := Finset.le_sup (f := f) hx
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul]
    exact L.smul_mem _ (hf x hx)
  | zero => rw [smul_zero]; exact L.zero_mem
  | add x z _ _ hx hz => rw [smul_add]; exact L.add_mem hx hz
  | smul c x _ hx =>
    rw [smul_smul, mul_comm, ← smul_smul]
    exact L.smul_mem c hx

set_option linter.unusedSectionVars false in
theorem finite_between {T : Submodule ℤ_[p] V} (hT : T.FG) (a : ℕ) :
    {L : Submodule ℤ_[p] V | (∀ x ∈ T, (p : ℤ_[p]) ^ a • x ∈ L) ∧ L ≤ T}.Finite := by
  obtain ⟨k, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hT
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let φ : (Fin k → ℤ_[p]) → V := fun c => ∑ i, c i • s i
  let red : (Fin k → ℤ_[p]) → (Fin k → ZMod (p ^ a)) := fun c i => PadicInt.toZModPow a (c i)
  let F : Submodule ℤ_[p] V → Set (Fin k → ZMod (p ^ a)) := fun L => red '' {c | φ c ∈ L}
  have memT : ∀ c, φ c ∈ T := by
    intro c
    rw [← hs]
    exact (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).mpr ⟨c, rfl⟩
  have key : ∀ L : Submodule ℤ_[p] V, (∀ x ∈ T, (p : ℤ_[p]) ^ a • x ∈ L) → ∀ c,
      φ c ∈ L ↔ red c ∈ F L := by
    intro L hL c
    constructor
    · intro hc
      exact ⟨c, hc, rfl⟩
    · rintro ⟨d, hd, hred⟩
      have ex : ∀ i, ∃ y : ℤ_[p], y * (p : ℤ_[p]) ^ a = c i - d i := by
        intro i
        rw [← Ideal.mem_span_singleton', ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub]
        have hi := congrFun hred i
        simp only [red] at hi
        rw [hi, sub_self]
      choose y hy using ex
      have e : φ c = φ d + (p : ℤ_[p]) ^ a • φ y := by
        simp only [φ, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [mul_comm ((p : ℤ_[p]) ^ a) (y i), hy i]
        ring
      rw [e]
      exact L.add_mem (show φ d ∈ L from hd) (hL _ (memT y))
  refine Set.Finite.of_finite_image (f := F) (Set.toFinite _) ?_
  rintro L₁ ⟨h₁, l₁⟩ L₂ ⟨h₂, l₂⟩ he
  have expand : ∀ x ∈ T, ∃ c, φ c = x := by
    intro x hx
    rw [← hs] at hx
    exact (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).mp hx
  refine SetLike.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨c, rfl⟩ := expand x (l₁ hx)
    have hF : F L₁ = F L₂ := he
    rw [key L₂ h₂, ← hF]
    exact (key L₁ h₁ c).mp hx
  · obtain ⟨c, rfl⟩ := expand x (l₂ hx)
    have hF : F L₁ = F L₂ := he
    rw [key L₁ h₁, hF]
    exact (key L₂ h₂ c).mp hx

theorem orbit_span_ge {G : Type} [Group G] (ρ : G →* V →ₗ[ℚ_[p]] V)
    {T : Submodule ℤ_[p] V} (hT : T.FG) (hρ : ∀ g, ∀ x ∈ T, ρ g x ∈ T)
    {x₀ x z : V} {a : ℕ} (hz : z ∈ T)
    (h₀ : ∀ t ∈ T, (p : ℤ_[p]) ^ a • t ∈ Submodule.span ℤ_[p] (Set.range fun g => ρ g x₀))
    (hx : x - x₀ = (p : ℤ_[p]) ^ (a + 1) • z) :
    ∀ t ∈ T, (p : ℤ_[p]) ^ a • t ∈ Submodule.span ℤ_[p] (Set.range fun g => ρ g x) := by
  let O := Submodule.span ℤ_[p] (Set.range fun g => ρ g x)
  let N : Submodule ℤ_[p] V := ((p : ℤ_[p]) ^ a) • T
  have hN : N.FG := hT.map _
  have sub : N ≤ O ⊔ IsLocalRing.maximalIdeal ℤ_[p] • N := by
    rw [PadicInt.maximalIdeal_eq_span_p, Submodule.ideal_span_singleton_smul]
    intro y hy
    obtain ⟨t, ht, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    have key : ∀ y ∈ Submodule.span ℤ_[p] (Set.range fun g => ρ g x₀),
        y ∈ O ⊔ (p : ℤ_[p]) • N := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g, rfl⟩ := hy
        show ρ g x₀ ∈ O ⊔ (p : ℤ_[p]) • N
        have e : ρ g x₀ = ρ g x - (p : ℤ_[p]) • ((p : ℤ_[p]) ^ a • ρ g z) := by
          rw [smul_smul, ← pow_succ', ← LinearMap.map_smul_of_tower, ← hx, map_sub]
          abel
        rw [e]
        refine Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨g, rfl⟩))
          (Submodule.mem_sup_right ?_)
        exact Submodule.smul_mem_pointwise_smul _ _ _
          (Submodule.smul_mem_pointwise_smul _ _ _ (hρ g z hz))
      | zero => exact Submodule.zero_mem _
      | add y y' _ _ h h' => exact Submodule.add_mem _ h h'
      | smul r y _ h => exact Submodule.smul_mem _ r h
    exact key _ (h₀ t ht)
  have jac : IsLocalRing.maximalIdeal ℤ_[p] ≤ Ring.jacobson ℤ_[p] := by
    rw [← Ideal.jacobson_bot]
    exact IsLocalRing.maximalIdeal_le_jacobson ⊥
  have le := Submodule.le_of_le_smul_of_le_jacobson hN jac sub
  intro t ht
  exact le (Submodule.smul_mem_pointwise_smul _ _ _ ht)

set_option linter.unusedSectionVars false in
theorem IsEquivariantOn.symm {G : Type} [Group G] {ρ : G →* V →ₗ[ℚ_[p]] V}
    {W : Submodule ℚ_[p] V} {f f' : V →ₗ[ℚ_[p]] V} (h : IsEquivariantOn ρ W f f')
    (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) : IsEquivariantOn ρ W f' f := by
  obtain ⟨eq, mf, mf', inv⟩ := h
  refine ⟨fun g x hx => ?_, mf', mf, fun x hx => ⟨(inv x hx).2, (inv x hx).1⟩⟩
  calc f' (ρ g x) = f' (ρ g (f (f' x))) := by rw [(inv x hx).1]
    _ = f' (f (ρ g (f' x))) := by rw [eq g _ (mf' x hx)]
    _ = ρ g (f' x) := (inv _ (hW g _ (mf' x hx))).2

set_option linter.unusedSectionVars false in
theorem IsEquivariantOn.comp {G : Type} [Group G] {ρ : G →* V →ₗ[ℚ_[p]] V}
    {W : Submodule ℚ_[p] V} {f f' h h' : V →ₗ[ℚ_[p]] V} (hf : IsEquivariantOn ρ W f f')
    (hh : IsEquivariantOn ρ W h h') : IsEquivariantOn ρ W (f ∘ₗ h) (h' ∘ₗ f') := by
  obtain ⟨eqf, mf, mf', invf⟩ := hf
  obtain ⟨eqh, mh, mh', invh⟩ := hh
  refine ⟨fun g x hx => ?_, fun x hx => mf _ (mh x hx), fun x hx => mh' _ (mf' x hx),
    fun x hx => ⟨?_, ?_⟩⟩
  · simp only [LinearMap.comp_apply]
    rw [eqh g x hx, eqf g _ (mh x hx)]
  · simp only [LinearMap.comp_apply]
    rw [(invh _ (mf' x hx)).1, (invf x hx).1]
  · simp only [LinearMap.comp_apply]
    rw [(invf _ (mh x hx)).2, (invh x hx).2]

set_option linter.unusedSectionVars false in
theorem IsInvariantLattice.le {G : Type} [Group G] {ρ : G →* V →ₗ[ℚ_[p]] V}
    {W : Submodule ℚ_[p] V} {L : Submodule ℤ_[p] V} (h : IsInvariantLattice ρ W L) :
    ∀ x ∈ L, x ∈ W := by
  intro x hx
  rw [← h.2.1]
  exact Submodule.subset_span hx

theorem IsInvariantLattice.map {G : Type} [Group G] {ρ : G →* V →ₗ[ℚ_[p]] V}
    {W : Submodule ℚ_[p] V} {L : Submodule ℤ_[p] V} (h : IsInvariantLattice ρ W L)
    {f f' : V →ₗ[ℚ_[p]] V} (hf : IsEquivariantOn ρ W f f') :
    IsInvariantLattice ρ W (L.map (f.restrictScalars ℤ_[p])) := by
  obtain ⟨eq, mapsf, mapsf', inv⟩ := hf
  refine ⟨h.1.map _, ?_, ?_⟩
  · rw [Submodule.map_coe, LinearMap.coe_restrictScalars, Submodule.span_image, h.2.1]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact mapsf x hx
    · intro x hx
      exact ⟨f' x, mapsf' x hx, (inv x hx).1⟩
  · rintro g _ ⟨x, hx, rfl⟩
    refine ⟨ρ g x, h.2.2 g x hx, ?_⟩
    simp only [LinearMap.coe_restrictScalars]
    exact eq g x (h.le x hx)

end B0198.RamifiedCharacters
