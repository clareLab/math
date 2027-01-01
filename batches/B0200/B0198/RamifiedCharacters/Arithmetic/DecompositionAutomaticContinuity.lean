module

public import B0198.RamifiedCharacters.Arithmetic.TameQuotient
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField

variable {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [Group Q]

theorem square_surjective_of_odd [ZeroDimensionalSpace G] (odd : oddFiniteQuotients G) :
    Function.Surjective (fun z : G => z ^ 2) := by
  intro g
  let S := Set.range (fun z : G => z ^ 2)
  have cl : IsClosed S := (isCompact_range (show Continuous (fun z : G => z ^ 2) by
    fun_prop)).isClosed
  by_contra ng
  have op : IsOpen ((fun z => g * z) ⁻¹' Sᶜ) := cl.isOpen_compl.preimage (by fun_prop)
  have one : (1 : G) ∈ (fun z => g * z) ⁻¹' Sᶜ := by
    rw [Set.mem_preimage, mul_one]
    exact ng
  obtain ⟨N, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op one
  let q := QuotientGroup.mk' N.toSubgroup
  have cq : Continuous q := continuous_quotient_mk'
  have lq : IsLocallyConstant q := (IsLocallyConstant.of_discrete id).comp_continuous cq
  obtain ⟨k, hk⟩ := odd _ q lq (QuotientGroup.mk'_surjective _)
  have e : q (g⁻¹ * (g ^ (k + 1)) ^ 2) = 1 := by
    rw [map_mul, map_inv, map_pow, map_pow, ← pow_mul,
      show (k + 1) * 2 = Nat.card (G ⧸ N.toSubgroup) + 1 by omega,
      pow_succ, pow_card_eq_one', one_mul, inv_mul_cancel]
  have h := sub ((QuotientGroup.eq_one_iff _).mp e)
  change g * (g⁻¹ * (g ^ (k + 1)) ^ 2) ∉ S at h
  rw [mul_inv_cancel_left] at h
  exact h ⟨_, rfl⟩

theorem odd_quotient_trivial [ZeroDimensionalSpace G] (odd : oddFiniteQuotients G)
    (n : ℕ) (e : ∀ z : Q, z ^ (2 ^ n : ℕ) = 1) (ρ : G →* Q) (g : G) : ρ g = 1 := by
  have roots (i : ℕ) (x : G) : ∃ y : G, y ^ (2 ^ i : ℕ) = x := by
    induction i generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ i ih =>
      obtain ⟨z, rfl⟩ := square_surjective_of_odd odd x
      obtain ⟨y, rfl⟩ := ih z
      exact ⟨y, by rw [pow_succ, pow_mul]⟩
  obtain ⟨z, rfl⟩ := roots n g
  rw [map_pow, e]

theorem procyclic_remainder (x : G) {m : ℕ} (hm : 0 < m) (g : procyclicSubgroup x) :
    ∃ (i : Fin m) (z : G), x ^ i.val * z ^ m = g.val := by
  let f (z : Fin m × G) := x ^ z.1.val * z.2 ^ m
  have cf : Continuous f :=
    ((show Continuous (fun i : Fin m => x ^ i.val) from continuous_of_discreteTopology).comp
      continuous_fst).mul (continuous_snd.pow m)
  have sub : (procyclicSubgroup x : Set G) ⊆ Set.range f := by
    rw [procyclic_closure]
    apply closure_minimal _ (isCompact_range cf).isClosed
    rintro _ ⟨k, rfl⟩
    refine ⟨(⟨k % m, Nat.mod_lt k hm⟩, x ^ (k / m)), ?_⟩
    change x ^ (k % m) * (x ^ (k / m)) ^ m = x ^ k
    rw [← pow_mul, Nat.mul_comm, ← pow_add, Nat.mod_add_div]
  obtain ⟨⟨i, z⟩, h⟩ := sub g.property
  exact ⟨i, z, h⟩

theorem procyclic_product_continuity (x y : G)
    (sur : Function.Surjective (fun p : procyclicSubgroup x × procyclicSubgroup y =>
      (p.1 : G) * (p.2 : G))) {m : ℕ} (hm : 0 < m) (e : ∀ z : Q, z ^ m = 1)
    (ρ : G →* Q) : IsLocallyConstant ρ := by
  classical
  intro S
  let I := {p : Fin m × Fin m // ρ x ^ p.1.val * ρ y ^ p.2.val ∉ S}
  let f (p : I × G × G) :=
    x ^ p.1.val.1.val * p.2.1 ^ m * (y ^ p.1.val.2.val * p.2.2 ^ m)
  have cx : Continuous (fun i : I => x ^ i.val.1.val) := continuous_of_discreteTopology
  have cy : Continuous (fun i : I => y ^ i.val.2.val) := continuous_of_discreteTopology
  have cf : Continuous f := ((cx.comp continuous_fst).mul
    ((continuous_fst.comp continuous_snd).pow m)).mul
      ((cy.comp continuous_fst).mul ((continuous_snd.comp continuous_snd).pow m))
  have eq : (ρ ⁻¹' S)ᶜ = Set.range f := by
    ext g
    constructor
    · intro hg
      obtain ⟨⟨a, b⟩, rfl⟩ := sur g
      obtain ⟨i, u, eu⟩ := procyclic_remainder x hm a
      obtain ⟨j, v, ev⟩ := procyclic_remainder y hm b
      change ρ (a.val * b.val) ∉ S at hg
      rw [← eu, ← ev, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
        e, e, mul_one, mul_one] at hg
      exact ⟨(⟨(i, j), hg⟩, u, v), congrArg₂ (· * ·) eu ev⟩
    rintro ⟨⟨i, u, v⟩, rfl⟩
    change ρ (x ^ i.val.1.val * u ^ m * (y ^ i.val.2.val * v ^ m)) ∉ S
    simpa only [map_mul, map_pow, e, mul_one] using i.property
  rw [← isClosed_compl_iff, eq]
  exact (isCompact_range cf).isClosed

theorem decomposition_automatic_continuity : Statements.DecompositionAutomaticContinuity := by
  intro F L _ _ _ _ _ p P odd prime lies D n Q _ hQ ρ
  have : CompactSpace D := isCompact_iff_compactSpace.mp
    (decomposition_closed (F := F) P).isCompact
  obtain ⟨N, norm, cl, ho, _, x, y, _, _, _, _, form, _⟩ :=
    tame_quotient F L p P odd prime lies
  have : CompactSpace N := isCompact_iff_compactSpace.mp cl.isCompact
  have ker : N ≤ ρ.ker := fun g hg =>
    odd_quotient_trivial ho n hQ (ρ.comp N.subtype) ⟨g, hg⟩
  let f := QuotientGroup.lift N ρ ker
  have cf := procyclic_product_continuity _ _ form.2 (by positivity) hQ f
  exact cf.comp_continuous (show Continuous (QuotientGroup.mk' N) from continuous_quotient_mk')

end B0198.RamifiedCharacters
