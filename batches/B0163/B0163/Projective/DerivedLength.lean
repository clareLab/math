module

public import B0163.Projective.AbelianApprox
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

namespace B0163

open Matrix Statements

open scoped commutatorElement

universe u

theorem finite_abelian_isAdmissible (G : Type*) [CommGroup G] [Fintype G]
    (α : NormalisedCocycle G) : IsAdmissible G α 5944620000 := by
  classical
  obtain ⟨N, hN, hmax⟩ := exists_maximal_isotropic α
  have hNs : IsAdmissible N (α.restrict N) 297231 :=
    isAdmissible_of_symmetric (α.restrict N) (fun n m => (hN n n.2 m m.2).2)
  have h := isAdmissible_extension N α 297231 1 (by norm_num) le_rfl hNs
    (fun S _ hfix inst β => by
      obtain ⟨χ, -, hχ⟩ := hfix hN
      have hSN : ∀ g ∈ S, g ∈ N := fun g hg => hmax g fun n hn => by
        have e := hχ g hg n hn
        rw [mul_inv_cancel_comm] at e
        exact mul_eq_right.1 e
      have : Subsingleton (imageSubgroup N S) := ⟨fun a b => by
        have h1 : ∀ c : imageSubgroup N S, c = 1 := fun c => by
          obtain ⟨s, hs, hsc⟩ := Subgroup.mem_map.1 c.2
          apply Subtype.ext
          rw [← hsc]
          exact (QuotientGroup.eq_one_iff s).2 (hSN s hs)
        rw [h1 a, h1 b]⟩
      exact isAdmissible_of_subsingleton β)
  exact isAdmissible_mono h (by norm_num)

theorem map_derivedSeries_derivedSeries_one (G : Type*) [Group G] (l : ℕ) :
    (Subgroup.derivedSeries (Subgroup.derivedSeries G 1) l).map
      (Subgroup.derivedSeries G 1).subtype = Subgroup.derivedSeries G (l + 1) := by
  induction l with
  | zero =>
    rw [Subgroup.derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  | succ l ih =>
    rw [Subgroup.derivedSeries_succ (G := Subgroup.derivedSeries G 1) l, Subgroup.map_commutator,
      ih, ← Subgroup.derivedSeries_succ (G := G) (l + 1)]

theorem quotient_derivedSeries_one_mul_comm {G : Type*} [Group G]
    (a b : G ⧸ Subgroup.derivedSeries G 1) : a * b = b * a := by
  induction a using QuotientGroup.induction_on with
  | H a =>
  induction b using QuotientGroup.induction_on with
  | H b =>
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  have e : (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ := by
    rw [commutatorElement_def]
    group
  rw [e]
  exact (Subgroup.commutator_mem_commutator (Subgroup.mem_top b⁻¹) (Subgroup.mem_top a⁻¹) :
    ⁅b⁻¹, a⁻¹⁆ ∈ ⁅(⊤ : Subgroup G), ⊤⁆)

theorem isAdmissible_of_derivedSeries (l : ℕ) : ∀ (G : Type u) [Group G] [Fintype G],
    Subgroup.derivedSeries G l = ⊥ → ∀ α : NormalisedCocycle G,
      IsAdmissible G α (2 ^ (48 * l)) := by
  induction l with
  | zero =>
    intro G _ _ hG α
    have h1 : ∀ a : G, a = 1 := fun a => by
      have h := Subgroup.mem_top a
      rw [← Subgroup.derivedSeries_zero, hG] at h
      exact Subgroup.mem_bot.1 h
    have : Subsingleton G := ⟨fun a b => (h1 a).trans (h1 b).symm⟩
    simpa using isAdmissible_of_subsingleton α
  | succ l ih =>
    intro G _ _ hG α
    classical
    have hN' : Subgroup.derivedSeries (Subgroup.derivedSeries G 1) l = ⊥ := by
      have h := map_derivedSeries_derivedSeries_one G l
      rw [hG] at h
      exact (Subgroup.map_eq_bot_iff_of_injective _ (Subgroup.subtype_injective _)).1 h
    have hNadm := ih (Subgroup.derivedSeries G 1) hN' (α.restrict _)
    have h := isAdmissible_extension (Subgroup.derivedSeries G 1) α (2 ^ (48 * l)) (2 ^ 33)
      (one_le_pow₀ (by norm_num)) (by norm_num) hNadm (fun S _ _ inst β => by
        let inst : CommGroup (imageSubgroup (Subgroup.derivedSeries G 1) S) :=
          { (inferInstance : Group (imageSubgroup (Subgroup.derivedSeries G 1) S)) with
            mul_comm := fun a b => Subtype.ext (quotient_derivedSeries_one_mul_comm a.1 b.1) }
        exact isAdmissible_mono (finite_abelian_isAdmissible _ β) (by norm_num))
    refine isAdmissible_mono h ?_
    have ha : (0 : ℝ) ≤ 2 ^ (48 * l) := by positivity
    have hc : (20000 : ℝ) * 2 ^ 33 ≤ 2 ^ 48 := by norm_num
    rw [show 48 * (l + 1) = 48 * l + 48 by ring, pow_add]
    calc (20000 : ℝ) * 2 ^ (48 * l) * 2 ^ 33 = 2 ^ (48 * l) * (20000 * 2 ^ 33) := by ring
      _ ≤ 2 ^ (48 * l) * 2 ^ 48 := mul_le_mul_of_nonneg_left hc ha

end B0163
