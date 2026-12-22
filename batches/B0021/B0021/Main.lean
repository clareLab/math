module

public import B0021.Statements.Main
public import B0021.Tensor.FamilyGrouped
public import B0021.Tensor.ThreeTwo
public import B0021.Bounds.Upper
import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

namespace B0021

open Statements Finset Filter Topology

universe u

private theorem mem_map_univ {N : ℕ} (r : Fin N → Graph) (k : Fin N) : r k ∈ univ.val.map r :=
  Multiset.mem_map_of_mem r (mem_univ k)

theorem rateBounds : RateBounds.{u} := by
  intro n hn
  obtain ⟨j, hj, hjn⟩ : ∃ j, 0 < j ∧ n ≤ 3 * j := ⟨(n + 2) / 3, by omega, by omega⟩
  obtain ⟨p, q, hpq⟩ := exists_twoThirdsPair j hj
  obtain ⟨N, p', q', hN, rfl, rfl⟩ := exists_enum_pair hpq.card_eq
  have hN0 : 0 < N := hN ▸ hpq.card_pos
  have hp : ∀ k e, p' k e ≤ 4 * (3 * j) + 1 := fun k e =>
    hpq.le_bound _ (Multiset.mem_add.mpr (Or.inl (mem_map_univ p' k))) e
  have hq : ∀ k e, q' k e ≤ 4 * (3 * j) + 1 := fun k e =>
    hpq.le_bound _ (Multiset.mem_add.mpr (Or.inr (mem_map_univ q' k))) e
  have : NeZero ((N + 1) ^ 2) := ⟨pow_ne_zero 2 N.succ_ne_zero⟩
  refine ⟨Fin N × (Fin 6 × Fin (4 * (3 * j) + 1) → LocalIndex ((N + 1) ^ 2)), inferInstance,
    graphFamilyTensor ((N + 1) ^ 2) _ p', graphFamilyTensor ((N + 1) ^ 2) _ q',
    graphFamilyTensor_le_one _ _ p', graphFamilyTensor_le_one _ _ q',
    fun c hc => graphFamilyTensor_grouped _ _ hp hq hpq.merge hc,
    fun K _ => ⟨restricts_graphFamilyTensor_three_two K _ _ hq hp hpq.blocks',
      restricts_graphFamilyTensor_three_two K _ _ hp hq hpq.blocks,
      fun π m h => ⟨fun hr => ?_, fun hr => ?_⟩⟩⟩
  · exact exponent_bound_mono hjn (by omega)
      (graphFamilyTensor_upper _ _ hN0 le_rfl hp hq π (hpq.obstruction π.symm).1 m h hr)
  · exact exponent_bound_mono hjn (by omega)
      (graphFamilyTensor_upper _ _ hN0 le_rfl hq hp π (hpq.obstruction π.symm).2 m h hr)

private theorem bound_eq (n : ℕ) (hn : 0 < n) :
    ((2 * n + 1 : ℕ) : ENNReal) / ((3 * n : ℕ) : ENNReal) =
      2 / 3 + ((3 * n : ℕ) : ENNReal)⁻¹ := by
  have h0 : (n : ENNReal) ≠ 0 := by exact_mod_cast hn.ne'
  have ht : (n : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top n
  push_cast
  rw [← ENNReal.mul_div_mul_left 2 3 h0 ht, ← one_div, mul_comm (n : ENNReal) 2,
    mul_comm (n : ENNReal) 3, ENNReal.div_add_div_same]

private theorem tendsto_bound :
    Tendsto (fun k : ℕ => (2 / 3 : ENNReal) + ((3 * (k + 1) : ℕ) : ENNReal)⁻¹) atTop
      (𝓝 (2 / 3)) := by
  have h : Tendsto (fun k : ℕ => 3 * (k + 1)) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 3 * (k + 1) by omega) tendsto_id
  simpa only [add_zero, Function.comp_def] using
    (ENNReal.tendsto_inv_nat_nhds_zero.comp h).const_add (2 / 3 : ENNReal)

private theorem tendsto_two_thirds {f : ℕ → ENNReal} (hl : ∀ k, 2 / 3 ≤ f k)
    (hu : ∀ k, f k ≤ 2 / 3 + ((3 * (k + 1) : ℕ) : ENNReal)⁻¹) :
    Tendsto f atTop (𝓝 (2 / 3)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_bound hl hu

variable {K : Type*} [CommSemiring K] {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem two_thirds_le {S : Tensor ι K} {T : Tensor κ K}
    (hr : Restricts (tensorPower S 3) (tensorPower T 2)) : 2 / 3 ≤ conversionRate S T := by
  have h := le_conversionRate (by norm_num : 0 < 3) hr
  exact_mod_cast h

private theorem rate_le_bound {n : ℕ} (hn : 0 < n) {S : Tensor ι K} {T : Tensor κ K}
    (hb : ∀ m h, Restricts (tensorPower S m) (tensorPower T h) →
      6 * n * h ≤ (4 * n + 2) * m) :
    conversionRate S T ≤ 2 / 3 + ((3 * n : ℕ) : ENNReal)⁻¹ := by
  rw [← bound_eq n hn]
  refine conversionRate_le (by omega) fun m h hr => ?_
  have hmh := hb m h hr
  refine Nat.le_of_mul_le_mul_left ?_ (by norm_num : 0 < 2)
  calc 2 * (3 * n * h) = 6 * n * h := by ring
    _ ≤ (4 * n + 2) * m := hmh
    _ = 2 * ((2 * n + 1) * m) := by ring

theorem rateLimit_of_rateBounds (h : RateBounds.{u}) : RateLimit.{u} := by
  choose ι hι S T _ _ hG hK using fun k : ℕ => h (k + 1) k.succ_pos
  refine ⟨ι, hι, S, T, hG, fun K _ => ⟨fun k => ⟨two_thirds_le (hK k K).1,
    two_thirds_le (hK k K).2.1⟩, ?_, ?_, ?_, ?_⟩⟩
  · exact tendsto_two_thirds (fun k => two_thirds_le (hK k K).1) fun k =>
      rate_le_bound k.succ_pos fun m h hr => ((hK k K).2.2 1 m h).1 (by rwa [relabel_one])
  · exact tendsto_two_thirds (fun k => two_thirds_le (hK k K).2.1) fun k =>
      rate_le_bound k.succ_pos fun m h hr => ((hK k K).2.2 1 m h).2 (by rwa [relabel_one])
  · exact tendsto_two_thirds
      (fun k => (two_thirds_le (hK k K).1).trans (le_iSup_of_le 1 (by rw [relabel_one])))
      fun k => iSup_le fun π =>
        rate_le_bound k.succ_pos fun m h hr => ((hK k K).2.2 π m h).1 hr
  · exact tendsto_two_thirds
      (fun k => (two_thirds_le (hK k K).2.1).trans (le_iSup_of_le 1 (by rw [relabel_one])))
      fun k => iSup_le fun π =>
        rate_le_bound k.succ_pos fun m h hr => ((hK k K).2.2 π m h).2 hr

theorem rateLimit : RateLimit.{u} := rateLimit_of_rateBounds rateBounds

end B0021
