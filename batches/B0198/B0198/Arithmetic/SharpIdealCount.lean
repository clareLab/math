module

public import B0198.Arithmetic.SharpSector

public section

namespace B0198.Arithmetic

open Finset NumberField Filter
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K]

theorem rayCount_eq_of_equivalent {m I J : IntegralIdeal K} (h : rayEquivalent m I J)
    (P : IntegralIdeal K → Prop) (Y : ℝ) : rayCount m I P Y = rayCount m J P Y := by
  unfold rayCount
  congr 2
  ext L
  simp only [mem_filter]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun g => g.trans h, fun g => g.trans h.symm⟩

theorem sharp_rayClasses (m : IntegralIdeal K) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : IntegralIdeal K, IsCoprime J.val m.val →
      ∀ Y : ℝ, 1 ≤ Y → |rayCount m J (fun _ => True) Y - rayCoefficient m * Y| ≤
        C * Y ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) := by
  have := finite_rayClass m
  let _ := Fintype.ofFinite (RayClass m)
  have he (c : RayClass m) :=
    rayCount_sharp m (representative c) (representative_coprime c)
  unfold PowerSaving at he
  choose C hp hc using he
  refine ⟨(∑ c, C c) + 1,
    add_pos_of_nonneg_of_pos (sum_nonneg fun c _ => (hp c).le) one_pos, fun J hj Y hy => ?_⟩
  let c := classOfIdeal m J hj
  rw [rayCount_eq_of_equivalent (representative_classOfIdeal hj)]
  have hl : C c ≤ ∑ i, C i := single_le_sum (f := C) (fun i _ => (hp i).le) (mem_univ c)
  have ht := one_pos.trans_le hy
  exact (hc c Y hy).trans (mul_le_mul_of_nonneg_right
    (hl.trans (le_add_of_nonneg_right zero_le_one)) (by positivity))

theorem rayClassCount : Statements.RayClassCount := by
  apply rayClassCount_of_power_saving
  intro K _ _ m
  obtain ⟨C, hc, he⟩ := sharp_rayClasses m
  exact ⟨_, C, rayCoefficient_pos m, hc, he⟩

theorem ideal_count_eq_ray_sum [Fintype (RayClass (1 : IntegralIdeal K))] (Y : ℝ) :
    ((idealsUpTo K Y).card : ℝ) =
      ∑ c : RayClass (1 : IntegralIdeal K), rayCount 1 (representative c) (fun _ => True) Y := by
  rw [← ray_count_sum]
  congr 2
  ext I
  simp only [mem_biUnion, rayIdeals, mem_filter]
  constructor
  · intro hi
    have hc : IsCoprime I.val (1 : IntegralIdeal K).val := isCoprime_one_right
    exact ⟨classOfIdeal _ I hc, mem_univ _, hi, trivial, representative_classOfIdeal hc⟩
  · rintro ⟨_, _, hi⟩
    exact hi.1

theorem idealCount_powerSaving (K : Type*) [Field K] [NumberField K] :
    PowerSaving (Module.finrank ℚ K) (fun Y => ((idealsUpTo K Y).card : ℝ))
      (dedekindZeta_residue K) := by
  let m : IntegralIdeal K := 1
  have := finite_rayClass m
  let _ := Fintype.ofFinite (RayClass m)
  have h := powerSaving_sum fun c : RayClass m =>
    rayCount_sharp m (representative c) (representative_coprime c)
  have he : PowerSaving (Module.finrank ℚ K) (fun Y => ((idealsUpTo K Y).card : ℝ))
      (Fintype.card (RayClass m) * rayCoefficient m) := by
    simp_rw [ideal_count_eq_ray_sum]
    exact h
  obtain ⟨C, hc, hl⟩ := he
  have hd : 0 < 1 / (Module.finrank ℚ K : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  have ha := tendsto_nhds_unique (idealCount_limit K) (limit_of_power_saving hd hl)
  rw [ha]
  exact ⟨C, hc, hl⟩

theorem sharpIdealCount : Statements.SharpIdealCount := by
  intro K _ _
  obtain ⟨C, hc, he⟩ := idealCount_powerSaving K
  exact ⟨_, C, dedekindZeta_residue_pos K, hc, he⟩

end B0198.Arithmetic
