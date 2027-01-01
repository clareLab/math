module

public import B0198.RamifiedCharacters.Algebra.ReductionModuloTwo
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.SpecificLimits.Basic

public section

namespace B0198.RamifiedCharacters

open Filter Topology

theorem relIndex_le_of_fibres {A : Type} [AddGroup A] {H K : AddSubgroup A} {R : Type}
    [Finite R] (φ : K → R) (h : ∀ a b, φ a = φ b → -(a : A) + b ∈ H) :
    H.relIndex K ≠ 0 ∧ H.relIndex K ≤ Nat.card R := by
  let f : K ⧸ H.addSubgroupOf K → R := fun q => φ (Quotient.out q)
  have inj : Function.Injective f := by
    intro q q' e
    rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.out_eq' q', QuotientAddGroup.eq,
      AddSubgroup.mem_addSubgroupOf]
    simpa using h _ _ e
  have : Finite (K ⧸ H.addSubgroupOf K) := Finite.of_injective f inj
  exact ⟨AddSubgroup.index_ne_zero_iff_finite.mpr this, Nat.card_le_card_of_injective f inj⟩

def powerMultiples (d k : ℕ) : AddSubgroup (Fin d → ℤ_[2]) where
  carrier := {z | ∀ i, (2 : ℤ_[2]) ^ k ∣ z i}
  zero_mem' := fun _ => dvd_zero _
  add_mem' := fun ha hb i => dvd_add (ha i) (hb i)
  neg_mem' := fun ha i => (dvd_neg).mpr (ha i)

theorem powerMultiples_isOpen (d k : ℕ) : IsOpen (powerMultiples d k : Set (Fin d → ℤ_[2])) := by
  apply AddSubgroup.isOpen_of_mem_nhds (g := 0)
  have pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := zpow_pos two_pos _
  filter_upwards [Metric.ball_mem_nhds (0 : Fin d → ℤ_[2]) pos] with z hz i
  rw [mem_ball_zero_iff] at hz
  have le : ‖z i‖ ≤ ((2 : ℕ) : ℝ) ^ (-(k : ℤ)) := by
    have := (norm_le_pi_norm z i).trans hz.le
    simpa using this
  have := (PadicInt.norm_le_pow_iff_mem_span_pow (z i) k).mp le
  rw [Ideal.mem_span_singleton] at this
  simpa using this

theorem card_le_index_of_le_powerMultiples {d k : ℕ} {X : AddSubgroup (Fin d → ℤ_[2])}
    (hX : X.index ≠ 0) (hle : X ≤ powerMultiples d k) : (2 ^ k) ^ d ≤ X.index := by
  have : Finite ((Fin d → ℤ_[2]) ⧸ X) := AddSubgroup.index_ne_zero_iff_finite.mp hX
  let f : (Fin d → Fin (2 ^ k)) → (Fin d → ℤ_[2]) ⧸ X :=
    fun v => QuotientAddGroup.mk fun i => ((v i : ℕ) : ℤ_[2])
  have inj : Function.Injective f := by
    intro v v' e
    have mem := hle (QuotientAddGroup.eq.mp e)
    funext i
    have h := mem i
    have hk : PadicInt.toZModPow k (-((v i : ℕ) : ℤ_[2]) + ((v' i : ℕ) : ℤ_[2])) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      simpa using h
    rw [map_add, map_neg, map_natCast, map_natCast, neg_add_eq_zero,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (v i).isLt,
      Nat.mod_eq_of_lt (v' i).isLt] at hk
    exact Fin.ext hk
  have := Nat.card_le_card_of_injective f inj
  rwa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this

theorem exists_pow_lt (N d m : ℕ) (h : N < 2 ^ d) : ∃ k, N ^ (m + k) < (2 ^ k) ^ d := by
  rcases Nat.eq_zero_or_pos N with rfl | pos
  · exact ⟨1, by rw [zero_pow (by omega)]; positivity⟩
  have Npos : (0 : ℝ) < N := by exact_mod_cast pos
  have r0 : (0 : ℝ) < N / (N + 1) := by positivity
  have r1 : (N : ℝ) / (N + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (pow_pos Npos m)) r1
  refine ⟨k, ?_⟩
  have real : (N : ℝ) ^ m * (N : ℝ) ^ k < ((N : ℝ) + 1) ^ k := by
    rw [div_pow, div_lt_iff₀ (by positivity)] at hk
    have := mul_lt_mul_of_pos_left hk (pow_pos Npos m)
    rwa [← mul_assoc, mul_inv_cancel₀ (pow_pos Npos m).ne', one_mul] at this
  have nat : N ^ m * N ^ k < (N + 1) ^ k := by exact_mod_cast real
  calc N ^ (m + k) = N ^ m * N ^ k := pow_add N m k
    _ < (N + 1) ^ k := nat
    _ ≤ (2 ^ d) ^ k := Nat.pow_le_pow_left h k
    _ = (2 ^ k) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm]

section Dimension

variable {G : Type} {n d : ℕ} (ρ : G → (Fin n → ℚ_[2]) →ₗ[ℚ_[2]] (Fin n → ℚ_[2]))
  (Z : Submodule ℚ_[2] (G → Fin n → ℚ_[2])) (u : Fin d → G → Fin n → ℚ_[2])

theorem combination_mem (hu : ∀ i, u i ∈ Z) (c : Fin d → ℚ_[2]) :
    (fun g => ∑ i, c i • u i g) ∈ Z := by
  have e : (fun g => ∑ i, c i • u i g) = ∑ i, c i • u i := by
    funext g
    simp [Finset.sum_apply]
  rw [e]
  exact Z.sum_mem fun i _ => Z.smul_mem _ (hu i)

theorem combination_integral (hi : ∀ i g j, ‖u i g j‖ ≤ 1) (z : Fin d → ℤ_[2]) (g : G)
    (j : Fin n) : ‖(∑ i, (z i : ℚ_[2]) • u i g) j‖ ≤ 1 := by
  rw [Finset.sum_apply]
  apply Finset.sum_induction _ (fun v : ℚ_[2] => ‖v‖ ≤ 1) (fun _ _ => norm_add_le_one)
    (by simp)
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  have hz : ‖((z i : ℤ_[2]) : ℚ_[2])‖ ≤ 1 := (z i).norm_le_one
  calc ‖((z i : ℤ_[2]) : ℚ_[2])‖ * ‖u i g j‖ ≤ 1 * 1 :=
        mul_le_mul hz (hi i g j) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

def divisibleCombinations (m : ℕ) : AddSubgroup (Fin d → ℤ_[2]) where
  carrier := {z | ∃ w ∈ Z, (∀ g i, ‖w g i‖ ≤ 1) ∧ ∃ x : Fin n → ℚ_[2],
    ∀ g, ∑ i, (z i : ℚ_[2]) • u i g = (2 : ℚ_[2]) ^ m • w g + (ρ g x - x)}
  zero_mem' := ⟨0, Z.zero_mem, by simp, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨w, hw, iw, x, hx⟩ ⟨w', hw', iw', x', hx'⟩
    refine ⟨w + w', Z.add_mem hw hw', fun g i => norm_add_le_one (iw g i) (iw' g i), x + x',
      fun g => ?_⟩
    simp only [Pi.add_apply, PadicInt.coe_add, add_smul, Finset.sum_add_distrib, hx, hx',
      map_add, smul_add]
    abel
  neg_mem' := by
    rintro a ⟨w, hw, iw, x, hx⟩
    refine ⟨-w, Z.neg_mem hw, fun g i => by simpa using iw g i, -x, fun g => ?_⟩
    simp only [Pi.neg_apply, PadicInt.coe_neg, neg_smul, Finset.sum_neg_distrib, hx, map_neg,
      smul_neg]
    abel

variable {ρ Z u}

theorem powerMultiples_le (hu : ∀ i, u i ∈ Z) (hi : ∀ i g j, ‖u i g j‖ ≤ 1) (m : ℕ) :
    powerMultiples d m ≤ divisibleCombinations ρ Z u m := by
  intro z hz
  choose y hy using hz
  refine ⟨fun g => ∑ i, (y i : ℚ_[2]) • u i g, combination_mem Z u hu _,
    combination_integral u hi y, 0, fun g => ?_⟩
  simp only [map_zero, sub_zero, add_zero, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hy i]
  simp [coe_two]

theorem divisibleCombinations_zero (hu : ∀ i, u i ∈ Z) (hi : ∀ i g j, ‖u i g j‖ ≤ 1) :
    divisibleCombinations ρ Z u 0 = ⊤ := by
  apply eq_top_iff.mpr
  intro z _
  apply powerMultiples_le hu hi 0
  intro i
  simp

theorem divisibleCombinations_succ_le (m : ℕ) :
    divisibleCombinations ρ Z u (m + 1) ≤ divisibleCombinations ρ Z u m := by
  rintro z ⟨w, hw, iw, x, hx⟩
  refine ⟨(2 : ℚ_[2]) • w, Z.smul_mem _ hw, fun g i => norm_two_mul_le (iw g i), x,
    fun g => ?_⟩
  rw [hx g, pow_succ, mul_smul]
  rfl

theorem divisibleCombinations_antitone :
    Antitone (divisibleCombinations ρ Z u) :=
  antitone_nat_of_succ_le divisibleCombinations_succ_le

theorem divisibleCombinations_isClosed (hu : ∀ i, u i ∈ Z) (hi : ∀ i g j, ‖u i g j‖ ≤ 1)
    (m : ℕ) : IsClosed (divisibleCombinations ρ Z u m : Set (Fin d → ℤ_[2])) :=
  AddSubgroup.isClosed_of_isOpen _
    (AddSubgroup.isOpen_mono (powerMultiples_le hu hi m) (powerMultiples_isOpen d m))

theorem divisibleCombinations_relIndex (R : Set (G → Fin n → ZMod (2 ^ 1))) (hR : R.Finite)
    (hRmem : ∀ w ∈ Z, (∀ g i, ‖w g i‖ ≤ 1) → (fun g i => reduction 1 (w g i)) ∈ R) (m : ℕ) :
    (divisibleCombinations ρ Z u (m + 1)).relIndex (divisibleCombinations ρ Z u m) ≠ 0 ∧
      (divisibleCombinations ρ Z u (m + 1)).relIndex (divisibleCombinations ρ Z u m) ≤
        R.ncard := by
  have : Finite R := hR.to_subtype
  rw [← Nat.card_coe_set_eq]
  let φ : divisibleCombinations ρ Z u m → R := fun z =>
    ⟨fun g i => reduction 1 (z.property.choose g i),
      hRmem _ z.property.choose_spec.1 z.property.choose_spec.2.1⟩
  refine relIndex_le_of_fibres φ fun a b e => ?_
  obtain ⟨wa, za, ia, xa, ha⟩ := a.property
  obtain ⟨hwa, iwa, xa', hxa⟩ := a.property.choose_spec
  obtain ⟨hwb, iwb, xb', hxb⟩ := b.property.choose_spec
  set wa' := a.property.choose
  set wb' := b.property.choose
  have red : ∀ g i, reduction 1 (wb' g i) = reduction 1 (wa' g i) := fun g i =>
    (congrFun (congrFun (congrArg Subtype.val e) g) i).symm
  choose t ht et using fun g i => reduction_eq (iwb g i) (iwa g i) (red g i)
  have tZ : t = (2 : ℚ_[2])⁻¹ • (wb' - wa') := by
    funext g i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, et g i]
    field_simp
  refine ⟨t, ?_, ht, xb' - xa', fun g => ?_⟩
  · rw [tZ]
    exact Z.smul_mem _ (Z.sub_mem hwb hwa)
  have et' : wb' g - wa' g = (2 : ℚ_[2]) • t g := funext fun i => by
    simp [et g i]
  simp only [Pi.add_apply, Pi.neg_apply,
    PadicInt.coe_add, PadicInt.coe_neg, add_smul, neg_smul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, hxa g, hxb g, map_sub]
  rw [pow_succ, mul_smul, ← et', smul_sub]
  abel

theorem divisibleCombinations_index (R : Set (G → Fin n → ZMod (2 ^ 1))) (hR : R.Finite)
    (hRmem : ∀ w ∈ Z, (∀ g i, ‖w g i‖ ≤ 1) → (fun g i => reduction 1 (w g i)) ∈ R)
    (hu : ∀ i, u i ∈ Z) (hi : ∀ i g j, ‖u i g j‖ ≤ 1) (m : ℕ) :
    (divisibleCombinations ρ Z u m).index ≠ 0 ∧
      (divisibleCombinations ρ Z u m).index ≤ R.ncard ^ m := by
  induction m with
  | zero =>
    rw [divisibleCombinations_zero hu hi, AddSubgroup.index_top]
    simp
  | succ m ih =>
    obtain ⟨h0, h1⟩ := divisibleCombinations_relIndex (ρ := ρ) (u := u) R hR hRmem m
    rw [← AddSubgroup.relIndex_mul_index (divisibleCombinations_succ_le m)]
    refine ⟨mul_ne_zero h0 ih.1, ?_⟩
    rw [pow_succ']
    exact Nat.mul_le_mul h1 ih.2

theorem divisibleCombinations_descent {m : ℕ}
    (h : ∀ z ∈ divisibleCombinations ρ Z u m, ∀ i, (2 : ℤ_[2]) ∣ z i) (k : ℕ) :
    ∀ z ∈ divisibleCombinations ρ Z u (m + k),
      ∃ y ∈ divisibleCombinations ρ Z u m, ∀ i, z i = 2 ^ k * y i := by
  induction k with
  | zero => exact fun z hz => ⟨z, hz, fun i => by simp⟩
  | succ k ih =>
    intro z hz
    have hzm : z ∈ divisibleCombinations ρ Z u m :=
      divisibleCombinations_antitone (Nat.le_add_right m (k + 1)) hz
    choose y hy using h z hzm
    have hyk : y ∈ divisibleCombinations ρ Z u (m + k) := by
      obtain ⟨w, hw, iw, x, hx⟩ := hz
      refine ⟨w, hw, iw, (2 : ℚ_[2])⁻¹ • x, fun g => ?_⟩
      have e : ∑ i, (z i : ℚ_[2]) • u i g = (2 : ℚ_[2]) • ∑ i, (y i : ℚ_[2]) • u i g := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hy i, smul_smul]
        simp [coe_two]
      have e2 := hx g
      rw [e, ← add_assoc m k 1, pow_succ, mul_comm, mul_smul] at e2
      have e3 := congrArg (fun v => (2 : ℚ_[2])⁻¹ • v) e2
      simp only [smul_add, smul_smul, inv_mul_cancel₀ (two_ne_zero' ℚ_[2]), one_smul] at e3
      rw [e3, map_smul, smul_sub, ← mul_assoc, inv_mul_cancel₀ (two_ne_zero' ℚ_[2]), one_mul]
    obtain ⟨y', hy', ey⟩ := ih y hyk
    refine ⟨y', hy', fun i => ?_⟩
    rw [hy i, ey i, pow_succ]
    ring

theorem divisibleCombinations_nondivisible (R : Set (G → Fin n → ZMod (2 ^ 1)))
    (hR : R.Finite)
    (hRmem : ∀ w ∈ Z, (∀ g i, ‖w g i‖ ≤ 1) → (fun g i => reduction 1 (w g i)) ∈ R)
    (hu : ∀ i, u i ∈ Z) (hi : ∀ i g j, ‖u i g j‖ ≤ 1) (hN : R.ncard < 2 ^ d) (m : ℕ) :
    ∃ z ∈ divisibleCombinations ρ Z u m, ¬ ∀ i, (2 : ℤ_[2]) ∣ z i := by
  by_contra hc
  push Not at hc
  obtain ⟨k, hk⟩ := exists_pow_lt R.ncard d m hN
  have hle : divisibleCombinations ρ Z u (m + k) ≤ powerMultiples d k := by
    intro z hz i
    obtain ⟨y, -, hy⟩ := divisibleCombinations_descent hc k z hz
    exact ⟨y i, hy i⟩
  obtain ⟨h0, h1⟩ := divisibleCombinations_index R hR hRmem hu hi (m + k)
  have := card_le_index_of_le_powerMultiples h0 hle
  omega

theorem combination_coboundary
    (z : Fin d → ℤ_[2]) (hz : ∀ m, z ∈ divisibleCombinations ρ Z u m) :
    ∃ x, ∀ g, ∑ i, (z i : ℚ_[2]) • u i g = ρ g x - x := by
  let δ : (Fin n → ℚ_[2]) →ₗ[ℚ_[2]] (G → Fin n → ℚ_[2]) :=
    { toFun := fun x g => ρ g x - x
      map_add' := fun x y => by
        funext g
        simp only [map_add, Pi.add_apply]
        abel
      map_smul' := fun c x => by
        funext g
        simp [smul_sub] }
  let B := LinearMap.range δ
  have closed : IsClosed (B : Set (G → Fin n → ℚ_[2])) := B.isClosed_of_finiteDimensional
  let U : G → Fin n → ℚ_[2] := fun g => ∑ i, (z i : ℚ_[2]) • u i g
  choose w hw iw x hx using hz
  have mem (m : ℕ) : (fun g => U g - (2 : ℚ_[2]) ^ m • w m g) ∈ B :=
    ⟨x m, funext fun g => by simp [δ, U, hx m g]⟩
  have lim : Tendsto (fun m => fun g => U g - (2 : ℚ_[2]) ^ m • w m g) atTop (𝓝 U) := by
    rw [tendsto_pi_nhds]
    intro g
    rw [tendsto_pi_nhds]
    intro j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2⁻¹ : ℝ) < 1))
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel_left, norm_neg,
      norm_mul, norm_pow, norm_two]
    exact mul_le_of_le_one_right (by positivity) (iw m g j)
  obtain ⟨y, hy⟩ := closed.mem_of_tendsto lim (Eventually.of_forall mem)
  exact ⟨y, fun g => (congrFun hy g).symm⟩

end Dimension

theorem reduction_dimension_bound : Statements.ReductionDimensionBound := by
  intro G n ρ Z bounded R hR d u hu ind
  choose c hc hci using fun i => bounded (u i) (hu i)
  let v : Fin d → G → Fin n → ℚ_[2] := fun i => c i • u i
  have hv : ∀ i, v i ∈ Z := fun i => Z.smul_mem _ (hu i)
  have hvi : ∀ i g j, ‖v i g j‖ ≤ 1 := fun i g j => hci i g j
  have indv : ∀ a : Fin d → ℚ_[2], (∃ x, ∀ g, ∑ i, a i • v i g = ρ g x - x) → a = 0 := by
    rintro a ⟨x, hx⟩
    have h := ind (fun i => a i * c i) ⟨x, fun g => by
      rw [← hx g]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [v, mul_smul]⟩
    funext i
    have := congrFun h i
    exact (mul_eq_zero.mp this).resolve_right (hc i)
  have hRmem : ∀ w ∈ Z, (∀ g i, ‖w g i‖ ≤ 1) → (fun g i => reduction 1 (w g i)) ∈ R :=
    fun w hw iw => ⟨w, hw, iw, fun _ _ => rfl⟩
  by_contra hlt
  push Not at hlt
  have nonempty (m : ℕ) := divisibleCombinations_nondivisible (ρ := ρ) R hR hRmem hv hvi hlt m
  let t : ℕ → Set (Fin d → ℤ_[2]) := fun m =>
    (divisibleCombinations ρ Z v m : Set (Fin d → ℤ_[2])) ∩ (powerMultiples d 1 : Set _)ᶜ
  have closed (m : ℕ) : IsClosed (t m) :=
    (divisibleCombinations_isClosed hv hvi m).inter (powerMultiples_isOpen d 1).isClosed_compl
  have inter := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun m => Set.inter_subset_inter_left _ (divisibleCombinations_succ_le m))
    (fun m => by
      obtain ⟨z, hz, hnd⟩ := nonempty m
      exact ⟨z, hz, fun h => hnd fun i => by simpa using h i⟩)
    (closed 0).isCompact closed
  obtain ⟨z, hz⟩ := inter
  rw [Set.mem_iInter] at hz
  obtain ⟨x, hx⟩ := combination_coboundary z fun m => (hz m).1
  have zero := indv (fun i => (z i : ℚ_[2])) ⟨x, hx⟩
  apply (hz 0).2
  intro i
  have : (z i : ℚ_[2]) = 0 := congrFun zero i
  have z0 : z i = 0 := PadicInt.ext this
  simp [z0]

end B0198.RamifiedCharacters
