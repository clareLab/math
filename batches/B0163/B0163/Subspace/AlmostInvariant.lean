module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace B0163

open Module

variable {k U : Type*} [Field k] [AddCommGroup U] [Module k U] [FiniteDimensional k U]

theorem finrank_inf_add_finrank_inf_le (Y Z W : Submodule k U) :
    finrank k ↥(Y ⊓ W) + finrank k ↥(Z ⊓ W) ≤
      finrank k ↥((Y ⊔ Z) ⊓ W) + finrank k ↥(Y ⊓ Z ⊓ W) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Y ⊓ W) (Z ⊓ W)
  have h1 : (Y ⊓ W) ⊔ (Z ⊓ W) ≤ (Y ⊔ Z) ⊓ W :=
    sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
  have h2 : (Y ⊓ W) ⊓ (Z ⊓ W) = Y ⊓ Z ⊓ W := by
    rw [inf_inf_inf_comm, inf_idem]
  have h3 := Submodule.finrank_mono h1
  rw [h2] at h
  omega

variable {G : Type*}

structure IsSubspaceAction [Group G] (act : G → Submodule k U → Submodule k U) : Prop where
  mul : ∀ g h Y, act g (act h Y) = act (g * h) Y
  one : ∀ Y, act 1 Y = Y
  inf : ∀ g Y Z, act g (Y ⊓ Z) = act g Y ⊓ act g Z
  sup : ∀ g Y Z, act g (Y ⊔ Z) = act g Y ⊔ act g Z
  finrank_eq : ∀ g Y, finrank k ↥(act g Y) = finrank k Y

variable (act : G → Submodule k U → Submodule k U)

noncomputable def intersectionAverage (W : Submodule k U) (l : List G) (s : Submodule k U) :
    ℝ :=
  (l.map fun g => (finrank k ↥(s ⊓ act g W) : ℝ)).sum / l.length

noncomputable def objective (W : Submodule k U) (l : List G) (t : ℝ) (s : Submodule k U) : ℝ :=
  t * finrank k s - intersectionAverage act W l s

noncomputable def minimumObjective (W : Submodule k U) (l : List G) (t : ℝ) : ℝ :=
  ⨅ s : Submodule k U, objective act W l t s

variable {act}

theorem intersectionAverage_le (W : Submodule k U) (l : List G) (s : Submodule k U) :
    intersectionAverage act W l s ≤ finrank k U := by
  unfold intersectionAverage
  rcases Nat.eq_zero_or_pos l.length with h | h
  · rw [h, Nat.cast_zero, div_zero]
    exact Nat.cast_nonneg _
  · rw [div_le_iff₀ (by exact_mod_cast h)]
    have h1 := List.sum_le_length_nsmul (l.map fun g => (finrank k ↥(s ⊓ act g W) : ℝ))
      (finrank k U) (by
        simp only [List.mem_map]
        rintro _ ⟨g, -, rfl⟩
        exact_mod_cast Submodule.finrank_le _)
    rw [List.length_map, nsmul_eq_mul] at h1
    linarith

omit [FiniteDimensional k U] in
theorem objective_bot (W : Submodule k U) (l : List G) (t : ℝ) :
    objective act W l t ⊥ = 0 := by
  unfold objective intersectionAverage
  rw [List.sum_eq_zero (fun x hx => ?_), zero_div, finrank_bot, Nat.cast_zero, mul_zero, sub_zero]
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  rw [bot_inf_eq, finrank_bot, Nat.cast_zero]

theorem bddBelow_objective (W : Submodule k U) (l : List G) {t : ℝ} (ht : 0 ≤ t) :
    BddBelow (Set.range (objective act W l t)) := by
  refine ⟨-(finrank k U : ℝ), ?_⟩
  rintro _ ⟨s, rfl⟩
  have h1 := intersectionAverage_le (act := act) W l s
  have h2 : 0 ≤ t * finrank k s := mul_nonneg ht (Nat.cast_nonneg _)
  unfold objective
  linarith

theorem minimumObjective_le (W : Submodule k U) (l : List G) {t : ℝ} (ht : 0 ≤ t)
    (s : Submodule k U) : minimumObjective act W l t ≤ objective act W l t s :=
  ciInf_le (bddBelow_objective W l ht) s

theorem minimumObjective_nonpos (W : Submodule k U) (l : List G) {t : ℝ} (ht : 0 ≤ t) :
    minimumObjective act W l t ≤ 0 :=
  (minimumObjective_le (act := act) W l ht ⊥).trans (objective_bot W l t).le

theorem objective_sup_add_inf (W : Submodule k U) (l : List G) (t : ℝ) (Y Z : Submodule k U) :
    objective act W l t (Y ⊔ Z) + objective act W l t (Y ⊓ Z) ≤
      objective act W l t Y + objective act W l t Z := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq Y Z
  have h2 : (l.map fun g => (finrank k ↥(Y ⊓ act g W) : ℝ)).sum +
      (l.map fun g => (finrank k ↥(Z ⊓ act g W) : ℝ)).sum ≤
      (l.map fun g => (finrank k ↥((Y ⊔ Z) ⊓ act g W) : ℝ)).sum +
      (l.map fun g => (finrank k ↥(Y ⊓ Z ⊓ act g W) : ℝ)).sum := by
    rw [← List.sum_map_add, ← List.sum_map_add]
    exact List.sum_le_sum fun g _ => by
      exact_mod_cast finrank_inf_add_finrank_inf_le Y Z (act g W)
  have h3 := div_le_div_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) l.length)
  rw [add_div, add_div] at h3
  have h4 : t * (finrank k ↥(Y ⊔ Z) : ℝ) + t * finrank k ↥(Y ⊓ Z) =
      t * finrank k Y + t * finrank k Z := by
    rw [← mul_add, ← mul_add]
    exact_mod_cast congrArg (fun x : ℕ => t * x) h1
  unfold objective intersectionAverage
  linarith

omit [FiniteDimensional k U] in
theorem objective_eq_add (W : Submodule k U) (l : List G) (t u : ℝ) (s : Submodule k U) :
    objective act W l u s = objective act W l t s + (u - t) * finrank k s := by
  unfold objective
  ring


variable (act) in
noncomputable def levelSum {ι : Type*} [Fintype ι] (W : Submodule k U) (t : ι → ℝ)
    (l : List G) : ℝ :=
  ∑ i, minimumObjective act W l (t i)

namespace IsSubspaceAction

variable [Group G] (ha : IsSubspaceAction act)
include ha

omit [FiniteDimensional k U] in
theorem act_inv_act (g : G) (Y : Submodule k U) : act g (act g⁻¹ Y) = Y := by
  rw [ha.mul, mul_inv_cancel, ha.one]

omit [FiniteDimensional k U] in
theorem finrank_inf_act_mul (h g : G) (s W : Submodule k U) :
    finrank k ↥(s ⊓ act (h * g) W) = finrank k ↥(act h⁻¹ s ⊓ act g W) := by
  have e1 : s ⊓ act (h * g) W = act h (act h⁻¹ s ⊓ act g W) := by
    rw [ha.inf, ha.act_inv_act, ha.mul]
  rw [e1, ha.finrank_eq]

omit [FiniteDimensional k U] in
theorem sum_map_mul (W : Submodule k U) (l : List G) (h : G) (s : Submodule k U) :
    ((l.map (h * ·)).map fun g => (finrank k ↥(s ⊓ act g W) : ℝ)).sum =
      (l.map fun g => (finrank k ↥(act h⁻¹ s ⊓ act g W) : ℝ)).sum := by
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply]
  rw [ha.finrank_inf_act_mul]

omit [FiniteDimensional k U] in
theorem objective_append_map_mul (W : Submodule k U) {l : List G} (hl : l ≠ []) (h : G)
    (t : ℝ) (s : Submodule k U) :
    objective act W (l ++ l.map (h * ·)) t s =
      (objective act W l t s + objective act W l t (act h⁻¹ s)) / 2 := by
  have hlen : (l.length : ℝ) ≠ 0 := by
    have : 0 < l.length := List.length_pos_of_ne_nil hl
    positivity
  unfold objective intersectionAverage
  rw [List.map_append, List.sum_append, ha.sum_map_mul, List.length_append, List.length_map,
    ha.finrank_eq]
  push_cast
  field_simp
  ring

omit [FiniteDimensional k U] in
theorem finrank_inf_act_of_invariant {s : Submodule k U} (hs : ∀ g, act g s = s) (g : G)
    (W : Submodule k U) : finrank k ↥(s ⊓ act g W) = finrank k ↥(s ⊓ W) := by
  rw [← hs g, ← ha.inf, ha.finrank_eq, hs g]

theorem exists_invariant (W : Submodule k U) (r : ℕ)
    (hW : ∀ g, finrank k W ≤ finrank k ↥(W ⊓ act g W) + r) :
    ∃ L : Submodule k U, (∀ g, act g L = L) ∧
      finrank k W + finrank k L ≤ 2 * finrank k ↥(W ⊓ L) + 2 * r := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, finrank k U = n := ⟨_, rfl⟩
  set η : ℝ := 1 / (4 * (2 * r + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηr : η * (2 * r + 1) = 1 / 4 := by
    rw [hη, div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by norm_num)]
    ring
  have hη4 : η ≤ 1 / 4 := by
    have := mul_nonneg hη0.le (Nat.cast_nonneg (α := ℝ) r)
    linarith
  set γ : ℝ := 2 * η / (n + 1) with hγ
  have hγ0 : 0 < γ := by positivity
  have hγn : γ * n ≤ 2 * η := by
    rw [hγ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hγ2 : γ ≤ 2 * η := by
    rw [hγ, div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set a : ℝ := γ / 8 with ha8
  have ha0 : 0 < a := by positivity
  set ε : ℝ := a / 4 with hε
  have hε0 : 0 < ε := by positivity
  set t : Fin (n + 1) → ℝ := fun i => 1 / 2 - η + γ * (i : ℕ) with ht
  have ht0 : ∀ i, 1 / 2 - η ≤ t i := fun i => by
    have : 0 ≤ γ * (i : ℕ) := mul_nonneg hγ0.le (Nat.cast_nonneg _)
    simp only [ht]
    linarith
  have ht1 : ∀ i, t i ≤ 1 / 2 + η := fun i => by
    have hi : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp i.2
    have : γ * (i : ℕ) ≤ γ * n := mul_le_mul_of_nonneg_left hi hγ0.le
    simp only [ht]
    linarith
  have htpos : ∀ i, 0 ≤ t i := fun i => by linarith [ht0 i]
  have htgap : ∀ i j : Fin (n + 1), i < j → γ ≤ t j - t i := fun i j hij => by
    have hij' : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    have := mul_le_mul_of_nonneg_left hij' hγ0.le
    simp only [ht]
    linarith
  have hbdd : BddAbove (Set.range fun l : {l : List G // l ≠ []} => levelSum act W t l.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨l, rfl⟩
    exact Finset.sum_nonpos fun i _ => minimumObjective_nonpos (act := act) W l.1 (htpos i)
  have : Nonempty {l : List G // l ≠ []} := ⟨⟨[1], by simp⟩⟩
  obtain ⟨l0, hl0⟩ : ∃ l0 : {l : List G // l ≠ []},
      (⨆ l : {l : List G // l ≠ []}, levelSum act W t l.1) - ε < levelSum act W t l0.1 :=
    exists_lt_of_lt_ciSup (by linarith)
  have hmle : ∀ i s, minimumObjective act W l0.1 (t i) ≤ objective act W l0.1 (t i) s :=
    fun i s => minimumObjective_le (act := act) W l0.1 (htpos i) s
  have claim1 : ∀ (h : G) (i : Fin (n + 1)), ∃ s,
      objective act W l0.1 (t i) s ≤ minimumObjective act W l0.1 (t i) + a ∧
      objective act W l0.1 (t i) (act h⁻¹ s) ≤ minimumObjective act W l0.1 (t i) + a := by
    intro h i
    let ν : {l : List G // l ≠ []} := ⟨l0.1 ++ l0.1.map (h * ·), by simp [l0.2]⟩
    have hν : ∀ j s, objective act W ν.1 (t j) s =
        (objective act W l0.1 (t j) s + objective act W l0.1 (t j) (act h⁻¹ s)) / 2 :=
      fun j s => ha.objective_append_map_mul W l0.2 h (t j) s
    have hmν : ∀ j, minimumObjective act W l0.1 (t j) ≤ minimumObjective act W ν.1 (t j) := by
      intro j
      show _ ≤ ⨅ s, objective act W ν.1 (t j) s
      exact le_ciInf fun s => by
        rw [hν]
        have := hmle j (act h⁻¹ s)
        have := hmle j s
        linarith
    have hsum : levelSum act W t ν.1 ≤ ⨆ l : {l : List G // l ≠ []}, levelSum act W t l.1 :=
      le_ciSup hbdd ν
    have hi : minimumObjective act W ν.1 (t i) < minimumObjective act W l0.1 (t i) + ε := by
      have h1 : ∑ j, (minimumObjective act W ν.1 (t j) - minimumObjective act W l0.1 (t j)) <
          ε := by
        rw [Finset.sum_sub_distrib]
        unfold levelSum at hsum hl0
        linarith
      have h2 := Finset.single_le_sum
        (f := fun j => minimumObjective act W ν.1 (t j) - minimumObjective act W l0.1 (t j))
        (fun j _ => sub_nonneg.2 (hmν j)) (Finset.mem_univ i)
      linarith
    have hi2 : minimumObjective act W ν.1 (t i) < minimumObjective act W l0.1 (t i) + 2 * ε := by
      linarith
    obtain ⟨s, hs⟩ := exists_lt_of_ciInf_lt (f := fun s => objective act W ν.1 (t i) s) hi2
    rw [hν] at hs
    have := hmle i (act h⁻¹ s)
    have := hmle i s
    exact ⟨s, by linarith, by linarith⟩
  have claim3 : ∀ i j : Fin (n + 1), i < j → ∀ p p' : Submodule k U,
      objective act W l0.1 (t i) p ≤ minimumObjective act W l0.1 (t i) + 2 * a →
      objective act W l0.1 (t j) p' ≤ minimumObjective act W l0.1 (t j) + 2 * a → p' ≤ p := by
    intro i j hij p p' hp hp'
    have hsub := objective_sup_add_inf (act := act) W l0.1 (t i) p p'
    have h1 := hmle i (p ⊔ p')
    have h2 := minimumObjective_le (act := act) W l0.1 (htpos j) (p ⊓ p')
    have e1 := objective_eq_add (act := act) W l0.1 (t j) (t i) p'
    have e2 := objective_eq_add (act := act) W l0.1 (t j) (t i) (p ⊓ p')
    have hgap := htgap i j hij
    have hle : finrank k ↥(p ⊓ p') ≤ finrank k p' := Submodule.finrank_mono inf_le_right
    have hD : finrank k p' ≤ finrank k ↥(p ⊓ p') := by
      by_contra hcon
      have h3 : (finrank k ↥(p ⊓ p') : ℝ) + 1 ≤ finrank k p' := by
        exact_mod_cast Nat.lt_iff_add_one_le.mp (not_le.mp hcon)
      have h4 : (t j - t i) * 1 ≤ (t j - t i) * ((finrank k p' : ℝ) - finrank k ↥(p ⊓ p')) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have heq : p ⊓ p' = p' := Submodule.eq_of_le_of_finrank_eq inf_le_right (le_antisymm hle hD)
    rw [← heq]
    exact inf_le_left
  have claim4 : ∃ i, ∀ x y, objective act W l0.1 (t i) x ≤ minimumObjective act W l0.1 (t i) + a →
      objective act W l0.1 (t i) y ≤ minimumObjective act W l0.1 (t i) + a → x = y := by
    by_contra hcon
    push Not at hcon
    choose x y hx hy hxy using hcon
    have hq : ∀ i,
        objective act W l0.1 (t i) (x i ⊔ y i) ≤ minimumObjective act W l0.1 (t i) + 2 * a ∧
        objective act W l0.1 (t i) (x i ⊓ y i) ≤ minimumObjective act W l0.1 (t i) + 2 * a := by
      intro i
      have h1 := objective_sup_add_inf (act := act) W l0.1 (t i) (x i) (y i)
      have h2 := hmle i (x i ⊔ y i)
      have h3 := hmle i (x i ⊓ y i)
      have h4 := hx i
      have h5 := hy i
      constructor <;> linarith
    have hlt : ∀ i, finrank k ↥(x i ⊓ y i) < finrank k ↥(x i ⊔ y i) := fun i => by
      refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (inf_le_left.trans le_sup_left)
        fun he => hxy i ?_)
      exact le_antisymm (le_sup_left.trans (he ▸ inf_le_right))
        (le_sup_right.trans (he ▸ inf_le_left))
    have hchain : ∀ j : ℕ, (hj : j ≤ n) →
        j + 1 ≤ finrank k ↥(x ⟨n - j, by omega⟩ ⊔ y ⟨n - j, by omega⟩) := by
      intro j
      induction j with
      | zero =>
        intro _
        have := hlt ⟨n - 0, by omega⟩
        omega
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 : x ⟨n - j, by omega⟩ ⊔ y ⟨n - j, by omega⟩ ≤
            x ⟨n - (j + 1), by omega⟩ ⊓ y ⟨n - (j + 1), by omega⟩ :=
          claim3 ⟨n - (j + 1), by omega⟩ ⟨n - j, by omega⟩
            (Fin.mk_lt_mk.mpr (by omega)) _ _ (hq _).2 (hq _).1
        have h3 := Submodule.finrank_mono h2
        have h4 := hlt ⟨n - (j + 1), by omega⟩
        omega
    have h5 := hchain n le_rfl
    have h6 := Submodule.finrank_le (x ⟨n - n, by omega⟩ ⊔ y ⟨n - n, by omega⟩)
    rw [hn] at h6
    omega
  obtain ⟨i, hi⟩ := claim4
  have hs0 : minimumObjective act W l0.1 (t i) < minimumObjective act W l0.1 (t i) + a := by
    linarith
  obtain ⟨s, hs⟩ := exists_lt_of_ciInf_lt (f := fun s => objective act W l0.1 (t i) s) hs0
  have hinv : ∀ g, act g s = s := by
    intro g
    obtain ⟨s', hs1, hs2⟩ := claim1 g⁻¹ i
    have e1 : s' = s := hi _ _ hs1 hs.le
    have e2 := hi _ _ hs2 hs.le
    rw [inv_inv, e1] at e2
    exact e2
  refine ⟨s, hinv, ?_⟩
  have hlpos : (0 : ℝ) < l0.1.length := by exact_mod_cast List.length_pos_of_ne_nil l0.2
  have hS : intersectionAverage act W l0.1 s = finrank k ↥(s ⊓ W) := by
    unfold intersectionAverage
    have e : l0.1.map (fun g => (finrank k ↥(s ⊓ act g W) : ℝ)) =
        l0.1.map (fun _ => (finrank k ↥(s ⊓ W) : ℝ)) :=
      List.map_congr_left fun g _ => by rw [ha.finrank_inf_act_of_invariant hinv g W]
    rw [e, List.map_const', List.sum_replicate, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hlpos.ne'
  have hWl : (finrank k W : ℝ) - r ≤ intersectionAverage act W l0.1 W := by
    unfold intersectionAverage
    rw [le_div_iff₀ hlpos]
    have h1 := List.length_nsmul_le_sum (l0.1.map fun g => (finrank k ↥(W ⊓ act g W) : ℝ))
      ((finrank k W : ℝ) - r) (by
        simp only [List.mem_map]
        rintro _ ⟨g, -, rfl⟩
        have h2 : (finrank k W : ℝ) ≤ finrank k ↥(W ⊓ act g W) + r := by exact_mod_cast hW g
        linarith)
    rw [List.length_map, nsmul_eq_mul] at h1
    linarith
  have hmain : objective act W l0.1 (t i) s ≤ objective act W l0.1 (t i) W + a := by
    have := hmle i W
    linarith
  unfold objective at hmain
  rw [hS, inf_comm] at hmain
  have hc1 : finrank k ↥(W ⊓ s) ≤ finrank k W := Submodule.finrank_mono inf_le_left
  have hc2 : finrank k ↥(W ⊓ s) ≤ finrank k s := Submodule.finrank_mono inf_le_right
  by_contra hcon
  have hbig : (2 * r + 1 : ℝ) ≤ ((finrank k W : ℝ) - finrank k ↥(W ⊓ s)) +
      ((finrank k s : ℝ) - finrank k ↥(W ⊓ s)) := by
    have h1 : 2 * finrank k ↥(W ⊓ s) + 2 * r + 1 ≤ finrank k W + finrank k s := by omega
    have h2 : (2 * finrank k ↥(W ⊓ s) + 2 * r + 1 : ℝ) ≤ finrank k W + finrank k s := by
      exact_mod_cast h1
    linarith
  have hA : (0 : ℝ) ≤ (finrank k W : ℝ) - finrank k ↥(W ⊓ s) := by
    have : (finrank k ↥(W ⊓ s) : ℝ) ≤ finrank k W := by exact_mod_cast hc1
    linarith
  have hB : (0 : ℝ) ≤ (finrank k s : ℝ) - finrank k ↥(W ⊓ s) := by
    have : (finrank k ↥(W ⊓ s) : ℝ) ≤ finrank k s := by exact_mod_cast hc2
    linarith
  have p1 := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 + η - t i by linarith [ht1 i]) hA
  have p2 := mul_nonneg (show (0 : ℝ) ≤ t i - (1 / 2 - η) by linarith [ht0 i]) hB
  have p3 := mul_le_mul_of_nonneg_left hbig (show (0 : ℝ) ≤ 1 / 2 - η by linarith)
  linarith

end IsSubspaceAction

end B0163
