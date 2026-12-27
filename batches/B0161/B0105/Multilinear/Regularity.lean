module

public import B0105.Multilinear.Slices
public import B0105.Multilinear.Bias

@[expose] public section

namespace B0105

open B0057

open Finset Function
open scoped Classical BigOperators

noncomputable section

section Parts

variable {ι V H : Type*} [DecidableEq ι] [AddCommMonoid V] [AddCommGroup H]

theorem part_add (J : Finset ι) (f g : (ι → V) → H) (x : ι → V) :
    part J (fun y => f y + g y) x = part J f x + part J g x := by
  unfold part
  simp only [smul_add, sum_add_distrib]

theorem part_add_of_dependsOn {I J : Finset ι} {f h : (ι → V) → H} (hJI : ¬J ⊆ I)
    (hh : DependsOn I h) (x : ι → V) : part J (fun y => f y + h y) x = part J f x := by
  obtain ⟨c, hcJ, hcI⟩ := not_subset.1 hJI
  rw [part_add, part_eq_zero_of_dependsOn hh hcJ hcI, add_zero]

theorem part_erase_update {S : Finset ι} {c : ι} (hc : c ∈ S) (f : (ι → V) → H) (x : ι → V) :
    part (S.erase c) (fun y => f (update y c (x c))) x = part S f x + part (S.erase c) f x := by
  rw [part_eq_sum_sub f hc]
  simp only [part]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun L _ => ?_
  rw [smul_sub, sub_add_cancel]

end Parts

theorem norm_expect_boole {α : Type*} [Fintype α] (p : α → Prop) :
    ‖𝔼 x, (if p x then (1 : ℂ) else 0)‖ = #{x | p x} / Fintype.card α := by
  rw [Fintype.expect_eq_sum_div_card, sum_boole, norm_div, Complex.norm_natCast,
    Complex.norm_natCast]

theorem card_mul_le_of_norm_expect_boole {α : Type*} [Fintype α] (p : α → Prop) {Q : ℕ}
    (h : ‖𝔼 x, (if p x then (1 : ℂ) else 0)‖ * Q ≤ 1) : #{x | p x} * Q ≤ Fintype.card α := by
  rw [norm_expect_boole] at h
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | h0
  · have h1 : #{x | p x} = 0 := Nat.le_zero.1 (h0 ▸ card_le_univ _)
    simp [h1]
  · have hN : (0 : ℝ) < Fintype.card α := by exact_mod_cast h0
    rw [div_mul_eq_mul_div, div_le_one hN] at h
    exact_mod_cast h

variable {K : Type*} [Field K] [Fintype K] {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module K V] [Fintype V]

omit [Fintype K] [Fintype ι] [Module K V] [Fintype V] in
theorem part_const_mul (J : Finset ι) (a : K) (f : (ι → V) → K) (x : ι → V) :
    part J (fun y => a * f y) x = a * part J f x := by
  simpa using part_map J f (AddMonoidHom.mulLeft a) x

omit [Fintype K] [Fintype V] in
theorem IsMultiaffine.comp_update {S : Finset ι} {g : (ι → V) → K} (hg : IsMultiaffine K S g)
    (y : ι → V) (c : ι) : IsMultiaffine K S (fun x => g (update y c (x c))) := by
  have e : ∀ x : ι → V, update y c (x c) = (univ.erase c).piecewise y x := fun x => by
    funext i
    by_cases hi : i = c
    · subst hi
      rw [update_self, piecewise_eq_of_notMem _ _ _ (notMem_erase i univ)]
    · rw [update_of_ne hi, piecewise_eq_of_mem _ _ _ (mem_erase.2 ⟨hi, mem_univ i⟩)]
  simp only [e]
  exact (hg.piecewise (J := univ.erase c) y).mono sdiff_subset

omit [Fintype K] [Fintype ι] [Fintype V] in
theorem IsMultiaffine.update_const {S : Finset ι} {g : (ι → V) → K} (hg : IsMultiaffine K S g)
    (c : ι) (t : V) : IsMultiaffine K (S.erase c) (fun x => g (update x c t)) := by
  have h := hg.piecewise (J := {c}) (fun _ => t)
  simp only [piecewise_singleton, sdiff_singleton_eq_erase] at h
  exact h

omit [Fintype K] [Fintype ι] [Fintype V] in
theorem IsMultilinear.update_const {S : Finset ι} {g : (ι → V) → K} (hg : IsMultilinear K S g)
    (c : ι) (t : V) : IsMultilinear K (S.erase c) (fun x => g (update x c t)) := by
  have h := hg.piecewise (J := {c}) (fun _ => t)
  simp only [piecewise_singleton, sdiff_singleton_eq_erase] at h
  exact h

theorem norm_expect_mul_le_of_part {S : Finset ι} (hS : S.Nonempty) {F u : (ι → V) → K}
    (hF : IsMultiaffine K S F) (hu : ∀ x, part S F x = u x) {Q : ℝ} (hQ : 0 ≤ Q)
    (h : ‖𝔼 x, addCharacter K (u x)‖ * Q ≤ 1) : ‖𝔼 x, addCharacter K (F x)‖ * Q ≤ 1 := by
  obtain ⟨a, ha0, -, hpa, hna⟩ := norm_expect_le_expect_part hS hF
  simp only [hu] at hpa
  rw [hpa, Complex.norm_real, Real.norm_of_nonneg ha0] at h
  exact (mul_le_mul_of_nonneg_right hna hQ).trans h

theorem card_columnForm_eq_mul_le {S : Finset ι} {c d : ι} (hc : c ∈ S) (hd : d ∈ S)
    (hdc : d ≠ c) {r : ℕ} {ρ : (ι → V) → K} {γ : Fin r → (ι → V) → K}
    (hρ : IsMultilinear K S ρ) (hγ : ∀ i, IsMultiaffine K S (γ i)) {Q : ℕ}
    (hU : ∀ μ : Fin r → K, ‖𝔼 x, addCharacter K (ρ x - ∑ i, μ i * part S (γ i) x)‖ * Q ≤ 1)
    (y : ι → V) (l m : Fin r → K) :
    #{x | columnForm ρ c x = ∑ i, l i • columnForm (K := K) (γ i) c x +
      ∑ i, m i • columnForm (K := K) (γ i) c y} * Q ≤ Fintype.card (ι → V) := by
  set G : (ι → V) → V →ₗ[K] K := fun x => columnForm ρ c x -
    ∑ i, l i • columnForm (γ i) c x - ∑ i, m i • columnForm (γ i) c y with hGdef
  have hset : ∀ x, (columnForm ρ c x = ∑ i, l i • columnForm (K := K) (γ i) c x +
      ∑ i, m i • columnForm (K := K) (γ i) c y) ↔ G x = 0 := fun x => by
    simp only [hGdef, sub_sub, sub_eq_zero]
  simp only [hset]
  refine card_mul_le_of_norm_expect_boole _ ?_
  have hG : ∀ x t, G (update x c t) = G x := fun x t => by
    simp only [hGdef, columnForm_update]
  have e1 : 𝔼 x, addCharacter K (G x (x c)) = 𝔼 x, (if G x = 0 then (1 : ℂ) else 0) := by
    rw [expect_eq_expect_update _ c]
    refine expect_congr rfl fun x _ => ?_
    simp only [hG, update_self]
    exact expect_addCharacter_linearMap (G x)
  rw [← e1]
  set F : (ι → V) → K := fun x => ((ρ x - ∑ i, l i * γ i x) +
    (∑ i, l i * γ i (update x c 0) - ρ (update x c 0))) +
    (∑ i, m i * γ i (update y c 0) - ∑ i, m i * γ i (update y c (x c))) with hFdef
  have hGF : ∀ x, G x (x c) = F x := fun x => by
    simp only [hGdef, hFdef, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, columnForm_apply hρ.isMultiaffine hc,
      columnForm_apply (hγ _) hc, update_eq_self, mul_sub, sum_sub_distrib]
    ring
  simp only [hGF]
  have hSn : S.Nonempty := ⟨c, hc⟩
  refine norm_expect_mul_le_of_part hSn ?_ (fun x => ?_) (Nat.cast_nonneg Q) (hU l)
  · refine ((hρ.isMultiaffine.sub (IsMultiaffine.sum _ fun i _ => ?_)).add
      ((IsMultiaffine.sum _ fun i _ => ?_).sub (hρ.isMultiaffine.update_zero c))).add
      ((IsMultiaffine.sum _ fun i _ => ?_).sub (IsMultiaffine.sum _ fun i _ => ?_))
    · simpa only [smul_eq_mul] using (hγ i).const_smul (l i)
    · simpa only [smul_eq_mul] using ((hγ i).update_zero c).const_smul (l i)
    · simpa only [smul_eq_mul] using
        (isMultiaffine_const (K := K) (V := V) S (γ i (update y c 0))).const_smul (m i)
    · simpa only [smul_eq_mul] using ((hγ i).comp_update y c).const_smul (m i)
  · have h2 : DependsOn {c} (fun x : ι → V => ∑ i, m i * γ i (update y c 0) -
        ∑ i, m i * γ i (update y c (x c))) := fun x x' h => by
      simp only
      rw [h c (mem_singleton_self c)]
    have h1 : DependsOn (S.erase c) (fun x : ι → V => ∑ i, l i * γ i (update x c 0) -
        ρ (update x c 0)) :=
      (DependsOn.sum _ fun i _ => ((hγ i).1.update_zero c).comp (l i * ·)).fun₂
        (hρ.1.update_zero c) (· - ·)
    rw [hFdef, part_add_of_dependsOn (fun h => hdc (mem_singleton.1 (h hd))) h2,
      part_add_of_dependsOn (fun h => notMem_erase c S (h hc)) h1]
    simp only [part_sub, part_sum, part_const_mul, part_self_of_isMultilinear hρ]

def columnSpan {r : ℕ} (γ : Fin r → (ι → V) → K) (c : ι) (x y : ι → V) :
    Submodule K (V →ₗ[K] K) :=
  Submodule.span K (Set.range (fun i => columnForm (γ i) c x) ∪
    Set.range (fun i => columnForm (γ i) c y))

omit [Fintype K] [Fintype ι] [Fintype V] in
theorem mem_columnSpan {r : ℕ} {γ : Fin r → (ι → V) → K} {c : ι} {x y : ι → V}
    {φ : V →ₗ[K] K} : φ ∈ columnSpan γ c x y ↔ ∃ l m : Fin r → K,
      φ = ∑ i, l i • columnForm (K := K) (γ i) c x + ∑ i, m i • columnForm (K := K) (γ i) c y := by
  rw [columnSpan, Submodule.span_union, Submodule.mem_sup]
  simp only [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨_, ⟨l, rfl⟩, _, ⟨m, rfl⟩, rfl⟩
    exact ⟨l, m, rfl⟩
  · rintro ⟨l, m, rfl⟩
    exact ⟨_, ⟨l, rfl⟩, _, ⟨m, rfl⟩, rfl⟩

omit [Fintype K] [Fintype ι] [Fintype V] in
theorem columnSpan_comm {r : ℕ} (γ : Fin r → (ι → V) → K) (c : ι) (x y : ι → V) :
    columnSpan γ c x y = columnSpan γ c y x := by
  rw [columnSpan, columnSpan, Set.union_comm]

theorem sum_card_filter_comm {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop) :
    ∑ x, #{y | P x y} = ∑ y, #{x | P x y} := by
  simp only [card_filter]
  exact sum_comm

theorem sum_card_columnSpan_mul_le {S : Finset ι} {c d : ι} (hc : c ∈ S) (hd : d ∈ S)
    (hdc : d ≠ c) {r : ℕ} {ρ : (ι → V) → K} {γ : Fin r → (ι → V) → K}
    (hρ : IsMultilinear K S ρ) (hγ : ∀ i, IsMultiaffine K S (γ i)) {Q : ℕ}
    (hU : ∀ μ : Fin r → K, ‖𝔼 x, addCharacter K (ρ x - ∑ i, μ i * part S (γ i) x)‖ * Q ≤ 1) :
    (∑ x, #{y | columnForm ρ c x ∈ columnSpan γ c x y ∨
      columnForm ρ c y ∈ columnSpan γ c x y}) * Q ≤
      2 * (Fintype.card K ^ r * Fintype.card K ^ r) *
        (Fintype.card (ι → V) * Fintype.card (ι → V)) := by
  set N := Fintype.card (ι → V)
  set A : (Fin r → K) × (Fin r → K) → (ι → V) → (ι → V) → Prop := fun l x y =>
    columnForm ρ c x = ∑ i, l.1 i • columnForm (K := K) (γ i) c x +
      ∑ i, l.2 i • columnForm (K := K) (γ i) c y with hA
  have h1 : ∀ x, #{y | columnForm ρ c x ∈ columnSpan γ c x y ∨
      columnForm ρ c y ∈ columnSpan γ c x y} ≤ ∑ l, (#{y | A l x y} + #{y | A l y x}) := by
    intro x
    refine (card_le_card (t := univ.biUnion fun l => ({y | A l x y} : Finset (ι → V)) ∪
      ({y | A l y x} : Finset (ι → V))) fun y hy => ?_).trans (card_biUnion_le.trans
      (sum_le_sum fun l _ => card_union_le _ _))
    simp only [mem_filter, mem_univ, true_and] at hy
    simp only [mem_biUnion, mem_univ, true_and, mem_union, mem_filter]
    rcases hy with h | h
    · obtain ⟨l, m, h⟩ := mem_columnSpan.1 h
      exact ⟨(l, m), Or.inl h⟩
    · rw [columnSpan_comm] at h
      obtain ⟨l, m, h⟩ := mem_columnSpan.1 h
      exact ⟨(l, m), Or.inr h⟩
  have h2 : ∀ l, (∑ x, #{y | A l x y}) * Q ≤ N * N := fun l => by
    rw [sum_card_filter_comm, sum_mul]
    calc ∑ y, #{x | A l x y} * Q ≤ ∑ _y : ι → V, N :=
          sum_le_sum fun y _ => card_columnForm_eq_mul_le hc hd hdc hρ hγ hU y l.1 l.2
      _ = N * N := by rw [sum_const, card_univ, smul_eq_mul]
  have h3 : ∀ l, (∑ x, #{y | A l y x}) * Q ≤ N * N := fun l => by
    rw [sum_mul]
    calc ∑ x, #{y | A l y x} * Q ≤ ∑ _x : ι → V, N :=
          sum_le_sum fun x _ => card_columnForm_eq_mul_le hc hd hdc hρ hγ hU x l.1 l.2
      _ = N * N := by rw [sum_const, card_univ, smul_eq_mul]
  calc (∑ x, #{y | columnForm ρ c x ∈ columnSpan γ c x y ∨
        columnForm ρ c y ∈ columnSpan γ c x y}) * Q ≤
        (∑ x, ∑ l, (#{y | A l x y} + #{y | A l y x})) * Q :=
        Nat.mul_le_mul_right _ (sum_le_sum fun x _ => h1 x)
    _ = ∑ l, ((∑ x, #{y | A l x y}) * Q + (∑ x, #{y | A l y x}) * Q) := by
        rw [sum_comm, sum_mul]
        refine sum_congr rfl fun l _ => ?_
        rw [sum_add_distrib, add_mul]
    _ ≤ ∑ _l : (Fin r → K) × (Fin r → K), (N * N + N * N) :=
        sum_le_sum fun l _ => Nat.add_le_add (h2 l) (h3 l)
    _ = 2 * (Fintype.card K ^ r * Fintype.card K ^ r) * (N * N) := by
        rw [sum_const, card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fin]
        ring

omit [Fintype ι] in
theorem card_le_card_columns_mul {r : ℕ} {ρ : (ι → V) → K} {γ : Fin r → (ι → V) → K}
    {c : ι} {x y : ι → V} (hx : columnForm ρ c x ∉ columnSpan γ c x y)
    (hy : columnForm ρ c y ∉ columnSpan γ c x y) :
    Fintype.card V ≤ #{t | (∀ i, columnForm (K := K) (γ i) c x t = 0 ∧
      columnForm (K := K) (γ i) c y t = 0) ∧ columnForm (K := K) ρ c x t ≠ 0 ∧
      columnForm (K := K) ρ c y t ≠ 0} * Fintype.card K ^ (2 * r + 2) := by
  set ψ : Fin r ⊕ Fin r → V →ₗ[K] K :=
    Sum.elim (fun i => columnForm (γ i) c x) (fun i => columnForm (γ i) c y) with hψ
  set ψ' : Fin (r + r) → V →ₗ[K] K := ψ ∘ finSumFinEquiv.symm with hψ'
  have hspan : columnSpan γ c x y = Submodule.span K (Set.range ψ') := by
    rw [columnSpan, hψ', EquivLike.range_comp, hψ, Set.Sum.elim_range]
  rw [hspan] at hx hy
  obtain ⟨z, hz, h1, h2⟩ := exists_ker_two_ne_zero_of_notMem_span ψ' hx hy
  have hzx : ∀ i, columnForm (K := K) (γ i) c x z = 0 := fun i => by
    have h := hz (finSumFinEquiv (Sum.inl i))
    rwa [hψ', Function.comp_apply, Equiv.symm_apply_apply, hψ, Sum.elim_inl] at h
  have hzy : ∀ i, columnForm (K := K) (γ i) c y z = 0 := fun i => by
    have h := hz (finSumFinEquiv (Sum.inr i))
    rwa [hψ', Function.comp_apply, Equiv.symm_apply_apply, hψ, Sum.elim_inr] at h
  let φ : (Fin r ⊕ Fin r) ⊕ Bool → V →ₗ[K] K :=
    Sum.elim ψ fun b => if b then columnForm ρ c x else columnForm ρ c y
  have hcard : Fintype.card ((Fin r ⊕ Fin r) ⊕ Bool) = 2 * r + 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    ring
  refine (card_le_card_solutions_mul_pow φ z).trans ?_
  rw [hcard]
  refine Nat.mul_le_mul_right _ (card_le_card fun t ht => ?_)
  simp only [mem_filter, mem_univ, true_and] at ht ⊢
  have hl := fun i => ht (Sum.inl (Sum.inl i))
  have hr := fun i => ht (Sum.inl (Sum.inr i))
  have ht1 := ht (Sum.inr true)
  have ht2 := ht (Sum.inr false)
  simp only [φ, hψ, Sum.elim_inl, Sum.elim_inr, ite_true, Bool.false_eq_true, ite_false]
    at hl hr ht1 ht2
  refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hl i, hzx i]
  · rw [hr i, hzy i]
  · rw [ht1]
    exact h1
  · rw [ht2]
    exact h2

theorem exists_column_uniformity {S : Finset ι} {c d : ι} (hc : c ∈ S) (hd : d ∈ S)
    (hdc : d ≠ c) {r : ℕ} {ρ : (ι → V) → K} {γ : Fin r → (ι → V) → K}
    (hρ : IsMultilinear K S ρ) (hγ : ∀ i, IsMultiaffine K S (γ i)) {Q : ℕ}
    (hU : ∀ μ : Fin r → K, ‖𝔼 x, addCharacter K (ρ x - ∑ i, μ i * part S (γ i) x)‖ * Q ≤ 1)
    (μ : Fin r → K) :
    ∃ a : V → ℝ, (∀ t, 0 ≤ a t) ∧ (∀ t, 𝔼 x, addCharacter K (ρ (update x c t) -
      ∑ i, μ i * part (S.erase c) (fun y => γ i (update y c t)) x) = a t) ∧
      (∑ t, a t) * Q ≤ Fintype.card V := by
  have hS' : (S.erase c).Nonempty := ⟨d, mem_erase.2 ⟨hdc, hd⟩⟩
  have hml : ∀ t, IsMultilinear K (S.erase c) (fun x => ρ (update x c t) -
      ∑ i, μ i * part (S.erase c) (fun y => γ i (update y c t)) x) := fun t =>
    (hρ.update_const c t).sub (IsMultilinear.sum _ fun i _ => by
      simpa only [smul_eq_mul] using
        (isMultilinear_part ((hγ i).update_const c t) subset_rfl).const_smul (μ i))
  have key : ∀ t, ∃ a : ℝ, 0 ≤ a ∧ 𝔼 x, addCharacter K (ρ (update x c t) -
      ∑ i, μ i * part (S.erase c) (fun y => γ i (update y c t)) x) = a := fun t => by
    obtain ⟨a, ha0, -, hpa, -⟩ := norm_expect_le_expect_part hS' (hml t).isMultiaffine
    simp only [part_self_of_isMultilinear (hml t)] at hpa
    exact ⟨a, ha0, hpa⟩
  choose a ha0 ha using key
  refine ⟨a, ha0, ha, ?_⟩
  set F : (ι → V) → K := fun x => (ρ x - ∑ i, μ i * part S (γ i) x) +
    -∑ i, μ i * part (S.erase c) (γ i) x with hFdef
  have hF : ∀ x t, F (update x c t) = ρ (update x c t) -
      ∑ i, μ i * part (S.erase c) (fun y => γ i (update y c t)) x := fun x t => by
    have h1 : ∀ i, part (S.erase c) (fun y => γ i (update y c t)) x =
        part S (γ i) (update x c t) + part (S.erase c) (γ i) (update x c t) := fun i => by
      have h2 := part_erase_update hc (γ i) (update x c t)
      rw [update_self] at h2
      rw [← h2]
      exact ((dependsOn_part _ _).update_of_notMem (notMem_erase c S) x t).symm
    simp only [hFdef, h1, mul_add, sum_add_distrib]
    ring
  have hE : 𝔼 x, addCharacter K (F x) = ((𝔼 t, a t : ℝ) : ℂ) := by
    rw [expect_eq_expect_update _ c]
    simp only [hF]
    rw [expect_comm]
    simp only [ha]
    rw [Complex.ofReal_expect]
  have hum : IsMultilinear K S (fun x => ρ x - ∑ i, μ i * part S (γ i) x) :=
    hρ.sub (IsMultilinear.sum _ fun i _ => by
      simpa only [smul_eq_mul] using (isMultilinear_part (hγ i) subset_rfl).const_smul (μ i))
  have hFa : IsMultiaffine K S F :=
    hum.isMultiaffine.add (IsMultiaffine.sum _ fun i _ => by
      simpa only [smul_eq_mul] using
        (((isMultilinear_part (hγ i) (erase_subset c S)).isMultiaffine.mono
          (erase_subset c S)).const_smul (μ i))).neg
  have hD : DependsOn (S.erase c) (fun x : ι → V => -∑ i, μ i * part (S.erase c) (γ i) x) :=
    (DependsOn.sum _ fun i _ => (dependsOn_part _ _).comp (μ i * ·)).comp (- ·)
  have hb := norm_expect_mul_le_of_part ⟨c, hc⟩ hFa (fun x => by
      rw [hFdef, part_add_of_dependsOn (fun h => notMem_erase c S (h hc)) hD,
        part_self_of_isMultilinear hum]) (Nat.cast_nonneg Q) (hU μ)
  have hnn : 0 ≤ 𝔼 t, a t := expect_nonneg fun t _ => ha0 t
  have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  rw [hE, Complex.norm_real, Real.norm_of_nonneg hnn, Fintype.expect_eq_sum_div_card,
    div_mul_eq_mul_div, div_le_one hV] at hb
  exact hb

omit [Field K] [AddCommGroup V] [Module K V] in
theorem card_not_forall_mul_le {r Q B : ℕ} (a : (Fin r → K) → V → ℝ)
    (ha0 : ∀ μ t, 0 ≤ a μ t) (ha : ∀ μ, (∑ t, a μ t) * Q ≤ Fintype.card V) :
    #{t | ¬∀ μ, a μ t * Q ≤ B} * B ≤ Fintype.card K ^ r * Fintype.card V := by
  have h1 : ∀ μ, (#{t | (B : ℝ) < a μ t * Q} : ℝ) * B ≤ Fintype.card V := fun μ => by
    calc (#{t | (B : ℝ) < a μ t * Q} : ℝ) * B = ∑ t ∈ {t | (B : ℝ) < a μ t * Q}, (B : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ {t | (B : ℝ) < a μ t * Q}, a μ t * Q :=
          sum_le_sum fun t ht => (mem_filter.1 ht).2.le
      _ ≤ ∑ t, a μ t * Q := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun t _ _ => mul_nonneg (ha0 μ t) (Nat.cast_nonneg Q)
      _ = (∑ t, a μ t) * Q := (sum_mul _ _ _).symm
      _ ≤ _ := ha μ
  have h2 : #{t | ¬∀ μ, a μ t * Q ≤ B} ≤ ∑ μ, #{t | (B : ℝ) < a μ t * Q} := by
    refine (card_le_card (t := univ.biUnion fun μ => ({t | (B : ℝ) < a μ t * Q} : Finset V))
      fun t ht => ?_).trans card_biUnion_le
    simp only [mem_filter, mem_univ, true_and, not_forall, not_le] at ht
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    exact ht
  have h3 : ((#{t | ¬∀ μ, a μ t * Q ≤ B} * B : ℕ) : ℝ) ≤
      ((Fintype.card K ^ r * Fintype.card V : ℕ) : ℝ) := by
    push_cast
    calc (#{t | ¬∀ μ, a μ t * Q ≤ B} : ℝ) * B ≤ (∑ μ, #{t | (B : ℝ) < a μ t * Q} : ℕ) * B :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (Nat.cast_nonneg B)
      _ = ∑ μ, (#{t | (B : ℝ) < a μ t * Q} : ℝ) * B := by push_cast; rw [sum_mul]
      _ ≤ ∑ _μ : Fin r → K, (Fintype.card V : ℝ) := sum_le_sum fun μ _ => h1 μ
      _ = (Fintype.card K : ℝ) ^ r * Fintype.card V := by
          rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
          push_cast
          ring
  exact_mod_cast h3

end

end B0105
