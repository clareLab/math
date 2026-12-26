module

public import B0105.Multilinear.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section

namespace B0105

open Finset Function

variable {ι V H H' : Type*} [DecidableEq ι]
theorem neg_one_pow_sub_eq {m n : ℕ} (h : m ≤ n) :
    (-1 : ℤ) ^ (n - m) = (-1) ^ n * (-1) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← sq, ← pow_mul, mul_comm m 2, pow_mul,
    neg_one_sq, one_pow, one_mul]

theorem sum_powerset_neg_one_pow_sub (T : Finset ι) :
    ∑ M ∈ T.powerset, (-1 : ℤ) ^ (T.card - M.card) = if T = ∅ then 1 else 0 := by
  rw [sum_congr rfl fun M hM => neg_one_pow_sub_eq (card_le_card (mem_powerset.1 hM)), ← mul_sum,
    sum_powerset_neg_one_pow_card]
  split_ifs with h
  · simp [h]
  · simp

theorem disjoint_of_subset_sdiff {G J N : Finset ι} (hN : N ⊆ J \ G) : Disjoint G N :=
  disjoint_right.2 fun _ ha haG => (mem_sdiff.1 (hN ha)).2 haG

theorem sum_filter_superset {M : Type*} [AddCommMonoid M] {G J : Finset ι} (hGJ : G ⊆ J)
    (F : Finset ι → M) :
    ∑ L ∈ J.powerset with G ⊆ L, F L = ∑ N ∈ (J \ G).powerset, F (G ∪ N) := by
  symm
  refine sum_nbij' (fun N => G ∪ N) (fun L => L \ G) (fun N hN => ?_) (fun L hL => ?_)
    (fun N hN => ?_) (fun L hL => ?_) (fun _ _ => rfl)
  · have hN := mem_powerset.1 hN
    exact mem_filter.2 ⟨mem_powerset.2 (union_subset hGJ (hN.trans sdiff_subset)),
      subset_union_left⟩
  · exact mem_powerset.2 (sdiff_subset_sdiff (mem_powerset.1 (mem_filter.1 hL).1) le_rfl)
  · rw [union_sdiff_left]
    exact sdiff_eq_self_of_disjoint (disjoint_of_subset_sdiff (mem_powerset.1 hN)).symm
  · exact union_sdiff_of_subset (mem_filter.1 hL).2

theorem sum_superset_neg_one_pow {G J : Finset ι} (hGJ : G ⊆ J) :
    ∑ L ∈ J.powerset with G ⊆ L, (-1 : ℤ) ^ (J.card - L.card) = if G = J then 1 else 0 := by
  rw [sum_filter_superset hGJ]
  have h : ∀ N ∈ (J \ G).powerset, (-1 : ℤ) ^ (J.card - (G ∪ N).card) =
      (-1) ^ ((J \ G).card - N.card) := fun N hN => by
    rw [card_union_of_disjoint (disjoint_of_subset_sdiff (mem_powerset.1 hN)),
      card_sdiff_of_subset hGJ]
    congr 1
    omega
  rw [sum_congr rfl h, sum_powerset_neg_one_pow_sub]
  by_cases hJG : J ⊆ G
  · rw [ite_eq_left (sdiff_eq_empty_iff_subset.2 hJG), ite_eq_left (subset_antisymm hGJ hJG)]
  · rw [ite_eq_right fun h => hJG (sdiff_eq_empty_iff_subset.1 h),
      ite_eq_right fun h => hJG (Finset.subset_of_eq h.symm)]

theorem sum_superset_neg_one_pow' {G J : Finset ι} (hGJ : G ⊆ J) :
    ∑ L ∈ J.powerset with G ⊆ L, (-1 : ℤ) ^ (L.card - G.card) = if G = J then 1 else 0 := by
  rw [sum_filter_superset hGJ]
  have h : ∀ N ∈ (J \ G).powerset, (-1 : ℤ) ^ ((G ∪ N).card - G.card) = (-1) ^ N.card :=
    fun N hN => by
      rw [card_union_of_disjoint (disjoint_of_subset_sdiff (mem_powerset.1 hN)),
        Nat.add_sub_cancel_left]
  rw [sum_congr rfl h, sum_powerset_neg_one_pow_card]
  by_cases hJG : J ⊆ G
  · rw [ite_eq_left (sdiff_eq_empty_iff_subset.2 hJG), ite_eq_left (subset_antisymm hGJ hJG)]
  · rw [ite_eq_right fun h => hJG (sdiff_eq_empty_iff_subset.1 h),
      ite_eq_right fun h => hJG (Finset.subset_of_eq h.symm)]

theorem piecewise_update_of_notMem_left {L : Finset ι} {c : ι} (hc : c ∉ L) (x z : ι → V)
    (t : V) : L.piecewise (update x c t) z = L.piecewise x z := by
  ext i
  by_cases hi : i ∈ L
  · rw [piecewise_eq_of_mem _ _ _ hi, piecewise_eq_of_mem _ _ _ hi,
      update_of_ne (fun h : i = c => hc (h ▸ hi))]
  · rw [piecewise_eq_of_notMem _ _ _ hi, piecewise_eq_of_notMem _ _ _ hi]

section Part

variable [AddCommMonoid V] [AddCommGroup H]

def part (J : Finset ι) (f : (ι → V) → H) (x : ι → V) : H :=
  ∑ L ∈ J.powerset, (-1 : ℤ) ^ (J.card - L.card) • f (L.piecewise x 0)

theorem piecewise_zero_apply_of_notMem {L : Finset ι} {c : ι} (hc : c ∉ L) (x : ι → V) :
    L.piecewise x 0 c = 0 :=
  piecewise_eq_of_notMem _ _ _ hc

theorem part_eq_sum_sub (f : (ι → V) → H) {J : Finset ι} {c : ι} (hc : c ∈ J) (x : ι → V) :
    part J f x = ∑ L ∈ (J.erase c).powerset, (-1 : ℤ) ^ ((J.erase c).card - L.card) •
      (f (update (L.piecewise x 0) c (x c)) - f (L.piecewise x 0)) := by
  have hc' : c ∉ J.erase c := notMem_erase c J
  have hJ : J = insert c (J.erase c) := (insert_erase hc).symm
  unfold part
  conv_lhs => rw [hJ]
  rw [sum_powerset_insert hc', card_insert_of_notMem hc', ← sum_add_distrib]
  refine sum_congr rfl fun L hL => ?_
  have hL' := mem_powerset.1 hL
  have hcL : c ∉ L := fun h => hc' (hL' h)
  have hle : L.card ≤ (J.erase c).card := card_le_card hL'
  rw [card_insert_of_notMem hcL, piecewise_insert, Nat.add_sub_add_right, Nat.sub_add_comm hle,
    pow_succ, mul_neg_one, neg_smul, smul_sub]
  abel

theorem dependsOn_part (J : Finset ι) (f : (ι → V) → H) : DependsOn J (part J f) :=
  fun x y h => sum_congr rfl fun L hL => by
    have e : L.piecewise x 0 = L.piecewise y 0 := by
      ext i
      by_cases hi : i ∈ L
      · rw [piecewise_eq_of_mem _ _ _ hi, piecewise_eq_of_mem _ _ _ hi]
        exact h i (mem_powerset.1 hL hi)
      · rw [piecewise_eq_of_notMem _ _ _ hi, piecewise_eq_of_notMem _ _ _ hi]
    rw [e]

theorem part_update (f : (ι → V) → H) {J : Finset ι} {c : ι} (hc : c ∈ J) (x : ι → V) (t : V) :
    part J f (update x c t) = ∑ L ∈ (J.erase c).powerset, (-1 : ℤ) ^ ((J.erase c).card - L.card) •
      (f (update (L.piecewise x 0) c t) - f (L.piecewise x 0)) := by
  rw [part_eq_sum_sub f hc]
  refine sum_congr rfl fun L hL => ?_
  have hcL : c ∉ L := fun h => notMem_erase c J (mem_powerset.1 hL h)
  rw [piecewise_update_of_notMem_left hcL, update_self]

theorem part_eq_zero_of_dependsOn {I J : Finset ι} {f : (ι → V) → H} (hf : DependsOn I f)
    {c : ι} (hc : c ∈ J) (hcI : c ∉ I) (x : ι → V) : part J f x = 0 := by
  rw [part_eq_sum_sub f hc]
  refine sum_eq_zero fun L _ => ?_
  rw [hf.update_of_notMem hcI, sub_self, smul_zero]

theorem part_sum {α : Type*} (s : Finset α) (J : Finset ι) (F : α → (ι → V) → H) (x : ι → V) :
    part J (fun y => ∑ a ∈ s, F a y) x = ∑ a ∈ s, part J (F a) x := by
  unfold part
  simp only [smul_sum]
  exact sum_comm

theorem part_map [AddCommGroup H'] (J : Finset ι) (f : (ι → V) → H) (g : H →+ H')
    (x : ι → V) : part J (fun y => g (f y)) x = g (part J f x) := by
  unfold part
  simp only [map_sum, map_zsmul]

theorem part_sub (J : Finset ι) (f g : (ι → V) → H) (x : ι → V) :
    part J (fun y => f y - g y) x = part J f x - part J g x := by
  unfold part
  simp only [smul_sub, sum_sub_distrib]

theorem eq_sum_part {I : Finset ι} {f : (ι → V) → H} (hf : DependsOn I f) (x : ι → V) :
    f x = ∑ J ∈ I.powerset, part J f x := by
  unfold part
  rw [sum_comm' (t' := I.powerset) (s' := fun L => I.powerset.filter (L ⊆ ·)) fun J L => by
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.2.trans h.1⟩, fun h => ⟨h.1.1, h.1.2⟩⟩]
  rw [sum_congr rfl fun L hL => by rw [← sum_smul, sum_superset_neg_one_pow' (mem_powerset.1 hL)]]
  simp only [ite_smul, one_smul, zero_smul]
  rw [sum_ite_eq' I.powerset I, ite_eq_left (mem_powerset_self I)]
  exact hf _ _ fun i hi => (piecewise_eq_of_mem _ _ _ hi).symm

section Module

variable {K : Type*} [Semiring K] [Module K V] [Module K H]

theorem exists_linearMap_sum {α : Type*} (s : Finset α) (n : α → ℤ) (φ : α → V →ₗ[K] H) :
    ∃ ψ : V →ₗ[K] H, ∀ t, ψ t = ∑ a ∈ s, n a • φ a t :=
  ⟨{ toFun := fun t => ∑ a ∈ s, n a • φ a t
     map_add' := fun t u => by simp only [map_add, smul_add, sum_add_distrib]
     map_smul' := fun k t => by
       simp only [map_smul, RingHom.id_apply, smul_sum]
       exact sum_congr rfl fun a _ => smul_comm _ _ _ }, fun _ => rfl⟩

theorem isMultilinear_part {I J : Finset ι} {f : (ι → V) → H} (hf : IsMultiaffine K I f)
    (hJ : J ⊆ I) : IsMultilinear K J (part J f) := by
  refine ⟨dependsOn_part J f, fun c hc x => ?_⟩
  have key : ∀ L : Finset ι, ∃ φ : V →ₗ[K] H, c ∉ L →
      ∀ t, f (update (L.piecewise x 0) c t) - f (L.piecewise x 0) = φ t := fun L => by
    obtain ⟨φ, hφ⟩ := hf.2 c (hJ hc) (L.piecewise x 0)
    refine ⟨φ, fun hcL t => ?_⟩
    rw [hφ t, update_eq_self_iff.2 (piecewise_zero_apply_of_notMem hcL x).symm,
      add_sub_cancel_left]
  choose φ hφ using key
  obtain ⟨ψ, hψ⟩ := exists_linearMap_sum (J.erase c).powerset
    (fun L => (-1 : ℤ) ^ ((J.erase c).card - L.card)) φ
  refine ⟨ψ, fun t => ?_⟩
  rw [part_update f hc, hψ]
  refine sum_congr rfl fun L hL => ?_
  rw [hφ L (fun h => notMem_erase c J (mem_powerset.1 hL h)) t]

theorem apply_piecewise_of_isMultilinear {G : Finset ι} {g : (ι → V) → H}
    (hg : IsMultilinear K G g) (L : Finset ι) (x : ι → V) :
    g (L.piecewise x 0) = if G ⊆ L then g x else 0 := by
  split_ifs with h
  · exact hg.1 _ _ fun i hi => piecewise_eq_of_mem _ _ _ (h hi)
  · obtain ⟨c, hcG, hcL⟩ := not_subset.1 h
    exact hg.eq_zero_of_eq_zero hcG (piecewise_eq_of_notMem _ _ _ hcL)

theorem part_of_isMultilinear {G : Finset ι} {g : (ι → V) → H} (hg : IsMultilinear K G g)
    (J : Finset ι) (x : ι → V) : part J g x = if G = J then g x else 0 := by
  unfold part
  simp only [apply_piecewise_of_isMultilinear hg, smul_ite, smul_zero]
  rw [← sum_filter, ← sum_smul]
  by_cases hGJ : G ⊆ J
  · rw [sum_superset_neg_one_pow hGJ]
    split_ifs <;> simp
  · have h0 : J.powerset.filter (G ⊆ ·) = ∅ :=
      filter_eq_empty_iff.2 fun L hL hGL => hGJ (hGL.trans (mem_powerset.1 hL))
    rw [h0, sum_empty, zero_smul, ite_eq_right fun h => hGJ (Finset.subset_of_eq h)]

theorem part_self_of_isMultilinear {G : Finset ι} {g : (ι → V) → H} (hg : IsMultilinear K G g)
    (x : ι → V) : part G g x = g x := by
  rw [part_of_isMultilinear hg, ite_eq_left rfl]

theorem part_eq_of_eq_sum {I J : Finset ι} {f : (ι → V) → H} {g : Finset ι → (ι → V) → H}
    (hg : ∀ G ∈ I.powerset, IsMultilinear K G (g G))
    (hf : ∀ x, f x = ∑ G ∈ I.powerset, g G x) (hJ : J ∈ I.powerset) (x : ι → V) :
    part J f x = g J x := by
  rw [show f = fun y => ∑ G ∈ I.powerset, g G y from funext hf, part_sum,
    sum_congr rfl fun G hG => part_of_isMultilinear (hg G hG) J x, sum_ite_eq', ite_eq_left hJ]

end Module

end Part

end B0105
