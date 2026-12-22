module

public import B0045.Kernels
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Lemmas

@[expose] public section

namespace B0045

open Statements Finset

variable {M I : Type} [AddCommGroup M] [Fintype I] [DecidableEq I] {k : ℕ} {a l : I}

theorem mem_nsmulRange {z : M} : z ∈ nsmulRange (M := M) k ↔ ∃ w, k • w = z := by
  simp [nsmulRange]

theorem mem_nsmulKernel {z : M} : z ∈ nsmulKernel (M := M) k ↔ k • z = 0 := by
  simp [nsmulKernel]

theorem map_total_difference_coordinate (hc : Fintype.card I = k + 1) (hal : a ≠ l) :
    ((({Sum.inr (Sum.inr 1)} ⊔ {Sum.inl l} : Finset (I ⊕ I ⊕ Fin 2)).inf
      (kernelFamily (M := M) k a l)).map totalSum) = nsmulRange k := by
  ext z
  simp only [AddSubgroup.mem_map, Finset.inf_union, Finset.inf_singleton,
    AddSubgroup.mem_inf, mem_difference, mem_coordinate, mem_nsmulRange, totalSum_apply]
  constructor
  · rintro ⟨y, ⟨⟨hd, -⟩, hl⟩, rfl⟩
    exact ⟨y a, by rw [sum_eq_nsmul_add hc hd, hl, add_zero]⟩
  · rintro ⟨w, rfl⟩
    refine ⟨fun i => if i = l then 0 else w, ⟨⟨fun i hi => by simp [hi, hal], by simp⟩, by simp⟩,
      ?_⟩
    rw [sum_eq_nsmul_add hc (a := a) (l := l) (y := fun i => if i = l then 0 else w)
      (fun i hi => by simp [hi, hal])]
    simp [hal]

theorem map_coordinate_difference :
    (kernelFamily (M := M) k a l (Sum.inr (Sum.inr 1))).map
      (Pi.evalAddMonoidHom (fun _ => M) l) = nsmulKernel k := by
  ext z
  simp only [AddSubgroup.mem_map, mem_difference, mem_nsmulKernel, Pi.evalAddMonoidHom_apply]
  constructor
  · rintro ⟨y, ⟨-, hk⟩, rfl⟩
    exact hk
  · intro hz
    by_cases hal : a = l
    · subst hal
      exact ⟨fun _ => z, ⟨fun _ _ => rfl, hz⟩, rfl⟩
    · exact ⟨fun i => if i = l then z else 0, ⟨fun i hi => by simp [hi, hal], by simpa⟩,
        by simp⟩

theorem map_coordinate_difference_erase (hal : a ≠ l) :
    ((({Sum.inr (Sum.inr 1)} ⊔ (univ.erase l).sup fun j => {Sum.inl j} :
      Finset (I ⊕ I ⊕ Fin 2)).inf (kernelFamily (M := M) k a l)).map
        (Pi.evalAddMonoidHom (fun _ => M) l)) = nsmulKernel k := by
  ext z
  simp only [AddSubgroup.mem_map, Finset.inf_union, Finset.inf_singleton,
    AddSubgroup.mem_inf, mem_difference, mem_coordinates_erase, mem_nsmulKernel,
    Pi.evalAddMonoidHom_apply]
  constructor
  · rintro ⟨y, ⟨⟨-, hk⟩, -⟩, rfl⟩
    exact hk
  · intro hz
    exact ⟨fun i => if i = l then z else 0,
      ⟨⟨fun i hi => by simp [hi, hal], by simpa⟩, fun j hj => by simp [hj]⟩, by simp⟩

theorem map_total_difference (hc : Fintype.card I = k + 1) (hal : a ≠ l) :
    (kernelFamily (M := M) k a l (Sum.inr (Sum.inr 1))).map totalSum =
      nsmulRange k ⊔ nsmulKernel k := by
  ext z
  simp only [AddSubgroup.mem_map, mem_difference, totalSum_apply]
  constructor
  · rintro ⟨y, ⟨hd, hk⟩, rfl⟩
    rw [sum_eq_nsmul_add hc hd]
    exact AddSubgroup.add_mem_sup (mem_nsmulRange.mpr ⟨y a, rfl⟩) (mem_nsmulKernel.mpr hk)
  · intro hz
    obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hz
    obtain ⟨w, rfl⟩ := mem_nsmulRange.mp hu
    refine ⟨fun i => if i = l then v else w,
      ⟨fun i hi => by simp [hi, hal], by simpa using mem_nsmulKernel.mp hv⟩, ?_⟩
    rw [sum_eq_nsmul_add hc (a := a) (l := l) (y := fun i => if i = l then v else w)
      (fun i hi => by simp [hi, hal])]
    simp [hal]

theorem map_total_omitted (hc : Fintype.card I = k + 1) :
    ((univ.sup fun j => ({Sum.inr (Sum.inl j)} : Finset (I ⊕ I ⊕ Fin 2))).inf
      (kernelFamily (M := M) k a l)).map totalSum = nsmulKernel k := by
  ext z
  simp only [AddSubgroup.mem_map, mem_omitted_all, mem_nsmulKernel, totalSum_apply]
  constructor
  · rintro ⟨y, hd, rfl⟩
    exact (omitted_eq_zero hc hd).2
  · intro hz
    refine ⟨fun _ => z, fun i => ?_, ?_⟩
    · rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, hc,
        Nat.add_sub_cancel, hz]
    · rw [Finset.sum_const, Finset.card_univ, hc, succ_nsmul, hz, zero_add]

theorem map_erase_eq_top (i : I) (φ : (I → M) →+ M) (hφ : ∀ z, φ (Pi.single i z) = z) :
    (((univ.erase i).sup fun j => ({Sum.inl j} : Finset (I ⊕ I ⊕ Fin 2))).inf
      (kernelFamily (M := M) k a l)).map φ = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ⟨Pi.single i z, ?_, hφ z⟩
  rw [SetLike.mem_coe, mem_coordinates_erase]
  intro j hj
  simp [hj]

theorem difference_coordinates_le :
    ((({Sum.inr (Sum.inr 1)} ⊔ {Sum.inl l} ⊔ {Sum.inl a} : Finset (I ⊕ I ⊕ Fin 2)).inf
      (kernelFamily (M := M) k a l))) ≤ kernelFamily k a l (Sum.inr (Sum.inr 0)) := by
  intro y hy
  simp only [Finset.inf_union, Finset.inf_singleton, AddSubgroup.mem_inf,
    mem_difference, mem_coordinate] at hy
  obtain ⟨⟨⟨hd, -⟩, hl⟩, ha⟩ := hy
  have hy0 : y = 0 := funext fun i => by
    by_cases hi : i = l
    · rw [hi, hl, Pi.zero_apply]
    · rw [hd i hi, ha, Pi.zero_apply]
  rw [hy0]
  exact zero_mem _

theorem coordinates_erase_eq_bot :
    ((((univ.erase l).sup fun j => {Sum.inl j}) ⊔ {Sum.inl l} : Finset (I ⊕ I ⊕ Fin 2)).inf
      (kernelFamily (M := M) k a l)) = ⊥ := by
  refine eq_bot_iff.mpr fun y hy => ?_
  simp only [Finset.inf_union, Finset.inf_singleton, AddSubgroup.mem_inf,
    mem_coordinates_erase, mem_coordinate] at hy
  refine (AddSubgroup.mem_bot).mpr (funext fun i => ?_)
  by_cases hi : i = l
  · rw [hi, hy.2, Pi.zero_apply]
  · rw [hy.1 i hi, Pi.zero_apply]

theorem coordinate_difference_erase_eq_bot :
    (({Sum.inl l} ⊔ ({Sum.inr (Sum.inr 1)} ⊔ (univ.erase l).sup fun j => {Sum.inl j}) :
      Finset (I ⊕ I ⊕ Fin 2)).inf (kernelFamily (M := M) k a l)) = ⊥ :=
  eq_bot_iff.mpr ((Finset.inf_mono (by
    intro x
    simp only [Finset.mem_union]
    tauto)).trans coordinates_erase_eq_bot.le)

theorem omitted_le_difference (hc : Fintype.card I = k + 1) :
    ((univ.sup fun j => ({Sum.inr (Sum.inl j)} : Finset (I ⊕ I ⊕ Fin 2))).inf
      (kernelFamily (M := M) k a l)) ≤ kernelFamily k a l (Sum.inr (Sum.inr 1)) := by
  intro y hy
  rw [mem_omitted_all] at hy
  obtain ⟨hy, hk⟩ := omitted_eq_zero hc hy
  rw [mem_difference]
  exact ⟨fun i _ => by rw [hy i, hy a], by rw [hy l]; exact hk⟩

theorem coordinates_erase_le_omitted (i : I) :
    (((univ.erase i).sup fun j => ({Sum.inl j} : Finset (I ⊕ I ⊕ Fin 2))).inf
      (kernelFamily (M := M) k a l)) ≤ kernelFamily k a l (Sum.inr (Sum.inl i)) := by
  intro y hy
  rw [mem_coordinates_erase] at hy
  rw [mem_omitted]
  exact Finset.sum_eq_zero fun j hj => hy j (Finset.ne_of_mem_erase hj)

theorem total_coordinate_le_omitted (i : I) :
    (({Sum.inr (Sum.inr 0)} ⊔ {Sum.inl i} : Finset (I ⊕ I ⊕ Fin 2)).inf
      (kernelFamily (M := M) k a l)) ≤ kernelFamily k a l (Sum.inr (Sum.inl i)) := by
  intro y hy
  simp only [Finset.inf_union, Finset.inf_singleton, AddSubgroup.mem_inf,
    mem_total, mem_coordinate] at hy
  rw [mem_omitted, Finset.sum_erase_eq_sub (mem_univ i), hy.1, hy.2, sub_zero]

theorem omitted_coordinate_le_total (i : I) :
    (({Sum.inr (Sum.inl i)} ⊔ {Sum.inl i} : Finset (I ⊕ I ⊕ Fin 2)).inf
      (kernelFamily (M := M) k a l)) ≤ kernelFamily k a l (Sum.inr (Sum.inr 0)) := by
  intro y hy
  simp only [Finset.inf_union, Finset.inf_singleton, AddSubgroup.mem_inf,
    mem_omitted, mem_coordinate] at hy
  rw [mem_total, ← Finset.sum_erase_add univ y (mem_univ i), hy.1, hy.2, add_zero]

end B0045
