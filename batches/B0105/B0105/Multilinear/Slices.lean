module

public import B0105.Multilinear.Layers

@[expose] public section

namespace B0105

open Finset Function
open scoped Classical BigOperators

variable {ι V : Type*}

theorem Adjacent.symm {x y : ι → V} (h : Adjacent x y) : Adjacent y x := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun i hi => (hc i hi).symm⟩

theorem adjacent_update_left [DecidableEq ι] (x : ι → V) (c : ι) (t : V) :
    Adjacent (update x c t) x :=
  (adjacent_update x c t).symm

theorem reflTransGen_symm {Y : Set (ι → V)} {x y : ι → V}
    (h : Relation.ReflTransGen (fun a b => a ∈ Y ∧ b ∈ Y ∧ Adjacent a b) x y) :
    Relation.ReflTransGen (fun a b => a ∈ Y ∧ b ∈ Y ∧ Adjacent a b) y x := by
  refine Relation.reflTransGen_swap.1 (Relation.ReflTransGen.mono ?_ x y h)
  intro a b hab
  exact ⟨hab.2.1, hab.1, hab.2.2.symm⟩

theorem reflTransGen_mono_set {Y Z : Set (ι → V)} (hYZ : Y ⊆ Z) {x y : ι → V}
    (h : Relation.ReflTransGen (fun a b => a ∈ Y ∧ b ∈ Y ∧ Adjacent a b) x y) :
    Relation.ReflTransGen (fun a b => a ∈ Z ∧ b ∈ Z ∧ Adjacent a b) x y :=
  Relation.ReflTransGen.mono (fun _ _ hab => ⟨hYZ hab.1, hYZ hab.2.1, hab.2.2⟩) x y h

variable [Fintype ι] [DecidableEq ι] [Fintype V]

theorem card_slice (S : Finset ι) (z : ι → V) :
    #{x : ι → V | ∀ i ∉ S, x i = z i} = Fintype.card V ^ S.card := by
  rw [← Fintype.card_subtype]
  let e : {x : ι → V // ∀ i ∉ S, x i = z i} ≃ (S → V) :=
    { toFun := fun x i => x.1 i
      invFun := fun w => ⟨fun i => if h : i ∈ S then w ⟨i, h⟩ else z i, fun i hi => by
        simp [hi]⟩
      left_inv := fun x => Subtype.ext (funext fun i => by
        by_cases h : i ∈ S
        · simp [h]
        · simp [h, x.2 i h])
      right_inv := fun w => funext fun i => by simp [i.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe]

theorem card_slice_filter_mul (S : Finset ι) (z : ι → V) {p : (ι → V) → Prop} [DecidablePred p]
    (hp : ∀ x y, (∀ i ∈ S, x i = y i) → (p x ↔ p y)) :
    #{x | (∀ i ∉ S, x i = z i) ∧ p x} * Fintype.card (ι → V) =
      #{x | p x} * Fintype.card V ^ S.card := by
  rw [← card_slice S z, ← card_univ, ← card_product, ← card_product]
  refine card_nbij' (fun a => (S.piecewise a.1 a.2, S.piecewise a.2 z))
    (fun b => (S.piecewise b.1 z, S.piecewise b.2 b.1)) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and] at ha ⊢
    refine ⟨(hp _ _ fun i hi => ?_).2 ha.1.2, fun i hi => ?_⟩
    · simp [piecewise_eq_of_mem _ _ _ hi]
    · simp [piecewise_eq_of_notMem _ _ _ hi]
  · intro b hb
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and] at hb ⊢
    refine ⟨⟨fun i hi => ?_, (hp _ _ fun i hi => ?_).2 hb.1⟩, trivial⟩
    · simp [piecewise_eq_of_notMem _ _ _ hi]
    · simp [piecewise_eq_of_mem _ _ _ hi]
  · intro a ha
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and] at ha
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · by_cases hi : i ∈ S
      · simp [piecewise_eq_of_mem _ _ _ hi]
      · simp [piecewise_eq_of_notMem _ _ _ hi, ha.1.1 i hi]
    · by_cases hi : i ∈ S
      · simp [piecewise_eq_of_mem _ _ _ hi]
      · simp [piecewise_eq_of_notMem _ _ _ hi]
  · intro b hb
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and] at hb
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · by_cases hi : i ∈ S
      · simp [piecewise_eq_of_mem _ _ _ hi]
      · simp [piecewise_eq_of_notMem _ _ _ hi]
    · by_cases hi : i ∈ S
      · simp [piecewise_eq_of_mem _ _ _ hi]
      · simp [piecewise_eq_of_notMem _ _ _ hi, hb.2 i hi]

variable {K : Type*} [Field K]

noncomputable def columnForm {H : Type*} [AddCommGroup H] [Module K H] [AddCommGroup V]
    [Module K V] (f : (ι → V) → H) (c : ι) (x : ι → V) : V →ₗ[K] H :=
  if h : ∃ φ : V →ₗ[K] H, ∀ t, f (update x c t) = f (update x c 0) + φ t then h.choose else 0

variable {H : Type*} [AddCommGroup H] [Module K H] [AddCommGroup V] [Module K V]

omit [Fintype ι] [Fintype V] in
theorem columnForm_apply {S : Finset ι} {f : (ι → V) → H} (hf : IsMultiaffine K S f) {c : ι}
    (hc : c ∈ S) (x : ι → V) (t : V) :
    columnForm (K := K) f c x t = f (update x c t) - f (update x c 0) := by
  have h : ∃ φ : V →ₗ[K] H, ∀ t, f (update x c t) = f (update x c 0) + φ t := hf.2 c hc x
  unfold columnForm
  split
  · rename_i h'
    rw [h'.choose_spec t]
    abel
  · exact absurd h ‹_›

omit [Fintype ι] [Fintype V] in
theorem columnForm_update (f : (ι → V) → H) (c : ι) (x : ι → V) (s : V) :
    columnForm (K := K) f c (update x c s) = columnForm f c x := by
  simp only [columnForm, update_idem]

omit [Fintype ι] [Fintype V] in
theorem columnForm_eq_of_eq {S : Finset ι} {f : (ι → V) → H} (hf : IsMultiaffine K S f) {c : ι}
    (hc : c ∈ S) {x y : ι → V} (h : ∀ i ∈ S.erase c, x i = y i) :
    columnForm (K := K) f c x = columnForm f c y := by
  have e : ∀ t, f (update x c t) = f (update y c t) := fun t => hf.1 _ _ fun i hi => by
    by_cases hic : i = c
    · subst hic
      simp
    · rw [update_of_ne hic, update_of_ne hic]
      exact h i (mem_erase.2 ⟨hic, hi⟩)
  exact LinearMap.ext fun t => by rw [columnForm_apply hf hc, columnForm_apply hf hc, e, e]

omit [Fintype ι] [Fintype V] in
theorem eq_add_columnForm {S : Finset ι} {f : (ι → V) → H} (hf : IsMultiaffine K S f) {c : ι}
    (hc : c ∈ S) (x : ι → V) : f x = f (update x c 0) + columnForm (K := K) f c x (x c) := by
  rw [columnForm_apply hf hc, update_eq_self]
  abel

theorem card_le_card_solutions_mul_pow [Fintype K] {κ : Type*} [Fintype κ] (φ : κ → V →ₗ[K] K)
    (t₀ : V) : Fintype.card V ≤ #{t | ∀ j, φ j t = φ j t₀} * Fintype.card K ^ Fintype.card κ := by
  let Φ : V →ₗ[K] (κ → K) := LinearMap.pi φ
  rw [← Nat.card_eq_fintype_card (α := V), ← AddSubgroup.card_ker_mul_card_range Φ.toAddMonoidHom]
  refine Nat.mul_le_mul ?_ ?_
  · rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun k => ⟨t₀ + k.1, ?_⟩) fun k k' h => ?_
    · have hk : ∀ j, φ j k.1 = 0 := fun j => congr_fun (AddMonoidHom.mem_ker.1 k.2) j
      simp only [mem_filter, mem_univ, true_and]
      intro j
      rw [map_add, hk j, add_zero]
    · exact Subtype.ext (add_left_cancel (congrArg Subtype.val h))
  · calc Nat.card Φ.toAddMonoidHom.range ≤ Nat.card (κ → K) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = Fintype.card K ^ Fintype.card κ := by rw [Nat.card_eq_fintype_card, Fintype.card_fun]

end B0105
