module

public import B0170.Cone.FiveLabels

@[expose] public section

namespace B0170

open B0047

variable {L : Type} [Fintype L] [DecidableEq L]

theorem isMinCutTable_of_card_le_five {t : Finset L → ℝ} (hL : Fintype.card L ≤ 5)
    (ht : IsSymTable t) (hSA : ∀ X Y, t (X ∪ Y) ≤ t X + t Y) (hM : SatisfiesMonogamy t) :
    IsMinCutTable t := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := L) (β := Fin 5)
    (by simpa using hL)
  obtain ⟨t', ht'⟩ : ∃ t' : Finset (Fin 5) → ℝ,
      ∀ X, t' X = t (Finset.univ.filter fun a => ι a ∈ X) := ⟨_, fun _ => rfl⟩
  have pre_union : ∀ X Y : Finset (Fin 5), (Finset.univ.filter fun a => ι a ∈ X ∪ Y) =
      (Finset.univ.filter fun a => ι a ∈ X) ∪ (Finset.univ.filter fun a => ι a ∈ Y) := by
    intro X Y
    ext a
    simp
  have pre_compl : ∀ X : Finset (Fin 5), (Finset.univ.filter fun a => ι a ∈ Xᶜ) =
      (Finset.univ.filter fun a => ι a ∈ X)ᶜ := by
    intro X
    ext a
    simp
  have pre_empty : (Finset.univ.filter fun a => ι a ∈ (∅ : Finset (Fin 5))) = ∅ := by
    ext a
    simp
  have pre_disj : ∀ X Y : Finset (Fin 5), Disjoint X Y →
      Disjoint (Finset.univ.filter fun a => ι a ∈ X) (Finset.univ.filter fun a => ι a ∈ Y) := by
    intro X Y h
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Finset.disjoint_left.mp h ha hb
  have hsym' : IsSymTable t' := by
    refine ⟨?_, fun X => ?_⟩
    · rw [ht', pre_empty, ht.1]
    · rw [ht', ht', pre_compl, ht.2]
  have hSA' : ∀ X Y, t' (X ∪ Y) ≤ t' X + t' Y := by
    intro X Y
    rw [ht', ht', ht', pre_union]
    exact hSA _ _
  have hM' : SatisfiesMonogamy t' := by
    intro X Y Z hXY hXZ hYZ
    have := hM _ _ _ (pre_disj X Y hXY) (pre_disj X Z hXZ) (pre_disj Y Z hYZ)
    simp only [tripartiteInfo, ht', pre_union] at this ⊢
    exact this
  have h5 := isMinCutTable_five hsym' hSA' hM'
  by_cases hne : Nonempty L
  · obtain ⟨a₀⟩ := hne
    classical
    obtain ⟨r, hr⟩ : ∃ r : Fin 5 → L, ∀ a, r (ι a) = a :=
      ⟨fun x => if h : ∃ a, ι a = x then h.choose else a₀, fun a => by
        have h : ∃ b, ι b = ι a := ⟨a, rfl⟩
        simp only [dite_eq_left h]
        exact ι.injective h.choose_spec⟩
    have e : t = fun S => t' (Finset.univ.filter fun x => r x ∈ S) := by
      funext S
      rw [ht']
      congr 1
      ext a
      simp [hr]
    rw [e]
    exact h5.pullback r
  · have hz : t = 0 := by
      funext S
      have hS : S = ∅ := by
        ext a
        exact absurd ⟨a⟩ hne
      rw [hS, ht.1]
      rfl
    rw [hz]
    exact isMinCutTable_zero

theorem monogamy_of_card_le_three {t : Finset L → ℝ} (hL : Fintype.card L ≤ 3)
    (ht : IsSymTable t) : SatisfiesMonogamy t := by
  intro X Y Z hXY hXZ hYZ
  simp only [tripartiteInfo]
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp only [Finset.empty_union, ht.1]
    linarith
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp only [Finset.empty_union, Finset.union_empty, ht.1]
    linarith
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · simp only [Finset.union_empty, ht.1]
    linarith
  have c1 := Finset.card_union_add_card_inter X Y
  have c2 := Finset.card_union_add_card_inter (X ∪ Y) Z
  rw [Finset.disjoint_iff_inter_eq_empty.mp hXY] at c1
  rw [Finset.disjoint_iff_inter_eq_empty.mp
    (Finset.disjoint_union_left.mpr ⟨hXZ, hYZ⟩)] at c2
  have huniv : X ∪ Y ∪ Z = Finset.univ := by
    apply Finset.eq_univ_of_card
    have := Finset.card_le_univ (X ∪ Y ∪ Z)
    have h1 := hX.card_pos
    have h2 := hY.card_pos
    have h3 := hZ.card_pos
    simp only [Finset.card_empty] at c1 c2
    omega
  have dXY : ∀ v, v ∈ X → v ∉ Y := fun _ hv => Finset.disjoint_left.mp hXY hv
  have dXZ : ∀ v, v ∈ X → v ∉ Z := fun _ hv => Finset.disjoint_left.mp hXZ hv
  have dYZ : ∀ v, v ∈ Y → v ∉ Z := fun _ hv => Finset.disjoint_left.mp hYZ hv
  have hv : ∀ v, v ∈ X ∨ v ∈ Y ∨ v ∈ Z := by
    intro v
    have : v ∈ X ∪ Y ∪ Z := huniv ▸ Finset.mem_univ v
    simp only [Finset.mem_union] at this
    tauto
  have e1 : X ∪ Y = Zᶜ := by
    ext v
    have := dXZ v
    have := dYZ v
    have := hv v
    simp only [Finset.mem_union, Finset.mem_compl]
    tauto
  have e2 : X ∪ Z = Yᶜ := by
    ext v
    have := dXY v
    have := dYZ v
    have := hv v
    simp only [Finset.mem_union, Finset.mem_compl]
    tauto
  have e3 : Y ∪ Z = Xᶜ := by
    ext v
    have := dXY v
    have := dXZ v
    have := hv v
    simp only [Finset.mem_union, Finset.mem_compl]
    tauto
  have hu : t Finset.univ = 0 := by rw [← Finset.compl_empty, ht.2, ht.1]
  rw [huniv, e1, e2, e3, ht.2, ht.2, ht.2, hu]
  linarith

end B0170
