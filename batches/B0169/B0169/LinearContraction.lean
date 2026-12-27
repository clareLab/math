module

public import B0055.Contraction

@[expose] public section

namespace B0169

open Finset Function B0055 B0055.Statements Labelling

open scoped Classical

variable {p : ℕ} [hpf : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

theorem decompOn_contraction {r : ℕ} (T : (Fin (r + p) → V) → ZMod p)
    (L' : Finset (Module.Dual (ZMod p) V)) {Λ : Type} [Fintype Λ] (g : Λ → Form (ZMod p) V)
    (c : (Λ → ℕ) → ZMod p)
    (hg : ∀ x, 2 ≤ (g x).1 ∧ (g x).1 < r + p ∧ IsMultilinearOn univ (g x).2 ∧
      IsSymmetricOn univ (g x).2)
    (hTeq : ∀ h, (∀ i, h i ∈ kernel L') →
      T h = ∑ μ ∈ Fintype.piFinset (fun _ : Λ => range (r + p + 1)),
        c μ * symmetrisedProduct g μ h) :
    DecompOn (kernel L') univ (fun h : Fin (r + 1) → V => T (h ∘ contractionIndex p r))
      (2 ^ (r + p) * Fintype.card Λ) := by
  set κ := contractionIndex p r with hκdef
  let P₀ : Finset (Fin (r + p)) := univ.filter fun i => (i : ℕ) < p
  have hP₀ : P₀.card = p := by
    have : P₀ = univ.map (Fin.castLEEmb (by omega : p ≤ r + p)) := by
      ext i
      simp only [P₀, mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
      constructor
      · intro hi
        exact ⟨⟨i, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, -, rfl⟩
        exact j.isLt
    rw [this, card_map, card_univ, Fintype.card_fin]
  obtain ⟨cy, hcp, hcA, htr⟩ := exists_cycle P₀ hP₀ hpf.out.two_le
  have hsymm : ∀ x, IsSymmetricOn univ (g x).2 := fun x => (hg x).2.2.2
  let Yset := univ.filter fun Lb : Labelling Λ (r + p) => IsPartition univ Lb.supp ∧
    Lb.permLabel cy = Lb ∧ ∀ B x, Lb B = some x → B.card = (g x).1
  have hYprop : ∀ Lb ∈ Yset, IsPartition univ Lb.supp ∧ Lb.permLabel cy = Lb ∧
      ∀ B x, Lb B = some x → B.card = (g x).1 := fun Lb h => (mem_filter.1 h).2
  have hB₀ : ∀ Lb ∈ Yset, ∃ B₀ ∈ Lb.supp, P₀ ⊆ B₀ := by
    intro Lb hLb
    obtain ⟨hP, hfix, hsz⟩ := hYprop Lb hLb
    refine exists_superset_of_fixed hP (fun B hB => ?_) hpf.out hP₀ hcp hcA htr hfix
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB)
    rw [hsz B x hx]
    exact (hg x).1
  have hκ0 : ∀ i, κ i = 0 ↔ i ∈ P₀ := fun i => by
    rw [hκdef, contractionIndex_eq_zero_iff]
    simp [P₀]
  have hsep : ∀ Lb ∈ Yset, ∀ B₁ ∈ Lb.supp, ∀ B₂ ∈ Lb.supp, ∀ j₁ ∈ B₁, ∀ j₂ ∈ B₂,
      κ j₁ = κ j₂ → B₁ = B₂ := by
    intro Lb hLb B₁ hB₁ B₂ hB₂ j₁ hj₁ j₂ hj₂ hκj
    obtain ⟨hP, -, -⟩ := hYprop Lb hLb
    obtain ⟨B₀, hB₀s, hPB₀⟩ := hB₀ Lb hLb
    by_cases h1 : j₁ ∈ P₀
    · have h2 : j₂ ∈ P₀ := (hκ0 j₂).1 (hκj ▸ (hκ0 j₁).2 h1)
      rw [hP.eq_of_mem hB₁ hB₀s hj₁ (hPB₀ h1), hP.eq_of_mem hB₂ hB₀s hj₂ (hPB₀ h2)]
    · have hlt : ¬((j₁ : ℕ) < p) := fun h => h1 (by simp [P₀, h])
      have := contractionIndex_injOn hlt hκj
      subst this
      exact hP.eq_of_mem hB₁ hB₂ hj₁ hj₂
  have hinj : ∀ Lb ∈ Yset, Set.InjOn (fun B : Finset (Fin (r + p)) => B.image κ) Lb.supp := by
    intro Lb hLb B₁ hB₁ B₂ hB₂ himg
    obtain ⟨hP, -, -⟩ := hYprop Lb hLb
    obtain ⟨j, hj⟩ := hP.nonempty B₁ hB₁
    have : κ j ∈ B₂.image κ := by
      have h1 : κ j ∈ B₁.image κ := mem_image_of_mem κ hj
      simp only at himg
      rwa [himg] at h1
    obtain ⟨j₂, hj₂, hκj⟩ := mem_image.1 this
    exact hsep Lb hLb B₁ hB₁ B₂ hB₂ j hj j₂ hj₂ hκj.symm
  have hTsum : ∀ h' : Fin (r + 1) → V, (∀ i, h' i ∈ kernel L') →
      T (h' ∘ κ) = ∑ Lb ∈ Yset, c Lb.count * labelEval g Lb (h' ∘ κ) := by
    intro h' hh'
    have hh : ∀ i, (h' ∘ κ) i ∈ kernel L' := fun i => hh' (κ i)
    rw [hTeq _ hh]
    have hconst : (h' ∘ κ) ∘ cy = h' ∘ κ := by
      funext i
      by_cases hi : i ∈ P₀
      · have hci : cy i ∈ P₀ := by
          by_contra hn
          have h2' : cy (cy i) = cy i := hcA _ hn
          rw [cy.injective h2'] at hn
          exact hn hi
        simp only [comp_apply]
        rw [(hκ0 _).2 hci, (hκ0 _).2 hi]
      · simp [hcA i hi]
    have hfixed : ∀ μ, symmetrisedProduct g μ (h' ∘ κ) =
        ∑ Lb ∈ Yset.filter (fun Lb => Lb.count = μ), labelEval g Lb (h' ∘ κ) := by
      intro μ
      unfold symmetrisedProduct
      rw [sum_eq_sum_fixed p (permLabel cy)
        (by funext Lb; rw [iterate_permLabel, hcp, permLabel_one]; rfl)]
      · rw [← sum_filter_of_ne (p := fun Lb => ∀ B x, Lb B = some x → B.card = (g x).1)
          fun Lb _ hne => by
            by_contra hns
            simp only [not_forall, exists_prop] at hns
            obtain ⟨B, x, hBx, hne'⟩ := hns
            exact hne (labelEval_eq_zero_of_card_ne _ hBx hne' _)]
        refine sum_congr ?_ fun _ _ => rfl
        ext Lb
        simp only [mem_filter, mem_univ, true_and, Yset]
        tauto
      · intro Lb hLb
        obtain ⟨hP, hcnt⟩ := (mem_filter.1 hLb).2
        exact mem_filter.2 ⟨mem_univ _, isPartition_permLabel hP cy,
          by rw [count_permLabel, hcnt]⟩
      · intro Lb _
        rw [labelEval_permLabel hsymm, hconst]
    simp only [hfixed, mul_sum]
    rw [← sum_fiberwise_of_maps_to (g := fun Lb : Labelling Λ (r + p) => Lb.count)
      (t := Fintype.piFinset fun _ : Λ => range (r + p + 1)) fun Lb hLb =>
        Fintype.mem_piFinset.2 fun x => mem_range.2 (Nat.lt_succ_of_le
          (count_le Lb (hYprop Lb hLb).1 x))]
    refine sum_congr rfl fun μ _ => sum_congr rfl fun Lb hLb => ?_
    rw [(mem_filter.1 hLb).2]
  let ι := {x : Finset (Fin (r + p)) × Λ // P₀ ⊆ x.1 ∧ x.1 ≠ univ}
  let blockFn : Finset (Fin (r + p)) → Λ → (Fin (r + 1) → V) → ZMod p :=
    fun B y h' => blockEval (g y).2 B (h' ∘ κ)
  let labelFn : Labelling Λ (r + p) → Finset (Fin (r + p)) → (Fin (r + 1) → V) → ZMod p :=
    fun Lb B h' => (Lb B).elim 1 fun y => blockFn B y h'
  let G : ι → (Fin (r + 1) → V) → ZMod p := fun x h' =>
    ∑ Lb ∈ Yset, if Lb x.1.1 = some x.1.2 then
      c Lb.count * ∏ B ∈ Lb.supp.erase x.1.1, labelFn Lb B h' else 0
  have hlabel : ∀ Lb ∈ Yset, ∀ h' : Fin (r + 1) → V,
      labelEval g Lb (h' ∘ κ) = ∑ x : ι, if Lb x.1.1 = some x.1.2 then
        blockFn x.1.1 x.1.2 h' * ∏ B ∈ Lb.supp.erase x.1.1, labelFn Lb B h' else 0 := by
    intro Lb hLb h'
    obtain ⟨hP, -, hsz⟩ := hYprop Lb hLb
    obtain ⟨B₀, hB₀s, hPB₀⟩ := hB₀ Lb hLb
    obtain ⟨y₀, hy₀⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB₀s)
    have hne : B₀ ≠ univ := by
      intro hu
      have := hsz B₀ y₀ hy₀
      rw [hu, card_univ, Fintype.card_fin] at this
      have := (hg y₀).2.1
      omega
    let x₀ : ι := ⟨(B₀, y₀), hPB₀, hne⟩
    rw [sum_eq_single x₀]
    · simp only [x₀, hy₀, ↓reduceIte]
      rw [labelEval_eq, ← mul_prod_erase _ _ hB₀s]
      simp only [hy₀, Option.elim, labelFn, blockFn]
    · intro x _ hx
      split_ifs with hc
      · exfalso
        apply hx
        have hxs : x.1.1 ∈ Lb.supp := by
          rw [mem_supp, hc]
          rfl
        obtain ⟨i₀, hi₀⟩ : P₀.Nonempty := by
          rw [← card_pos, hP₀]
          exact hpf.out.pos
        have hx1 : x.1.1 = B₀ := hP.eq_of_mem hxs hB₀s (x.2.1 hi₀) (hPB₀ hi₀)
        have hx2 : x.1.2 = y₀ := by
          rw [hx1, hy₀] at hc
          exact (Option.some_injective _ hc).symm
        exact Subtype.ext (Prod.ext hx1 hx2)
      · rfl
    · intro h0
      exact absurd (mem_univ x₀) h0
  have hFm : ∀ x : ι, IsMultilinearOn (x.1.1.image κ) (blockFn x.1.1 x.1.2) := by
    intro x
    have hF := blockEval_isMultilinearOn (hg x.1.2).2.2.1 x.1.1
    have hFs := isSymmetricOn_blockEval (hsymm x.1.2) x.1.1
    refine isMultilinearOn_comp hF hFs (A := x.1.1 ∩ P₀) inter_subset_left ?_ κ ?_ ?_
    · right
      rw [inter_eq_right.2 x.2.1, hP₀]
    · intro j hj j' hj'
      rw [(hκ0 j).2 (mem_inter.1 hj).2, (hκ0 j').2 (mem_inter.1 hj').2]
    · intro j hj j' _ hκj hjA
      have hjP : j ∉ P₀ := fun h => hjA (mem_inter.2 ⟨hj, h⟩)
      exact contractionIndex_injOn (fun h => hjP (by simp [P₀, h])) hκj
  have hcompl : ∀ x : ι, ∀ i' : Fin (r + 1), i' ∉ x.1.1.image κ ↔
      ∃ j, κ j = i' ∧ j ∉ x.1.1 := by
    intro x i'
    constructor
    · intro hi'
      obtain ⟨j, rfl⟩ := contractionIndex_surjective (p := p) (r := r) i'
      exact ⟨j, rfl, fun hj => hi' (mem_image_of_mem κ hj)⟩
    · rintro ⟨j, rfl, hj⟩ hi'
      obtain ⟨j', hj', hκj⟩ := mem_image.1 hi'
      apply hj
      by_cases hjP : j ∈ P₀
      · exact x.2.1 hjP
      · have hlt : ¬((j : ℕ) < p) := fun h => hjP (by simp [P₀, h])
        rw [contractionIndex_injOn hlt hκj.symm]
        exact hj'
  have hGm : ∀ x : ι, IsMultilinearOn (x.1.1.image κ)ᶜ (G x) := by
    intro x
    refine IsMultilinearOn.sum _ fun Lb hLb => ?_
    by_cases hc : Lb x.1.1 = some x.1.2
    · obtain ⟨hP, -, -⟩ := hYprop Lb hLb
      have hxs : x.1.1 ∈ Lb.supp := by
        rw [mem_supp, hc]
        rfl
      have hPe := hP.erase hxs
      let Q := (Lb.supp.erase x.1.1).image fun B => B.image κ
      have hfib : ∀ B ∈ Lb.supp.erase x.1.1,
          (Lb.supp.erase x.1.1).filter (fun B₂ => B₂.image κ = B.image κ) = {B} := by
        intro B hB
        ext B₂
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hB₂, himg⟩
          exact hinj Lb hLb (mem_of_mem_erase hB₂) (mem_of_mem_erase hB) himg
        · rintro rfl
          exact ⟨hB, rfl⟩
      have hQ : IsPartition (x.1.1.image κ)ᶜ Q := by
        refine ⟨fun B' hB' => ?_, fun B₁' hB₁' B₂' hB₂' hne => ?_, fun i' => ?_⟩
        · obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
          exact (hPe.nonempty B hB).image κ
        · obtain ⟨B₁, hB₁, rfl⟩ := mem_image.1 hB₁'
          obtain ⟨B₂, hB₂, rfl⟩ := mem_image.1 hB₂'
          rw [disjoint_left]
          intro i' hi₁ hi₂
          obtain ⟨j₁, hj₁, rfl⟩ := mem_image.1 hi₁
          obtain ⟨j₂, hj₂, hκj⟩ := mem_image.1 hi₂
          exact hne (by rw [hsep Lb hLb B₁ (mem_of_mem_erase hB₁) B₂ (mem_of_mem_erase hB₂)
            j₁ hj₁ j₂ hj₂ hκj.symm])
        · rw [mem_compl, hcompl x i']
          constructor
          · rintro ⟨j, rfl, hj⟩
            obtain ⟨B, hB, hjB⟩ := (hP.mem_iff j).1 (mem_univ j)
            have hBx : B ≠ x.1.1 := fun h => hj (h ▸ hjB)
            exact ⟨B.image κ, mem_image_of_mem _ (mem_erase.2 ⟨hBx, hB⟩), mem_image_of_mem κ hjB⟩
          · rintro ⟨B', hB', hi'⟩
            obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
            obtain ⟨j, hj, rfl⟩ := mem_image.1 hi'
            refine ⟨j, rfl, fun hjx => ?_⟩
            exact (ne_of_mem_erase hB) (hP.eq_of_mem (mem_of_mem_erase hB) hxs hj hjx)
      have hprod : ∀ h', ∏ B ∈ Lb.supp.erase x.1.1, labelFn Lb B h' =
          ∏ B' ∈ Q, ∏ B ∈ (Lb.supp.erase x.1.1).filter (fun B => B.image κ = B'),
            labelFn Lb B h' := fun h' =>
        (prod_fiberwise_of_maps_to (fun B hB => mem_image_of_mem _ hB) _).symm
      refine IsMultilinearOn.congr
        (f := fun h' => c Lb.count * ∏ B ∈ Lb.supp.erase x.1.1, labelFn Lb B h')
        (((IsMultilinearOn.prod hQ (F := fun B' h' =>
          ∏ B ∈ (Lb.supp.erase x.1.1).filter (fun B => B.image κ = B'), labelFn Lb B h')
          fun B' hB' => ?_).const_mul (c Lb.count)).congr
        fun h' => (congrArg (c Lb.count * ·) (hprod h')).symm)
        fun h' => by simp only [hc, ↓reduceIte]
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
      rw [hfib B hB]
      simp only [prod_singleton]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_supp.1 (mem_of_mem_erase hB))
      have hF := blockEval_isMultilinearOn (hg y).2.2.1 B
      have hFs := isSymmetricOn_blockEval (hsymm y) B
      refine (isMultilinearOn_comp hF hFs (A := B ∩ P₀) inter_subset_left ?_ κ ?_ ?_).congr
        fun h' => by simp only [labelFn, blockFn, hy, Option.elim]
      · left
        rw [eq_empty_iff_forall_notMem]
        intro j hj
        exact (ne_of_mem_erase hB) (hP.eq_of_mem (mem_of_mem_erase hB) hxs (mem_inter.1 hj).1
          (x.2.1 (mem_inter.1 hj).2))
      · intro j hj j' hj'
        rw [(hκ0 j).2 (mem_inter.1 hj).2, (hκ0 j').2 (mem_inter.1 hj').2]
      · intro j hj j' _ hκj hjA
        have hjP : j ∉ P₀ := fun h => hjA (mem_inter.2 ⟨hj, h⟩)
        exact contractionIndex_injOn (fun h => hjP (by simp [P₀, h])) hκj
    · exact IsMultilinearOn.zero.congr fun h' => by simp only [hc, ↓reduceIte]
  have himgne : ∀ x : ι, (x.1.1.image κ).Nonempty := fun x => by
    obtain ⟨i₀, hi₀⟩ : P₀.Nonempty := by
      rw [← card_pos, hP₀]
      exact hpf.out.pos
    exact ⟨κ i₀, mem_image_of_mem κ (x.2.1 hi₀)⟩
  have himgc : ∀ x : ι, (x.1.1.image κ)ᶜ.Nonempty := fun x => by
    obtain ⟨j, hj⟩ := (eq_univ_iff_forall.not).1 x.2.2 |> not_forall.1
    exact ⟨κ j, mem_compl.2 ((hcompl x (κ j)).2 ⟨j, rfl, hj⟩)⟩
  have hne : ∀ x : ι, x.1.1.image κ ≠ (x.1.1.image κ)ᶜ := fun x =>
    ne_compl_of_nonempty (himgne x)
  let t : ι → Term (ZMod p) V (r + 1) := fun x =>
    ⟨{x.1.1.image κ, (x.1.1.image κ)ᶜ},
      fun B => if B = x.1.1.image κ then blockFn x.1.1 x.1.2 else G x, 1⟩
  refine ⟨ι, inferInstance, t, ?_, fun x => ⟨⟨isPartition_pair (himgne x) (himgc x),
    fun B hB => ?_⟩, ?_⟩, fun h' hh' => ?_⟩
  · calc Fintype.card ι ≤ Fintype.card (Finset (Fin (r + p)) × Λ) := Fintype.card_subtype_le _
      _ = 2 ^ (r + p) * Fintype.card Λ := by simp [Fintype.card_prod, Fintype.card_finset]
  · rcases mem_insert.1 hB with rfl | hB
    · simp only [t, ↓reduceIte]
      exact hFm x
    · rw [mem_singleton.1 hB]
      simp only [t, (hne x).symm, ↓reduceIte]
      exact hGm x
  · simp only [t]
    rw [card_pair (hne x)]
  · show T (h' ∘ κ) = _
    rw [hTsum h' hh']
    simp only [Term.eval, t, one_mul]
    have he : ∀ x : ι, ∏ B ∈ ({x.1.1.image κ, (x.1.1.image κ)ᶜ} : Finset (Finset (Fin (r + 1)))),
        (if B = x.1.1.image κ then blockFn x.1.1 x.1.2 else G x) h' =
        blockFn x.1.1 x.1.2 h' * G x h' := fun x => by
      rw [prod_pair (hne x)]
      simp only [(hne x).symm, ↓reduceIte]
    simp only [he, G, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun Lb hLb => ?_
    rw [hlabel Lb hLb h', mul_sum]
    refine sum_congr rfl fun x _ => ?_
    split_ifs
    · ring
    · simp

end B0169
