module

public import B0176.LinearAlgebra.LinearSystem
public import B0176.Valuation.Necessity
public import Mathlib.Order.Zorn

@[expose] public section

noncomputable section

namespace B0176

universe u v w z

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)}

def IsIntegerModule (v : AddValuation K (WithTop Γ)) (H : AddSubgroup K) : Prop :=
  ∀ a ∈ integer v, ∀ x ∈ H, a * x ∈ H

theorem IsIntegerModule.mem_of_val_le {H : AddSubgroup K} (hH : IsIntegerModule v H) {h x : K}
    (hh : h ∈ H) (h0 : h ≠ 0) (hle : v h ≤ v x) : x ∈ H := by
  have h1 : x * h⁻¹ ∈ integer v := (mul_inv_mem_integer_iff h0).mpr hle
  have h2 := hH _ h1 h hh
  rwa [inv_mul_cancel_right₀ h0] at h2

theorem IsIntegerModule.val_lt {H : AddSubgroup K} (hH : IsIntegerModule v H) {h y : K}
    (hy : y ∈ H) (hh : h ∉ H) : v h < v y := by
  by_contra hlt
  push Not at hlt
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [v.map_zero, top_le_iff, v.top_iff] at hlt
    exact hh (hlt ▸ H.zero_mem)
  exact hh (hH.mem_of_val_le hy hy0 hlt)

theorem IsIntegerModule.le_total {H H' : AddSubgroup K} (hH : IsIntegerModule v H)
    (hH' : IsIntegerModule v H') : H ≤ H' ∨ H' ≤ H := by
  by_contra hc
  push Not at hc
  obtain ⟨h₁, h₂⟩ := hc
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp h₁
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp h₂
  have e1 := hH'.val_lt hy hx'
  have e2 := hH.val_lt hx hy'
  exact lt_asymm e1 e2

theorem coset_subset {H H' : AddSubgroup K} (hle : H ≤ H') {c c' z₀ : K} (h₀ : z₀ - c ∈ H)
    (h₀' : z₀ - c' ∈ H') {z : K} (hz : z - c ∈ H) : z - c' ∈ H' := by
  have e : z - c' = (z - c) - (z₀ - c) + (z₀ - c') := by ring
  rw [e]
  exact H'.add_mem (H'.sub_mem (hle hz) (hle h₀)) h₀'

theorem closedBall_subset {c₁ c₂ x₀ : K} {γ₁ γ₂ : Γ} (h₁ : x₀ ∈ closedBall v c₁ γ₁)
    (h₂ : x₀ ∈ closedBall v c₂ γ₂) (hle : γ₂ ≤ γ₁) :
    closedBall v c₁ γ₁ ⊆ closedBall v c₂ γ₂ := by
  intro x hx
  have hle' : (γ₂ : WithTop Γ) ≤ γ₁ := WithTop.coe_le_coe.mpr hle
  have h1 : (γ₂ : WithTop Γ) ≤ v (c₁ - x₀) := by
    have : (γ₁ : WithTop Γ) ≤ v (x₀ - c₁) := h₁
    rw [v.map_sub_swap]
    exact hle'.trans this
  have e : x - c₂ = (x - c₁) + (c₁ - x₀) + (x₀ - c₂) := by ring
  show (γ₂ : WithTop Γ) ≤ v (x - c₂)
  rw [e]
  exact v.map_le_add (v.map_le_add (hle'.trans hx) h1) h₂

theorem exists_mem_cosets (hsph : IsSphericallyComplete v) {J : Type w} (c : J → K)
    (H : J → AddSubgroup K) (hH : ∀ j, IsIntegerModule v (H j))
    (hint : ∀ j j', ∃ z, z - c j ∈ H j ∧ z - c j' ∈ H j') : ∃ z, ∀ j, z - c j ∈ H j := by
  by_cases hmin : ∃ j₀, ∀ j, H j₀ ≤ H j
  · obtain ⟨j₀, hj₀⟩ := hmin
    refine ⟨c j₀, fun j => ?_⟩
    obtain ⟨z₀, hz₀, hz₀'⟩ := hint j₀ j
    exact coset_subset (hj₀ j) hz₀ hz₀' (by rw [sub_self]; exact (H j₀).zero_mem)
  push Not at hmin
  let T : Set (K × Γ) := {p | ∃ j j' h, p.1 - c j' ∈ H j' ∧ h ∈ H j ∧ h ∉ H j' ∧ v h = p.2}
  have hT1 : ∀ p ∈ T, ∃ j', p.1 - c j' ∈ H j' ∧
      ∀ x, x - c j' ∈ H j' → x ∈ closedBall v p.1 p.2 := by
    rintro p ⟨j, j', h, hp, hh, hh', hv⟩
    refine ⟨j', hp, fun x hx => ?_⟩
    have hx' : x - p.1 ∈ H j' := by
      have e : x - p.1 = (x - c j') - (p.1 - c j') := by ring
      rw [e]
      exact (H j').sub_mem hx hp
    show (p.2 : WithTop Γ) ≤ v (x - p.1)
    rw [← hv]
    exact ((hH j').val_lt hx' hh').le
  have hchain : IsChain (fun p q : K × Γ => closedBall v p.1 p.2 ⊆ closedBall v q.1 q.2) T := by
    intro p hp q hq _
    obtain ⟨jp, -, hp1⟩ := hT1 p hp
    obtain ⟨jq, -, hq1⟩ := hT1 q hq
    obtain ⟨z₀, hz₀, hz₀'⟩ := hint jp jq
    rcases le_total p.2 q.2 with hle | hle
    · exact Or.inr (closedBall_subset (hq1 _ hz₀') (hp1 _ hz₀) hle)
    · exact Or.inl (closedBall_subset (hp1 _ hz₀) (hq1 _ hz₀') hle)
  obtain ⟨x, hx⟩ := hsph T hchain
  refine ⟨x, fun j => ?_⟩
  obtain ⟨j₁, hj₁⟩ := hmin j
  have hle : H j₁ ≤ H j := ((hH j).le_total (hH j₁)).resolve_left hj₁
  obtain ⟨h, hh, hh'⟩ := Set.not_subset.mp hj₁
  have h0 : h ≠ 0 := fun h0 => hh' (h0 ▸ (H j₁).zero_mem)
  obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr h0)
  obtain ⟨z₁, hz₁, -⟩ := hint j₁ j₁
  have hp : ((z₁, γ) : K × Γ) ∈ T := ⟨j, j₁, h, hz₁, hh, hh', hγ.symm⟩
  have hxb := hx _ hp
  have key : closedBall v z₁ γ ⊆ {y | y - c j ∈ H j} := by
    intro y hy
    have hyz : y - z₁ ∈ H j := by
      have hy' : (γ : WithTop Γ) ≤ v (y - z₁) := hy
      rw [hγ] at hy'
      exact (hH j).mem_of_val_le hh h0 hy'
    obtain ⟨z₀, hz₀, hz₀'⟩ := hint j₁ j
    have hz₁j : z₁ - c j ∈ H j := coset_subset hle hz₀ hz₀' hz₁
    have e : y - c j = (y - z₁) + (z₁ - c j) := by ring
    show y - c j ∈ H j
    rw [e]
    exact (H j).add_mem hyz hz₁j
  exact key hxb

theorem evalForm_congr {ι : Type w} (φ : ι →₀ K) {x y : ι → K} (h : ∀ a ∈ φ.support, x a = y a) :
    evalForm φ x = evalForm φ y := by
  rw [evalForm_apply, evalForm_apply, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun a ha => by rw [h a ha]

theorem exists_subset_of_isChain {α : Type w} {c : Set (Set α)} (hc : IsChain (· ⊆ ·) c)
    (hne : c.Nonempty) (s : Finset α) (hs : (s : Set α) ⊆ ⋃₀ c) : ∃ t ∈ c, (s : Set α) ⊆ t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨t, ht⟩ := hne
    exact ⟨t, ht, by simp⟩
  | insert a s _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    obtain ⟨t₁, ht₁, hat₁⟩ := Set.mem_sUnion.mp hs.1
    obtain ⟨t₂, ht₂, hst₂⟩ := ih hs.2
    rcases hc.total ht₁ ht₂ with h | h
    · exact ⟨t₂, ht₂, by rw [Finset.coe_insert]; exact Set.insert_subset (h hat₁) hst₂⟩
    · exact ⟨t₁, ht₁, by rw [Finset.coe_insert]; exact Set.insert_subset hat₁ (hst₂.trans h)⟩

theorem exists_solution_of_isSphericallyComplete (hsph : IsSphericallyComplete v) {ι : Type w}
    {E : Type z} (φ : E → ι →₀ K) (β : E → K) (H : E → AddSubgroup K)
    (hH : ∀ e, IsIntegerModule v (H e))
    (h : ∀ s : Finset E, ∃ x : ι → K, ∀ e ∈ s, evalForm (φ e) x - β e ∈ H e) :
    ∃ x : ι → K, ∀ e, evalForm (φ e) x - β e ∈ H e := by
  classical
  let Sol : Finset E → (ι → K) → Prop := fun s y => ∀ e ∈ s, evalForm (φ e) y - β e ∈ H e
  let Good : Set (ι × K) → Prop := fun g => ∀ (s : Finset E) (g' : Finset (ι × K)),
    (g' : Set (ι × K)) ⊆ g → ∃ y : ι → K, Sol s y ∧ ∀ p ∈ g', y p.1 = p.2
  obtain ⟨m, hm⟩ := zorn_subset {g | Good g} (fun c hcS hc => by
    refine ⟨⋃₀ c, fun s g' hg' => ?_, fun t ht => Set.subset_sUnion_of_mem ht⟩
    rcases c.eq_empty_or_nonempty with hce | hne
    · have hg0 : g' = ∅ := by
        rw [hce, Set.sUnion_empty] at hg'
        exact Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hg')
      obtain ⟨y, hy⟩ := h s
      exact ⟨y, hy, by simp [hg0]⟩
    · obtain ⟨t, ht, hgt⟩ := exists_subset_of_isChain hc hne g' hg'
      exact hcS ht s g' hgt)
  have hgood : Good m := hm.1
  have htot : ∀ i, ∃ a, (i, a) ∈ m := by
    intro i
    by_contra hi
    push Not at hi
    let J := {p : Finset E × Finset (ι × K) // (p.2 : Set (ι × K)) ⊆ m}
    have hy₀ : ∀ j : J, ∃ y, Sol j.1.1 y ∧ ∀ p ∈ j.1.2, y p.1 = p.2 :=
      fun j => hgood j.1.1 j.1.2 j.2
    choose y₀ hy₀s hy₀a using hy₀
    let Hj : J → AddSubgroup K := fun j =>
      { carrier := {z | ∃ hv : ι → K, (∀ e ∈ j.1.1, evalForm (φ e) hv ∈ H e) ∧
          (∀ p ∈ j.1.2, hv p.1 = 0) ∧ hv i = z}
        zero_mem' := ⟨0, fun e _ => by rw [map_zero]; exact (H e).zero_mem, fun _ _ => rfl, rfl⟩
        add_mem' := by
          rintro _ _ ⟨a, ha1, ha2, rfl⟩ ⟨b, hb1, hb2, rfl⟩
          refine ⟨a + b, fun e he => ?_, fun p hp => ?_, rfl⟩
          · rw [map_add]
            exact (H e).add_mem (ha1 e he) (hb1 e he)
          · simp [ha2 p hp, hb2 p hp]
        neg_mem' := by
          rintro _ ⟨a, ha1, ha2, rfl⟩
          refine ⟨-a, fun e he => ?_, fun p hp => ?_, rfl⟩
          · rw [map_neg]
            exact (H e).neg_mem (ha1 e he)
          · simp [ha2 p hp] }
    have hHj : ∀ j, IsIntegerModule v (Hj j) := by
      rintro j b hb _ ⟨a, ha1, ha2, rfl⟩
      refine ⟨b • a, fun e he => ?_, fun p hp => ?_, rfl⟩
      · rw [map_smul, smul_eq_mul]
        exact hH e b hb _ (ha1 e he)
      · simp [ha2 p hp]
    have hmem : ∀ j z, z - y₀ j i ∈ Hj j ↔
        ∃ y, Sol j.1.1 y ∧ (∀ p ∈ j.1.2, y p.1 = p.2) ∧ y i = z := by
      intro j z
      constructor
      · rintro ⟨a, ha1, ha2, ha3⟩
        refine ⟨y₀ j + a, fun e he => ?_, fun p hp => ?_, ?_⟩
        · have e1 : evalForm (φ e) (y₀ j + a) - β e =
              (evalForm (φ e) (y₀ j) - β e) + evalForm (φ e) a := by
            rw [map_add]
            ring
          rw [e1]
          exact (H e).add_mem (hy₀s j e he) (ha1 e he)
        · simp [ha2 p hp, hy₀a j p hp]
        · simp [ha3]
      · rintro ⟨y, hy1, hy2, hy3⟩
        refine ⟨y - y₀ j, fun e he => ?_, fun p hp => ?_, by simp [hy3]⟩
        · have e1 : evalForm (φ e) (y - y₀ j) =
              (evalForm (φ e) y - β e) - (evalForm (φ e) (y₀ j) - β e) := by
            rw [map_sub]
            ring
          rw [e1]
          exact (H e).sub_mem (hy1 e he) (hy₀s j e he)
        · simp [hy2 p hp, hy₀a j p hp]
    obtain ⟨z, hz⟩ := exists_mem_cosets hsph (fun j => y₀ j i) Hj hHj (fun j j' => by
      have hjj : ((j.1.2 ∪ j'.1.2 : Finset (ι × K)) : Set (ι × K)) ⊆ m := by
        rw [Finset.coe_union]
        exact Set.union_subset j.2 j'.2
      obtain ⟨y, hy1, hy2⟩ := hgood (j.1.1 ∪ j'.1.1) (j.1.2 ∪ j'.1.2) hjj
      refine ⟨y i, (hmem j _).mpr ⟨y, fun e he => hy1 e (Finset.mem_union_left _ he),
        fun p hp => hy2 p (Finset.mem_union_left _ hp), rfl⟩,
        (hmem j' _).mpr ⟨y, fun e he => hy1 e (Finset.mem_union_right _ he),
        fun p hp => hy2 p (Finset.mem_union_right _ hp), rfl⟩⟩)
    have hgood' : Good (insert (i, z) m) := by
      intro s g'' hg''
      have hsub : ((g''.erase (i, z) : Finset (ι × K)) : Set (ι × K)) ⊆ m := by
        intro p hp
        rw [Finset.coe_erase] at hp
        rcases hg'' hp.1 with h1 | h1
        · exact absurd h1 hp.2
        · exact h1
      obtain ⟨y, hy1, hy2, hy3⟩ := (hmem ⟨(s, g''.erase (i, z)), hsub⟩ z).mp (hz _)
      refine ⟨y, hy1, fun p hp => ?_⟩
      by_cases hpz : p = (i, z)
      · rw [hpz]
        exact hy3
      · exact hy2 p (Finset.mem_erase.mpr ⟨hpz, hp⟩)
    have hle := hm.2 hgood' (Set.subset_insert _ _)
    exact hi z (hle (Set.mem_insert _ _))
  choose x hx using htot
  refine ⟨x, fun e => ?_⟩
  have hsub : (((φ e).support.image fun a => (a, x a) : Finset (ι × K)) : Set (ι × K)) ⊆ m := by
    intro p hp
    rw [Finset.coe_image] at hp
    obtain ⟨a, -, rfl⟩ := hp
    exact hx a
  obtain ⟨y, hy1, hy2⟩ := hgood {e} _ hsub
  have hxy : evalForm (φ e) x = evalForm (φ e) y := evalForm_congr _ fun a ha =>
    (hy2 (a, x a) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)).symm
  rw [hxy]
  exact hy1 e (Finset.mem_singleton_self e)

end B0176
