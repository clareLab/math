module

public import B0140.Family.Embedding

@[expose] public section

namespace B0140

open B0047

def IsTailEmbedding {k' k : ℕ} (e : Label k' → Label k) : Prop :=
  StrictMono e ∧ (∀ x : Label k', x.val < 7 → (e x).val = x.val) ∧
    ∀ x : Label k', (e x).val % 2 = x.val % 2

theorem isTailEmbedding_id (k : ℕ) : IsTailEmbedding (id : Label k → Label k) :=
  ⟨strictMono_id, fun _ _ => rfl, fun _ => rfl⟩

theorem IsTailEmbedding.comp {k'' k' k : ℕ} {e : Label k' → Label k}
    {f : Label k'' → Label k'} (he : IsTailEmbedding e) (hf : IsTailEmbedding f) :
    IsTailEmbedding (e ∘ f) := by
  refine ⟨he.1.comp hf.1, fun x hx => ?_, fun x => ?_⟩
  · have h1 := hf.2.1 x hx
    have h2 := he.2.1 (f x) (by omega)
    simp only [Function.comp_apply]
    omega
  · have h1 := hf.2.2 x
    have h2 := he.2.2 (f x)
    simp only [Function.comp_apply]
    omega

theorem IsTailEmbedding.familyF_pullbackTable {k' k : ℕ} {e : Label k' → Label k}
    (he : IsTailEmbedding e) (g : Finset (Label k') → ℝ) :
    familyF k (pullbackTable e g) = familyF k' g :=
  B0140.familyF_pullbackTable he.1 he.2.1 he.2.2 g

def liftLabel (k : ℕ) (x : Label k) : Label (k + 1) := ⟨x.val, by have := x.isLt; omega⟩

theorem isTailEmbedding_liftLabel (k : ℕ) : IsTailEmbedding (liftLabel k) :=
  ⟨fun _ _ h => Fin.lt_def.mpr (Fin.lt_def.mp h), fun _ _ => rfl, fun _ => rfl⟩

def skipLabel (k m : ℕ) (x : Label k) : Label (k + 2) :=
  if x.val < m then ⟨x.val, by have := x.isLt; omega⟩ else ⟨x.val + 2, by have := x.isLt; omega⟩

theorem skipLabel_val (k m : ℕ) (x : Label k) :
    (skipLabel k m x).val = if x.val < m then x.val else x.val + 2 := by
  unfold skipLabel
  split_ifs <;> rfl

theorem isTailEmbedding_skipLabel (k m : ℕ) (hm : 7 ≤ m) : IsTailEmbedding (skipLabel k m) := by
  refine ⟨fun a b h => ?_, fun x hx => ?_, fun x => ?_⟩
  · rw [Fin.lt_def] at h ⊢
    rw [skipLabel_val, skipLabel_val]
    split_ifs <;> omega
  · rw [skipLabel_val, ite_eq_left (by omega)]
  · rw [skipLabel_val]
    split_ifs <;> omega

def tailCount {k : ℕ} (T : Finset (Label k)) : ℕ := (T.filter fun x => 7 ≤ x.val).card

theorem le_two_mul_card_of_cover (n : ℕ) : ∀ S : Finset ℕ, (∀ i ∈ S, i < n) → n - 1 ∈ S →
    (∀ i, i + 1 < n → i ∈ S ∨ i + 1 ∈ S) → n ≤ 2 * S.card := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS htop hpair
    rcases Nat.lt_or_ge n 3 with hn | hn
    · have := Finset.card_pos.mpr ⟨_, htop⟩
      omega
    · have hsub : ∀ m, m < n → (S.filter (· < m)).card + 1 ≤ S.card := by
        intro m hm
        have hss : S.filter (· < m) ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
          have h' : n - 1 ∈ S.filter (· < m) := by
            rw [h]
            exact htop
          have := (Finset.mem_filter.mp h').2
          omega
        exact Finset.card_lt_card hss
      have hrestrict : ∀ m, m ≤ n → ∀ i, i + 1 < m →
          i ∈ S.filter (· < m) ∨ i + 1 ∈ S.filter (· < m) := by
        intro m hm i hi
        rcases hpair i (by omega) with h | h
        · exact Or.inl (Finset.mem_filter.mpr ⟨h, by omega⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨h, by omega⟩)
      by_cases h2 : n - 2 ∈ S
      · have h := ih (n - 1) (by omega) (S.filter (· < n - 1))
          (fun i hi => (Finset.mem_filter.mp hi).2)
          (Finset.mem_filter.mpr ⟨by rwa [show n - 1 - 1 = n - 2 by omega], by omega⟩)
          (hrestrict (n - 1) (by omega))
        have := hsub (n - 1) (by omega)
        omega
      · have h3 : n - 3 ∈ S := by
          rcases hpair (n - 3) (by omega) with h | h
          · exact h
          · rw [show n - 3 + 1 = n - 2 by omega] at h
            exact absurd h h2
        have h := ih (n - 2) (by omega) (S.filter (· < n - 2))
          (fun i hi => (Finset.mem_filter.mp hi).2)
          (Finset.mem_filter.mpr ⟨by rwa [show n - 2 - 1 = n - 3 by omega], by omega⟩)
          (hrestrict (n - 2) (by omega))
        have := hsub (n - 2) (by omega)
        omega

theorem exists_gap {k : ℕ} (T : Finset (Label k)) (hk : 2 * tailCount T < k)
    (htop : ∃ x ∈ T, x.val = k + 6) :
    ∃ u, 7 ≤ u ∧ u + 1 < k + 7 ∧ (∀ x ∈ T, x.val ≠ u) ∧ ∀ x ∈ T, x.val ≠ u + 1 := by
  by_contra hno
  push Not at hno
  set S := (T.filter fun x => 7 ≤ x.val).image fun x => x.val - 7
  have hcard : S.card = tailCount T := by
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    have hab' : a.val - 7 = b.val - 7 := hab
    exact Fin.ext (by omega)
  have hmem : ∀ i, i ∈ S ↔ ∃ x ∈ T, x.val = i + 7 := by
    intro i
    simp only [S, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, h7⟩, rfl⟩
      exact ⟨x, hx, by omega⟩
    · rintro ⟨x, hx, hxi⟩
      exact ⟨x, ⟨hx, by omega⟩, by omega⟩
  have h := le_two_mul_card_of_cover k S ?_ ?_ ?_
  · omega
  · intro i hi
    obtain ⟨x, _, hx⟩ := (hmem i).mp hi
    have := x.isLt
    omega
  · obtain ⟨x, hx, hxv⟩ := htop
    exact (hmem _).mpr ⟨x, hx, by omega⟩
  · intro i hi
    by_cases h : ∃ x ∈ T, x.val = i + 7
    · exact Or.inl ((hmem i).mpr h)
    · push Not at h
      obtain ⟨x, hx, hxv⟩ := hno (i + 7) (by omega) (by omega) h
      exact Or.inr ((hmem (i + 1)).mpr ⟨x, hx, by omega⟩)

theorem tailCount_preimageSet_le {k' k : ℕ} {e : Label k' → Label k}
    (he : IsTailEmbedding e) (T : Finset (Label k)) :
    tailCount (preimageSet e T) ≤ tailCount T := by
  refine Finset.card_le_card_of_injOn e (fun x hx => ?_) (fun x _ y _ h => he.1.injective h)
  rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
  simp only [preimageSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  refine ⟨hx.1, ?_⟩
  have hp := he.2.2 x
  rcases lt_or_ge x.val 7 with h | h
  · omega
  · have h6 : (e ⟨6, by omega⟩).val = 6 := he.2.1 ⟨6, by omega⟩ (by norm_num)
    have h6x : (⟨6, by omega⟩ : Label k') < x := Fin.lt_def.mpr (show 6 < x.val by omega)
    have hlt := Fin.lt_def.mp (he.1 h6x)
    omega

theorem exists_tailEmbedding (k : ℕ) : ∀ T : Finset (Label k), ∃ k', k' ≤ 2 * tailCount T ∧
    ∃ e : Label k' → Label k, IsTailEmbedding e ∧ ∀ x ∈ T, ∃ y, e y = x := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T
    by_cases hk : k ≤ 2 * tailCount T
    · exact ⟨k, hk, id, isTailEmbedding_id k, fun x _ => ⟨x, rfl⟩⟩
    push Not at hk
    by_cases htop : ∃ x ∈ T, x.val = k + 6
    · obtain ⟨u, hu7, huk, hu1, hu2⟩ := exists_gap T hk htop
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      have hskip := isTailEmbedding_skipLabel j u hu7
      obtain ⟨k', hk', e, he, hcov⟩ := ih j (by omega) (preimageSet (skipLabel j u) T)
      refine ⟨k', hk'.trans (by have := tailCount_preimageSet_le hskip T; omega),
        skipLabel j u ∘ e, hskip.comp he, fun x hx => ?_⟩
      have h1 := hu1 x hx
      have h2 := hu2 x hx
      have hx' := x.isLt
      have hlt : (if x.val < u then x.val else x.val - 2) < j + 7 := by
        split_ifs <;> omega
      obtain ⟨x', hx'val⟩ : ∃ x' : Label j, x'.val = if x.val < u then x.val else x.val - 2 :=
        ⟨⟨_, hlt⟩, rfl⟩
      have hx'v : skipLabel j u x' = x := by
        apply Fin.ext
        rw [skipLabel_val, hx'val]
        split_ifs <;> omega
      have hmem : x' ∈ preimageSet (skipLabel j u) T := by
        simp only [preimageSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hx'v]
        exact hx
      obtain ⟨y, hy⟩ := hcov x' hmem
      exact ⟨y, by rw [Function.comp_apply, hy, hx'v]⟩
    · push Not at htop
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hlift := isTailEmbedding_liftLabel j
      obtain ⟨k', hk', e, he, hcov⟩ := ih j (by omega) (preimageSet (liftLabel j) T)
      refine ⟨k', hk'.trans (by have := tailCount_preimageSet_le hlift T; omega),
        liftLabel j ∘ e, hlift.comp he, fun x hx => ?_⟩
      have h1 := htop x hx
      have hx' := x.isLt
      have hx'v : liftLabel j ⟨x.val, by omega⟩ = x := Fin.ext rfl
      have hmem : (⟨x.val, by omega⟩ : Label j) ∈ preimageSet (liftLabel j) T := by
        simp only [preimageSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hx'v]
        exact hx
      obtain ⟨y, hy⟩ := hcov ⟨x.val, by omega⟩ hmem
      exact ⟨y, by rw [Function.comp_apply, hy, hx'v]⟩

def labelSupport {k : ℕ} (w : Label k → ℕ) : Finset (Label k) := Finset.univ.filter fun x => w x ≠ 0

theorem exists_familyF_starCut_eq (k : ℕ) (w : Label k → ℕ) :
    ∃ k', k' ≤ 2 * tailCount (labelSupport w) ∧ ∃ e : Label k' → Label k,
      IsTailEmbedding e ∧ (∀ x, w x ≠ 0 → ∃ y, e y = x) ∧
        familyF k (starCut w) = familyF k' (starCut (w ∘ e)) := by
  obtain ⟨k', hk', e, he, hcov⟩ := exists_tailEmbedding k (labelSupport w)
  have hw : ∀ x, w x ≠ 0 → ∃ y, e y = x := fun x hx => hcov x (by simp [labelSupport, hx])
  refine ⟨k', hk', e, he, hw, ?_⟩
  rw [starCut_eq_pullbackTable he.1.injective w hw, he.familyF_pullbackTable]

end B0140
