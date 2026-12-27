module

public import B0156.Comparison.Charging

@[expose] public section

namespace B0156

open Finset

variable {n : ℕ}

noncomputable def bernoulliWeight (p : Fin n → ℝ) (L T : Finset (Fin n)) : ℝ :=
  (∏ k ∈ T, p k) * ∏ k ∈ L \ T, (1 - p k)

section Bernoulli

variable {p : Fin n → ℝ}

lemma bernoulliWeight_nonneg (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (L T : Finset (Fin n)) :
    0 ≤ bernoulliWeight p L T :=
  mul_nonneg (prod_nonneg fun k _ => hp0 k) (prod_nonneg fun k _ => sub_nonneg.mpr (hp1 k))

lemma bernoulliWeight_insert {L T : Finset (Fin n)} {k : Fin n} (hk : k ∉ L) (hT : T ⊆ L) :
    bernoulliWeight p (insert k L) T = (1 - p k) * bernoulliWeight p L T := by
  unfold bernoulliWeight
  have hkT : k ∉ T := fun h => hk (hT h)
  rw [insert_sdiff_of_notMem _ hkT, prod_insert fun h => hk (mem_sdiff.mp h).1]
  ring

lemma bernoulliWeight_insert_insert {L T : Finset (Fin n)} {k : Fin n} (hk : k ∉ L)
    (hT : T ⊆ L) :
    bernoulliWeight p (insert k L) (insert k T) = p k * bernoulliWeight p L T := by
  unfold bernoulliWeight
  have hkT : k ∉ T := fun h => hk (hT h)
  rw [prod_insert hkT, insert_sdiff_insert, sdiff_insert_of_notMem hk]
  ring

lemma sum_bernoulliWeight_subset (L : Finset (Fin n)) :
    ∀ W ⊆ L, ∑ T ∈ L.powerset, bernoulliWeight p L T * (if W ⊆ T then 1 else 0) =
      ∏ k ∈ W, p k := by
  induction L using Finset.induction_on with
  | empty =>
    intro W hW
    rw [subset_empty.mp hW]
    simp [bernoulliWeight]
  | insert k L hk ih =>
    intro W hW
    rw [sum_powerset_insert hk]
    have e1 : ∀ T ∈ L.powerset, bernoulliWeight p (insert k L) T * (if W ⊆ T then 1 else 0) =
        (1 - p k) * (bernoulliWeight p L T * (if W ⊆ T then 1 else 0)) := fun T hT => by
      rw [bernoulliWeight_insert hk (mem_powerset.mp hT)]
      ring
    have e2 : ∀ T ∈ L.powerset,
        bernoulliWeight p (insert k L) (insert k T) * (if W ⊆ insert k T then 1 else 0) =
          p k * (bernoulliWeight p L T * (if W.erase k ⊆ T then 1 else 0)) := fun T hT => by
      rw [bernoulliWeight_insert_insert hk (mem_powerset.mp hT)]
      have hkT : k ∉ T := fun h => hk (mem_powerset.mp hT h)
      have : (W ⊆ insert k T) ↔ (W.erase k ⊆ T) := by
        rw [← erase_subset_iff_of_mem (mem_insert_self k T),
          subset_insert_iff_of_notMem (notMem_erase k W)]
      simp only [this]
      ring
    rw [sum_congr rfl e1, sum_congr rfl e2, ← mul_sum, ← mul_sum]
    by_cases hkW : k ∈ W
    · have hz : ∑ T ∈ L.powerset, bernoulliWeight p L T * (if W ⊆ T then 1 else 0) = 0 := by
        refine sum_eq_zero fun T hT => ?_
        have : ¬ W ⊆ T := fun h => hk (mem_powerset.mp hT (h hkW))
        rw [ite_eq_right this, mul_zero]
      have hW' : W.erase k ⊆ L := by
        intro x hx
        rcases mem_insert.mp (hW (mem_of_mem_erase hx)) with h | h
        · exact absurd h (ne_of_mem_erase hx)
        · exact h
      rw [hz, ih _ hW', ← prod_erase_mul _ _ hkW]
      ring
    · have hW' : W ⊆ L := by
        intro x hx
        rcases mem_insert.mp (hW hx) with h | h
        · exact absurd (h ▸ hx) hkW
        · exact h
      rw [erase_eq_of_notMem hkW, ih _ hW']
      ring

end Bernoulli

section Average

variable {p : Fin n → ℝ} {G : Finset (Fin n) → Finset (Fin n) → Fin n → Fin n → ℝ}

theorem sum_bernoulliWeight_kronReduction_le (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (hp : ∀ k, 1 - p k ≤ 1 / 6) (hG0 : ∀ D L x y, 0 ≤ G D L x y)
    (hGs : ∀ D L x y, G D L x y = G D L y x)
    (hGmono : ∀ D L k x y, k ∉ D → G (insert k D) L x y ≤ G D L x y)
    (hGins : ∀ D L k x y, k ∉ D → k ∉ L →
      G D (insert k L) x y = G (insert k D) L x y + p k * (G D L x y - G (insert k D) L x y))
    (hGpath : ∀ D L k x y, x ≠ k → y ≠ k → x ≠ y →
      G (insert k D) L x y ≤ 2 * (G (insert k D) L x k + G (insert k D) L k y))
    (ℓ : List (Fin n)) (hℓ : ℓ.Nodup) (u : Fin n → Fin n → ℝ) (hu : IsWeight u)
    (D : Finset (Fin n)) (hD : Disjoint D ℓ.toFinset) :
    ∑ T ∈ ℓ.toFinset.powerset, bernoulliWeight p ℓ.toFinset T *
        ∑ x, ∑ y, kronReduction u (ℓ.filter fun k => k ∉ T) x y *
          G (D ∪ (ℓ.toFinset \ T)) ∅ x y ≤
      ∑ x, ∑ y, u x y * G D ℓ.toFinset x y * edgeFactor ℓ.toFinset x y := by
  induction ℓ generalizing u D with
  | nil =>
    simp [bernoulliWeight, kronReduction, edgeFactor]
  | cons k ℓ ih =>
    rw [List.nodup_cons] at hℓ
    obtain ⟨hkℓ, hℓ'⟩ := hℓ
    have hks : k ∉ ℓ.toFinset := fun h => hkℓ (List.mem_toFinset.mp h)
    rw [List.toFinset_cons] at hD ⊢
    have hkD : k ∉ D := fun h => Finset.disjoint_left.mp hD h (mem_insert_self k _)
    have hD' : Disjoint D ℓ.toFinset := Finset.disjoint_of_subset_right (subset_insert _ _) hD
    have hD'' : Disjoint (insert k D) ℓ.toFinset := by
      rw [Finset.disjoint_insert_left]
      exact ⟨hks, hD'⟩
    rw [sum_powerset_insert hks]
    have e1 : ∀ T ∈ ℓ.toFinset.powerset,
        bernoulliWeight p (insert k ℓ.toFinset) T *
          ∑ x, ∑ y, kronReduction u ((k :: ℓ).filter fun k => k ∉ T) x y *
            G (D ∪ (insert k ℓ.toFinset \ T)) ∅ x y =
        (1 - p k) * (bernoulliWeight p ℓ.toFinset T *
          ∑ x, ∑ y, kronReduction (kronStep u k) (ℓ.filter fun k => k ∉ T) x y *
            G (insert k D ∪ (ℓ.toFinset \ T)) ∅ x y) := by
      intro T hT
      have hTs := mem_powerset.mp hT
      have hkT : k ∉ T := fun h => hks (hTs h)
      rw [bernoulliWeight_insert hks hTs, List.filter_cons, ite_eq_left (by simpa using hkT),
        kronReduction_cons, insert_sdiff_of_notMem _ hkT, union_insert, insert_union]
      ring
    have e2 : ∀ T ∈ ℓ.toFinset.powerset,
        bernoulliWeight p (insert k ℓ.toFinset) (insert k T) *
          ∑ x, ∑ y, kronReduction u ((k :: ℓ).filter fun k' => k' ∉ insert k T) x y *
            G (D ∪ (insert k ℓ.toFinset \ insert k T)) ∅ x y =
        p k * (bernoulliWeight p ℓ.toFinset T *
          ∑ x, ∑ y, kronReduction u (ℓ.filter fun k => k ∉ T) x y *
            G (D ∪ (ℓ.toFinset \ T)) ∅ x y) := by
      intro T hT
      have hTs := mem_powerset.mp hT
      have hf : (ℓ.filter fun k' => k' ∉ insert k T) = ℓ.filter fun k' => k' ∉ T := by
        refine List.filter_congr fun x hx => ?_
        have hxk : x ≠ k := fun h => hkℓ (h ▸ hx)
        simp [hxk]
      rw [bernoulliWeight_insert_insert hks hTs, List.filter_cons, ite_eq_right (by simp), hf,
        insert_sdiff_insert, sdiff_insert_of_notMem hks]
      ring
    rw [sum_congr rfl e1, sum_congr rfl e2, ← mul_sum, ← mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (ih hℓ' (kronStep u k) (isWeight_kronStep hu k)
      (insert k D) hD'') (show (0 : ℝ) ≤ 1 - p k by linarith [hp1 k])
    have h2 := mul_le_mul_of_nonneg_left (ih hℓ' u hu D hD') (hp0 k)
    have hstep := kronStep_potential_le (u := u) (a := G (insert k D) ℓ.toFinset)
      (b := fun x y => G D ℓ.toFinset x y - G (insert k D) ℓ.toFinset x y) hu
      (hG0 _ _) (hGs _ _) (fun x y => sub_nonneg.mpr (hGmono D _ k x y hkD))
      (hGpath D ℓ.toFinset k) hks (hp0 k) (hp1 k) (hp k)
    simp only [add_sub_cancel] at hstep
    simp only [fun x y => (hGins D ℓ.toFinset k x y hkD hks).symm] at hstep
    linarith

end Average

end B0156
