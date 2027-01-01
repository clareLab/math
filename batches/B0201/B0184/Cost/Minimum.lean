module

public import B0184.Cost.Graph

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Posterior

variable {A B ι : Type} [Fintype A] [Fintype B] [Fintype ι] {P : Table A B}

theorem line_mem (hP : IsLaw P) (r : Extension P) :
    line P (r.costE - (2 * entropy P id - hX P - hY P)) ∈ hull P := by
  let I := supportImage r.μ r.C
  let l : I → ℕ := Subtype.val
  let w : I → ℝ := fun i => law r.μ r.C (l i)
  let Z := fun i => (r.X i, r.Y i)
  let J := fun i => (Z i, r.C i)
  let Q : I → Table A B := fun i z => law r.μ J (z, l i) / w i
  have hw : ∀ i, 0 < w i := fun i => law_pos_of_mem r.isLaw.1 i.property
  have hs : ∑ i, w i = 1 := by
    change ∑ i : I, law r.μ r.C i.val = 1
    rw [sum_coe_sort, sum_law r.isLaw]
  have hq : ∀ i, Q i ∈ face P := by
    intro i
    refine ⟨⟨fun z => div_nonneg (law_nonneg r.isLaw.1 _ _) (hw i).le, ?_⟩, ?_⟩
    · have h := law_eq_sum_pair' r.μ Z r.C (l i)
      change ∑ z, law r.μ J (z, l i) / w i = 1
      rw [← sum_div, ← h]
      exact div_self (hw i).ne'
    · intro z hz
      have he : law r.μ J (z, l i) ≤ P z := by
        rw [← congrFun r.marginal z]
        exact law_le_law r.isLaw.1 fun _ e => (Prod.mk.inj e).1
      rw [(mem_face hP).2 z hz] at he
      simp only [Q, le_antisymm he (law_nonneg r.isLaw.1 J _), zero_div]
  have hj : ∀ z i, law r.μ J (z, l i) = w i * Q i z := by
    intro z i
    unfold Q
    rw [mul_div_cancel₀ _ (hw i).ne']
  have hc : ∀ i, 0 < r.μ i → r.C i ∈ Set.range l :=
    fun i hi => ⟨⟨_, mem_supportImage.mpr ⟨i, hi, rfl⟩⟩, rfl⟩
  have he := cost_posterior r hP l Subtype.val_injective hc w Q (fun i => (hq i).1) hj
  unfold hull
  refine mem_convexHull_of_exists_fintype w (fun i => point P (Q i)) (fun i => (hw i).le) hs
    (fun i => ⟨Q i, hq i, rfl⟩) ?_
  funext z
  have hb : ∑ i, w i * Q i z.val = P z.val := by
    simp_rw [← hj]
    change ∑ i : I, law r.μ J (z.val, i.val) = _
    rw [sum_coe_sort I (fun i => law r.μ J (z.val, i))]
    exact (sum_law_pair_snd r.isLaw.1 r.C Z z.val).trans (congrFun r.marginal _)
  change (∑ i : I, w i • point P (Q i)) z = _
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, point, line, mul_add, sum_add_distrib, hb]
  linarith

theorem realize (hP : IsLaw P) {t : ℝ} (ht : line P t ∈ hull P) :
    ∃ r : Extension P, r.costE = 2 * entropy P id - hX P - hY P + t ∧
      r.cardC ≤ (cells P).card + 1 := by
  obtain ⟨I, f, w, z, hi, hw, hz, he⟩ := convex_representation ht
  change ∀ i, ∃ Q ∈ face P, point P Q = z i at hz
  choose Q hq hQ using hz
  have e : ∑ i, w i • point P (Q i) = line P t := by simp_rw [hQ]; exact he
  obtain ⟨hb, ho⟩ := recover_mean hP hw hq e
  let μ : I × A × B → ℝ := fun p => w p.1 * Q p.1 p.2
  have hμ : IsLaw μ := by
    refine ⟨fun i => mul_nonneg (hw.1 _) ((hq i.1).1.1 _), ?_⟩
    simp only [μ, Fintype.sum_prod_type, ← mul_sum]
    have hs : ∀ i, ∑ x, ∑ y, Q i (x, y) = 1 := fun i =>
      (Fintype.sum_prod_type (Q i)).symm.trans (hq i).1.2
    simp [hs, hw.2]
  have hm : law μ Prod.snd = P := by
    funext p
    rw [law_def, sum_filter, Fintype.sum_prod_type, ← hb p]
    exact sum_congr rfl fun _ _ => by simp [μ]
  let r := Extension.ofRecords P μ hμ (fun z => z.2.1) (fun z => z.2.2)
    Prod.fst (fun _ => ()) hm
  have hj : ∀ p i, law μ (fun z => (z.2, code z.1)) (p, code i) = w i * Q i p := by
    intro p i
    rw [law_def, sum_filter, Fintype.sum_prod_type]
    simp only [Prod.mk.injEq, code_inj]
    rw [Fintype.sum_eq_single i (fun j hj => by simp [hj])]
    simp [μ]
  refine ⟨r, ?_, ?_⟩
  · rw [cost_posterior r hP code code_injective (fun i _ => ⟨i.1, rfl⟩)
      w Q (fun i => (hq i).1) hj, ho]
  · have hc : r.cardC ≤ Fintype.card I := by
      refine (card_le_card (t := univ.image (code (α := I))) ?_).trans
        (card_image_le.trans card_univ.le)
      intro i hi'
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi'
      exact mem_image_of_mem _ (mem_univ j.1)
    exact hc.trans (by simpa only [Fintype.card_coe] using hi)

theorem minimum (hP : IsLaw P) :
    ∃ r : Extension P, r.costE = E P ∧ r.cardC ≤ (cells P).card + 1 := by
  obtain ⟨t, ht, hm⟩ := exists_minimum hP
  obtain ⟨r, hr, hc⟩ := realize hP ht
  have := nonempty_extension hP
  refine ⟨r, le_antisymm (le_E fun q => ?_) (E_le r), hc⟩
  linarith [hm _ (line_mem hP q)]

end Posterior

end B0184
