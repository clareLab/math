import B0004.Structure

namespace B0004

open Finset Statements

section Bounds

variable {S : Type}

lemma comp_inl {G : ℕ} {x : Base S G} {s : S} (h : comp x = .inl s) : ∃ k, x = .inl (s, k) := by
  rcases x with ⟨s', k⟩ | ⟨g', k⟩
  · simp only [comp, Sum.map_inl, Sum.inl.injEq] at h
    exact ⟨k, by rw [h]⟩
  · simp [comp] at h

lemma comp_inr {G : ℕ} {x : Base S G} {g : Fin G} (h : comp x = .inr g) : ∃ k, x = .inr (g, k) := by
  rcases x with ⟨s', k⟩ | ⟨g', k⟩
  · simp [comp] at h
  · simp only [comp, Sum.map_inr, Sum.inr.injEq] at h
    exact ⟨k, by rw [h]⟩

variable [DecidableEq S] [Fintype S] (sys : System S)

def CondBound (β₀ : ℝ) : Prop := ∀ g : Fin sys.conds.length,
  (((BSol sys).filter fun y => lam y (sys.conds.get g).cond = true).card : ℝ) ≤
    β₀ * (BSol sys).card

lemma small_bound {β₀ : ℝ} (hβ : 0 ≤ β₀) (hb : CondBound sys β₀)
    (T : Finset (Base S sys.conds.length)) (hne : T.Nonempty) (hc : T.card ≤ 2) :
    |∑ y ∈ BSol sys, chi T y| ≤ β₀ * (BSol sys).card := by
  obtain ⟨b, hb0⟩ := hne
  rcases b with ⟨s, k⟩ | ⟨g, a⟩
  · have : ∃ k2 : Fin 3, (Sum.inl (s, k2) : Base S sys.conds.length) ∉ T := by
      by_contra hall
      push Not at hall
      have hsub : (univ : Finset (Fin 3)).image
          (fun k2 => (Sum.inl (s, k2) : Base S sys.conds.length)) ⊆ T := by
        intro x hx
        simp only [mem_image, mem_univ, true_and] at hx
        obtain ⟨k2, rfl⟩ := hx
        exact hall k2
      have h3 := card_le_card hsub
      rw [card_image_of_injective _ (fun a b h => by simpa using h), card_univ,
        Fintype.card_fin] at h3
      omega
    obtain ⟨k2, hk2⟩ := this
    rw [sum_symFlip_zero sys T s k k2 hb0 hk2, abs_zero]
    positivity
  · refine (le_trans ?_ (hb g))
    by_cases hx : ∃ b : Fin 9, (Sum.inr (g, b) : Base S sys.conds.length) ∈ T ∧ b ≠ a
    · obtain ⟨b, hbT, hba⟩ := hx
      apply sum_gadget_bound sys T g a b hb0
      intro k hk
      by_contra hne
      push Not at hne
      have hsub : ({Sum.inr (g, a), Sum.inr (g, b), Sum.inr (g, k)} :
          Finset (Base S sys.conds.length)) ⊆ T := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have h3 := card_le_card hsub
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] at h3
      · omega
      · simp [hne.2.symm]
      · simp [hba.symm, hne.1.symm]
    · push Not at hx
      apply sum_gadget_bound sys T g a a hb0
      intro k hk
      left
      exact hx k hk

lemma interval_bound {β₀ : ℝ} (hβ : 0 ≤ β₀) (hb : CondBound sys β₀)
    (ρ : XorCycle (Base S sys.conds.length)) (hρ : CycleOK ρ)
    (j k : ℕ) (hjk : j < k) (hk : k < ρ.len) :
    |∑ y ∈ BSol sys, ∏ i ∈ Ico j k, sgn (uAt ρ y i)| ≤ β₀ * (BSol sys).card := by
  have hq := cycleOK_len_pos hρ
  set q := ρ.1.length with hqdef
  set T := (univ.filter (fun i : Fin ρ.len => j ≤ (i : ℕ) ∧ (i : ℕ) < k)).image ρ.pos with hT
  have hprod : ∀ y, ∏ i ∈ Ico j k, sgn (uAt ρ y i) = chi T y := by
    intro y
    rw [chi, prod_image (fun a _ b _ h => pos_inj hρ h)]
    apply prod_bij (fun a ha => (⟨a, by simp only [mem_Ico] at ha; omega⟩ : Fin ρ.len))
    · intro a ha
      simp only [mem_Ico] at ha
      simp only [mem_filter, mem_univ, true_and]
      exact ha
    · intro a _ b _ h
      simpa using congrArg Fin.val h
    · intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb
      exact ⟨b.val, by simp only [mem_Ico]; exact hb, rfl⟩
    · intro a ha
      simp only [mem_Ico] at ha
      rw [uAt, dif_pos (by omega)]
  simp only [hprod]
  have hk3 : k < 3 * q := hk
  obtain ⟨i0, hi0, m1, hm1, m2, hm2, hin, hout⟩ := cut_exists hq hjk hk3
  obtain ⟨I0, rfl⟩ : ∃ I0 : Fin q, (I0 : ℕ) = i0 := ⟨⟨i0, hi0⟩, rfl⟩
  obtain ⟨M1, rfl⟩ : ∃ M1 : Fin 3, (M1 : ℕ) = m1 := ⟨⟨m1, hm1⟩, rfl⟩
  obtain ⟨M2, rfl⟩ : ∃ M2 : Fin 3, (M2 : ℕ) = m2 := ⟨⟨m2, hm2⟩, rfl⟩
  have hm12 : (M1 : ℕ) ≠ M2 := by
    intro h
    rw [h] at hin
    exact hout hin
  obtain ⟨M3, hM3⟩ : ∃ M3 : Fin 3, (M3 : ℕ) = 3 - M1 - M2 :=
    ⟨⟨3 - M1 - M2, by have := M1.isLt; have := M2.isLt; omega⟩, rfl⟩
  have hmem : ∀ (m : Fin 3), j ≤ I0 + q * m → I0 + q * m < k → ρ.1.get I0 m ∈ T := by
    intro m h1 h2
    have hlt : (I0 : ℕ) + q * m < ρ.len := by
      show (I0 : ℕ) + q * m < 3 * q
      have : q * m ≤ q * 2 := Nat.mul_le_mul_left _ (by have := m.isLt; omega)
      have := I0.isLt
      omega
    refine mem_image.mpr ⟨⟨I0 + q * m, hlt⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      exact ⟨h1, h2⟩
    · exact pos_val ρ _ I0 m rfl
  have hmem1 : ρ.1.get I0 M1 ∈ T := hmem M1 hin.1 hin.2
  have hpos : ∀ x ∈ T, ∃ (i1 : Fin q) (m : Fin 3), x = ρ.1.get i1 m ∧
      j ≤ i1 + q * m ∧ i1 + q * m < k := by
    intro x hx
    simp only [hT, mem_image, mem_filter, mem_univ, true_and] at hx
    obtain ⟨i, ⟨h1, h2⟩, rfl⟩ := hx
    obtain ⟨i1, m, hi, hp⟩ := pos_get ρ i
    have hi' : (i : ℕ) = i1 + q * m := hi
    exact ⟨i1, m, hp, by omega, by omega⟩
  have hmem2 : ρ.1.get I0 M2 ∉ T := by
    intro hx
    obtain ⟨i1, m, he, h1, h2⟩ := hpos _ hx
    have hi1 : I0 = i1 := comp_get hρ (congrArg comp he)
    subst hi1
    have hm : M2 = m := hρ.2.2.1 _ (List.get_mem _ I0) he
    subst hm
    exact hout ⟨h1, h2⟩
  have hthird : ∀ (i1 : Fin q) (m : Fin 3) (x : Base S sys.conds.length), x = ρ.1.get i1 m →
      comp x = comp (ρ.1.get I0 0) → j ≤ i1 + q * m → i1 + q * m < k →
      i1 = I0 ∧ (m = M1 ∨ m = M3) := by
    intro i1 m x hx hcx h1 h2
    have hi1 : i1 = I0 := comp_get hρ (by rw [← hx]; exact hcx)
    subst hi1
    refine ⟨rfl, ?_⟩
    have hm2 : (m : ℕ) ≠ M2 := by
      intro hmm
      apply hout
      rw [← hmm]
      exact ⟨h1, h2⟩
    have := m.isLt
    have := M1.isLt
    have := M2.isLt
    by_cases hmm1 : (m : ℕ) = M1
    · left; exact Fin.ext hmm1
    · right; apply Fin.ext; omega
  rcases hc : comp (ρ.1.get I0 0) with s | g
  · have e1 := hρ.2.1 _ (List.get_mem _ I0) M1
    have e2 := hρ.2.1 _ (List.get_mem _ I0) M2
    rw [hc] at e1 e2
    obtain ⟨k1, hk1⟩ := comp_inl e1
    obtain ⟨k2, hk2⟩ := comp_inl e2
    rw [hk1] at hmem1
    rw [hk2] at hmem2
    rw [sum_symFlip_zero sys T s k1 k2 hmem1 hmem2, abs_zero]
    positivity
  · refine le_trans ?_ (hb g)
    have e1 := hρ.2.1 _ (List.get_mem _ I0) M1
    have e3 := hρ.2.1 _ (List.get_mem _ I0) M3
    rw [hc] at e1 e3
    obtain ⟨a, ha⟩ := comp_inr e1
    obtain ⟨b, hb'⟩ := comp_inr e3
    rw [ha] at hmem1
    apply sum_gadget_bound sys T g a b hmem1
    intro k' hk'
    obtain ⟨i1, m, he, h1, h2⟩ := hpos _ hk'
    have hcm : comp (Sum.inr (g, k') : Base S sys.conds.length) = comp (ρ.1.get I0 0) := by
      rw [hc]; rfl
    obtain ⟨hi1, hm⟩ := hthird i1 m _ he hcm h1 h2
    subst hi1
    rcases hm with rfl | rfl
    · left
      have := he.trans ha
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
      exact this
    · right
      have := he.trans hb'
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
      exact this

end Bounds

end B0004
