module

public import B0199.Moment.Cube.GlobalLiftValues

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet mobius)

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem cand_ne (Q : CubeData D d m) {s s' : Position m} {ν ν' : Bool} (h : s ≠ s') :
    Q.cand s ν ≠ Q.cand s' ν' := fun e =>
  h (congrArg Prod.fst (@Q.cand_injective (s, ν) (s', ν') e))

namespace ControlData

variable {K : ControlData D d m} {g : Gal(D.L/D.F)}

theorem Y_eq_zero (h : K.ZA g = 0) : K.Y g = 0 := by
  simp only [ZA, Prod.mk_eq_zero, neg_eq_zero] at h
  obtain ⟨-, h1, h2⟩ := h
  rwa [h2, ZMod.val_zero, zero_smul, sub_zero] at h1

theorem Z_eq_zero (h : K.ZB g = 0) : K.Z g = 0 := by
  simp only [ZB, Prod.mk_eq_zero, neg_eq_zero] at h
  obtain ⟨-, h1, h2⟩ := h
  rwa [h2, ZMod.val_zero, zero_smul, sub_zero] at h1

theorem Y_eq_of_F (h : K.F g = 0) : K.Y g = (K.ZA g).2.1 := by
  simp [ZA, h]

theorem Z_eq_of_F (h : K.F g = 0) : K.Z g = (K.ZB g).2.1 := by
  simp [ZB, h]

end ControlData

theorem insert_emb_eq_singleton (a : Fin 2) (I : Finset (Fin (m - 2))) :
    insert (Sum.inr a) (Local.emb I) = ({Sum.inr a} : Finset (Position m)) ↔ I = ∅ := by
  constructor
  · intro h
    ext i
    have hi : (Sum.inl i : Position m) ∈ insert (Sum.inr a) (Local.emb I) ↔
        (Sum.inl i : Position m) ∈ ({Sum.inr a} : Finset (Position m)) := by rw [h]
    simp [Local.emb] at hi
    simp [hi]
  · rintro rfl
    simp [Local.emb]

theorem insert_emb_ne_singleton {a : Fin 2} {s : Position m} (hs : s ≠ Sum.inr a)
    (I : Finset (Fin (m - 2))) : insert (Sum.inr a) (Local.emb I) ≠ {s} := by
  intro h
  have : (Sum.inr a : Position m) ∈ ({s} : Finset (Position m)) := by
    rw [← h]
    exact mem_insert_self _ _
  exact hs (mem_singleton.mp this).symm

theorem coeff_selTau (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec)
    {Q : CubeData D d m} {E : Set Gal(D.L/D.F)} {K : ControlData D d m} (hK : IsControlP Q E K)
    (s : Position m) (ν : Bool) (J : Finset (Position m)) (hJ : ¬(posA m ∈ J ∧ posB m ∈ J))
    (hne : J.Nonempty) :
    K.coeff (selTau D (Q.cand s ν)) J =
      if J = {s} then (if ν then (Q.γ s).val • Q.label s else -((Q.γ s).val • Q.label s))
      else 0 := by
  classical
  obtain ⟨hPP, -, -, -, -, -, -, -, hplace, hIA, hIB, hτA, hτB⟩ := hK
  have hq := Q.cand_not_enlarged s ν
  have hτI : selTau D (Q.cand s ν) ∈ inertiaAt D (Q.cand s ν) := selTau_mem_inertia hT hS hq
  have hτD := inertia_le_decomposition _ hτI
  have hAB : posA m ≠ posB m := by simp [posA, posB]
  have hFend : ∀ j : Fin 2, s = Sum.inr j → K.F (selTau D (Q.cand s ν)) = 0 := by
    rintro j rfl
    exact hPP.2.2.2.2.1 _ hq (fun i => ⟨cand_ne Q (by simp), cand_ne Q (by simp)⟩) _ hτI
  have hF : ∀ I : Finset (Fin (m - 2)), I ≠ ∅ → K.F (selTau D (Q.cand s ν)) I = 0 := by
    intro I hI
    rcases s with i | j
    · have h := hPP.2.2.2.2.2 i I hI
      cases ν
      · exact h.1
      · exact h.2
    · rw [hFend j rfl]
      rfl
  have hY : K.Y (selTau D (Q.cand s ν)) = if s = posA m then
      (if ν then Pi.single ∅ ((Q.γ (posA m)).val • Q.label (posA m))
        else -Pi.single ∅ ((Q.γ (posA m)).val • Q.label (posA m))) else 0 := by
    by_cases hs : s = posA m
    · subst hs
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ControlData.Y_eq_of_F (hFend 0 rfl), hτA ν]
      cases ν <;> rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
      refine ControlData.Y_eq_zero ?_
      rcases s with i | j
      · exact (hplace _ (Or.inr (Or.inr ⟨i, ν, rfl⟩)) _ hτD).1
      · exact hIA _ hq (fun ν' => cand_ne Q hs) _ hτI
  have hZ : K.Z (selTau D (Q.cand s ν)) = if s = posB m then
      (if ν then Pi.single ∅ ((Q.γ (posB m)).val • Q.label (posB m))
        else -Pi.single ∅ ((Q.γ (posB m)).val • Q.label (posB m))) else 0 := by
    by_cases hs : s = posB m
    · subst hs
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ControlData.Z_eq_of_F (hFend 1 rfl), hτB ν]
      cases ν <;> rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
      refine ControlData.Z_eq_zero ?_
      rcases s with i | j
      · exact (hplace _ (Or.inr (Or.inr ⟨i, ν, rfl⟩)) _ hτD).2
      · exact hIB _ hq (fun ν' => cand_ne Q hs) _ hτI
  by_cases hA : posA m ∈ J
  · have hB : posB m ∉ J := fun hB => hJ ⟨hA, hB⟩
    rw [eq_insertA_emb hA hB, Local.coeff_insertA, hY]
    by_cases hs : s = posA m
    · subst hs
      have e := insert_emb_eq_singleton (m := m) 0 (prefixPart J)
      simp only [posA] at e ⊢
      cases ν <;> simp [e, Pi.single_apply]
      split_ifs <;> simp
    · have hne2 : insert (posA m) (Local.emb (prefixPart J)) ≠ {s} :=
        insert_emb_ne_singleton hs _
      rw [ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hne2)]
      rfl
  · by_cases hB : posB m ∈ J
    · rw [eq_insertB_emb hA hB, Local.coeff_insertB, hZ]
      by_cases hs : s = posB m
      · subst hs
        have e := insert_emb_eq_singleton (m := m) 1 (prefixPart J)
        simp only [posB] at e ⊢
        cases ν <;> simp [e, Pi.single_apply]
        split_ifs <;> simp
      · have hne2 : insert (posB m) (Local.emb (prefixPart J)) ≠ {s} :=
          insert_emb_ne_singleton hs _
        rw [ite_eq_right_of_eq_false _ _ (eq_false hs),
          ite_eq_right_of_eq_false _ _ (eq_false hne2)]
        rfl
    · have hJe := eq_emb_prefixPart hA hB
      have hI : prefixPart J ≠ ∅ := by
        intro h
        rw [h] at hJe
        rw [hJe] at hne
        simp [Local.emb] at hne
      rw [hJe, Local.coeff_emb, hF _ hI]
      split_ifs with h1 h2
      · obtain ⟨i, -, hi⟩ := mem_map.mp (show s ∈ Local.emb (prefixPart J) by
          rw [h1]; exact mem_singleton_self s)
        subst hi
        simp [Q.prefix_label]
      · obtain ⟨i, -, hi⟩ := mem_map.mp (show s ∈ Local.emb (prefixPart J) by
          rw [h1]; exact mem_singleton_self s)
        subst hi
        simp [Q.prefix_label]
      · rfl

end B0199.Moment.Cube
