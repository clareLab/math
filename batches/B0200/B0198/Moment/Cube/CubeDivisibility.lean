module

public import B0198.Moment.Cube.CubeInterpolation

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

section Lists

variable {M : Type} [AddCommGroup M]

theorem mixedDifference_eq_powerset {ι : Type} [DecidableEq ι] (b : (ι → Bool) → M) :
    ∀ (L : List ι), L.Nodup → ∀ ε : ι → Bool, mixedDifference b L ε =
      ∑ J ∈ L.toFinset.powerset, ((-1 : ℤ) ^ (L.toFinset.card - J.card)) •
        b (fun i => if i ∈ L.toFinset then decide (i ∈ J) else ε i)
  | [], _, ε => by simp [mixedDifference]
  | i :: L, hnd, ε => by
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp hnd
    have hiS : i ∉ L.toFinset := by simpa using hi
    rw [mixedDifference, mixedDifference_eq_powerset b L hL, mixedDifference_eq_powerset b L hL,
      List.toFinset_cons, Finset.sum_powerset_insert hiS, Finset.card_insert_of_notMem hiS,
      sub_eq_neg_add, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun J hJ => ?_
      have hJ' := Finset.mem_powerset.mp hJ
      have hiJ : i ∉ J := fun h => hiS (hJ' h)
      have hc : L.toFinset.card + 1 - J.card = (L.toFinset.card - J.card) + 1 := by
        have := Finset.card_le_card hJ'
        omega
      rw [hc, pow_succ, mul_neg_one, neg_smul]
      congr 3
      funext j
      by_cases hj : j = i
      · subst hj
        simp [hiS, hiJ]
      · simp [hj]
    · refine Finset.sum_congr rfl fun J hJ => ?_
      have hJ' := Finset.mem_powerset.mp hJ
      have hiJ : i ∉ J := fun h => hiS (hJ' h)
      rw [Finset.card_insert_of_notMem hiJ, Nat.add_sub_add_right]
      congr 2
      funext j
      by_cases hj : j = i
      · subst hj
        simp [hiS]
      · simp [hj]

theorem cornerDifference_eq_mixedDifference {k : ℕ} (b : (Fin k → Bool) → M)
    (I : Finset (Fin k)) : cornerDifference b I = mixedDifference b I.toList (fun _ => false) := by
  rw [mixedDifference_eq_powerset b I.toList (Finset.nodup_toList I), Finset.toList_toFinset]
  unfold cornerDifference
  refine Finset.sum_congr rfl fun J hJ => ?_
  congr 2
  funext i
  unfold indicatorOf
  by_cases hi : i ∈ I
  · simp [hi]
  · have : i ∉ J := fun h => hi (Finset.mem_powerset.mp hJ h)
    simp [hi, this]

theorem cornerDifference_add {k : ℕ} (b b' : (Fin k → Bool) → M) (I : Finset (Fin k)) :
    cornerDifference (fun δ => b δ + b' δ) I = cornerDifference b I + cornerDifference b' I := by
  unfold cornerDifference
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun J _ => smul_add _ _ _

theorem cornerDifference_sub {k : ℕ} (b b' : (Fin k → Bool) → M) (I : Finset (Fin k)) :
    cornerDifference (fun δ => b δ - b' δ) I = cornerDifference b I - cornerDifference b' I := by
  unfold cornerDifference
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun J _ => smul_sub _ _ _

def extendCorner {k : ℕ} (δ : Fin k → Bool) (a b : Bool) : Fin k ⊕ Bool → Bool
  | .inl i => δ i
  | .inr false => a
  | .inr true => b

theorem extendCorner_update {k : ℕ} (δ : Fin k → Bool) (a b : Bool) (i : Fin k) (v : Bool) :
    extendCorner (Function.update δ i v) a b =
      Function.update (extendCorner δ a b) (.inl i) v := by
  funext x
  rcases x with j | _ | _
  · by_cases hj : j = i
    · subst hj
      simp [extendCorner]
    · simp [extendCorner, hj]
  · rfl
  · rfl

theorem extendCorner_update_first {k : ℕ} (δ : Fin k → Bool) (a b v : Bool) :
    Function.update (extendCorner δ a b) (.inr false) v = extendCorner δ v b := by
  funext x
  rcases x with j | _ | _ <;> simp [extendCorner]

theorem extendCorner_update_second {k : ℕ} (δ : Fin k → Bool) (a b v : Bool) :
    Function.update (extendCorner δ a b) (.inr true) v = extendCorner δ a v := by
  funext x
  rcases x with j | _ | _ <;> simp [extendCorner]

theorem mixedDifference_extend {k : ℕ} (c : (Fin k ⊕ Bool → Bool) → M) (a b : Bool) :
    ∀ (L : List (Fin k)) (δ : Fin k → Bool),
      mixedDifference (fun δ => c (extendCorner δ a b)) L δ =
        mixedDifference c (L.map Sum.inl) (extendCorner δ a b)
  | [], _ => rfl
  | i :: L, δ => by
    simp only [mixedDifference, List.map_cons]
    rw [mixedDifference_extend c a b L, mixedDifference_extend c a b L, extendCorner_update,
      extendCorner_update]

def cornerOfIndex {k : ℕ} (c : Local.Corner k → M) (ε : Fin k ⊕ Bool → Bool) : M :=
  c (fun i => ε (.inl i), ε (.inr false), ε (.inr true))

omit [AddCommGroup M] in
theorem cornerOfIndex_extend {k : ℕ} (c : Local.Corner k → M) (δ : Fin k → Bool) (a b : Bool) :
    cornerOfIndex c (extendCorner δ a b) = c (δ, a, b) := rfl

theorem cornerDifference_face {k : ℕ} (c : Local.Corner k → M) (a b : Bool)
    (I : Finset (Fin k)) :
    cornerDifference (fun δ => c (δ, a, b)) I =
      mixedDifference (cornerOfIndex c) (I.toList.map Sum.inl)
        (extendCorner (fun _ => false) a b) := by
  rw [cornerDifference_eq_mixedDifference]
  exact mixedDifference_extend (cornerOfIndex c) a b I.toList (fun _ => false)

theorem nodup_map_inl {k : ℕ} (I : Finset (Fin k)) :
    (I.toList.map (Sum.inl : Fin k → Fin k ⊕ Bool)).Nodup :=
  (Finset.nodup_toList I).map Sum.inl_injective

theorem not_mem_map_inl {k : ℕ} (I : Finset (Fin k)) (b : Bool) :
    (Sum.inr b : Fin k ⊕ Bool) ∉ I.toList.map Sum.inl := by
  simp

end Lists

variable {D : Datum} {T : Set (Space D.n)} {k : ℕ}

theorem cornerDivisibility_of {N : ℕ} (c : Local.Corner k → Residue D T N)
    (h8 : ∀ L : List (Fin k ⊕ Bool), L.Nodup → ∀ ε,
      mixedDifference (cornerOfIndex c) L ε ∈ powerMultiples (Residue D T N) (min L.length N)) :
    CornerDivisibility c := by
  have face : ∀ a b I, cornerDifference (fun δ => c (δ, a, b)) I =
      mixedDifference (cornerOfIndex c) (I.toList.map Sum.inl)
        (extendCorner (fun _ => false) a b) := fun a b I => cornerDifference_face c a b I
  have len : ∀ I : Finset (Fin k), (I.toList.map (Sum.inl : Fin k → Fin k ⊕ Bool)).length =
      I.card := fun I => by rw [List.length_map, Finset.length_toList]
  refine ⟨fun I => ?_, fun I => ?_, fun I => ?_, fun I => ?_⟩
  · change cornerDifference (fun δ => c (δ, false, false)) I ∈ _
    rw [face, add_zero, ← len I]
    exact h8 _ (nodup_map_inl I) _
  · change cornerDifference (fun δ => c (δ, false, false) - c (δ, true, false)) I ∈ _
    rw [cornerDifference_sub, face, face]
    have h := h8 (.inr false :: I.toList.map Sum.inl)
      (List.nodup_cons.mpr ⟨not_mem_map_inl I false, nodup_map_inl I⟩)
      (extendCorner (fun _ => false) false false)
    rw [List.length_cons, len, mixedDifference, extendCorner_update_first,
      extendCorner_update_first] at h
    rw [← neg_sub]
    exact neg_mem h
  · change cornerDifference (fun δ => c (δ, false, false) - c (δ, false, true)) I ∈ _
    rw [cornerDifference_sub, face, face]
    have h := h8 (.inr true :: I.toList.map Sum.inl)
      (List.nodup_cons.mpr ⟨not_mem_map_inl I true, nodup_map_inl I⟩)
      (extendCorner (fun _ => false) false false)
    rw [List.length_cons, len, mixedDifference, extendCorner_update_second,
      extendCorner_update_second] at h
    rw [← neg_sub]
    exact neg_mem h
  · change cornerDifference (fun δ => c (δ, true, true) - c (δ, true, false) - c (δ, false, true) +
      c (δ, false, false)) I ∈ _
    rw [cornerDifference_add, cornerDifference_sub, cornerDifference_sub, face, face, face, face]
    have hnd : (Sum.inr false :: Sum.inr true :: I.toList.map Sum.inl).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨not_mem_map_inl I true,
        nodup_map_inl I⟩⟩
      simp
    have h := h8 _ hnd (extendCorner (fun _ => false) false false)
    rw [List.length_cons, List.length_cons, len, mixedDifference, mixedDifference,
      mixedDifference, extendCorner_update_first, extendCorner_update_first,
      extendCorner_update_second, extendCorner_update_second, extendCorner_update_second,
      extendCorner_update_second] at h
    rw [show I.card + 1 + 1 = I.card + 2 by omega] at h
    convert h using 1
    abel

end B0198.Moment.Cube
