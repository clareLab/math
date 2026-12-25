module

public import B0058.Lattice.Region

@[expose] public section

namespace B0058

open Finset Function

variable {A : Type*} [AddCommGroup A] {n : ℕ}

def slab (l : List (Fin n)) : Set (Fin n → ℤ) :=
  {x | ∀ a ∈ l, x a = 0 ∨ x a = 1}

theorem slab_nil : slab ([] : List (Fin n)) = Set.univ := by
  ext x
  simp [slab]

theorem mem_slab_cons {a : Fin n} {l : List (Fin n)} {x : Fin n → ℤ} :
    x ∈ slab (a :: l) ↔ (x a = 0 ∨ x a = 1) ∧ x ∈ slab l := by
  simp [slab]

theorem update_mem_slab {l : List (Fin n)} {x : Fin n → ℤ} (hx : x ∈ slab l) (a : Fin n)
    {t : ℤ} (ht : t = 0 ∨ t = 1) : Function.update x a t ∈ slab l := by
  intro b hb
  by_cases hba : b = a
  · subst hba
    simpa using ht
  · rw [Function.update_of_ne hba]
    exact hx b hb

def linearInterpolation (a : Fin n) (F : (Fin n → ℤ) → A) (x : Fin n → ℤ) : A :=
  F (Function.update x a 0) + x a • (F (Function.update x a 1) - F (Function.update x a 0))

def multilinearInterpolation (l : List (Fin n)) (F : (Fin n → ℤ) → A) : (Fin n → ℤ) → A :=
  l.foldr linearInterpolation F

theorem multilinearInterpolation_cons (a : Fin n) (l : List (Fin n)) (F : (Fin n → ℤ) → A) :
    multilinearInterpolation (a :: l) F = linearInterpolation a (multilinearInterpolation l F) :=
  rfl

theorem linearInterpolation_eq {a : Fin n} (F : (Fin n → ℤ) → A) {x : Fin n → ℤ}
    (hx : x a = 0 ∨ x a = 1) : linearInterpolation a F x = F x := by
  unfold linearInterpolation
  rcases hx with h | h
  · rw [h, zero_smul, add_zero, ← h, Function.update_eq_self]
  · rw [h, one_smul, ← h, Function.update_eq_self]
    abel

theorem multilinearInterpolation_eq (F : (Fin n → ℤ) → A) :
    ∀ (l : List (Fin n)) {x : Fin n → ℤ}, x ∈ slab l → multilinearInterpolation l F x = F x
  | [], _, _ => rfl
  | a :: l, x, hx => by
    rw [multilinearInterpolation_cons, linearInterpolation_eq _ (mem_slab_cons.1 hx).1,
      multilinearInterpolation_eq F l (mem_slab_cons.1 hx).2]

theorem multilinearInterpolation_congr : ∀ (l : List (Fin n)) (V : Set (Fin n → ℤ))
    (F G : (Fin n → ℤ) → A),
    (∀ y ∈ V, ∀ a ∈ l, ∀ t : ℤ, (t = 0 ∨ t = 1) → Function.update y a t ∈ V) →
    (∀ y ∈ V, y ∈ slab l → F y = G y) →
    ∀ x ∈ V, multilinearInterpolation l F x = multilinearInterpolation l G x
  | [], _, _, _, _, hFG, x, hx => hFG x hx (by simp [slab])
  | a :: l, V, F, G, hV, hFG, x, hx => by
    have ih := multilinearInterpolation_congr l {y | y ∈ V ∧ (y a = 0 ∨ y a = 1)}
      (F := F) (G := G)
      (fun y hy b hb t ht => ⟨hV y hy.1 b (List.mem_cons.2 (Or.inr hb)) t ht, by
        by_cases hab : a = b
        · subst hab
          simpa using ht
        · rw [Function.update_of_ne hab]
          exact hy.2⟩)
      (fun y hy hyl => hFG y hy.1 (mem_slab_cons.2 ⟨hy.2, hyl⟩))
    have h0 := ih (Function.update x a 0)
      ⟨hV x hx a (List.mem_cons.2 (Or.inl rfl)) 0 (Or.inl rfl), by simp⟩
    have h1 := ih (Function.update x a 1)
      ⟨hV x hx a (List.mem_cons.2 (Or.inl rfl)) 1 (Or.inr rfl), by simp⟩
    rw [multilinearInterpolation_cons, multilinearInterpolation_cons]
    unfold linearInterpolation
    rw [h0, h1]

theorem isPeriodic_linearInterpolation {p : ℕ} (hA : ∀ z : A, p • z = 0)
    {F : (Fin n → ℤ) → A} (hF : IsPeriodic p F) (a : Fin n) :
    IsPeriodic p (linearInterpolation a F) := by
  intro x i
  unfold linearInterpolation
  by_cases hia : i = a
  · subst hia
    rw [update_add_smul_unitVector_self, update_add_smul_unitVector_self,
      add_smul_unitVector_apply_self, smul_add_prime_smul hA]
  · have hu : ∀ t : ℤ, Function.update (x + (p : ℤ) • unitVector i) a t =
        Function.update x a t + (p : ℤ) • unitVector i := fun t =>
      update_add_of_eq_zero x _ a (by simp [unitVector, Ne.symm hia]) t
    have hxa : (x + (p : ℤ) • unitVector i) a = x a := by
      simp [unitVector, Ne.symm hia]
    rw [hu, hu, hxa, hF, hF]

theorem isPeriodic_multilinearInterpolation {p : ℕ} (hA : ∀ z : A, p • z = 0)
    {F : (Fin n → ℤ) → A} (hF : IsPeriodic p F) :
    ∀ l : List (Fin n), IsPeriodic p (multilinearInterpolation l F)
  | [] => hF
  | a :: l => isPeriodic_linearInterpolation hA (isPeriodic_multilinearInterpolation hA hF l) a

theorem update_zero_of_eq_zero {x : Fin n → ℤ} {a : Fin n} (h : x a = 0) :
    Function.update x a 0 = x := by
  rw [← h]
  exact Function.update_eq_self a x

theorem cast_fin_two_cases (s : Fin 2) : ((s : ℕ) : ℤ) = 0 ∨ ((s : ℕ) : ℤ) = 1 := by
  rcases fin_two_cases s with h | h <;> simp [h]

theorem isPolynomialLTOn_linearInterpolation {r : ℕ} {a : Fin n} {l : List (Fin n)}
    {F : (Fin n → ℤ) → A} (hF : IsPolynomialLTOn (r + 1) (slab (a :: l)) F) :
    IsPolynomialLTOn (r + 1) (slab l) (linearInterpolation a F) := by
  have h0 : IsPolynomialLTOn (r + 1) (slab l) (fun x => F (Function.update x a 0)) := by
    have := hF.comp_affine (coordinateProjection a) 0 (fun y hy => by
      rw [add_zero, coordinateProjection_apply]
      exact mem_slab_cons.2 ⟨by simp, update_mem_slab hy a (Or.inl rfl)⟩)
    simpa [coordinateProjection_apply] using this
  have hd : IsPolynomialLTOn r {y | y a = 0 ∧ y ∈ slab l} (fwdDiff (unitVector a) F) := by
    have := hF.fwdDiff (unitVector a) (U' := {y | y a = 0 ∧ y ∈ slab l}) (fun m x h hx v => by
      rw [parallelepiped_snoc_eq]
      have hv := hx (Fin.init v)
      rw [← update_zero_of_eq_zero hv.1, ← update_eq_add_smul_unitVector]
      exact mem_slab_cons.2 ⟨by simpa using cast_fin_two_cases (v (Fin.last m)),
        update_mem_slab hv.2 a (cast_fin_two_cases _)⟩)
    simpa using this
  have hH : IsPolynomialLTOn r (slab l)
      (fun x => fwdDiff (unitVector a) F (Function.update x a 0)) := by
    have := hd.comp_affine (coordinateProjection a) 0 (fun y hy => by
      rw [add_zero, coordinateProjection_apply]
      exact ⟨by simp, update_mem_slab hy a (Or.inl rfl)⟩)
    simpa [coordinateProjection_apply] using this
  have hJ : linearInterpolation a F = fun x => F (Function.update x a 0) +
      x a • fwdDiff (unitVector a) F (Function.update x a 0) := by
    funext x
    simp only [linearInterpolation, fwdDiff, update_add_unitVector, zero_add]
  rw [hJ]
  exact h0.add (IsPolynomialLTOn.smul_of_le (IsPolynomialLT.coord a) hH (fun _ => by omega))

theorem isPolynomialLTOn_multilinearInterpolation {r : ℕ} :
    ∀ (l l' : List (Fin n)) {F : (Fin n → ℤ) → A},
      IsPolynomialLTOn (r + 1) (slab (l ++ l')) F →
      IsPolynomialLTOn (r + 1) (slab l') (multilinearInterpolation l F)
  | [], _, _, hF => hF
  | a :: l, l', F, hF => by
    have hsub : slab (l ++ a :: l') ⊆ slab (a :: l ++ l') := fun x hx b hb =>
      hx b (by simp only [List.cons_append, List.mem_append, List.mem_cons] at hb ⊢; tauto)
    have h1 : IsPolynomialLTOn (r + 1) (slab (l ++ a :: l')) F := hF.subset hsub
    exact isPolynomialLTOn_linearInterpolation
      (isPolynomialLTOn_multilinearInterpolation l (a :: l') h1)

theorem exists_eq_on_slab {p : ℕ} (hA : ∀ z : A, p • z = 0) {r : ℕ} (i : Fin n)
    (l : List (Fin n)) {P Q : (Fin n → ℤ) → A} (hP : IsPolynomialLTOn (r + 1) (slab [i]) P)
    (hQ : IsPolynomialLTOn (r + 1) (slab l) Q) (hPp : IsPeriodic p P) (hQp : IsPeriodic p Q)
    (hPQ : ∀ x ∈ slab (i :: l), P x = Q x) :
    ∃ E : (Fin n → ℤ) → A, IsPolynomialLT (r + 1) E ∧ IsPeriodic p E ∧
      (∀ x ∈ slab [i], E x = P x) ∧ ∀ x ∈ slab l, E x = Q x := by
  refine ⟨fun x => linearInterpolation i P x + multilinearInterpolation l Q x -
    linearInterpolation i (multilinearInterpolation l P) x, ?_, ?_, ?_, ?_⟩
  · rw [← isPolynomialLTOn_univ, ← slab_nil]
    have h1 := isPolynomialLTOn_linearInterpolation (l := []) hP
    have h2 := isPolynomialLTOn_multilinearInterpolation l [] (by rw [List.append_nil]; exact hQ)
    have hsub : slab (l ++ [i]) ⊆ slab [i] := fun x hx b hb =>
      hx b (List.mem_append.2 (Or.inr hb))
    have h3 := isPolynomialLTOn_linearInterpolation (l := [])
      (isPolynomialLTOn_multilinearInterpolation l [i] (hP.subset hsub))
    exact (h1.add h2).sub h3
  · intro x j
    have h1 := isPeriodic_linearInterpolation hA hPp i x j
    have h2 := isPeriodic_multilinearInterpolation hA hQp l x j
    have h3 := isPeriodic_linearInterpolation hA (isPeriodic_multilinearInterpolation hA hPp l) i
      x j
    simp only [h1, h2, h3]
  · intro x hx
    have hxi := (mem_slab_cons.1 hx).1
    have hc := multilinearInterpolation_congr l (slab [i]) (F := Q) (G := P)
      (fun y hy b _ t ht => update_mem_slab hy b ht)
      (fun y hy hyl => (hPQ y (mem_slab_cons.2 ⟨(mem_slab_cons.1 hy).1, hyl⟩)).symm) x hx
    simp only
    rw [linearInterpolation_eq _ hxi, linearInterpolation_eq _ hxi, hc]
    abel
  · intro x hx
    have hJ : linearInterpolation i (multilinearInterpolation l P) x =
        linearInterpolation i P x := by
      unfold linearInterpolation
      rw [multilinearInterpolation_eq P l (update_mem_slab hx i (Or.inl rfl)),
        multilinearInterpolation_eq P l (update_mem_slab hx i (Or.inr rfl))]
    simp only
    rw [hJ, multilinearInterpolation_eq Q l hx]
    abel

def box (p : ℕ) (l : List (Fin n)) : Set (Fin n → ℤ) :=
  {x | ∀ a ∈ l, 0 ≤ x a ∧ x a < p}

theorem isPolynomialLTOn_fwdDiff_iterate_box {p r : ℕ} (i : Fin n) (l : List (Fin n))
    {δ : (Fin n → ℤ) → A} (hδ : IsPolynomialLTOn r (box p (i :: l)) δ) :
    ∀ m : ℕ, IsPolynomialLTOn (r - m) {y | y ∈ box p l ∧ 0 ≤ y i ∧ y i + m < p}
      ((fwdDiff (unitVector i))^[m] δ)
  | 0 => by
    have hsub : {y | y ∈ box p l ∧ 0 ≤ y i ∧ y i + ((0 : ℕ) : ℤ) < p} ⊆ box p (i :: l) := by
      intro y hy b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨hy.2.1, by simpa using hy.2.2⟩
      · exact hy.1 b hb
    exact hδ.subset hsub
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    have := (isPolynomialLTOn_fwdDiff_iterate_box i l hδ m).fwdDiff (unitVector i)
      (U' := {y | y ∈ box p l ∧ 0 ≤ y i ∧ y i + (m + 1 : ℕ) < p}) (fun k x h hx v => by
        rw [parallelepiped_snoc_eq]
        have hv := hx (Fin.init v)
        have hs := cast_fin_two_cases (v (Fin.last k))
        set y := parallelepiped x h (Fin.init v)
        set s := ((v (Fin.last k) : ℕ) : ℤ)
        have hy1 : y ∈ box p l := hv.1
        have hy2 : 0 ≤ y i := hv.2.1
        have hy3 : y i + ((m : ℤ) + 1) < p := by
          have := hv.2.2
          push_cast at this
          exact this
        have hs0 : 0 ≤ s := by rcases hs with hh | hh <;> omega
        have hs1 : s ≤ 1 := by rcases hs with hh | hh <;> omega
        have hyi : (y + s • unitVector i) i = y i + s := by
          simp only [Pi.add_apply, Pi.smul_apply, unitVector_apply_self, smul_eq_mul, mul_one]
        refine ⟨fun b hb => ?_, by rw [hyi]; omega, by rw [hyi]; omega⟩
        by_cases hbi : b = i
        · rw [hbi, hyi]
          constructor <;> omega
        · have hyb : (y + s • unitVector i) b = y b := by
            simp only [Pi.add_apply, Pi.smul_apply, unitVector_apply_of_ne hbi, smul_zero,
              add_zero]
          rw [hyb]
          exact hy1 b hb)
    rwa [Nat.sub_sub] at this

theorem exists_periodic_coord_of_box {p : ℕ} (hp : p.Prime) (hA : ∀ z : A, p • z = 0) {r : ℕ}
    (i : Fin n) (l : List (Fin n)) {δ : (Fin n → ℤ) → A}
    (hδ : IsPolynomialLTOn r (box p (i :: l)) δ) :
    ∃ δ' : (Fin n → ℤ) → A, IsPolynomialLTOn r (box p l) δ' ∧
      (∀ x, δ' (x + (p : ℤ) • unitVector i) = δ' x) ∧
      (∀ x : Fin n → ℤ, 0 ≤ x i → x i < p → δ' x = δ x) ∧
      ∀ w : Fin n → ℤ, w i = 0 → (∀ x, δ (x + w) = δ x) → ∀ x, δ' (x + w) = δ' x := by
  refine ⟨fun x => ∑ m ∈ range p, Ring.choose (x i) m •
    (fwdDiff (unitVector i))^[m] δ (Function.update x i 0), ?_, ?_, ?_, ?_⟩
  · refine IsPolynomialLTOn.sum _ fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have h1 := (isPolynomialLTOn_fwdDiff_iterate_box i l hδ m).comp_affine
      (U' := box p l) (coordinateProjection i) 0 (fun y hy => by
        rw [add_zero, coordinateProjection_apply]
        refine ⟨fun b hb => ?_, by simp, by simp; omega⟩
        by_cases hbi : b = i
        · subst hbi
          simp only [Function.update_self]
          exact ⟨le_refl 0, by exact_mod_cast hp.pos⟩
        · rw [Function.update_of_ne hbi]
          exact hy b hb)
    simp only [add_zero, coordinateProjection_apply] at h1
    exact IsPolynomialLTOn.smul_of_le (isPolynomialLT_choose i m) h1 (fun _ => by omega)
  · intro x
    simp only
    rw [update_add_smul_unitVector_self, add_smul_unitVector_apply_self]
    refine Finset.sum_congr rfl fun m hm => ?_
    exact choose_add_prime_smul hp (by rw [natCast_zsmul]; exact hA _) _ (Finset.mem_range.1 hm)
  · intro x hx0 hxp
    obtain ⟨t, ht⟩ : ∃ t : ℕ, x i = t := ⟨(x i).toNat, by omega⟩
    have htp : t < p := by omega
    have hx : x = Function.update x i 0 + t • unitVector i := by
      rw [← natCast_zsmul, ← ht, ← update_eq_add_smul_unitVector, Function.update_eq_self]
    simp only
    conv_rhs => rw [hx, shift_eq_sum_fwdDiff_iter (unitVector i) δ t (Function.update x i 0)]
    rw [ht]
    symm
    refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega))
      (fun m hm hm' => ?_)).trans (Finset.sum_congr rfl fun m _ => ?_)
    · have : t < m := by simp only [Finset.mem_range] at hm hm'; omega
      rw [Nat.choose_eq_zero_of_lt this, zero_smul]
    · rw [Ring.choose_natCast, natCast_zsmul]
  · intro w hw hδw x
    have hδ' : (fun y => δ (y + w)) = δ := funext hδw
    simp only [Pi.add_apply, hw, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [update_add_of_eq_zero x w i hw, ← fwdDiff_iter_comp_add, hδ']

theorem exists_periodic_of_box_aux {p : ℕ} (hp : p.Prime) (hA : ∀ z : A, p • z = 0) {r : ℕ} :
    ∀ (l l' : List (Fin n)) (δ : (Fin n → ℤ) → A), l.Nodup →
      IsPolynomialLTOn r (box p (l ++ l')) δ →
      ∃ δ' : (Fin n → ℤ) → A, IsPolynomialLTOn r (box p l') δ' ∧
        (∀ a ∈ l, ∀ x, δ' (x + (p : ℤ) • unitVector a) = δ' x) ∧
        (∀ x ∈ box p l, δ' x = δ x) ∧
        ∀ w : Fin n → ℤ, (∀ a ∈ l, w a = 0) → (∀ x, δ (x + w) = δ x) → ∀ x, δ' (x + w) = δ' x
  | [], _, δ, _, hδ => ⟨δ, hδ, by simp, fun _ _ => rfl, fun _ _ h => h⟩
  | i :: l, l', δ, hnd, hδ => by
    have hil : i ∉ l := (List.nodup_cons.1 hnd).1
    obtain ⟨δ₁, h₁, hp₁, he₁, hw₁⟩ := exists_periodic_coord_of_box hp hA i (l ++ l') hδ
    obtain ⟨δ₂, h₂, hp₂, he₂, hw₂⟩ :=
      exists_periodic_of_box_aux hp hA l l' δ₁ (List.nodup_cons.1 hnd).2 h₁
    refine ⟨δ₂, h₂, fun a ha x => ?_, fun x hx => ?_, fun w hw hδw x => ?_⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · refine hw₂ _ (fun b hb => ?_) hp₁ x
        have hba : b ≠ a := fun h => hil (h ▸ hb)
        simp [unitVector_apply_of_ne hba]
      · exact hp₂ a ha x
    · rw [he₂ x (fun b hb => hx b (List.mem_cons.2 (Or.inr hb))),
        he₁ x (hx i (List.mem_cons.2 (Or.inl rfl))).1 (hx i (List.mem_cons.2 (Or.inl rfl))).2]
    · exact hw₂ w (fun b hb => hw b (List.mem_cons.2 (Or.inr hb)))
        (hw₁ w (hw i (List.mem_cons.2 (Or.inl rfl))) hδw) x

theorem exists_periodic_eq_on_box {p : ℕ} (hp : p.Prime) (hA : ∀ z : A, p • z = 0) {r : ℕ}
    {δ : (Fin n → ℤ) → A} (hδ : IsPolynomialLTOn r {x | ∀ i, 0 ≤ x i ∧ x i < p} δ) :
    ∃ F : (Fin n → ℤ) → A, IsPolynomialLT r F ∧ IsPeriodic p F ∧
      ∀ x : Fin n → ℤ, (∀ i, 0 ≤ x i ∧ x i < p) → F x = δ x := by
  have hsub : box p (List.finRange n ++ []) ⊆ {x | ∀ i, 0 ≤ x i ∧ x i < p} :=
    fun x hx i => hx i (by simp)
  have hsub' : (Set.univ : Set (Fin n → ℤ)) ⊆ box p [] := fun x _ => by simp [box]
  obtain ⟨F, hF, hFp, hFe, -⟩ := exists_periodic_of_box_aux hp hA (List.finRange n) [] δ
    (List.nodup_finRange n) (hδ.subset hsub)
  exact ⟨F, isPolynomialLTOn_univ.1 (hF.subset hsub'),
    fun x i => hFp i (List.mem_finRange i) x, fun x hx => hFe x fun a _ => hx a⟩

end B0058
