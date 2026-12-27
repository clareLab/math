module

public import B0156.Comparison.OctopusIdentity

@[expose] public section

namespace B0156

open Matrix Equiv Finset
open scoped MatrixOrder ComplexOrder

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma posSemidef_injectiveSum {k : ℕ} {w : (Fin k → V) → ℂ} {G : (Fin k → V) → Matrix ι ι ℂ}
    (h : ∀ f, Function.Injective f → (w f • G f).PosSemidef) : (injectiveSum w G).PosSemidef := by
  unfold injectiveSum
  refine Finset.sum_induction _ (fun A : Matrix ι ι ℂ => A.PosSemidef)
    (fun A B hA hB => hA.add hB) PosSemidef.zero fun f _ => ?_
  split_ifs with hf
  · exact h f hf
  · exact PosSemidef.zero

omit [Fintype V] [DecidableEq V] in
lemma nodup_of_injective_four {f : Fin 4 → V} (hf : Function.Injective f) (a b c d : Fin 4)
    (h : [a, b, c, d].Nodup) : [f a, f b, f c, f d].Nodup := by
  simpa using h.map hf

omit [Fintype V] in
lemma representationSum_fourSetList_comp (ρ : Perm V →* Matrix ι ι ℂ) {f : Fin 4 → V}
    (hf : Function.Injective f) :
    representationSum ρ (fourSetList (f 1) (f 0) (f 2) (f 3)) =
        representationSum ρ (fourSetList (f 0) (f 1) (f 2) (f 3)) ∧
      representationSum ρ (fourSetList (f 2) (f 1) (f 0) (f 3)) =
        representationSum ρ (fourSetList (f 0) (f 1) (f 2) (f 3)) ∧
      representationSum ρ (fourSetList (f 3) (f 1) (f 2) (f 0)) =
        representationSum ρ (fourSetList (f 0) (f 1) (f 2) (f 3)) := by
  have s := fun a b c d (h : [a, b, c, d].Nodup) =>
    representationSum_fourSetList_swap ρ (nodup_of_injective_four hf a b c d h)
  refine ⟨(s 0 1 2 3 (by decide)).1, ?_, ?_⟩
  · rw [(s 1 2 0 3 (by decide)).1, (s 1 0 2 3 (by decide)).2.1, (s 0 1 2 3 (by decide)).1]
  · rw [(s 1 3 2 0 (by decide)).1, (s 1 2 3 0 (by decide)).2.1, (s 1 2 0 3 (by decide)).2.2,
      (s 1 0 2 3 (by decide)).2.1, (s 0 1 2 3 (by decide)).1]

section Weights

variable (ρ : Perm V →* Matrix ι ι ℂ) (c : V → ℝ) (x : V)

noncomputable def headWeight (d : ℂ) (g : Fin 4 → V) : ℂ :=
  (if g 0 = x then d else 0) * ((c (g 1) : ℂ) * (c (g 2) : ℂ) * (c (g 3) : ℂ))

omit [Fintype V] in
lemma headWeight_eq (d : ℂ) (g : Fin 4 → V) :
    headWeight c x d g = (if g 0 = x then d else 0) * ∏ i : Fin 3, (c (g i.succ) : ℂ) := by
  rw [headWeight, Fin.prod_univ_three]
  rfl

omit [Fintype V] in
lemma prod_sub_head (d : ℝ) {f : Fin 4 → V} (hf : Function.Injective f) :
    ∏ i, (((c (f i) - if f i = x then d else 0 : ℝ)) : ℂ) =
      ∏ i, (c (f i) : ℂ) - headWeight c x d f - headWeight c x d (f ∘ swap 0 1) -
        headWeight c x d (f ∘ swap 0 2) - headWeight c x d (f ∘ swap 0 3) := by
  have hz : ∀ a b : Fin 4, a ≠ b →
      (if f a = x then (d : ℂ) else 0) * (if f b = x then (d : ℂ) else 0) = 0 := by
    intro a b hab
    split_ifs with h1 h2
    · exact absurd (hf (h1.trans h2.symm)) hab
    all_goals simp
  have h01 := hz 0 1 (by decide)
  have h02 := hz 0 2 (by decide)
  have h03 := hz 0 3 (by decide)
  have h12 := hz 1 2 (by decide)
  have h13 := hz 1 3 (by decide)
  have h23 := hz 2 3 (by decide)
  have e : ∀ y, (((c y - if y = x then d else 0 : ℝ)) : ℂ) =
      (c y : ℂ) - if y = x then (d : ℂ) else 0 := by
    intro y
    split_ifs <;> push_cast <;> ring
  have s1 : (f ∘ swap 0 1) 0 = f 1 ∧ (f ∘ swap 0 1) 1 = f 0 ∧ (f ∘ swap 0 1) 2 = f 2 ∧
      (f ∘ swap 0 1) 3 = f 3 := by
    simp +decide [swap_apply_def]
  have s2 : (f ∘ swap 0 2) 0 = f 2 ∧ (f ∘ swap 0 2) 1 = f 1 ∧ (f ∘ swap 0 2) 2 = f 0 ∧
      (f ∘ swap 0 2) 3 = f 3 := by
    simp +decide [swap_apply_def]
  have s3 : (f ∘ swap 0 3) 0 = f 3 ∧ (f ∘ swap 0 3) 1 = f 1 ∧ (f ∘ swap 0 3) 2 = f 2 ∧
      (f ∘ swap 0 3) 3 = f 0 := by
    simp +decide [swap_apply_def]
  rw [headWeight, headWeight, headWeight, headWeight, s1.1, s1.2.1, s1.2.2.1, s1.2.2.2, s2.1,
    s2.2.1, s2.2.2.1, s2.2.2.2, s3.1, s3.2.1, s3.2.2.1, s3.2.2.2, Fin.prod_univ_four,
    Fin.prod_univ_four, e, e, e, e]
  linear_combination
    ((c (f 2) : ℂ) - (if f 2 = x then (d : ℂ) else 0)) *
      ((c (f 3) : ℂ) - (if f 3 = x then (d : ℂ) else 0)) * h01 +
    (c (f 1) : ℂ) * ((c (f 3) : ℂ) - (if f 3 = x then (d : ℂ) else 0)) * h02 +
    (c (f 1) : ℂ) * (c (f 2) : ℂ) * h03 +
    (c (f 0) : ℂ) * ((c (f 3) : ℂ) - (if f 3 = x then (d : ℂ) else 0)) * h12 +
    (c (f 0) : ℂ) * (c (f 2) : ℂ) * h13 + (c (f 0) : ℂ) * (c (f 1) : ℂ) * h23

lemma injectiveSum_headWeight_comp (σ : Perm (Fin 4)) (d : ℂ)
    (hσ : ∀ f : Fin 4 → V, Function.Injective f →
      representationSum ρ (fourSetList ((f ∘ σ) 0) ((f ∘ σ) 1) ((f ∘ σ) 2) ((f ∘ σ) 3)) =
        representationSum ρ (fourSetList (f 0) (f 1) (f 2) (f 3))) :
    injectiveSum (fun f => headWeight c x d (f ∘ σ))
        (fun f => representationSum ρ (fourSetList (f 0) (f 1) (f 2) (f 3))) =
      injectiveSum (headWeight c x d)
        (fun f => representationSum ρ (fourSetList (f 0) (f 1) (f 2) (f 3))) := by
  rw [← injectiveSum_comp σ (headWeight c x d)]
  exact injectiveSum_congr fun f hf => by rw [hσ f hf]

omit [Fintype V] in
lemma representationSum_fiveSetList_expand (x p q r t : V) :
    representationSum ρ (fiveSetList x p q r t) =
      representationSum ρ (fourSetList x q r t) + representationSum ρ (fourSetList x p r t) +
        representationSum ρ (fourSetList x p q t) + representationSum ρ (fourSetList x p q r) -
        representationSum ρ (fourSetList p q r t) := by
  simp only [fiveSetList, representationSum_append, representationSum_listScale]
  push_cast
  module

end Weights

section Decomposition

variable (ρ : Perm V →* Matrix ι ι ℂ) (c : V → ℝ) (x : V)

lemma injectiveSum_signed_fourSetList (hx : c x = 0) :
    injectiveSum (fun f : Fin 4 → V => ∏ i, (((c (f i) - if f i = x then ∑ t, c t else 0 : ℝ)) : ℂ))
        (fun f => representationSum ρ (fourSetList (f 0) (f 1) (f 2) (f 3))) =
      injectiveSum (fun f : Fin 4 → V => ∏ i, (c (f i) : ℂ))
          (fun f => representationSum ρ (fourSetList (f 0) (f 1) (f 2) (f 3))) -
        (4 : ℂ) • (injectiveSum (fun g : Fin 3 → V => ∏ i, (c (g i) : ℂ))
            (fun g => (∑ i, (c (g i) : ℂ)) •
              representationSum ρ (fourSetList x (g 0) (g 1) (g 2))) +
          injectiveSum (fun f : Fin 4 → V => ∏ i, (c (f i) : ℂ))
            (fun f => representationSum ρ (fourSetList x (f 1) (f 2) (f 3)))) := by
  set d : ℝ := ∑ t, c t with hd
  rw [injectiveSum_congr (G' := fun f => representationSum ρ (fourSetList (f 0) (f 1) (f 2) (f 3)))
    (w' := fun f => ∏ i, (c (f i) : ℂ) - headWeight c x d f - headWeight c x d (f ∘ swap 0 1) -
      headWeight c x d (f ∘ swap 0 2) - headWeight c x d (f ∘ swap 0 3))
    (fun f hf => by rw [prod_sub_head c x d hf])]
  rw [injectiveSum_weight_sub, injectiveSum_weight_sub, injectiveSum_weight_sub,
    injectiveSum_weight_sub]
  have c1 := injectiveSum_headWeight_comp ρ c x (swap 0 1) d fun f hf => by
    have : (f ∘ swap 0 1) 0 = f 1 ∧ (f ∘ swap 0 1) 1 = f 0 ∧ (f ∘ swap 0 1) 2 = f 2 ∧
        (f ∘ swap 0 1) 3 = f 3 := by simp +decide [swap_apply_def]
    rw [this.1, this.2.1, this.2.2.1, this.2.2.2]
    exact (representationSum_fourSetList_comp ρ hf).1
  have c2 := injectiveSum_headWeight_comp ρ c x (swap 0 2) d fun f hf => by
    have : (f ∘ swap 0 2) 0 = f 2 ∧ (f ∘ swap 0 2) 1 = f 1 ∧ (f ∘ swap 0 2) 2 = f 0 ∧
        (f ∘ swap 0 2) 3 = f 3 := by simp +decide [swap_apply_def]
    rw [this.1, this.2.1, this.2.2.1, this.2.2.2]
    exact (representationSum_fourSetList_comp ρ hf).2.1
  have c3 := injectiveSum_headWeight_comp ρ c x (swap 0 3) d fun f hf => by
    have : (f ∘ swap 0 3) 0 = f 3 ∧ (f ∘ swap 0 3) 1 = f 1 ∧ (f ∘ swap 0 3) 2 = f 2 ∧
        (f ∘ swap 0 3) 3 = f 0 := by simp +decide [swap_apply_def]
    rw [this.1, this.2.1, this.2.2.1, this.2.2.2]
    exact (representationSum_fourSetList_comp ρ hf).2.2
  rw [c1, c2, c3]
  have hhead : injectiveSum (headWeight c x d)
      (fun f => representationSum ρ (fourSetList (f 0) (f 1) (f 2) (f 3))) =
      (d : ℂ) • injectiveSum (fun g : Fin 3 → V => ∏ i, (c (g i) : ℂ))
        (fun g => representationSum ρ (fourSetList x (g 0) (g 1) (g 2))) := by
    rw [show headWeight c x (d : ℂ) = fun f => (if f 0 = x then (d : ℂ) else 0) *
      ∏ i : Fin 3, (c (f i.succ) : ℂ) from funext (headWeight_eq c x d)]
    rw [injectiveSum_head (fun y => (c y : ℂ)) (by simp [hx]) (d : ℂ)]
    rfl
  have hsum : (∑ t, (c t : ℂ)) = (d : ℂ) := by
    rw [hd]
    push_cast
    rfl
  have htail : (d : ℂ) • injectiveSum (fun g : Fin 3 → V => ∏ i, (c (g i) : ℂ))
        (fun g => representationSum ρ (fourSetList x (g 0) (g 1) (g 2))) =
      injectiveSum (fun g : Fin 3 → V => ∏ i, (c (g i) : ℂ))
        (fun g => (∑ i, (c (g i) : ℂ)) • representationSum ρ (fourSetList x (g 0) (g 1) (g 2))) +
      injectiveSum (fun f : Fin 4 → V => ∏ i, (c (f i) : ℂ))
        (fun f => representationSum ρ (fourSetList x (f 1) (f 2) (f 3))) := by
    rw [← hsum]
    exact injectiveSum_tail_add (fun y => (c y : ℂ))
      (fun g : Fin 3 → V => representationSum ρ (fourSetList x (g 0) (g 1) (g 2)))
  rw [hhead, htail]
  module

lemma injectiveSum_fiveSetList :
    injectiveSum (fun f : Fin 4 → V => ∏ i, (c (f i) : ℂ))
        (fun f => representationSum ρ (fiveSetList x (f 0) (f 1) (f 2) (f 3))) =
      (4 : ℂ) • injectiveSum (fun f : Fin 4 → V => ∏ i, (c (f i) : ℂ))
          (fun f => representationSum ρ (fourSetList x (f 1) (f 2) (f 3))) -
        injectiveSum (fun f : Fin 4 → V => ∏ i, (c (f i) : ℂ))
          (fun f => representationSum ρ (fourSetList (f 0) (f 1) (f 2) (f 3))) := by
  simp only [representationSum_fiveSetList_expand, injectiveSum_add, injectiveSum_sub]
  have r1 := injectiveSum_reindex (fun y => (c y : ℂ)) (swap (0 : Fin 4) 1)
    (G := fun f => representationSum ρ (fourSetList x (f 1) (f 2) (f 3)))
    (G' := fun f => representationSum ρ (fourSetList x (f 0) (f 2) (f 3)))
    (fun f => by simp +decide [swap_apply_def])
  have r2 := injectiveSum_reindex (fun y => (c y : ℂ)) (swap (0 : Fin 4) 1 * swap 0 2)
    (G := fun f => representationSum ρ (fourSetList x (f 1) (f 2) (f 3)))
    (G' := fun f => representationSum ρ (fourSetList x (f 0) (f 1) (f 3)))
    (fun f => by simp +decide [swap_apply_def])
  have r3 := injectiveSum_reindex (fun y => (c y : ℂ)) (swap (0 : Fin 4) 1 * swap 0 2 * swap 0 3)
    (G := fun f => representationSum ρ (fourSetList x (f 1) (f 2) (f 3)))
    (G' := fun f => representationSum ρ (fourSetList x (f 0) (f 1) (f 2)))
    (fun f => by simp +decide [swap_apply_def])
  rw [r1, r2, r3]
  module

lemma injectiveSum_fiveSetList_add :
    ((1 / 6 : ℝ) : ℂ) • (injectiveSum (fun f : Fin 4 → V => ∏ i, (c (f i) : ℂ))
        (fun f => representationSum ρ (fiveSetList x (f 0) (f 1) (f 2) (f 3))) +
      (4 : ℂ) • injectiveSum (fun g : Fin 3 → V => ∏ i, (c (g i) : ℂ))
        (fun g => (∑ i, (c (g i) : ℂ)) • representationSum ρ (fourSetList x (g 0) (g 1) (g 2)))) =
      (-(1 / 6) : ℂ) • (injectiveSum (fun f : Fin 4 → V => ∏ i, (c (f i) : ℂ))
          (fun f => representationSum ρ (fourSetList (f 0) (f 1) (f 2) (f 3))) -
        (4 : ℂ) • (injectiveSum (fun g : Fin 3 → V => ∏ i, (c (g i) : ℂ))
            (fun g => (∑ i, (c (g i) : ℂ)) •
              representationSum ρ (fourSetList x (g 0) (g 1) (g 2))) +
          injectiveSum (fun f : Fin 4 → V => ∏ i, (c (f i) : ℂ))
            (fun f => representationSum ρ (fourSetList x (f 1) (f 2) (f 3))))) := by
  rw [injectiveSum_fiveSetList]
  push_cast
  module

end Decomposition

section Positivity

variable (ρ : Perm V →* Matrix ι ι ℂ) (hρ : IsUnitaryRepresentation ρ) (c : V → ℝ) (x : V)

include hρ in
lemma posSemidef_injectiveSum_fiveSetList (hc : ∀ y, 0 ≤ c y) (hx : c x = 0) :
    (injectiveSum (fun f : Fin 4 → V => ∏ i, (c (f i) : ℂ))
      (fun f => representationSum ρ (fiveSetList x (f 0) (f 1) (f 2) (f 3)))).PosSemidef := by
  refine posSemidef_injectiveSum fun f hf => ?_
  have hw : ∏ i, (c (f i) : ℂ) = ((∏ i, c (f i) : ℝ) : ℂ) := by push_cast; rfl
  rw [hw]
  by_cases h0 : ∏ i, c (f i) = 0
  · rw [h0, Complex.ofReal_zero, zero_smul]
    exact PosSemidef.zero
  · have hne : ∀ i, f i ≠ x := fun i hi => h0 (prod_eq_zero (mem_univ i) (by rw [hi, hx]))
    have hnd : [x, f 0, f 1, f 2, f 3].Nodup := by
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, nodup_of_injective_four hf 0 1 2 3 (by decide)⟩
      simp only [List.mem_cons] at hmem
      rcases hmem with h | h | h | h | h
      · exact hne 0 h.symm
      · exact hne 1 h.symm
      · exact hne 2 h.symm
      · exact hne 3 h.symm
      · simp at h
    exact (posSemidef_fiveSetList ρ hρ hnd).smul
      (Complex.zero_le_real.mpr (prod_nonneg fun i _ => hc (f i)))

include hρ in
lemma posSemidef_injectiveSum_fourSetList (hc : ∀ y, 0 ≤ c y) (hx : c x = 0) :
    (injectiveSum (fun g : Fin 3 → V => ∏ i, (c (g i) : ℂ))
      (fun g => (∑ i, (c (g i) : ℂ)) •
        representationSum ρ (fourSetList x (g 0) (g 1) (g 2)))).PosSemidef := by
  refine posSemidef_injectiveSum fun g hg => ?_
  have hw : (∏ i, (c (g i) : ℂ)) • (∑ i, (c (g i) : ℂ)) •
      representationSum ρ (fourSetList x (g 0) (g 1) (g 2)) =
      (((∏ i, c (g i)) * ∑ i, c (g i) : ℝ) : ℂ) •
        representationSum ρ (fourSetList x (g 0) (g 1) (g 2)) := by
    rw [smul_smul, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_sum]
  rw [hw]
  by_cases h0 : ∏ i, c (g i) = 0
  · rw [h0, zero_mul, Complex.ofReal_zero, zero_smul]
    exact PosSemidef.zero
  · have hne : ∀ i, g i ≠ x := fun i hi => h0 (prod_eq_zero (mem_univ i) (by rw [hi, hx]))
    have hnd : [x, g 0, g 1, g 2].Nodup := by
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, ?_⟩
      · simp only [List.mem_cons] at hmem
        rcases hmem with h | h | h | h
        · exact hne 0 h.symm
        · exact hne 1 h.symm
        · exact hne 2 h.symm
        · simp at h
      · simpa using (show ([0, 1, 2] : List (Fin 3)).Nodup by decide).map hg
    exact (posSemidef_fourSetList ρ hnd hρ).smul (Complex.zero_le_real.mpr
      (mul_nonneg (prod_nonneg fun i _ => hc (g i)) (sum_nonneg fun i _ => hc (g i))))

end Positivity

section Assembly

variable (ρ : Perm V →* Matrix ι ι ℂ)

lemma sum_sum_smul_eq_add (a : V → ℂ) :
    ∑ y, ∑ z, (a y * a z) • ρ (swap y z) =
      (∑ y, a y ^ 2) • (1 : Matrix ι ι ℂ) +
        ∑ i, ∑ j, if i = j then 0 else (a i * a j) • ρ (swap i j) := by
  have e : ∀ y z, (a y * a z) • ρ (swap y z) =
      (if y = z then (a y ^ 2) • (1 : Matrix ι ι ℂ) else 0) +
        (if y = z then 0 else (a y * a z) • ρ (swap y z)) := by
    intro y z
    split_ifs with h
    · subst h
      rw [swap_self, add_zero]
      change (a y * a y) • ρ 1 = _
      rw [map_one, sq]
    · rw [zero_add]
  rw [sum_congr rfl fun y _ => sum_congr rfl fun z _ => e y z]
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_smul]

lemma octopus_expand (c : V → ℝ) (x : V) (d : ℝ) :
    ∑ y, ∑ z, (((c y - if y = x then d else 0 : ℝ) : ℂ) *
        ((c z - if z = x then d else 0 : ℝ) : ℂ)) •
        ρ (swap y z) =
      ∑ y, ∑ z, ((c y : ℂ) * (c z : ℂ)) • ρ (swap y z) -
        (d : ℂ) • ∑ y, (c y : ℂ) • ρ (swap x y) - (d : ℂ) • ∑ y, (c y : ℂ) • ρ (swap x y) +
        ((d : ℂ) * (d : ℂ)) • (1 : Matrix ι ι ℂ) := by
  have e : ∀ y z, (((c y - if y = x then d else 0 : ℝ) : ℂ) *
      ((c z - if z = x then d else 0 : ℝ) : ℂ)) • ρ (swap y z) =
      ((c y : ℂ) * (c z : ℂ)) • ρ (swap y z) -
        ((c y : ℂ) * (if z = x then (d : ℂ) else 0)) • ρ (swap y z) -
        ((if y = x then (d : ℂ) else 0) * (c z : ℂ)) • ρ (swap y z) +
        ((if y = x then (d : ℂ) else 0) * (if z = x then (d : ℂ) else 0)) • ρ (swap y z) := by
    intro y z
    have hy : ((c y - if y = x then d else 0 : ℝ) : ℂ) =
        (c y : ℂ) - if y = x then (d : ℂ) else 0 := by
      split_ifs <;> push_cast <;> ring
    have hz : ((c z - if z = x then d else 0 : ℝ) : ℂ) =
        (c z : ℂ) - if z = x then (d : ℂ) else 0 := by
      split_ifs <;> push_cast <;> ring
    rw [hy, hz]
    module
  simp only [e, sum_add_distrib, sum_sub_distrib]
  have h1 : ∑ y, ∑ z, ((c y : ℂ) * (if z = x then (d : ℂ) else 0)) • ρ (swap y z) =
      (d : ℂ) • ∑ y, (c y : ℂ) • ρ (swap x y) := by
    rw [smul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [mul_ite, mul_zero, ite_smul, zero_smul, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [rep_swap_comm ρ y x, smul_smul, mul_comm]
  have h2 : ∑ y, ∑ z, ((if y = x then (d : ℂ) else 0) * (c z : ℂ)) • ρ (swap y z) =
      (d : ℂ) • ∑ y, (c y : ℂ) • ρ (swap x y) := by
    simp only [ite_mul, zero_mul, ite_smul, zero_smul]
    rw [sum_comm, smul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [sum_ite_eq', mem_univ, ↓reduceIte, smul_smul]
  have h3 : ∑ y, ∑ z, ((if y = x then (d : ℂ) else 0) * (if z = x then (d : ℂ) else 0)) •
      ρ (swap y z) = ((d : ℂ) * (d : ℂ)) • (1 : Matrix ι ι ℂ) := by
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, ite_smul, zero_smul, sum_ite_eq', mem_univ,
      ↓reduceIte]
    rw [swap_self]
    exact congrArg _ (map_one ρ)
  rw [h1, h2, h3]

end Assembly

theorem octopus_inequality (ρ : Perm V →* Matrix ι ι ℂ) (hρ : IsUnitaryRepresentation ρ)
    (c : V → ℝ) (hc : ∀ y, 0 ≤ c y) (x : V) (hx : c x = 0) :
    ∑ y, ∑ z, ((c y * c z : ℝ) : ℂ) • (1 - ρ (swap y z)) ≤
      ((2 * ∑ y, c y : ℝ) : ℂ) • ∑ y, (c y : ℂ) • (1 - ρ (swap x y)) := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ∑ y, c y := ⟨_, rfl⟩
  rw [← hd]
  obtain ⟨a, ha⟩ : ∃ a : V → ℂ, a = fun y => ((c y - if y = x then d else 0 : ℝ) : ℂ) :=
    ⟨_, rfl⟩
  have hsum : ∑ y, a y = 0 := by
    rw [ha]
    show ∑ y, ((c y - if y = x then d else 0 : ℝ) : ℂ) = 0
    rw [← Complex.ofReal_sum, sum_sub_distrib, sum_ite_eq', ← hd]
    simp
  have hid := octopus_identity ρ a hsum
  have hw : injectiveSum (fun f : Fin 4 → V => ∏ i, a (f i))
      (fun f => representationSum ρ (fourSetList (f 0) (f 1) (f 2) (f 3))) =
      injectiveSum
        (fun f : Fin 4 → V => ∏ i, (((c (f i) - if f i = x then ∑ t, c t else 0 : ℝ)) : ℂ))
        (fun f => representationSum ρ (fourSetList (f 0) (f 1) (f 2) (f 3))) := by
    rw [ha, hd]
  rw [hw, injectiveSum_signed_fourSetList ρ c x hx, ← injectiveSum_fiveSetList_add ρ c x] at hid
  obtain ⟨N, hN⟩ : ∃ N : Matrix ι ι ℂ,
      N = ∑ i, ∑ j, if i = j then 0 else (a i * a j) • ρ (swap i j) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℂ, P = ∑ y, a y ^ 2 := ⟨_, rfl⟩
  rw [← hN, ← hP] at hid
  have hpos : ((P ^ 2) • (1 : Matrix ι ι ℂ) - N * N).PosSemidef := by
    rw [hid]
    refine ((posSemidef_injectiveSum_fiveSetList ρ hρ c x hc hx).add
      ((posSemidef_injectiveSum_fourSetList ρ hρ c x hc hx).smul ?_)).smul ?_
    · norm_num
    · exact Complex.zero_le_real.mpr (by norm_num)
  have hE : ((2 * d : ℝ) : ℂ) • ∑ y, (c y : ℂ) • (1 - ρ (swap x y)) -
      ∑ y, ∑ z, ((c y * c z : ℝ) : ℂ) • (1 - ρ (swap y z)) = P • (1 : Matrix ι ι ℂ) + N := by
    rw [hP, hN, ← sum_sum_smul_eq_add ρ a, ha]
    beta_reduce
    rw [octopus_expand ρ c x d]
    have hl : ∑ y, ∑ z, ((c y * c z : ℝ) : ℂ) • (1 - ρ (swap y z)) =
        ((d : ℂ) * (d : ℂ)) • (1 : Matrix ι ι ℂ) -
          ∑ y, ∑ z, ((c y : ℂ) * (c z : ℂ)) • ρ (swap y z) := by
      have e : ∀ y z, ((c y * c z : ℝ) : ℂ) • (1 - ρ (swap y z)) =
          ((c y : ℂ) * (c z : ℂ)) • (1 : Matrix ι ι ℂ) -
            ((c y : ℂ) * (c z : ℂ)) • ρ (swap y z) := by
        intro y z
        push_cast
        rw [smul_sub]
      simp only [e, sum_sub_distrib, ← sum_smul, ← sum_mul_sum, hd]
      push_cast
      rfl
    have hr : ((2 * d : ℝ) : ℂ) • ∑ y, (c y : ℂ) • (1 - ρ (swap x y)) =
        ((2 * d : ℝ) : ℂ) • ((d : ℂ) • (1 : Matrix ι ι ℂ) - ∑ y, (c y : ℂ) • ρ (swap x y)) := by
      congr 1
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, hd]
      push_cast
      rfl
    rw [hl, hr]
    push_cast
    module
  rw [Matrix.le_iff, hE]
  have hNH : Nᴴ = N := by
    rw [hN, conjTranspose_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [conjTranspose_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · simp
    · rw [conjTranspose_smul, hρ, swap_inv]
      congr 1
      simp [ha, Complex.conj_ofReal]
  have hPr : P = ((∑ y, (c y - if y = x then d else 0) ^ 2 : ℝ) : ℂ) := by
    rw [hP, ha]
    push_cast
    rfl
  by_cases hP0 : ∑ y, (c y - if y = x then d else 0) ^ 2 = 0
  · have hz : ∀ y, a y = 0 := by
      intro y
      have h := (sum_eq_zero_iff_of_nonneg fun y _ =>
        sq_nonneg (c y - if y = x then d else 0)).mp hP0 y (mem_univ y)
      rw [pow_eq_zero_iff two_ne_zero] at h
      rw [ha]
      show ((c y - if y = x then d else 0 : ℝ) : ℂ) = 0
      rw [h, Complex.ofReal_zero]
    have hP' : P = 0 := by simp [hP, hz]
    have hN' : N = 0 := by simp [hN, hz]
    rw [hP', hN', zero_smul, add_zero]
    exact PosSemidef.zero
  · have hrpos : 0 < ∑ y, (c y - if y = x then d else 0) ^ 2 :=
      lt_of_le_of_ne (sum_nonneg fun y _ => sq_nonneg _) (Ne.symm hP0)
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ∑ y, (c y - if y = x then d else 0) ^ 2 := ⟨_, rfl⟩
    rw [← hr] at hPr hrpos
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
    have hH : (P • (1 : Matrix ι ι ℂ) + N)ᴴ = P • (1 : Matrix ι ι ℂ) + N := by
      rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, hNH, hPr, Complex.star_def,
        Complex.conj_ofReal]
    have h2 : (P • (1 : Matrix ι ι ℂ) + N) * (P • (1 : Matrix ι ι ℂ) + N) +
        ((P ^ 2) • (1 : Matrix ι ι ℂ) - N * N) = (2 * P) • (P • (1 : Matrix ι ι ℂ) + N) := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      module
    have hinv : (((2 * r)⁻¹ : ℝ) : ℂ) * (2 * P) = 1 := by
      rw [hPr]
      push_cast
      field_simp
    have e : P • (1 : Matrix ι ι ℂ) + N = (((2 * r)⁻¹ : ℝ) : ℂ) •
        ((P • (1 : Matrix ι ι ℂ) + N)ᴴ * (P • (1 : Matrix ι ι ℂ) + N) +
          ((P ^ 2) • (1 : Matrix ι ι ℂ) - N * N)) := by
      rw [hH, h2, smul_smul, hinv, one_smul]
    rw [e]
    refine ((posSemidef_conjTranspose_mul_self _).add hpos).smul ?_
    exact Complex.zero_le_real.mpr (by positivity)

end B0156
