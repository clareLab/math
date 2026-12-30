module

public import B0191.Thompson.Replacement

@[expose] public section

namespace B0191

open Statements

noncomputable section

def zeroSequence : ℕ → Bool := fun _ => false

def wordSequence (w : List Bool) : ℕ → Bool := prefixAppend (w ++ [true]) zeroSequence

theorem wordSequence_apply_length (w : List Bool) : wordSequence w w.length = true := by
  rw [wordSequence, prefixAppend_lt _ (by simp)]
  simp

theorem wordSequence_apply_of_lt {w : List Bool} {i : ℕ} (h : w.length < i) :
    wordSequence w i = false := by
  rw [wordSequence, prefixAppend_ge _ (by simp; omega)]
  rfl

theorem wordSequence_injective : Function.Injective wordSequence := by
  have key : ∀ u v : List Bool, wordSequence u = wordSequence v → u.length < v.length → False := by
    intro u v h hl
    have := congrFun h v.length
    rw [wordSequence_apply_of_lt hl, wordSequence_apply_length] at this
    exact absurd this (by decide)
  intro u v h
  rcases lt_trichotomy u.length v.length with hl | hl | hl
  · exact (key u v h hl).elim
  · have hp := prefix_of_prefixAppend_eq h (by simp [hl])
    have := hp.eq_of_length (by simp [hl])
    simpa using this
  · exact (key v u h.symm hl).elim

theorem wordSequence_ne_zeroSequence (w : List Bool) : wordSequence w ≠ zeroSequence := by
  intro h
  have := congrFun h w.length
  rw [wordSequence_apply_length] at this
  simp [zeroSequence] at this

theorem exists_wordSequence_eq (N : ℕ) {s : ℕ → Bool} (hN : ∀ i, N ≤ i → s i = false)
    (hs : s ≠ zeroSequence) : ∃ w, s = wordSequence w := by
  induction N with
  | zero => exact (hs (funext fun i => hN i (Nat.zero_le i))).elim
  | succ N ih =>
    by_cases hsN : s N = true
    · refine ⟨initialSegment N s, funext fun i => ?_⟩
      rcases lt_trichotomy i N with hi | hi | hi
      · rw [wordSequence, prefixAppend_lt _ (by simp [length_initialSegment]; omega),
          List.getElem_append_left (by simp [length_initialSegment]; omega)]
        simp [initialSegment]
      · have := wordSequence_apply_length (initialSegment N s)
        rw [length_initialSegment] at this
        rw [hi, this, hsN]
      · rw [wordSequence_apply_of_lt (by simp [length_initialSegment]; omega), hN i (by omega)]
    · refine ih fun i hi => ?_
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · simpa using hsN
      · exact hN i hi

def wordStabilizer : Subgroup (Equiv.Perm (ℕ → Bool)) where
  carrier := {g | g ∈ thompsonV ∧ g zeroSequence = zeroSequence ∧
    g (wordSequence []) = wordSequence []}
  one_mem' := ⟨thompsonV.one_mem, rfl, rfl⟩
  mul_mem' := by
    rintro g h ⟨hg, hg0, hg1⟩ ⟨hh, hh0, hh1⟩
    refine ⟨thompsonV.mul_mem hg hh, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, hh0, hg0]
    · rw [Equiv.Perm.mul_apply, hh1, hg1]
  inv_mem' := by
    rintro g ⟨hg, hg0, hg1⟩
    refine ⟨thompsonV.inv_mem hg, ?_, ?_⟩
    · conv_lhs => rw [← hg0]
      exact perm_inv_apply_self g _
    · conv_lhs => rw [← hg1]
      exact perm_inv_apply_self g _

theorem mem_wordStabilizer {g : Equiv.Perm (ℕ → Bool)} :
    g ∈ wordStabilizer ↔ g ∈ thompsonV ∧ g zeroSequence = zeroSequence ∧
      g (wordSequence []) = wordSequence [] :=
  Iff.rfl

theorem exists_apply_wordSequence {g : Equiv.Perm (ℕ → Bool)} (hg : g ∈ thompsonV)
    (h0 : g zeroSequence = zeroSequence) (w : List Bool) :
    ∃ w', g (wordSequence w) = wordSequence w' := by
  obtain ⟨L, hL⟩ := (isPrefixReplacement_iff g).1 (isPrefixReplacement_of_mem hg)
  obtain ⟨b, hb⟩ := hL (initialSegment L (wordSequence w))
    (length_initialSegment L (wordSequence w))
  have hx : g (wordSequence w) = prefixAppend b (tailSeq L (wordSequence w)) := by
    conv_lhs => rw [← prefixAppend_initialSegment L (wordSequence w)]
    exact hb _
  have hne : g (wordSequence w) ≠ zeroSequence := by
    intro h
    rw [← h0] at h
    exact wordSequence_ne_zeroSequence w (g.injective h)
  refine exists_wordSequence_eq (b.length + w.length + 1) (fun i hi => ?_) hne
  rw [hx, prefixAppend_ge _ (by omega)]
  show wordSequence w (i - b.length + L) = false
  exact wordSequence_apply_of_lt (by omega)

def wordMap (g : wordStabilizer) (w : List Bool) : List Bool :=
  Classical.choose (exists_apply_wordSequence (mem_wordStabilizer.1 g.2).1
    (mem_wordStabilizer.1 g.2).2.1 w)

theorem wordSequence_wordMap (g : wordStabilizer) (w : List Bool) :
    wordSequence (wordMap g w) = (g : Equiv.Perm (ℕ → Bool)) (wordSequence w) :=
  (Classical.choose_spec (exists_apply_wordSequence (mem_wordStabilizer.1 g.2).1
    (mem_wordStabilizer.1 g.2).2.1 w)).symm

theorem wordMap_mul (g h : wordStabilizer) (w : List Bool) :
    wordMap (g * h) w = wordMap g (wordMap h w) := by
  apply wordSequence_injective
  simp only [wordSequence_wordMap, Subgroup.coe_mul, Equiv.Perm.mul_apply]

theorem wordMap_one (w : List Bool) : wordMap 1 w = w := by
  apply wordSequence_injective
  simp only [wordSequence_wordMap, OneMemClass.coe_one, Equiv.Perm.one_apply]

def wordAction : wordStabilizer →* Equiv.Perm (List Bool) where
  toFun g :=
    { toFun := wordMap g
      invFun := wordMap g⁻¹
      left_inv := fun w => by rw [← wordMap_mul, inv_mul_cancel, wordMap_one]
      right_inv := fun w => by rw [← wordMap_mul, mul_inv_cancel, wordMap_one] }
  map_one' := Equiv.ext wordMap_one
  map_mul' g h := Equiv.ext (wordMap_mul g h)

theorem wordSequence_wordAction (g : wordStabilizer) (w : List Bool) :
    wordSequence (wordAction g w) = (g : Equiv.Perm (ℕ → Bool)) (wordSequence w) :=
  wordSequence_wordMap g w

theorem wordAction_nil (g : wordStabilizer) : wordAction g [] = [] := by
  apply wordSequence_injective
  rw [wordSequence_wordAction]
  exact (mem_wordStabilizer.1 g.2).2.2

theorem exists_table (g : wordStabilizer) : ∃ (L : ℕ) (f : List Bool → List Bool),
    ∀ c : List Bool, c.length = L → ReplacesPrefix g c (f c) := by
  obtain ⟨L, hL⟩ := (isPrefixReplacement_iff _).1
    (isPrefixReplacement_of_mem (mem_wordStabilizer.1 g.2).1)
  choose! f hf using hL
  exact ⟨L, f, hf⟩

theorem wordAction_of_table {g : wordStabilizer} {L : ℕ} {f : List Bool → List Bool}
    (hf : ∀ c : List Bool, c.length = L → ReplacesPrefix g c (f c)) {w : List Bool}
    (hw : L ≤ w.length) : wordAction g w = f (w.take L) ++ w.drop L := by
  apply wordSequence_injective
  have hw' : w ++ [true] = w.take L ++ (w.drop L ++ [true]) := by
    rw [← List.append_assoc, List.take_append_drop]
  rw [wordSequence_wordAction, wordSequence, wordSequence, hw', ← prefixAppend_append,
    hf _ (by rw [List.length_take]; omega), prefixAppend_append, List.append_assoc]

theorem length_wordAction_lt_of_table {g : wordStabilizer} {L : ℕ}
    {f : List Bool → List Bool} (hf : ∀ c : List Bool, c.length = L → ReplacesPrefix g c (f c))
    {w : List Bool} (hw : w.length < L) :
    (wordAction g w).length < (f (initialSegment L (wordSequence w))).length := by
  have htail : tailSeq L (wordSequence w) = zeroSequence :=
    funext fun i => wordSequence_apply_of_lt (by omega)
  have hx : (g : Equiv.Perm (ℕ → Bool)) (wordSequence w) =
      prefixAppend (f (initialSegment L (wordSequence w))) zeroSequence := by
    conv_lhs => rw [← prefixAppend_initialSegment L (wordSequence w)]
    rw [hf _ (length_initialSegment L _), htail]
  by_contra hle
  have h1 := wordSequence_apply_length (wordAction g w)
  rw [wordSequence_wordAction, hx, prefixAppend_ge _ (by omega)] at h1
  simp [zeroSequence] at h1

theorem exists_shift_bound (g : wordStabilizer) : ∃ K : ℕ, ∀ w : List Bool,
    (wordAction g w).length ≤ w.length + K ∧
      ∀ u : List Bool, K ≤ w.length → wordAction g (w ++ u) = wordAction g w ++ u := by
  obtain ⟨L, f, hf⟩ := exists_table g
  obtain ⟨C, hC⟩ : ∃ C : ℕ, ∀ c : List Bool, c.length = L → (f c).length ≤ C := by
    refine ⟨(Finset.univ : Finset (Fin L → Bool)).sup fun v => (f (List.ofFn v)).length,
      fun c hc => ?_⟩
    have hc' : c = List.ofFn (fun i : Fin L => c[i.val]'(by rw [hc]; exact i.isLt)) := by
      apply List.ext_getElem (by simp [hc])
      intro i h1 h2
      simp
    rw [hc']
    exact Finset.le_sup (f := fun v : Fin L → Bool => (f (List.ofFn v)).length)
      (Finset.mem_univ _)
  refine ⟨L + C, fun w => ⟨?_, fun u hu => ?_⟩⟩
  · by_cases hw : L ≤ w.length
    · rw [wordAction_of_table hf hw, List.length_append, List.length_drop]
      have := hC (w.take L) (by rw [List.length_take]; omega)
      omega
    · have h1 := length_wordAction_lt_of_table hf (Nat.lt_of_not_le hw)
      have h2 := hC _ (length_initialSegment L (wordSequence w))
      omega
  · rw [wordAction_of_table hf (by rw [List.length_append]; omega),
      wordAction_of_table hf (by omega),
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      List.append_assoc]

theorem wordAction_injective : Function.Injective wordAction := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨L, f, hf⟩ := exists_table g
  have hfix : ∀ c : List Bool, c.length = L → f c = c := by
    intro c hc
    have h := wordAction_of_table hf (w := c) (by omega)
    rw [hg, List.take_of_length_le (by omega), List.drop_of_length_le (by omega),
      List.append_nil] at h
    exact h.symm
  apply Subtype.ext
  refine Equiv.ext fun x => ?_
  have h1 : (g : Equiv.Perm (ℕ → Bool)) x = x := by
    conv_lhs => rw [← prefixAppend_initialSegment L x]
    rw [hf _ (length_initialSegment L x), hfix _ (length_initialSegment L x),
      prefixAppend_initialSegment]
  exact h1

theorem not_inCylinder_true_true {x : ℕ → Bool} (h : x 0 = false ∨ x 1 = false) :
    ¬ InCylinder [true, true] x := by
  rintro ⟨y, rfl⟩
  rcases h with h | h
  · rw [prefixAppend_lt _ (by simp)] at h
    simp at h
  · rw [prefixAppend_lt _ (by simp)] at h
    simp at h

theorem prefixEmbedding_mem_wordStabilizer {g : Equiv.Perm (ℕ → Bool)} (hg : g ∈ thompsonV) :
    prefixEmbedding [true, true] g ∈ wordStabilizer := by
  refine mem_wordStabilizer.2 ⟨prefixEmbedding_mem _ hg, ?_, ?_⟩
  · exact prefixEmbedding_of_not g (not_inCylinder_true_true (Or.inl rfl))
  · refine prefixEmbedding_of_not g (not_inCylinder_true_true (Or.inr ?_))
    exact wordSequence_apply_of_lt (by simp)

def wordStabilizerEmbedding : thompsonV →* wordStabilizer :=
  ((prefixEmbedding [true, true]).comp thompsonV.subtype).codRestrict wordStabilizer
    fun g => prefixEmbedding_mem_wordStabilizer g.2

theorem wordStabilizerEmbedding_injective : Function.Injective wordStabilizerEmbedding := by
  intro g h hgh
  apply Subtype.ext
  apply prefixEmbedding_injective [true, true]
  exact congrArg Subtype.val hgh

end

end B0191
