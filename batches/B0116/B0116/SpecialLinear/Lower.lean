module

public import B0116.SpecialLinear.Boxes
public import B0116.SpecialLinear.Upper
public import B0116.Information.Pair
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0116

open MeasureTheory Finset Real

noncomputable section

theorem exists_factorization {α β γ : Type*} [Nonempty γ] (f : α → β) (k : α → γ)
    (hk : ∀ a a', f a = f a' → k a = k a') : ∃ h : β → γ, ∀ a, h (f a) = k a := by
  classical
  refine ⟨fun b => if hb : ∃ a, f a = b then k hb.choose else Classical.arbitrary γ,
    fun a => ?_⟩
  have hb : ∃ a', f a' = f a := ⟨a, rfl⟩
  dsimp only
  rw [dite_eq_left hb]
  exact hk _ _ hb.choose_spec

section Uniform

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

theorem uniformOn_univ_finset (s : Finset Ω) :
    ProbabilityTheory.uniformOn (Set.univ : Set Ω) ↑s = #s / Fintype.card Ω := by
  rw [ProbabilityTheory.uniformOn_univ, Measure.count_apply_finset]

theorem uniformOn_real_finset (s : Finset Ω) :
    (ProbabilityTheory.uniformOn (Set.univ : Set Ω)).real ↑s = #s / Fintype.card Ω := by
  rw [measureReal_def, uniformOn_univ_finset, ENNReal.toReal_div]
  simp

theorem uniformOn_real_setOf (φ : Ω → Prop) [DecidablePred φ] :
    (ProbabilityTheory.uniformOn (Set.univ : Set Ω)).real {ω | φ ω} =
      #(univ.filter φ) / Fintype.card Ω := by
  rw [← uniformOn_real_finset]
  congr 1
  ext ω
  simp

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem card_filter_comp_equiv (e : Ω ≃ Ω) (φ : Ω → Prop) [DecidablePred φ] :
    #(univ.filter fun ω => φ (e ω)) = #(univ.filter φ) :=
  card_nbij' e e.symm (fun ω hω => by simpa using hω) (fun ω hω => by simpa using hω)
    (fun ω _ => by simp) fun ω _ => by simp

theorem uniformOn_map_equiv (e : Ω ≃ Ω) :
    (ProbabilityTheory.uniformOn (Set.univ : Set Ω)).map e =
      ProbabilityTheory.uniformOn (Set.univ : Set Ω) := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_of_finite e) hs]
  have h1 : ⇑e ⁻¹' s = ↑(univ.filter fun ω => e ω ∈ s) := by
    ext ω
    simp
  have h2 : s = ↑(univ.filter fun ω => ω ∈ s) := by
    ext ω
    simp
  rw [h1]
  conv_rhs => rw [h2]
  rw [uniformOn_univ_finset, uniformOn_univ_finset]
  congr 2
  exact card_filter_comp_equiv e (· ∈ s)

theorem lawPair_comp_equiv {A B : Type*} (e : Ω ≃ Ω) (X : Ω → A) (Y : Ω → B) (r : A × B) :
    lawPair (ProbabilityTheory.uniformOn (Set.univ : Set Ω)) (fun ω => X (e ω))
        (fun ω => Y (e ω)) r =
      lawPair (ProbabilityTheory.uniformOn (Set.univ : Set Ω)) X Y r := by
  classical
  unfold lawPair
  rw [uniformOn_real_setOf, uniformOn_real_setOf]
  congr 2
  exact card_filter_comp_equiv e fun ω => X ω = r.1 ∧ Y ω = r.2

end Uniform

theorem lawPair_swap {Ω A B : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → A)
    (Y : Ω → B) (r : B × A) : lawPair μ X Y r.swap = lawPair μ Y X r := by
  unfold lawPair
  congr 1
  ext ω
  exact and_comm

theorem sum_lawPair {Ω A B : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [Fintype B] (X : Ω → A) (Y : Ω → B) (a : A) :
    ∑ b, lawPair μ X Y (a, b) = μ.real {ω | X ω = a} := by
  have hd : ∀ b ∈ (univ : Finset B), ∀ b' ∈ (univ : Finset B), b ≠ b' →
      Disjoint {ω | X ω = a ∧ Y ω = b} {ω | X ω = a ∧ Y ω = b'} :=
    fun b _ b' _ hbb' => Set.disjoint_left.2 fun ω h1 h2 => hbb' (h1.2.symm.trans h2.2)
  have e := measureReal_biUnion_eq μ univ (fun b => {ω | X ω = a ∧ Y ω = b}) hd
  refine e.symm.trans ?_
  congr 1
  ext ω
  simp

theorem log_sub_le_mul (m p L : ℕ) (hm : 0 < m) (hmm : m * m ≤ p) (hL : 21 ≤ L)
    (hLm : L ≤ m + 1) :
    Real.log L - 6 * Real.log 2 ≤ Real.log (L / 21) * ((m * (p / m) : ℕ) / p : ℝ) := by
  have hp : 0 < p := lt_of_lt_of_le (Nat.mul_pos hm hm) hmm
  have hdiv : p < m * (p / m) + m := by
    have h1 := Nat.div_add_mod p m
    have h2 := Nat.mod_lt p hm
    omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set θ : ℝ := ((m * (p / m) : ℕ) : ℝ) / p with hθdef
  have hθ : 1 - 1 / (m : ℝ) ≤ θ := by
    have h1 : (p : ℝ) < ((m * (p / m) : ℕ) : ℝ) + m := by exact_mod_cast hdiv
    have h2 : (m : ℝ) * m ≤ p := by exact_mod_cast hmm
    have h3 : (m : ℝ) / p ≤ 1 / m := by
      rw [div_le_div_iff₀ hpR hmR]
      linarith
    have h4 : 1 - (m : ℝ) / p ≤ θ := by
      have e : (1 - (m : ℝ) / p) * p = p - m := by field_simp
      rw [hθdef, le_div_iff₀ hpR, e]
      linarith
    linarith
  set ℓ := Real.log (L / 21) with hℓdef
  have hLR : (21 : ℝ) ≤ L := by exact_mod_cast hL
  have hLm' : (L : ℝ) ≤ m + 1 := by exact_mod_cast hLm
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ (by norm_num), one_mul]; exact hLR)
  have hℓm : ℓ ≤ m := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L / 21 by positivity)
    have h1 : (L : ℝ) / 21 - 1 ≤ m := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    linarith
  have hℓθ : ℓ - 1 ≤ ℓ * θ := by
    have h1 : ℓ * (1 - 1 / m) ≤ ℓ * θ := mul_le_mul_of_nonneg_left hθ hℓ0
    have h2 : ℓ * (1 / m) ≤ 1 := by
      rw [mul_one_div, div_le_one hmR]
      exact hℓm
    have e : ℓ * (1 - 1 / m) = ℓ - ℓ * (1 / m) := by ring
    linarith
  have hlog : ℓ = Real.log L - Real.log 21 := Real.log_div (by positivity) (by norm_num)
  have h21 : Real.log 21 + 1 ≤ 6 * Real.log 2 := by
    have he := Real.exp_one_lt_d9
    have e1 : Real.log 21 + 1 = Real.log (21 * Real.exp 1) := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    have e2 : 6 * Real.log 2 = Real.log (2 ^ 6) := by
      rw [Real.log_pow]
      norm_num
    rw [e1, e2]
    exact Real.log_le_log (by positivity) (by norm_num; linarith)
  linarith

variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ}

local notation "SL" => Matrix.SpecialLinearGroup (Fin d) (ZMod p)

local notation "mat" g => ((g : Matrix.SpecialLinearGroup (Fin d) (ZMod p)) :
  Matrix (Fin d) (Fin d) (ZMod p))

def boxVector (p d : ℕ) (W : Fin d → ZMod p) : Fin d → ℕ := fun k => (W k).val / Nat.sqrt p

omit hp in
theorem boxIndex_one_eq (U : Fin d → ZMod p) : boxIndex p d 1 U = boxVector p d U :=
  funext (boxIndex_one U)

omit hp in
theorem mulVec_update (M : Matrix (Fin d) (Fin d) (ZMod p)) (U : Fin d → ZMod p) (j : Fin d)
    (t : ZMod p) (i : Fin d) :
    M.mulVec (Function.update U j t) i = M i j * t + M.mulVec (Function.update U j 0) i := by
  have e : Function.update U j t = Function.update U j 0 + Pi.single j t := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp
    · simp [hk]
  rw [e, Matrix.mulVec_add, Pi.add_apply, add_comm]
  congr 1
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem filter_row_eq (U0 : Fin d → ZMod p) (j : Fin d) :
    (univ.filter fun U : Fin d → ZMod p =>
        boxVector p d U = boxVector p d U0 ∧ Function.update U j 0 = Function.update U0 j 0) =
      (univ.filter fun t : ZMod p => t.val / Nat.sqrt p = (U0 j).val / Nat.sqrt p).image
        (Function.update U0 j) := by
  ext U
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨hb, hu⟩
    refine ⟨U j, congrFun hb j, funext fun k => ?_⟩
    by_cases hk : k = j
    · subst hk
      simp
    · have := congrFun hu k
      simp only [Function.update_apply, hk, ite_false] at this ⊢
      exact this.symm
  · rintro ⟨t, ht, rfl⟩
    refine ⟨funext fun k => ?_, by simp⟩
    by_cases hk : k = j
    · subst hk
      simp [boxVector, ht]
    · simp [boxVector, hk]

theorem card_filter_coord_mul (j : Fin d) (φ : ZMod p → Prop) [DecidablePred φ] :
    #(univ.filter fun U : Fin d → ZMod p => φ (U j)) * p =
      #(univ.filter φ) * Fintype.card (Fin d → ZMod p) := by
  set c := #(univ.filter fun U : Fin d → ZMod p => U j = 0)
  have hfib : ∀ t : ZMod p, #(univ.filter fun U : Fin d → ZMod p => U j = t) = c := by
    intro t
    refine card_nbij' (fun U => U - Pi.single j t) (fun U => U + Pi.single j t) ?_ ?_ ?_ ?_
    · intro U hU
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hU ⊢
      simp [hU]
    · intro U hU
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hU ⊢
      simp [hU]
    · intro U _
      simp
    · intro U _
      simp
  have hsum : ∀ (ψ : ZMod p → Prop) [DecidablePred ψ],
      #(univ.filter fun U : Fin d → ZMod p => ψ (U j)) = #(univ.filter ψ) * c := by
    intro ψ _
    rw [card_eq_sum_card_fiberwise (f := fun U : Fin d → ZMod p => U j)
      (s := univ.filter fun U : Fin d → ZMod p => ψ (U j)) (t := univ.filter ψ)
      fun U hU => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hU).2⟩]
    calc ∑ t ∈ univ.filter ψ, #((univ.filter fun U : Fin d → ZMod p => ψ (U j)).filter
          fun U => U j = t)
        = ∑ _t ∈ univ.filter ψ, c := by
          refine sum_congr rfl fun t ht => ?_
          rw [filter_filter, ← hfib t]
          refine congrArg card (filter_congr fun U _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩)
          rw [h]
          exact (mem_filter.1 ht).2
      _ = #(univ.filter ψ) * c := by rw [sum_const, smul_eq_mul]
  have htot : Fintype.card (Fin d → ZMod p) = p * c := by
    have h := hsum (fun _ => True)
    rw [filter_true_of_mem fun _ _ => trivial, filter_true_of_mem fun _ _ => trivial,
      card_univ, card_univ, ZMod.card] at h
    exact h
  rw [hsum φ, htot]
  ring

theorem card_filter_val_div_lt (m : ℕ) (hm : 0 < m) :
    #(univ.filter fun t : ZMod p => t.val / m < p / m) = m * (p / m) := by
  have hK : p / m * m ≤ p := Nat.div_mul_le_self p m
  rw [← card_image_of_injective _ (ZMod.val_injective p)]
  have e : (univ.filter fun t : ZMod p => t.val / m < p / m).image ZMod.val =
      range (p / m * m) := by
    ext k
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (Nat.div_lt_iff_lt_mul hm).1 ht
    · intro hk
      have hkp : k < p := lt_of_lt_of_le hk hK
      refine ⟨(k : ZMod p), ?_, ZMod.val_cast_of_lt hkp⟩
      rw [ZMod.val_cast_of_lt hkp]
      exact (Nat.div_lt_iff_lt_mul hm).2 hk
  rw [e, card_range, mul_comm]

theorem condEntropy_boxVector_ge (M : Matrix (Fin d) (Fin d) (ZMod p)) (i j : Fin d) (n : ℕ)
    (hP : ∀ U, Encodable.encode (boxVector p d U) ≤ n)
    (hQ : ∀ U, Encodable.encode (boxVector p d (M.mulVec U)) ≤ n) (hp5 : 5 ≤ p)
    (hL : 21 ≤ rationalHeight p (M i j)) :
    Real.log (rationalHeight p (M i j) / 21) *
        ((Nat.sqrt p * (p / Nat.sqrt p) : ℕ) / p : ℝ) ≤
      condEntropy (lawPair (ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → ZMod p)))
        (fun U => truncate n (Encodable.encode (boxVector p d U)))
        fun U => truncate n (Encodable.encode (boxVector p d (M.mulVec U)))) := by
  classical
  set μ := ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → ZMod p)) with hμ
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  set m := Nat.sqrt p with hm
  set L := rationalHeight p (M i j) with hLdef
  have hm0 : 0 < m := Nat.sqrt_pos.2 hp.out.pos
  set N : ℝ := (Fintype.card (Fin d → ZMod p) : ℝ) with hN
  have hN0 : 0 < N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  set P := fun U : Fin d → ZMod p => truncate n (Encodable.encode (boxVector p d U)) with hPdef
  set Q := fun U : Fin d → ZMod p => truncate n (Encodable.encode (boxVector p d (M.mulVec U)))
    with hQdef
  set Y : (Fin d → ZMod p) → Fin (p + 1) := fun U => truncate p ((M.mulVec U i).val / m)
    with hY
  obtain ⟨h, hh⟩ := exists_factorization Q Y fun U U' hUU' => by
    have e1 := truncate_inj (hQ U) (hQ U') hUU'
    have e2 := Encodable.encode_injective e1
    exact congrArg (truncate p) (congrFun e2 i)
  set X : (Fin d → ZMod p) → Fin (n + 1) × (Fin d → ZMod p) :=
    fun U => (P U, Function.update U j 0) with hX
  have h1 := condEntropy_lawPair_le μ X Prod.fst Q h
  have e1 : (fun U => h (Q U)) = Y := funext hh
  rw [e1] at h1
  refine le_trans ?_ h1
  have hcard : ∀ (φ : (Fin d → ZMod p) → Prop) [DecidablePred φ],
      μ.real {U | φ U} = #(univ.filter φ) / N := fun φ _ => uniformOn_real_setOf φ
  have hrowset : ∀ U0 U, X U = X U0 ↔
      boxVector p d U = boxVector p d U0 ∧ Function.update U j 0 = Function.update U0 j 0 := by
    intro U0 U
    simp only [hX, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Encodable.encode_injective (truncate_inj (hP U) (hP U0) h1), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨congrArg (fun v => truncate n (Encodable.encode v)) h1, h2⟩
  have hrowcard : ∀ U0 : Fin d → ZMod p, (U0 j).val / m < p / m →
      #(univ.filter fun U => X U = X U0) = m := by
    intro U0 hU0
    have e : (univ.filter fun U => X U = X U0) = (univ.filter fun U : Fin d → ZMod p =>
        boxVector p d U = boxVector p d U0 ∧ Function.update U j 0 = Function.update U0 j 0) :=
      filter_congr fun U _ => hrowset U0 U
    rw [e, filter_row_eq, card_image_of_injective _ (Function.update_injective U0 j)]
    exact card_box_eq m _ hm0 ((Nat.mul_le_mul_right m hU0).trans (Nat.div_mul_le_self p m))
  have hentry : ∀ U0 : Fin d → ZMod p, (U0 j).val / m < p / m → ∀ b : Fin (p + 1),
      (#(univ.filter fun U => X U = X U0 ∧ Y U = b) : ℝ) ≤ 21 * m / L := by
    intro U0 hU0 b
    set c := M.mulVec (Function.update U0 j 0) i with hc
    have hsub : (univ.filter fun U => X U = X U0 ∧ Y U = b) ⊆
        (univ.filter fun t : ZMod p => t.val / m = (U0 j).val / m ∧
          (M i j * t + c).val / m = b.val).image (Function.update U0 j) := by
      intro U hU
      rw [mem_filter] at hU
      have hr := (hrowset U0 U).1 hU.2.1
      have hU' : U ∈ (univ.filter fun U : Fin d → ZMod p =>
          boxVector p d U = boxVector p d U0 ∧ Function.update U j 0 = Function.update U0 j 0) :=
        mem_filter.2 ⟨mem_univ _, hr⟩
      rw [filter_row_eq] at hU'
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hU'
      refine mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2, ?_⟩, rfl⟩
      have hb : truncate p ((M i j * t + c).val / m) = b := by
        have := hU.2.2
        simp only [hY] at this
        rwa [mulVec_update] at this
      have hk : (M i j * t + c).val / m ≤ p := (Nat.div_le_self _ _).trans (ZMod.val_lt _).le
      have := congrArg Fin.val hb
      simp only [truncate, min_eq_left hk] at this
      exact this
    calc (#(univ.filter fun U => X U = X U0 ∧ Y U = b) : ℝ)
        ≤ #((univ.filter fun t : ZMod p => t.val / m = (U0 j).val / m ∧
          (M i j * t + c).val / m = b.val).image (Function.update U0 j)) := by
          exact_mod_cast card_le_card hsub
      _ ≤ #(univ.filter fun t : ZMod p => t.val / m = (U0 j).val / m ∧
          (M i j * t + c).val / m = b.val) := by exact_mod_cast card_image_le
      _ ≤ #(boxPairs (M i j) ((M i j * (((U0 j).val / m * m : ℕ) : ZMod p) + c -
          ((b.val * m : ℕ) : ZMod p)).val : ℤ) m) := by
          exact_mod_cast card_box_preimage_le (M i j) c m ((U0 j).val / m) b.val hm0
      _ ≤ 21 * m / L := card_boxPairs_le (M i j) _ hp5
  have hsum : ∀ a, ∑ b, lawPair μ X Y (a, b) = #(univ.filter fun U => X U = a) / N := by
    intro a
    rw [sum_lawPair, hcard]
  have hentry' : ∀ a b, lawPair μ X Y (a, b) = #(univ.filter fun U => X U = a ∧ Y U = b) / N :=
    fun a b => hcard _
  set good := univ.filter fun a : Fin (n + 1) × (Fin d → ZMod p) =>
    ∃ U, X U = a ∧ (U j).val / m < p / m with hgood
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hκ : (0 : ℝ) < 21 / L := by positivity
  have key := condEntropy_ge_of_rows (lawPair_nonneg μ X Y) good hκ fun a ha b => by
    obtain ⟨U0, rfl, hU0⟩ := (mem_filter.1 ha).2
    rw [hsum, hentry', hrowcard U0 hU0]
    calc (#(univ.filter fun U => X U = X U0 ∧ Y U = b) : ℝ) / N ≤ 21 * m / L / N :=
          div_le_div_of_nonneg_right (hentry U0 hU0 b) hN0.le
      _ = 21 / L * (m / N) := by ring
  have hmass : ((m * (p / m) : ℕ) / p : ℝ) ≤ ∑ a ∈ good, ∑ b, lawPair μ X Y (a, b) := by
    simp only [hsum]
    rw [← sum_div, ← Nat.cast_sum]
    have hfib : ∑ a ∈ good, #(univ.filter fun U => X U = a) =
        #(univ.filter fun U => X U ∈ good) := by
      rw [card_eq_sum_card_fiberwise (f := X) (s := univ.filter fun U => X U ∈ good) (t := good)
        fun U hU => (mem_filter.1 hU).2]
      refine sum_congr rfl fun a ha => ?_
      rw [filter_filter]
      refine congrArg card (filter_congr fun U _ => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩)
      rw [h]
      exact ha
    rw [hfib]
    have hge : #(univ.filter fun U : Fin d → ZMod p => (U j).val / m < p / m) ≤
        #(univ.filter fun U => X U ∈ good) :=
      card_le_card fun U hU => mem_filter.2 ⟨mem_univ _,
        mem_filter.2 ⟨mem_univ _, U, rfl, (mem_filter.1 hU).2⟩⟩
    have hcoord := card_filter_coord_mul (d := d) j fun t : ZMod p => t.val / m < p / m
    rw [card_filter_val_div_lt m hm0] at hcoord
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    have hc : ((m * (p / m) : ℕ) : ℝ) * N =
        (#(univ.filter fun U : Fin d → ZMod p => (U j).val / m < p / m) : ℝ) * p := by
      rw [hN]
      exact_mod_cast hcoord.symm
    calc ((m * (p / m) : ℕ) : ℝ) / p =
          #(univ.filter fun U : Fin d → ZMod p => (U j).val / m < p / m) / N := by
          rw [div_eq_div_iff hpR.ne' hN0.ne', hc]
      _ ≤ #(univ.filter fun U => X U ∈ good) / N :=
          div_le_div_of_nonneg_right (by exact_mod_cast hge) hN0.le
  have hlogpos : 0 ≤ Real.log (L / 21) :=
    Real.log_nonneg (by
      rw [le_div_iff₀ (by norm_num), one_mul]
      exact_mod_cast hL)
  have e : Real.log (1 / (21 / (L : ℝ))) = Real.log (L / 21) := by rw [one_div_div]
  rw [e] at key
  exact (mul_le_mul_of_nonneg_left hmass hlogpos).trans key

def mulVecEquiv (g : SL) : (Fin d → ZMod p) ≃ (Fin d → ZMod p) where
  toFun U := (mat g).mulVec U
  invFun U := (mat g⁻¹).mulVec U
  left_inv U := by
    show (mat g⁻¹).mulVec ((mat g).mulVec U) = U
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  right_inv U := by
    show (mat g).mulVec ((mat g⁻¹).mulVec U) = U
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

theorem one_le_matrixHeight (g : SL) (hd : 1 ≤ d) : 1 ≤ matrixHeight p d g :=
  (one_le_rationalHeight _).trans (rationalHeight_le_matrixHeight g ⟨0, hd⟩ ⟨0, hd⟩)

theorem logb_matrixHeight_sub_le (g : SL) (hd : 1 ≤ d) :
    Real.logb 2 (matrixHeight p d g) - 6 ≤
      maxCondEntropy (ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → ZMod p)))
        (fun U => Encodable.encode (boxIndex p d 1 U))
        (fun U => Encodable.encode (boxIndex p d g U)) := by
  classical
  set μ := ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → ZMod p)) with hμ
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  set P : (Fin d → ZMod p) → ℕ := fun U => Encodable.encode (boxIndex p d 1 U) with hPdef
  set Q : (Fin d → ZMod p) → ℕ := fun U => Encodable.encode (boxIndex p d g U) with hQdef
  set n := univ.sup fun U => max (P U) (Q U)
  have hPn : ∀ U, P U ≤ n := fun U =>
    (le_max_left _ _).trans (le_sup (f := fun U => max (P U) (Q U)) (mem_univ U))
  have hQn : ∀ U, Q U ≤ n := fun U =>
    (le_max_right _ _).trans (le_sup (f := fun U => max (P U) (Q U)) (mem_univ U))
  have hPm : Measurable P := measurable_of_countable P
  have hQm : Measurable Q := measurable_of_countable Q
  have key := maxCondEntropy_min_eq μ hPm hQm n
  have e1 : (fun U => min (P U) n) = P := funext fun U => min_eq_left (hPn U)
  have e2 : (fun U => min (Q U) n) = Q := funext fun U => min_eq_left (hQn U)
  rw [e1, e2] at key
  rw [key, truncLaw_eq_lawPair]
  set ν := lawPair μ (fun U => truncate n (P U)) fun U => truncate n (Q U) with hν
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set B := matrixHeight p d g with hBdef0
  suffices hs : Real.log B - 6 * Real.log 2 ≤
      max (condEntropy ν) (condEntropy fun r => ν r.swap) by
    unfold lawEntropyBits Real.logb
    have e : Real.log B / Real.log 2 - 6 = (Real.log B - 6 * Real.log 2) / Real.log 2 := by
      rw [sub_div, mul_div_assoc, div_self hl2.ne', mul_one]
    rw [e]
    exact div_le_div_of_nonneg_right hs hl2.le
  have hν0 : ∀ r, 0 ≤ ν r := lawPair_nonneg μ _ _
  by_cases hB : B ≤ 64
  · have h0 : 0 ≤ condEntropy ν := condEntropy_nonneg hν0
    have h1 : Real.log B ≤ 6 * Real.log 2 := by
      rcases Nat.eq_zero_or_pos B with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]
        positivity
      · calc Real.log B ≤ Real.log 64 :=
            Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hB)
          _ = 6 * Real.log 2 := by
            rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
            norm_num
    exact le_max_of_le_left (by linarith)
  push Not at hB
  have hne : (univ : Finset (Fin d × Fin d)).Nonempty := ⟨(⟨0, hd⟩, ⟨0, hd⟩), mem_univ _⟩
  obtain ⟨ij, -, hij⟩ := exists_mem_eq_sup univ hne fun ij : Fin d × Fin d =>
    max (rationalHeight p ((mat g) ij.1 ij.2)) (rationalHeight p ((mat g⁻¹) ij.1 ij.2))
  have hBdef : B = max (rationalHeight p ((mat g) ij.1 ij.2))
      (rationalHeight p ((mat g⁻¹) ij.1 ij.2)) := hij
  have hBm : B ≤ Nat.sqrt p + 1 := by
    rw [hBdef]
    exact max_le (rationalHeight_le_sqrt_add_one _) (rationalHeight_le_sqrt_add_one _)
  have hm64 : 64 ≤ Nat.sqrt p := by omega
  have hsq : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
  have hp5 : 5 ≤ p := by nlinarith
  have hPv : ∀ U, Encodable.encode (boxVector p d U) ≤ n := fun U =>
    (congrArg Encodable.encode (boxIndex_one_eq U)).symm.le.trans (hPn U)
  have hQv : ∀ U, Encodable.encode (boxVector p d ((mat g⁻¹).mulVec U)) ≤ n := fun U => hQn U
  have eP : (fun U => truncate n (P U)) =
      fun U => truncate n (Encodable.encode (boxVector p d U)) :=
    funext fun U => congrArg (fun v => truncate n (Encodable.encode v)) (boxIndex_one_eq U)
  have hνeq : ν = lawPair μ (fun U => truncate n (Encodable.encode (boxVector p d U)))
      (fun U => truncate n (Encodable.encode (boxVector p d ((mat g⁻¹).mulVec U)))) := by
    rw [hν, eP]
    rfl
  rcases le_total (rationalHeight p ((mat g) ij.1 ij.2))
      (rationalHeight p ((mat g⁻¹) ij.1 ij.2)) with hle | hle
  · rw [max_eq_right hle] at hBdef
    refine le_max_of_le_left ?_
    have h := condEntropy_boxVector_ge (mat g⁻¹) ij.1 ij.2 n hPv hQv hp5
      (by rw [← hBdef]; omega)
    rw [← hμ, ← hνeq, ← hBdef] at h
    have hnum := log_sub_le_mul (Nat.sqrt p) p B (by omega) hsq (by omega) hBm
    linarith
  · rw [max_eq_left hle] at hBdef
    refine le_max_of_le_right ?_
    have hswap : (fun r => ν r.swap) =
        lawPair μ (fun U => truncate n (Encodable.encode (boxVector p d U)))
          (fun U => truncate n (Encodable.encode (boxVector p d ((mat g).mulVec U)))) := by
      funext r
      rw [hνeq, lawPair_swap, ← lawPair_comp_equiv (mulVecEquiv g)]
      refine congrArg₂ (fun F G => lawPair μ F G r) ?_ rfl
      funext U
      exact congrArg (fun v => truncate n (Encodable.encode (boxVector p d v)))
        ((mulVecEquiv g).symm_apply_apply U)
    have h := condEntropy_boxVector_ge (mat g) ij.1 ij.2 n hPv (fun U => hPv _) hp5
      (by rw [← hBdef]; omega)
    rw [← hμ, ← hswap, ← hBdef] at h
    have hnum := log_sub_le_mul (Nat.sqrt p) p B (by omega) hsq (by omega) hBm
    linarith

theorem boxPartitionEntropyHeight (hd : 1 ≤ d) (g : SL) :
    Real.logb 2 (matrixHeight p d g) - 6 ≤
        maxCondEntropy (ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → ZMod p)))
          (fun U => Encodable.encode (boxIndex p d 1 U))
          (fun U => Encodable.encode (boxIndex p d g U)) ∧
      maxCondEntropy (ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → ZMod p)))
          (fun U => Encodable.encode (boxIndex p d 1 U))
          (fun U => Encodable.encode (boxIndex p d g U)) ≤
        boxEntropyConstant d + d * (d + 1) * Real.logb 2 (matrixHeight p d g) :=
  ⟨logb_matrixHeight_sub_le g hd, (maxCondEntropy_boxIndex_le g).trans
    (logb_boxCountBound_le d _ (one_le_matrixHeight g hd))⟩

end

end B0116
