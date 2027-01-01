module

public import B0206.Base.Carnot.CommutatorWords

@[expose] public section

namespace B0206.Base

open scoped InnerProductSpace ComplexConjugate

section Projection

variable {m : ℕ}

noncomputable def lineProjection (a v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (⟪a, v⟫_ℝ / ‖a‖ ^ 2) • a

theorem sum_mul_eq_inner (w a : EuclideanSpace ℝ (Fin m)) : ∑ i, w i * a i = ⟪w, a⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

theorem lineProjection_mem (a v : EuclideanSpace ℝ (Fin m)) :
    lineProjection a v ∈ Submodule.span ℝ {a} :=
  Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)

theorem inner_sub_lineProjection (a v : EuclideanSpace ℝ (Fin m)) :
    ⟪v - lineProjection a v, a⟫_ℝ = 0 := by
  by_cases ha : a = 0
  · rw [ha, inner_zero_right]
  · have h : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 ha)
    rw [lineProjection, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm a v, div_mul_cancel₀ _ h, sub_self]

theorem norm_lineProjection_le (a v : EuclideanSpace ℝ (Fin m)) :
    ‖lineProjection a v‖ ≤ ‖v‖ := by
  by_cases ha : a = 0
  · rw [lineProjection, ha, smul_zero, norm_zero]
    exact norm_nonneg v
  · have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha
    rw [lineProjection, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖a‖),
      div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc |⟪a, v⟫_ℝ| * ‖a‖ ≤ ‖a‖ * ‖v‖ * ‖a‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm a v) hpos.le
      _ = ‖v‖ * ‖a‖ ^ 2 := by ring

theorem norm_sub_lineProjection_le (a v : EuclideanSpace ℝ (Fin m)) :
    ‖v - lineProjection a v‖ ≤ 2 * ‖v‖ := by
  have h := norm_sub_le v (lineProjection a v)
  have h' := norm_lineProjection_le a v
  linarith

theorem sum_map_le_length_mul {α : Type*} (f : α → ℝ) (b : ℝ) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ b) → (l.map f).sum ≤ l.length * b
  | [], _ => by simp
  | x :: l, h => by
    have ih := sum_map_le_length_mul f b l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    linarith

theorem sum_map_flatten_le {α β : Type*} (f : α → ℝ) (g : β → List α) (L : List β) {n : ℕ}
    {b : ℝ} (hb : 0 ≤ b) (hg : ∀ c ∈ L, (g c).length ≤ n) (hf : ∀ c ∈ L, ∀ x ∈ g c, f x ≤ b) :
    ((L.map g).flatten.map f).sum ≤ L.length * (n * b) := by
  rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
  refine sum_map_le_length_mul _ _ L fun c hc => ?_
  simp only [Function.comp_apply]
  calc ((g c).map f).sum ≤ (g c).length * b := sum_map_le_length_mul f b _ (hf c hc)
    _ ≤ n * b := mul_le_mul_of_nonneg_right (by exact_mod_cast hg c hc) hb

end Projection

section Expansion

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

open Classical in
noncomputable def rescaledCommutatorWord (K : Submodule ℝ V) (ε : ℝ) (c : List V) : List V :=
  if ∀ x ∈ c, x ∈ K then [] else
    commutatorWord ((scaledPairs K ε (countIn K c) c).map fun p => p.1 • p.2)

theorem sum_rescaledCommutatorWord (K : Submodule ℝ V) (ε : ℝ) {c : List V} (hc : 2 ≤ c.length) :
    (rescaledCommutatorWord K ε c).sum = 0 := by
  unfold rescaledCommutatorWord
  split_ifs
  · rfl
  · have hlen : ((scaledPairs K ε (countIn K c) c).map fun p => p.1 • p.2).length = c.length := by
      rw [List.length_map, length_scaledPairs]
    generalize (scaledPairs K ε (countIn K c) c).map (fun p => p.1 • p.2) = L at hlen ⊢
    match L, hlen with
    | x :: y :: l, _ => exact sum_commutatorWord x y l
    | [], h => rw [List.length_nil] at h; omega
    | [x], h => rw [List.length_singleton] at h; omega

theorem length_rescaledCommutatorWord_le (K : Submodule ℝ V) (ε : ℝ) (c : List V) :
    (rescaledCommutatorWord K ε c).length ≤ 4 ^ c.length := by
  unfold rescaledCommutatorWord
  split_ifs
  · simp
  · have h := length_commutatorWord_le ((scaledPairs K ε (countIn K c) c).map fun p => p.1 • p.2)
    rwa [List.length_map, length_scaledPairs] at h

theorem mem_rescaledCommutatorWord {K : Submodule ℝ V} {ε : ℝ} {c : List V} {w : V}
    (hw : w ∈ rescaledCommutatorWord K ε c) : (∃ x ∈ c, x ∉ K) ∧
      ∃ p ∈ scaledPairs K ε (countIn K c) c, w = p.1 • p.2 ∨ w = -(p.1 • p.2) := by
  unfold rescaledCommutatorWord at hw
  split_ifs at hw with hK
  · simp at hw
  · push Not at hK
    refine ⟨hK, ?_⟩
    obtain ⟨x, hx, hwx⟩ := mem_commutatorWord _ w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact ⟨p, hp, hwx⟩

variable {m : ℕ}

noncomputable def orthogonalSplitting (a : EuclideanSpace ℝ (Fin m))
    (vs : List (EuclideanSpace ℝ (Fin m))) :
    List (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
  vs.map fun v => (lineProjection a v, v - lineProjection a v)

noncomputable def commutatorExpansionWord (a : EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (vs : List (EuclideanSpace ℝ (Fin m))) : List (EuclideanSpace ℝ (Fin m)) :=
  ((choices (orthogonalSplitting a vs)).map
    (rescaledCommutatorWord (Submodule.span ℝ {a}) ε)).flatten

theorem length_of_mem_choices_orthogonalSplitting {a : EuclideanSpace ℝ (Fin m)}
    {vs : List (EuclideanSpace ℝ (Fin m))} {c : List (EuclideanSpace ℝ (Fin m))}
    (hc : c ∈ choices (orthogonalSplitting a vs)) : c.length = vs.length := by
  rw [(forall₂_of_mem_choices _ c hc).length_eq, orthogonalSplitting, List.length_map]

theorem sum_commutatorExpansionWord (a : EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    {vs : List (EuclideanSpace ℝ (Fin m))} (hvs : 2 ≤ vs.length) :
    (commutatorExpansionWord a ε vs).sum = 0 := by
  rw [commutatorExpansionWord, List.sum_flatten, List.map_map]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  exact sum_rescaledCommutatorWord _ ε
    (by rw [length_of_mem_choices_orthogonalSplitting hc]; exact hvs)

theorem letter_bound_commutatorExpansionWord {a : EuclideanSpace ℝ (Fin m)} {ε M : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {vs : List (EuclideanSpace ℝ (Fin m))}
    (hM : ∀ v ∈ vs, ‖v‖ ≤ M) {w : EuclideanSpace ℝ (Fin m)}
    (hw : w ∈ commutatorExpansionWord a ε vs) :
    |⟪w, a⟫_ℝ| ≤ ε * (2 * M * ‖a‖) ∧ ‖w‖ ≤ ε⁻¹ ^ (vs.length - 1) * (2 * M) := by
  obtain ⟨W, hW, hwW⟩ := List.mem_flatten.1 hw
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hW
  obtain ⟨hK, p, hp, hwp⟩ := mem_rescaledCommutatorWord hwW
  obtain ⟨hp2, hcase⟩ := mem_scaledPairs _ ε _ c p hp
  have hcl := length_of_mem_choices_orthogonalSplitting hc
  obtain ⟨pq, hpq, hpq2⟩ := exists_mem_of_forall₂ (forall₂_of_mem_choices _ c hc) p.2 hp2
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hpq
  dsimp only at hpq2
  have hMv := hM v hv
  have hM0 : 0 ≤ M := (norm_nonneg v).trans hMv
  have hn2 : ‖p.2‖ ≤ 2 * M := by
    rcases hpq2 with h | h <;> rw [h]
    · have := norm_lineProjection_le a v
      linarith
    · have := norm_sub_lineProjection_le a v
      linarith
  have hw1 : |⟪w, a⟫_ℝ| = |p.1| * |⟪p.2, a⟫_ℝ| := by
    rcases hwp with rfl | rfl <;> simp [real_inner_smul_left, inner_neg_left, abs_mul]
  have hw2 : ‖w‖ = |p.1| * ‖p.2‖ := by
    rcases hwp with rfl | rfl <;> simp [norm_smul]
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε1
  have hpow1 : 1 ≤ ε⁻¹ ^ (vs.length - 1) := one_le_pow₀ hinv
  have ha0 := norm_nonneg a
  rcases hcase with ⟨hK2, hp1⟩ | ⟨hK2, hp1⟩
  · rw [hp1, abs_of_pos hε] at hw1 hw2
    refine ⟨?_, ?_⟩
    · rw [hw1]
      calc ε * |⟪p.2, a⟫_ℝ| ≤ ε * (‖p.2‖ * ‖a‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm p.2 a) hε.le
        _ ≤ ε * (2 * M * ‖a‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn2 ha0) hε.le
    · rw [hw2]
      calc ε * ‖p.2‖ ≤ 1 * (2 * M) := mul_le_mul hε1 hn2 (norm_nonneg _) zero_le_one
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow1 (by linarith)
  · have hp2v : p.2 = v - lineProjection a v := by
      rcases hpq2 with h | h
      · exact absurd (h ▸ lineProjection_mem a v) hK2
      · exact h
    have hpa : ⟪p.2, a⟫_ℝ = 0 := by
      rw [hp2v]
      exact inner_sub_lineProjection a v
    have hp1le : |p.1| ≤ ε⁻¹ ^ (vs.length - 1) := by
      rcases hp1 with h | h
      · rw [h, abs_of_pos (by positivity)]
        have := countIn_lt_length _ c hK
        exact pow_le_pow_right₀ hinv (by omega)
      · rw [h, abs_one]
        exact hpow1
    refine ⟨?_, ?_⟩
    · rw [hw1, hpa, abs_zero, mul_zero]
      positivity
    · rw [hw2]
      exact mul_le_mul hp1le hn2 (norm_nonneg _) (by positivity)

end Expansion

namespace Stratification

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)

noncomputable def horizontalInclusion : EuclideanSpace ℝ (Fin σ.horizontalRank) →ₗ[ℝ] 𝔤 :=
  (σ.layer 1).subtype ∘ₗ σ.horizontalEquiv.toLinearMap

theorem horizontalInclusion_apply (v : EuclideanSpace ℝ (Fin σ.horizontalRank)) :
    σ.horizontalInclusion v = (σ.horizontalEquiv v : 𝔤) := rfl

theorem horizontalInclusion_mem (v : EuclideanSpace ℝ (Fin σ.horizontalRank)) :
    σ.horizontalInclusion v ∈ σ.layer 1 :=
  (σ.horizontalEquiv v).property

theorem foldl_coordinateHorizontal_eq_groupProduct
    (l : List (EuclideanSpace ℝ (Fin σ.horizontalRank))) :
    l.foldl (fun x v => σ.coordinateMul x (σ.coordinateHorizontal v)) 0 =
      coordinateEquiv 𝔤 (σ.groupProduct (l.map σ.horizontalInclusion)) := by
  rw [σ.foldl_coordinateMul_coordinateHorizontal, map_zero]
  rfl

variable (h2 : 2 ≤ σ.step)
include h2

theorem exists_rightNormedBracket_ne_zero :
    ∃ l : List (EuclideanSpace ℝ (Fin σ.horizontalRank)),
      l.length = σ.step ∧ rightNormedBracket (l.map σ.horizontalInclusion) ≠ 0 := by
  by_contra hne
  push Not at hne
  apply σ.top_ne_bot
  refine eq_bot_iff.2 ((σ.layer_le_span_rightNormedBracket σ.step (by omega) le_rfl).trans ?_)
  rw [Submodule.span_le]
  rintro _ ⟨l, ⟨hl, hl1⟩, rfl⟩
  set l' := l.attach.map fun x => σ.horizontalEquiv.symm ⟨x.1, hl1 x.1 x.2⟩ with hl'
  have e : l'.map σ.horizontalInclusion = l := by
    rw [hl', List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val l]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, horizontalInclusion_apply, LinearEquiv.apply_symm_apply]
  have hlen : l'.length = σ.step := by rw [hl', List.length_map, List.length_attach, hl]
  have h0 := hne l' hlen
  rw [e] at h0
  rw [h0]
  exact (Submodule.mem_bot ℝ).2 rfl

omit [FiniteDimensional ℝ 𝔤] in
theorem groupProduct_rescaledCommutatorWord {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ι : V →ₗ[ℝ] 𝔤) (a : V) {ε : ℝ} (hε : ε ≠ 0) {c : List V} (hc : c.length = σ.step) :
    σ.groupProduct ((rescaledCommutatorWord (Submodule.span ℝ {a}) ε c).map ι) =
      rightNormedBracket (c.map ι) := by
  unfold rescaledCommutatorWord
  split_ifs with hK
  · rw [List.map_nil, groupProduct_nil,
      rightNormedBracket_map_eq_zero_of_mem_span ι c (by omega) hK]
  · push Not at hK
    have hlen : (((scaledPairs (Submodule.span ℝ {a}) ε (countIn (Submodule.span ℝ {a}) c)
        c).map fun p => p.1 • p.2).map ι).length = σ.step := by
      rw [List.length_map, List.length_map, length_scaledPairs, hc]
    rw [map_commutatorWord ι (fun x => map_neg ι x), σ.groupProduct_commutatorWord h2,
      σ.iteratedGroupCommutator_eq h2 hlen]
    generalize hsp : scaledPairs (Submodule.span ℝ {a}) ε (countIn (Submodule.span ℝ {a}) c) c
      = sp
    have hsnd : sp.map Prod.snd = c := by rw [← hsp, map_snd_scaledPairs]
    have hfst : (sp.map Prod.fst).prod = 1 := by
      rw [← hsp, prod_scaledPairs _ ε _ c hK, ← mul_pow, mul_inv_cancel₀ hε, one_pow]
    have e : (sp.map fun p => p.1 • p.2).map ι =
        (sp.map fun p => (p.1, ι p.2)).map fun p => p.1 • p.2 := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p _ => by simp only [Function.comp_apply, map_smul]
    have e1 : (sp.map fun p => (p.1, ι p.2)).map Prod.fst = sp.map Prod.fst := by
      rw [List.map_map]
      rfl
    have e2 : (sp.map fun p => (p.1, ι p.2)).map Prod.snd = c.map ι := by
      rw [← hsnd, List.map_map, List.map_map]
      rfl
    rw [e, rightNormedBracket_map_smul, e1, e2, hfst, one_smul]

omit [FiniteDimensional ℝ 𝔤] in
theorem groupProduct_commutatorExpansionWord {m : ℕ} (ι : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] 𝔤)
    (a : EuclideanSpace ℝ (Fin m)) {ε : ℝ} (hε : ε ≠ 0) {vs : List (EuclideanSpace ℝ (Fin m))}
    (hvs : vs.length = σ.step) :
    σ.groupProduct ((commutatorExpansionWord a ε vs).map ι) = rightNormedBracket (vs.map ι) := by
  have hlenc : ∀ c ∈ choices (orthogonalSplitting a vs), c.length = σ.step := fun c hc => by
    rw [length_of_mem_choices_orthogonalSplitting hc, hvs]
  have hmap : (commutatorExpansionWord a ε vs).map ι = ((choices (orthogonalSplitting a vs)).map
      fun c => (rescaledCommutatorWord (Submodule.span ℝ {a}) ε c).map ι).flatten := by
    rw [commutatorExpansionWord, List.map_flatten, List.map_map]
    rfl
  have hne : orthogonalSplitting a vs ≠ [] := by
    refine List.ne_nil_of_length_pos ?_
    rw [orthogonalSplitting, List.length_map, hvs]
    omega
  rw [hmap, σ.groupProduct_flatten_of_mem h2 _ ?_]
  · rw [List.map_map]
    have e : (choices (orthogonalSplitting a vs)).map (σ.groupProduct ∘
        fun c => (rescaledCommutatorWord (Submodule.span ℝ {a}) ε c).map ι) =
        (choices (orthogonalSplitting a vs)).map fun c => rightNormedBracket (c.map ι) :=
      List.map_congr_left fun c hc => σ.groupProduct_rescaledCommutatorWord h2 ι a hε (hlenc c hc)
    rw [e, ← rightNormedBracket_expand ι _ hne, orthogonalSplitting, List.map_map]
    congr 1
    exact List.map_congr_left fun v _ => by simp only [Function.comp_apply, add_sub_cancel]
  · intro W hW
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hW
    rw [σ.groupProduct_rescaledCommutatorWord h2 ι a hε (hlenc c hc)]
    have h := σ.rightNormedBracket_mem_lowerCentralPiece 1 (c.map ι) fun x _ =>
      σ.mem_lowerCentralPiece_of_le_one le_rfl x
    rwa [List.length_map, hlenc c hc, mul_one] at h

theorem exists_horizontalWords : ∃ z : CoordinateSpace 𝔤, z ≠ 0 ∧ ∃ C : ℝ,
    ∀ a : Fin σ.horizontalRank → ℝ, (∀ i, |a i| ≤ 1) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ l : List (EuclideanSpace ℝ (Fin σ.horizontalRank)),
        l.foldl (fun x v => σ.coordinateMul x (σ.coordinateHorizontal v)) 0 = z ∧ l.sum = 0 ∧
        (l.map fun w => |∑ i, w i * a i|).sum ≤ C * ε ∧
        (l.map fun w => ‖w‖).sum ≤ C * ε⁻¹ ^ (σ.step - 1) := by
  obtain ⟨vs, hvs, hne⟩ := σ.exists_rightNormedBracket_ne_zero h2
  set M : ℝ := (vs.map fun v => ‖v‖).sum with hMdef
  have hMv : ∀ v ∈ vs, ‖v‖ ≤ M := fun v hv =>
    List.single_le_sum (fun x hx => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
      exact norm_nonneg w) _ (List.mem_map_of_mem hv)
  have hM0 : 0 ≤ M := List.sum_nonneg fun x hx => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
    exact norm_nonneg w
  refine ⟨coordinateEquiv 𝔤 (rightNormedBracket (vs.map σ.horizontalInclusion)), fun h => hne
    ((coordinateEquiv 𝔤).injective (h.trans (map_zero _).symm)),
    2 ^ σ.step * (4 ^ σ.step * (2 * M * (σ.horizontalRank + 1))), ?_⟩
  intro a ha ε hε hε1
  set a' : EuclideanSpace ℝ (Fin σ.horizontalRank) := WithLp.toLp 2 a with ha'
  have hsum : ∀ w : EuclideanSpace ℝ (Fin σ.horizontalRank), ∑ i, w i * a i = ⟪w, a'⟫_ℝ :=
    fun w => by rw [← sum_mul_eq_inner]
  have hn0 : (0 : ℝ) ≤ σ.horizontalRank := Nat.cast_nonneg _
  have hna : ‖a'‖ ≤ σ.horizontalRank + 1 := by
    have hsq : ‖a'‖ ^ 2 ≤ σ.horizontalRank := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i, ‖a' i‖ ^ 2 ≤ ∑ _i : Fin σ.horizontalRank, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => by
              rw [ha', PiLp.toLp_apply, Real.norm_eq_abs]
              exact pow_le_one₀ (abs_nonneg _) (ha i)
        _ = σ.horizontalRank := by simp
    nlinarith [norm_nonneg a']
  have hlen : (choices (orthogonalSplitting a' vs)).length = 2 ^ σ.step := by
    rw [length_choices, orthogonalSplitting, List.length_map, hvs]
  have hwl : ∀ c ∈ choices (orthogonalSplitting a' vs),
      (rescaledCommutatorWord (Submodule.span ℝ {a'}) ε c).length ≤ 4 ^ σ.step := fun c hc => by
    have h := length_rescaledCommutatorWord_le (Submodule.span ℝ {a'}) ε c
    rwa [length_of_mem_choices_orthogonalSplitting hc, hvs] at h
  have hmem : ∀ c ∈ choices (orthogonalSplitting a' vs),
      ∀ w ∈ rescaledCommutatorWord (Submodule.span ℝ {a'}) ε c,
        w ∈ commutatorExpansionWord a' ε vs := fun c hc w hw =>
    List.mem_flatten.2 ⟨_, List.mem_map_of_mem hc, hw⟩
  have hb : 0 ≤ 2 * M * (σ.horizontalRank + 1) := by positivity
  refine ⟨commutatorExpansionWord a' ε vs, ?_, sum_commutatorExpansionWord a' ε (by omega), ?_, ?_⟩
  · rw [σ.foldl_coordinateHorizontal_eq_groupProduct,
      σ.groupProduct_commutatorExpansionWord h2 _ a' hε.ne' hvs]
  · have h := sum_map_flatten_le
      (fun w : EuclideanSpace ℝ (Fin σ.horizontalRank) => |∑ i, w i * a i|)
      (rescaledCommutatorWord (Submodule.span ℝ {a'}) ε) (choices (orthogonalSplitting a' vs))
      (b := ε * (2 * M * (σ.horizontalRank + 1))) (mul_nonneg hε.le hb) hwl
      fun c hc w hw => by
        show |∑ i, w i * a i| ≤ _
        rw [hsum]
        refine (letter_bound_commutatorExpansionWord hε hε1 hMv (hmem c hc w hw)).1.trans
          (mul_le_mul_of_nonneg_left ?_ hε.le)
        exact mul_le_mul_of_nonneg_left hna (by linarith)
    rw [hlen] at h
    refine (le_of_eq_of_le rfl h).trans (le_of_eq ?_)
    push_cast
    ring
  · have h := sum_map_flatten_le (fun w : EuclideanSpace ℝ (Fin σ.horizontalRank) => ‖w‖)
      (rescaledCommutatorWord (Submodule.span ℝ {a'}) ε) (choices (orthogonalSplitting a' vs))
      (b := ε⁻¹ ^ (σ.step - 1) * (2 * M * (σ.horizontalRank + 1)))
      (mul_nonneg (by positivity) hb) hwl fun c hc w hw => by
        show ‖w‖ ≤ _
        refine (letter_bound_commutatorExpansionWord hε hε1 hMv (hmem c hc w hw)).2.trans ?_
        rw [hvs]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith
    rw [hlen] at h
    refine (le_of_eq_of_le rfl h).trans (le_of_eq ?_)
    push_cast
    ring

end Stratification

end B0206.Base
