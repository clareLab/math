module

public import B0184.FourCycle.Limit

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

def Meets (P : Table A B) (v w : A ⊕ B) : Prop := ∃ z, 0 < P z ∧ InVertex z v ∧ InVertex z w

theorem prob_eq_zero_of {Ω : Type} [Fintype Ω] {ν : Ω → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {s : Ω → Prop} (h : ∀ i, 0 < ν i → ¬ s i) : prob ν s = 0 := by
  rw [prob_eq_sum_ite]
  refine sum_eq_zero fun i _ => ?_
  rcases (hν i).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
  · simp only [h i h0, ↓reduceIte, mul_zero]

theorem not_of_prob_eq_zero {Ω : Type} [Fintype Ω] {ν : Ω → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {s : Ω → Prop} (h : prob ν s = 0) {t : Ω} (ht : 0 < ν t) : ¬ s t := by
  intro hs
  rw [prob_eq_sum_ite] at h
  have h1 := (sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hν i) (by split_ifs <;> norm_num)).mp h t (mem_univ t)
  simp only [hs, ↓reduceIte, mul_one] at h1
  linarith

theorem prob_nonneg {Ω : Type} [Fintype Ω] {ν : Ω → ℝ} (hν : ∀ i, 0 ≤ ν i) (s : Ω → Prop) :
    0 ≤ prob ν s :=
  sum_nonneg fun i _ => hν i

theorem star_of_column (hP : IsLaw P) {y : B} (h : ∀ z, 0 < P z → z.2 = y) :
    StarCriterion P := by
  obtain ⟨z, hz⟩ := exists_pos_of_isLaw hP
  have hu : prob P (fun w => w.2 ≠ y) = 0 := prob_eq_zero_of hP.1 fun w hw hne => hne (h w hw)
  have hv : prob P (fun w => w.1 ≠ z.1) ≤ 1 := by
    rw [← hP.2]
    exact sum_le_univ_sum_of_nonneg hP.1
  refine ⟨z.1, y, ?_, fun w hw => Or.inr (h w hw), ?_⟩
  · rw [← h z hz]
    exact hz
  · rw [hu, Real.sqrt_zero, zero_add]
    exact Real.sqrt_le_one.mpr hv

theorem star_of_row (hP : IsLaw P) {x : A} (h : ∀ z, 0 < P z → z.1 = x) :
    StarCriterion P := by
  obtain ⟨z, hz⟩ := exists_pos_of_isLaw hP
  have hv : prob P (fun w => w.1 ≠ x) = 0 := prob_eq_zero_of hP.1 fun w hw hne => hne (h w hw)
  have hu : prob P (fun w => w.2 ≠ z.2) ≤ 1 := by
    rw [← hP.2]
    exact sum_le_univ_sum_of_nonneg hP.1
  refine ⟨x, z.2, ?_, fun w hw => Or.inl (h w hw), ?_⟩
  · rw [← h z hz]
    exact hz
  · rw [hv, Real.sqrt_zero, add_zero]
    exact Real.sqrt_le_one.mpr hu

omit [Fintype A] [Fintype B] in
theorem meets_row_row {x x' : A} (h : Meets P (.inl x) (.inl x')) : x = x' := by
  obtain ⟨z, -, h1, h2⟩ := h
  exact h1.symm.trans h2

omit [Fintype A] [Fintype B] in
theorem meets_col_col {y y' : B} (h : Meets P (.inr y) (.inr y')) : y = y' := by
  obtain ⟨z, -, h1, h2⟩ := h
  exact h1.symm.trans h2

omit [Fintype A] [Fintype B] in
theorem meets_row_col {x : A} {y : B} (h : Meets P (.inl x) (.inr y)) : 0 < P (x, y) := by
  obtain ⟨z, hz, h1, h2⟩ := h
  have e : z = (x, y) := Prod.ext h1 h2
  rw [← e]
  exact hz

theorem column_of_two_rows (hP : IsLaw P) (hc : NoFourCycle P) {R R' : A ⊕ B → Prop}
    (hm : ∀ v w, R v → R' w → Meets P v w)
    (hcov : ∀ z, 0 < P z → ∃ w, R' w ∧ InVertex z w)
    {x₁ x₂ : A} (hx : x₁ ≠ x₂) (h₁ : R (.inl x₁)) (h₂ : R (.inl x₂)) :
    ∃ y, ∀ z, 0 < P z → z.2 = y := by
  have hcol : ∀ w, R' w → ∃ y, w = .inr y ∧ 0 < P (x₁, y) ∧ 0 < P (x₂, y) := by
    intro w hw
    cases w with
    | inl x =>
      exact absurd ((meets_row_row (hm _ _ h₁ hw)).trans
        (meets_row_row (hm _ _ h₂ hw)).symm) hx
    | inr y => exact ⟨y, rfl, meets_row_col (hm _ _ h₁ hw), meets_row_col (hm _ _ h₂ hw)⟩
  obtain ⟨z₀, hz₀⟩ := exists_pos_of_isLaw hP
  obtain ⟨w₀, hw₀, -⟩ := hcov z₀ hz₀
  obtain ⟨y₀, rfl, hy₁, hy₂⟩ := hcol w₀ hw₀
  refine ⟨y₀, fun z hz => ?_⟩
  obtain ⟨w, hw, hzw⟩ := hcov z hz
  obtain ⟨y, rfl, hy₃, hy₄⟩ := hcol w hw
  by_contra hne
  have hyy : y ≠ y₀ := fun e => hne (e ▸ hzw)
  exact hc x₁ x₂ y y₀ hx hyy ⟨hy₃, hy₁, hy₄, hy₂⟩

theorem row_of_two_columns (hP : IsLaw P) (hc : NoFourCycle P) {R R' : A ⊕ B → Prop}
    (hm : ∀ v w, R v → R' w → Meets P v w)
    (hcov : ∀ z, 0 < P z → ∃ w, R' w ∧ InVertex z w)
    {y₁ y₂ : B} (hy : y₁ ≠ y₂) (h₁ : R (.inr y₁)) (h₂ : R (.inr y₂)) :
    ∃ x, ∀ z, 0 < P z → z.1 = x := by
  have hrow : ∀ w, R' w → ∃ x, w = .inl x ∧ 0 < P (x, y₁) ∧ 0 < P (x, y₂) := by
    intro w hw
    cases w with
    | inl x =>
      obtain ⟨z, hz, h1, h2⟩ := hm _ _ h₁ hw
      obtain ⟨z', hz', h1', h2'⟩ := hm _ _ h₂ hw
      refine ⟨x, rfl, ?_, ?_⟩
      · have e : z = (x, y₁) := Prod.ext h2 h1
        rw [← e]
        exact hz
      · have e : z' = (x, y₂) := Prod.ext h2' h1'
        rw [← e]
        exact hz'
    | inr y =>
      exact absurd ((meets_col_col (hm _ _ h₁ hw)).trans
        (meets_col_col (hm _ _ h₂ hw)).symm) hy
  obtain ⟨z₀, hz₀⟩ := exists_pos_of_isLaw hP
  obtain ⟨w₀, hw₀, -⟩ := hcov z₀ hz₀
  obtain ⟨x₀, rfl, hx₁, hx₂⟩ := hrow w₀ hw₀
  refine ⟨x₀, fun z hz => ?_⟩
  obtain ⟨w, hw, hzw⟩ := hcov z hz
  obtain ⟨x, rfl, hx₃, hx₄⟩ := hrow w hw
  by_contra hne
  have hxx : x ≠ x₀ := fun e => hne (e ▸ hzw)
  exact hc x x₀ y₁ y₂ hxx hy ⟨hx₃, hx₄, hx₁, hx₂⟩

theorem sqrt_add_sqrt_le {u v r s : ℝ} (hu : u ≤ r * s) (hv : v ≤ (1 - r) * (1 - s))
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) : √u + √v ≤ 1 := by
  have h1 : √u ≤ (r + s) / 2 := by
    calc √u ≤ √(((r + s) / 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (r - s)])
      _ = (r + s) / 2 := Real.sqrt_sq (by linarith)
  have h2 : √v ≤ ((1 - r) + (1 - s)) / 2 := by
    calc √v ≤ √((((1 - r) + (1 - s)) / 2) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (r - s)])
      _ = ((1 - r) + (1 - s)) / 2 := Real.sqrt_sq (by linarith)
  linarith

theorem prob_le_prob_of_support {Ω : Type} [Fintype Ω] {ν : Ω → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {s s' : Ω → Prop} (h : ∀ i, 0 < ν i → s i → s' i) : prob ν s ≤ prob ν s' := by
  rw [prob_eq_sum_ite, prob_eq_sum_ite]
  refine sum_le_sum fun i _ => ?_
  rcases (hν i).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  by_cases hs : s i
  · simp only [hs, h i h0 hs, ↓reduceIte, le_refl]
  · simp only [hs, ↓reduceIte, mul_zero]
    split_ifs <;> linarith

theorem cover_cases (hP : IsLaw P) {R : A ⊕ B → Prop}
    (hcov : ∀ z, 0 < P z → ∃ v, R v ∧ InVertex z v)
    (hrow : ∀ x x', R (.inl x) → R (.inl x') → x = x')
    (hcol : ∀ y y', R (.inr y) → R (.inr y') → y = y') :
    (∃ y, ∀ z, 0 < P z → z.2 = y) ∨ (∃ x, ∀ z, 0 < P z → z.1 = x) ∨
      (∃ x y, R (.inl x) ∧ R (.inr y)) := by
  by_cases hr : ∃ x, R (.inl x)
  · obtain ⟨x, hx⟩ := hr
    by_cases hc : ∃ y, R (.inr y)
    · obtain ⟨y, hy⟩ := hc
      exact Or.inr (Or.inr ⟨x, y, hx, hy⟩)
    · refine Or.inr (Or.inl ⟨x, fun z hz => ?_⟩)
      obtain ⟨v, hv, hzv⟩ := hcov z hz
      cases v with
      | inl x' => exact (show z.1 = x' from hzv).trans (hrow x' x hv hx)
      | inr y => exact absurd ⟨y, hv⟩ hc
  · obtain ⟨z₀, hz₀⟩ := exists_pos_of_isLaw hP
    obtain ⟨v₀, hv₀, -⟩ := hcov z₀ hz₀
    cases v₀ with
    | inl x => exact absurd ⟨x, hv₀⟩ hr
    | inr y₀ =>
      refine Or.inl ⟨y₀, fun z hz => ?_⟩
      obtain ⟨v, hv, hzv⟩ := hcov z hz
      cases v with
      | inl x => exact absurd ⟨x, hv⟩ hr
      | inr y => exact (show z.2 = y from hzv).trans (hcol y y₀ hv hv₀)

def firstVertex (ν : VertexTriple A B → ℝ) : A ⊕ B → ℝ := law ν fun t => t.2.1

def secondVertex (ν : VertexTriple A B → ℝ) : A ⊕ B → ℝ := law ν fun t => t.2.2

theorem star_of_vertexLaw [Nonempty B] (hP : IsLaw P) (hc : NoFourCycle P)
    {ν : VertexTriple A B → ℝ} (hν : ν ∈ vertexLaws P) (h0 : vertexDefect ν = 0) :
    StarCriterion P := by
  obtain ⟨hl, hm⟩ := hν
  have e1 := prob_nonneg hl.1 (fun t : VertexTriple A B => ¬ InVertex t.1 t.2.1)
  have e2 := prob_nonneg hl.1 (fun t : VertexTriple A B => ¬ InVertex t.1 t.2.2)
  have e3 := sum_nonneg (s := (univ : Finset ((A ⊕ B) × (A ⊕ B)))) fun w _ =>
    abs_nonneg (law ν Prod.snd w - firstVertex ν w.1 * secondVertex ν w.2)
  unfold vertexDefect at h0
  have z1 : prob ν (fun t : VertexTriple A B => ¬ InVertex t.1 t.2.1) = 0 := by
    unfold firstVertex secondVertex at e3
    linarith
  have z2 : prob ν (fun t : VertexTriple A B => ¬ InVertex t.1 t.2.2) = 0 := by
    unfold firstVertex secondVertex at e3
    linarith
  have z3 : ∑ w : (A ⊕ B) × (A ⊕ B),
      |law ν Prod.snd w - firstVertex ν w.1 * secondVertex ν w.2| = 0 := by
    unfold firstVertex secondVertex
    unfold firstVertex secondVertex at e3
    linarith
  have hin1 : ∀ t, 0 < ν t → InVertex t.1 t.2.1 := fun t ht => by
    by_contra hn
    exact not_of_prob_eq_zero hl.1 z1 ht hn
  have hin2 : ∀ t, 0 < ν t → InVertex t.1 t.2.2 := fun t ht => by
    by_contra hn
    exact not_of_prob_eq_zero hl.1 z2 ht hn
  have hprod : ∀ w : (A ⊕ B) × (A ⊕ B),
      law ν Prod.snd w = firstVertex ν w.1 * secondVertex ν w.2 := by
    intro w
    have := (sum_eq_zero_iff_of_nonneg fun w _ => abs_nonneg _).mp z3 w (mem_univ w)
    exact sub_eq_zero.mp (abs_eq_zero.mp this)
  have ha : IsLaw (firstVertex ν) := isLaw_law hl _
  have hb : IsLaw (secondVertex ν) := isLaw_law hl _
  have hmeet : ∀ v w, 0 < firstVertex ν v → 0 < secondVertex ν w → Meets P v w := by
    intro v w hv hw
    have hpos : 0 < law ν Prod.snd (v, w) := by rw [hprod]; exact mul_pos hv hw
    obtain ⟨t, ht, htw⟩ := mem_supportImage.mp ((mem_supportImage_iff hl.1).mpr hpos)
    refine ⟨t.1, ?_, ?_, ?_⟩
    · rw [← hm]
      exact law_pos hl.1 Prod.fst ht
    · have := hin1 t ht
      rw [show t.2.1 = v from congrArg Prod.fst htw] at this
      exact this
    · have := hin2 t ht
      rw [show t.2.2 = w from congrArg Prod.snd htw] at this
      exact this
  have hmeet' : ∀ v w, 0 < secondVertex ν v → 0 < firstVertex ν w → Meets P v w := by
    intro v w hv hw
    obtain ⟨z, hz, h1, h2⟩ := hmeet w v hw hv
    exact ⟨z, hz, h2, h1⟩
  have hcovA : ∀ z, 0 < P z → ∃ v, 0 < firstVertex ν v ∧ InVertex z v := by
    intro z hz
    rw [← hm] at hz
    obtain ⟨t, ht, rfl⟩ := mem_supportImage.mp ((mem_supportImage_iff hl.1).mpr hz)
    exact ⟨t.2.1, law_pos hl.1 (fun t : VertexTriple A B => t.2.1) ht, hin1 t ht⟩
  have hcovB : ∀ z, 0 < P z → ∃ v, 0 < secondVertex ν v ∧ InVertex z v := by
    intro z hz
    rw [← hm] at hz
    obtain ⟨t, ht, rfl⟩ := mem_supportImage.mp ((mem_supportImage_iff hl.1).mpr hz)
    exact ⟨t.2.2, law_pos hl.1 (fun t : VertexTriple A B => t.2.2) ht, hin2 t ht⟩
  by_cases r1 : ∃ x₁ x₂, x₁ ≠ x₂ ∧ 0 < firstVertex ν (.inl x₁) ∧ 0 < firstVertex ν (.inl x₂)
  · obtain ⟨x₁, x₂, hx, h₁, h₂⟩ := r1
    obtain ⟨y, hy⟩ := column_of_two_rows hP hc hmeet hcovB hx h₁ h₂
    exact star_of_column hP hy
  by_cases c1 : ∃ y₁ y₂, y₁ ≠ y₂ ∧ 0 < firstVertex ν (.inr y₁) ∧ 0 < firstVertex ν (.inr y₂)
  · obtain ⟨y₁, y₂, hy, h₁, h₂⟩ := c1
    obtain ⟨x, hx⟩ := row_of_two_columns hP hc hmeet hcovB hy h₁ h₂
    exact star_of_row hP hx
  by_cases r2 : ∃ x₁ x₂, x₁ ≠ x₂ ∧ 0 < secondVertex ν (.inl x₁) ∧
      0 < secondVertex ν (.inl x₂)
  · obtain ⟨x₁, x₂, hx, h₁, h₂⟩ := r2
    obtain ⟨y, hy⟩ := column_of_two_rows hP hc hmeet' hcovA hx h₁ h₂
    exact star_of_column hP hy
  by_cases c2 : ∃ y₁ y₂, y₁ ≠ y₂ ∧ 0 < secondVertex ν (.inr y₁) ∧
      0 < secondVertex ν (.inr y₂)
  · obtain ⟨y₁, y₂, hy, h₁, h₂⟩ := c2
    obtain ⟨x, hx⟩ := row_of_two_columns hP hc hmeet' hcovA hy h₁ h₂
    exact star_of_row hP hx
  simp only [not_exists, not_and] at r1 c1 r2 c2
  have uA : ∀ x x', 0 < firstVertex ν (.inl x) → 0 < firstVertex ν (.inl x') → x = x' :=
    fun x x' h h' => by
      by_contra hne
      exact r1 x x' hne h h'
  have vA : ∀ y y', 0 < firstVertex ν (.inr y) → 0 < firstVertex ν (.inr y') → y = y' :=
    fun y y' h h' => by
      by_contra hne
      exact c1 y y' hne h h'
  have uB : ∀ x x', 0 < secondVertex ν (.inl x) → 0 < secondVertex ν (.inl x') → x = x' :=
    fun x x' h h' => by
      by_contra hne
      exact r2 x x' hne h h'
  have vB : ∀ y y', 0 < secondVertex ν (.inr y) → 0 < secondVertex ν (.inr y') → y = y' :=
    fun y y' h h' => by
      by_contra hne
      exact c2 y y' hne h h'
  rcases cover_cases hP hcovA uA vA with ⟨y, hy⟩ | ⟨x, hx⟩ | ⟨x₁, y₁, hx₁, hy₁⟩
  · exact star_of_column hP hy
  · exact star_of_row hP hx
  rcases cover_cases hP hcovB uB vB with ⟨y, hy⟩ | ⟨x, hx⟩ | ⟨x₂, y₂, hx₂, hy₂⟩
  · exact star_of_column hP hy
  · exact star_of_row hP hx
  have ex : x₁ = x₂ := meets_row_row (hmeet _ _ hx₁ hx₂)
  have ey : y₁ = y₂ := meets_col_col (hmeet _ _ hy₁ hy₂)
  subst ex ey
  have hcell : 0 < P (x₁, y₁) := meets_row_col (hmeet _ _ hx₁ hy₂)
  have hPfun : law ν Prod.fst = P := funext hm
  have sA : ∀ t, 0 < ν t → (t.1.2 ≠ y₁ → t.2.1 = .inl x₁) ∧ (t.1.1 ≠ x₁ → t.2.1 = .inr y₁) := by
    intro t ht
    have hin := hin1 t ht
    have hpos : 0 < firstVertex ν t.2.1 := law_pos hl.1 (fun t : VertexTriple A B => t.2.1) ht
    rcases ht2 : t.2.1 with x | y
    · rw [ht2] at hin hpos
      exact ⟨fun _ => by rw [uA x x₁ hpos hx₁],
        fun hne => absurd ((show t.1.1 = x from hin).trans (uA x x₁ hpos hx₁)) hne⟩
    · rw [ht2] at hin hpos
      exact ⟨fun hne => absurd ((show t.1.2 = y from hin).trans (vA y y₁ hpos hy₁)) hne,
        fun _ => by rw [vA y y₁ hpos hy₁]⟩
  have sB : ∀ t, 0 < ν t → (t.1.2 ≠ y₁ → t.2.2 = .inl x₁) ∧ (t.1.1 ≠ x₁ → t.2.2 = .inr y₁) := by
    intro t ht
    have hin := hin2 t ht
    have hpos : 0 < secondVertex ν t.2.2 := law_pos hl.1 (fun t : VertexTriple A B => t.2.2) ht
    rcases ht2 : t.2.2 with x | y
    · rw [ht2] at hin hpos
      exact ⟨fun _ => by rw [uB x x₁ hpos hx₂],
        fun hne => absurd ((show t.1.1 = x from hin).trans (uB x x₁ hpos hx₂)) hne⟩
    · rw [ht2] at hin hpos
      exact ⟨fun hne => absurd ((show t.1.2 = y from hin).trans (vB y y₁ hpos hy₂)) hne,
        fun _ => by rw [vB y y₁ hpos hy₂]⟩
  have hu : prob P (fun w => w.2 ≠ y₁) ≤ law ν Prod.snd (.inl x₁, .inl x₁) := by
    rw [← hPfun, prob_law hl]
    exact prob_le_prob_of_support hl.1 fun t ht hne =>
      Prod.ext ((sA t ht).1 hne) ((sB t ht).1 hne)
  have hv : prob P (fun w => w.1 ≠ x₁) ≤ law ν Prod.snd (.inr y₁, .inr y₁) := by
    rw [← hPfun, prob_law hl]
    exact prob_le_prob_of_support hl.1 fun t ht hne =>
      Prod.ext ((sA t ht).2 hne) ((sB t ht).2 hne)
  rw [hprod] at hu hv
  have hpair : ∀ p : A ⊕ B → ℝ, IsLaw p → p (.inl x₁) + p (.inr y₁) ≤ 1 := by
    intro p hp
    rw [← hp.2, ← sum_pair (show (Sum.inl x₁ : A ⊕ B) ≠ .inr y₁ from Sum.inl_ne_inr)]
    exact sum_le_univ_sum_of_nonneg hp.1
  have pa := hpair _ ha
  have pb := hpair _ hb
  have a0 := ha.1 (.inl x₁)
  have a1 := ha.1 (.inr y₁)
  have b0 := hb.1 (.inl x₁)
  have b1 := hb.1 (.inr y₁)
  refine ⟨x₁, y₁, hcell, fun z hz => ?_, ?_⟩
  · obtain ⟨v, hv', hzv⟩ := hcovA z hz
    cases v with
    | inl x => exact Or.inl ((show z.1 = x from hzv).trans (uA x x₁ hv' hx₁))
    | inr y => exact Or.inr ((show z.2 = y from hzv).trans (vA y y₁ hv' hy₁))
  · refine sqrt_add_sqrt_le hu (hv.trans ?_) a0 (by linarith) b0 (by linarith)
    exact mul_le_mul (by linarith) (by linarith) b1 (by linarith)

end B0184
