module

public import B0189.TracialRank.Basic

@[expose] public section

noncomputable section

namespace B0189

open Statements
open scoped ComplexOrder

def relationTracialValues {ι : Type} (R : ι → ι → Prop) : Set ℝ :=
  {c | 0 < c ∧ ∃ (A : Type) (_ : CStarAlgebra A) (τ : TracialState A) (P : ι → A),
    (∀ v, IsStarProjection (P v) ∧ τ.toLinearMap (P v) = ((c⁻¹ : ℝ) : ℂ)) ∧
    ∀ v w, ¬ R v w → P v * P w = 0}

theorem tracialValues_eq_relationTracialValues (G : Graph) :
    tracialValues G = relationTracialValues G.rel := rfl

theorem relationTracialValues_congr {ι κ : Type} (e : ι ≃ κ) {R : ι → ι → Prop}
    {R' : κ → κ → Prop} (h : ∀ a b, R' (e a) (e b) ↔ R a b) :
    relationTracialValues R' = relationTracialValues R := by
  ext c
  constructor
  · rintro ⟨hc, A, _, τ, P, hP, hR⟩
    exact ⟨hc, A, inferInstance, τ, fun v => P (e v), fun v => hP (e v),
      fun v w hvw => hR _ _ fun h' => hvw ((h v w).1 h')⟩
  · rintro ⟨hc, A, _, τ, P, hP, hR⟩
    refine ⟨hc, A, inferInstance, τ, fun v => P (e.symm v), fun v => hP (e.symm v),
      fun v w hvw => hR _ _ fun h' => hvw ?_⟩
    have := (h (e.symm v) (e.symm w)).2 h'
    rwa [e.apply_symm_apply, e.apply_symm_apply] at this

theorem relationTracialValues_ofRelation {ι : Type} [Fintype ι] (R : ι → ι → Prop)
    (hr : ∀ i, R i i) (hs : ∀ i j, R i j → R j i) :
    relationTracialValues (ofRelation R hr hs).rel = relationTracialValues R :=
  relationTracialValues_congr (Fintype.equivFin ι) fun a b => by
    change R ((Fintype.equivFin ι).symm ((Fintype.equivFin ι) a))
      ((Fintype.equivFin ι).symm ((Fintype.equivFin ι) b)) ↔ R a b
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem tracialValues_disjointUnion (G H : Graph) :
    tracialValues (disjointUnion G H) = relationTracialValues (sumRel G H) :=
  relationTracialValues_ofRelation _ _ _

theorem tracialValues_strongProduct (G H : Graph) :
    tracialValues (strongProduct G H) =
      relationTracialValues (fun x y : Fin G.n × Fin H.n => G.rel x.1 y.1 ∧ H.rel x.2 y.2) :=
  relationTracialValues_ofRelation _ _ _

section States

variable {A : Type} [CStarAlgebra A]

theorem Statements.TracialState.apply_eq_re (τ : TracialState A) {p : A}
    (hp : IsStarProjection p) : τ.toLinearMap p = ((τ.toLinearMap p).re : ℂ) := by
  have h := Complex.le_def.1 (τ.nonneg p)
  rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at h
  exact Complex.ext rfl (by simpa using h.2.symm)

theorem Statements.TracialState.re_nonneg (τ : TracialState A) {p : A}
    (hp : IsStarProjection p) : 0 ≤ (τ.toLinearMap p).re := by
  have h := Complex.le_def.1 (τ.nonneg p)
  rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at h
  simpa using h.1

theorem Statements.TracialState.re_le_one (τ : TracialState A) {p : A}
    (hp : IsStarProjection p) :
    (τ.toLinearMap p).re ≤ 1 := by
  have h := τ.re_nonneg hp.one_sub
  rw [map_sub, τ.map_one, Complex.sub_re, Complex.one_re] at h
  linarith

def prodTracialState {B : Type} [CStarAlgebra B] (τ : TracialState A) (σ : TracialState B)
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : TracialState (A × B) where
  toLinearMap := (θ : ℂ) • (τ.toLinearMap ∘ₗ LinearMap.fst ℂ A B) +
    ((1 - θ : ℝ) : ℂ) • (σ.toLinearMap ∘ₗ LinearMap.snd ℂ A B)
  map_one := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, Prod.fst_one, Prod.snd_one, τ.map_one,
      σ.map_one, smul_eq_mul, mul_one]
    push_cast
    ring
  nonneg a := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, Prod.fst_mul, Prod.snd_mul, Prod.fst_star,
      Prod.snd_star, smul_eq_mul]
    exact add_nonneg (mul_nonneg (Complex.zero_le_real.2 h0) (τ.nonneg _))
      (mul_nonneg (Complex.zero_le_real.2 (by linarith)) (σ.nonneg _))
  map_mul_comm a b := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, Prod.fst_mul, Prod.snd_mul, smul_eq_mul,
      τ.map_mul_comm a.1, σ.map_mul_comm a.2]

theorem prodTracialState_apply {B : Type} [CStarAlgebra B] (τ : TracialState A)
    (σ : TracialState B) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (a : A × B) :
    (prodTracialState τ σ θ h0 h1).toLinearMap a =
      (θ : ℂ) * τ.toLinearMap a.1 + ((1 - θ : ℝ) : ℂ) * σ.toLinearMap a.2 := rfl

theorem isStarProjection_prod {B : Type} [CStarAlgebra B] {p : A} {q : B}
    (hp : IsStarProjection p) (hq : IsStarProjection q) : IsStarProjection (p, q) :=
  ⟨Prod.ext hp.isIdempotentElem.eq hq.isIdempotentElem.eq,
    Prod.ext hp.isSelfAdjoint.star_eq hq.isSelfAdjoint.star_eq⟩

end States

section Relaxation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → ι → Prop}

omit [Fintype ι] in
theorem exists_tracialState_eq_on {A : Type} [CStarAlgebra A] (τ : TracialState A) (P : ι → A)
    (hP : ∀ v, IsStarProjection (P v)) (hR : ∀ v w, ¬ R v w → P v * P w = 0) {t : ℝ}
    (ht : 0 < t) (hle : ∀ v, t ≤ (τ.toLinearMap (P v)).re) (s : Finset ι) :
    ∃ (B : Type) (_ : CStarAlgebra B) (σ : TracialState B) (Q : ι → B),
      (∀ v, IsStarProjection (Q v)) ∧ (∀ v w, ¬ R v w → Q v * Q w = 0) ∧
      (∀ v, t ≤ (σ.toLinearMap (Q v)).re) ∧ ∀ v ∈ s, σ.toLinearMap (Q v) = (t : ℂ) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨A, inferInstance, τ, P, hP, hR, hle, fun v hv => absurd hv (by simp)⟩
  | insert u s hu ih =>
    obtain ⟨B, _, σ, Q, hQ, hQR, hQle, hQs⟩ := ih
    set x := (σ.toLinearMap (Q u)).re with hx
    have hx0 : 0 < x := lt_of_lt_of_le ht (hQle u)
    have h0 : 0 ≤ t / x := (div_pos ht hx0).le
    have h1 : t / x ≤ 1 := (div_le_one hx0).2 (hQle u)
    have hre : ∀ v, σ.toLinearMap (Q v) = ((σ.toLinearMap (Q v)).re : ℂ) :=
      fun v => σ.apply_eq_re (hQ v)
    let Q' : ι → B × B := fun v => (Q v, if v = u then 0 else Q v)
    have htr : ∀ v, (prodTracialState σ σ (t / x) h0 h1).toLinearMap (Q' v) =
        if v = u then (t : ℂ) else σ.toLinearMap (Q v) := by
      intro v
      rw [prodTracialState_apply]
      by_cases hv : v = u
      · subst hv
        simp only [Q', ↓reduceIte, map_zero, mul_zero, add_zero]
        rw [hre v, ← Complex.ofReal_mul, ← hx, div_mul_cancel₀ t hx0.ne']
      · simp only [Q', hv, ↓reduceIte]
        rw [← add_mul, ← Complex.ofReal_add]
        simp
    refine ⟨B × B, inferInstance, prodTracialState σ σ (t / x) h0 h1, Q', fun v => ?_,
      fun v w h => ?_, fun v => ?_, fun v hv => ?_⟩
    · by_cases hv : v = u
      · simp only [Q', hv, ↓reduceIte]
        exact isStarProjection_prod (hQ u) (IsStarProjection.zero _)
      · simp only [Q', hv, ↓reduceIte]
        exact isStarProjection_prod (hQ v) (hQ v)
    · have hz := hQR v w h
      refine Prod.ext hz ?_
      change (if v = u then 0 else Q v) * (if w = u then 0 else Q w) = 0
      split_ifs <;> simp [hz]
    · rw [htr]
      split_ifs
      · simp
      · exact hQle v
    · rw [htr]
      rcases Finset.mem_insert.1 hv with h | h
      · simp [h]
      · have hvu : v ≠ u := fun e => hu (e ▸ h)
        simp [hvu, hQs v h]

theorem inv_mem_relationTracialValues {A : Type} [CStarAlgebra A] (τ : TracialState A)
    (P : ι → A) (hP : ∀ v, IsStarProjection (P v)) (hR : ∀ v w, ¬ R v w → P v * P w = 0)
    {t : ℝ} (ht : 0 < t) (hle : ∀ v, t ≤ (τ.toLinearMap (P v)).re) :
    t⁻¹ ∈ relationTracialValues R := by
  obtain ⟨B, _, σ, Q, hQ, hQR, -, hQs⟩ :=
    exists_tracialState_eq_on τ P hP hR ht hle Finset.univ
  exact ⟨inv_pos.2 ht, B, inferInstance, σ, Q,
    fun v => ⟨hQ v, by rw [inv_inv, hQs v (Finset.mem_univ v)]⟩, hQR⟩

end Relaxation

section Laws

variable {ι : Type} {R : ι → ι → Prop}

theorem one_le_of_mem_relationTracialValues [Nonempty ι] {c : ℝ}
    (hc : c ∈ relationTracialValues R) : 1 ≤ c := by
  obtain ⟨hc0, A, _, τ, P, hP, -⟩ := hc
  obtain ⟨v⟩ := ‹Nonempty ι›
  have h := τ.re_le_one (hP v).1
  rw [(hP v).2, Complex.ofReal_re] at h
  rwa [inv_le_one₀ hc0] at h

theorem relationTracialValues_bddBelow : BddBelow (relationTracialValues R) :=
  ⟨0, fun _ hc => hc.1.le⟩

theorem relationTracialValues_nonneg {c : ℝ} (hc : c ∈ relationTracialValues R) : 0 ≤ c :=
  hc.1.le

theorem one_mem_tracialValues_edgeless : (1 : ℝ) ∈ tracialValues (edgeless 1) := by
  have h := mem_tracialValues_of_map (G := edgeless 1) one_pos (fun v => v) fun v w h hvw =>
    h hvw
  simpa using h

theorem complementTracialRank_edgeless_one : complementTracialRank (edgeless 1) = 1 := by
  rw [complementTracialRank_eq]
  have : Nonempty (Fin (edgeless 1).n) := ⟨⟨0, Nat.one_pos⟩⟩
  exact le_antisymm (csInf_le (tracialValues_bddBelow _) one_mem_tracialValues_edgeless)
    (le_csInf ⟨1, one_mem_tracialValues_edgeless⟩ fun c hc =>
      one_le_of_mem_relationTracialValues hc)

theorem add_mem_relationTracialValues_sumRel (G H : Graph) {a b : ℝ}
    (ha : a ∈ tracialValues G) (hb : b ∈ tracialValues H) :
    a + b ∈ relationTracialValues (sumRel G H) := by
  obtain ⟨ha0, A, _, τ, P, hP, hG⟩ := ha
  obtain ⟨hb0, B, _, σ, Q, hQ, hH⟩ := hb
  have hab : 0 < a + b := add_pos ha0 hb0
  have h0 : 0 ≤ a / (a + b) := (div_pos ha0 hab).le
  have h1 : a / (a + b) ≤ 1 := (div_le_one hab).2 (by linarith)
  let P' : Fin G.n ⊕ Fin H.n → A × B := fun x => Sum.elim (fun v => (P v, 0))
    (fun w => (0, Q w)) x
  refine ⟨hab, A × B, inferInstance, prodTracialState τ σ _ h0 h1, P', fun x => ?_,
    fun x y h => ?_⟩
  · rcases x with v | w
    · refine ⟨isStarProjection_prod (hP v).1 (IsStarProjection.zero _), ?_⟩
      change (prodTracialState τ σ _ h0 h1).toLinearMap (P v, 0) = _
      rw [prodTracialState_apply, (hP v).2, map_zero, mul_zero, add_zero,
        ← Complex.ofReal_mul]
      congr 1
      field_simp
    · refine ⟨isStarProjection_prod (IsStarProjection.zero _) (hQ w).1, ?_⟩
      change (prodTracialState τ σ _ h0 h1).toLinearMap (0, Q w) = _
      rw [prodTracialState_apply, (hQ w).2, map_zero, mul_zero, zero_add,
        ← Complex.ofReal_mul]
      congr 1
      field_simp
      ring
  · rcases x with v | w <;> rcases y with v' | w'
    · simp [P', hG v v' h]
    · simp [P']
    · simp [P']
    · simp [P', hH w w' h]

end Laws

end B0189

end
