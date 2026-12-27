module

public import B0047.Quantum.Flat

@[expose] public section

namespace B0047

open Matrix

section Glue

variable {κ : Type} [DecidableEq κ] {q : ℕ} (K : Finset κ)

theorem glue_add (u u' : {i // i ∈ K} → Fin q) (v v' : {i // i ∉ K} → Fin q) :
    glue K (u + u') (v + v') = glue K u v + glue K u' v' := by
  funext i
  by_cases h : i ∈ K <;> simp [glue, h]

theorem glue_sub (u u' : {i // i ∈ K} → Fin q) (v v' : {i // i ∉ K} → Fin q) :
    glue K (u - u') (v - v') = glue K u v - glue K u' v' := by
  funext i
  by_cases h : i ∈ K <;> simp [glue, h]

theorem glue_zero [NeZero q] : glue K (0 : {i // i ∈ K} → Fin q) 0 = 0 := by
  funext i
  by_cases h : i ∈ K <;> simp [glue, h]

theorem glue_restrict_out [NeZero q] {x : κ → Fin q} (hx : ∀ i ∈ K, x i = 0) :
    glue K 0 (fun i : {i // i ∉ K} => x i.1) = x := by
  funext i
  by_cases hi : i ∈ K
  · simp [glue, hi, hx i hi]
  · simp [glue, hi]

theorem glue_restrict_in [NeZero q] {x : κ → Fin q} (hx : ∀ i, i ∉ K → x i = 0) :
    glue K (fun i : {i // i ∈ K} => x i.1) 0 = x := by
  funext i
  by_cases hi : i ∈ K
  · simp [glue, hi]
  · simp [glue, hi, hx i hi]

end Glue

section Code

variable {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} [NeZero q]
  {P : (κ → Fin q) → Prop} [DecidablePred P]

omit [Fintype κ] [DecidableEq κ] [DecidablePred P] in
theorem code_add (hz : P 0) (hs : ∀ x y, P x → P y → P (x - y)) {x y : κ → Fin q}
    (hx : P x) (hy : P y) : P (x + y) := by
  have h := hs x (0 - y) hx (hs 0 y hz hy)
  simpa using h

omit [Fintype κ] [DecidableEq κ] [DecidablePred P] in
theorem code_add_iff (hz : P 0) (hs : ∀ x y, P x → P y → P (x - y)) {x : κ → Fin q}
    (hx : P x) (y : κ → Fin q) : P (x + y) ↔ P y := by
  refine ⟨fun h => ?_, code_add hz hs hx⟩
  have h' := hs (x + y) x h hx
  simpa using h'

variable (P) in
def codeIndicator (K : Finset κ) : Matrix ({i // i ∈ K} → Fin q) ({i // i ∉ K} → Fin q) ℂ :=
  fun u v => if P (glue K u v) then 1 else 0

variable (P) in
def cardIn (K : Finset κ) : ℕ :=
  (Finset.univ.filter fun a : {i // i ∈ K} → Fin q => P (glue K a 0)).card

variable (P) in
def cardOut (K : Finset κ) : ℕ :=
  (Finset.univ.filter fun b : {i // i ∉ K} → Fin q => P (glue K 0 b)).card

variable (P) in
noncomputable def codeState (α : ℝ) : (κ → Fin q) → ℂ := fun x => if P x then (α : ℂ) else 0

theorem triple_sum (hz : P 0) (hs : ∀ x y, P x → P y → P (x - y)) (K : Finset κ)
    (u : {i // i ∈ K} → Fin q) (v' : {i // i ∉ K} → Fin q) :
    ∑ u'', ∑ v, (if P (glue K u v) then (1 : ℂ) else 0) * (if P (glue K u'' v) then 1 else 0) *
      (if P (glue K u'' v') then 1 else 0) =
      ((cardIn P K * cardOut P K : ℕ) : ℂ) * (if P (glue K u v') then 1 else 0) := by
  by_cases h0 : P (glue K u v')
  · simp only [h0, ↓reduceIte, mul_one]
    rw [← Equiv.sum_comp (Equiv.addLeft u)]
    have inner : ∀ a, ∑ v, (if P (glue K u v) then (1 : ℂ) else 0) *
        (if P (glue K (Equiv.addLeft u a) v) then 1 else 0) *
        (if P (glue K (Equiv.addLeft u a) v') then 1 else 0) =
        (if P (glue K a 0) then 1 else 0) * ∑ b, (if P (glue K 0 b) then (1 : ℂ) else 0) := by
      intro a
      rw [← Equiv.sum_comp (Equiv.addLeft v'), Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Equiv.coe_addLeft]
      have e1 : glue K u (v' + b) = glue K u v' + glue K 0 b := by
        rw [← glue_add, add_zero]
      have e2 : glue K (u + a) (v' + b) = glue K u v' + (glue K a 0 + glue K 0 b) := by
        rw [← glue_add, ← glue_add, add_zero, zero_add]
      have e3 : glue K (u + a) v' = glue K u v' + glue K a 0 := by
        rw [← glue_add, add_zero]
      by_cases ha : P (glue K a 0)
      · by_cases hb : P (glue K 0 b)
        · simp [e1, e2, e3, code_add_iff hz hs h0, ha, hb, code_add hz hs ha hb]
        · simp [e1, e2, e3, code_add_iff hz hs h0, ha, hb]
      · simp [e1, e2, e3, code_add_iff hz hs h0, ha]
    simp only [inner]
    rw [← Finset.sum_mul, Finset.sum_boole, Finset.sum_boole]
    simp only [cardIn, cardOut, Nat.cast_mul]
  · simp only [h0, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun u'' _ => Finset.sum_eq_zero fun v _ => ?_
    by_cases h1 : P (glue K u v)
    · by_cases h2 : P (glue K u'' v)
      · by_cases h3 : P (glue K u'' v')
        · exfalso
          apply h0
          have e : glue K u v' = glue K u v - glue K u'' v + glue K u'' v' := by
            rw [← glue_sub, ← glue_add, sub_add_cancel, sub_self, zero_add]
          rw [e]
          exact code_add hz hs (hs _ _ h1 h2) h3
        · simp [h3]
      · simp [h2]
    · simp [h1]

theorem codeIndicator_mul (hz : P 0) (hs : ∀ x y, P x → P y → P (x - y)) (K : Finset κ) :
    codeIndicator P K * (codeIndicator P K)ᴴ * codeIndicator P K =
      ((cardIn P K * cardOut P K : ℕ) : ℂ) • codeIndicator P K := by
  ext u v'
  rw [Matrix.smul_apply, smul_eq_mul]
  show (codeIndicator P K * (codeIndicator P K)ᴴ * codeIndicator P K) u v' =
    ((cardIn P K * cardOut P K : ℕ) : ℂ) * (if P (glue K u v') then 1 else 0)
  rw [← triple_sum hz hs K u v']
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u'' _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [codeIndicator]
  split_ifs <;> simp

omit [Fintype κ] [NeZero q] in
theorem reshape_codeState (K : Finset κ) (α : ℝ) :
    reshape K (codeState P α) = (α : ℂ) • codeIndicator P K := by
  ext u v
  simp only [reshape, codeState, codeIndicator, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

omit [NeZero q] in
theorem marginal_codeState (K : Finset κ) (α : ℝ) :
    reshape K (codeState P α) * (reshape K (codeState P α))ᴴ =
      ((α ^ 2 : ℝ) : ℂ) • (codeIndicator P K * (codeIndicator P K)ᴴ) := by
  rw [reshape_codeState, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

theorem marginal_sq (hz : P 0) (hs : ∀ x y, P x → P y → P (x - y)) (K : Finset κ) (α : ℝ) :
    (reshape K (codeState P α) * (reshape K (codeState P α))ᴴ) *
      (reshape K (codeState P α) * (reshape K (codeState P α))ᴴ) =
      ((α ^ 2 * ((cardIn P K * cardOut P K : ℕ) : ℝ) : ℝ) : ℂ) •
        (reshape K (codeState P α) * (reshape K (codeState P α))ᴴ) := by
  rw [marginal_codeState]
  have hF : codeIndicator P K * (codeIndicator P K)ᴴ * (codeIndicator P K * (codeIndicator P K)ᴴ) =
      ((cardIn P K * cardOut P K : ℕ) : ℂ) • (codeIndicator P K * (codeIndicator P K)ᴴ) := by
    rw [← Matrix.mul_assoc, codeIndicator_mul hz hs, Matrix.smul_mul]
  rw [Matrix.smul_mul, Matrix.mul_smul, hF]
  simp only [smul_smul]
  congr 1
  push_cast
  ring

omit [NeZero q] in
theorem trace_codeIndicator (K : Finset κ) :
    (codeIndicator P K * (codeIndicator P K)ᴴ).trace = ((Finset.univ.filter P).card : ℂ) := by
  have h : ∀ u v, (if P (glue K u v) then (1 : ℂ) else 0) *
      star (if P (glue K u v) then (1 : ℂ) else 0) = if P (glue K u v) then 1 else 0 := by
    intro u v
    split_ifs <;> simp
  have he : ∀ p : ({i // i ∈ K} → Fin q) × ({i // i ∉ K} → Fin q),
      glue K p.1 p.2 = (Equiv.piEquivPiSubtypeProd (· ∈ K) (fun _ => Fin q)).symm p :=
    fun _ => rfl
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, codeIndicator, h]
  rw [← Fintype.sum_prod_type']
  simp only [he]
  rw [Equiv.sum_comp (Equiv.piEquivPiSubtypeProd (· ∈ K) (fun _ => Fin q)).symm
    (fun x => if P x then (1 : ℂ) else 0), Finset.sum_boole]

theorem cardOut_pos (hz : P 0) (K : Finset κ) : 0 < cardOut P K :=
  Finset.card_pos.mpr ⟨0, by simp [glue_zero, hz]⟩

omit [Fintype κ] in
theorem cardIn_pos (hz : P 0) (K : Finset κ) : 0 < cardIn P K :=
  Finset.card_pos.mpr ⟨0, by simp [glue_zero, hz]⟩

theorem entropy_codeState (hz : P 0) (hs : ∀ x y, P x → P y → P (x - y)) (α : ℝ)
    (hα : α ^ 2 * (Finset.univ.filter P).card = 1) (K : Finset κ) :
    entropy K (codeState P α) =
      Real.log (Finset.univ.filter P).card - Real.log (cardIn P K) - Real.log (cardOut P K) := by
  have hsq := marginal_sq hz hs K α
  have htr : (reshape K (codeState P α) * (reshape K (codeState P α))ᴴ).trace = 1 := by
    rw [marginal_codeState, Matrix.trace_smul, trace_codeIndicator, smul_eq_mul]
    exact_mod_cast hα
  unfold entropy
  rw [sum_negMulLog_eigenvalues (isHermitian_mul_conjTranspose_self _) hsq htr]
  have hA : (cardIn P K : ℝ) ≠ 0 := by exact_mod_cast (cardIn_pos hz K).ne'
  have hB : (cardOut P K : ℝ) ≠ 0 := by exact_mod_cast (cardOut_pos hz K).ne'
  have hα2 : α ^ 2 ≠ 0 := by
    intro h
    rw [h, zero_mul] at hα
    exact zero_ne_one hα
  have hN : ((Finset.univ.filter P).card : ℝ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hα
    exact zero_ne_one hα
  have hlogα : Real.log (α ^ 2) = -Real.log (Finset.univ.filter P).card := by
    have h : Real.log (α ^ 2 * (Finset.univ.filter P).card) = 0 := by rw [hα, Real.log_one]
    rw [Real.log_mul hα2 hN] at h
    linarith
  rw [show α ^ 2 * ((cardIn P K * cardOut P K : ℕ) : ℝ) =
      α ^ 2 * (cardIn P K : ℝ) * (cardOut P K : ℝ) by push_cast; ring]
  rw [Real.log_mul (mul_ne_zero hα2 hA) hB, Real.log_mul hα2 hA, hlogα]
  ring

theorem cardOut_eq (K : Finset κ) :
    cardOut P K = (Finset.univ.filter fun x : κ → Fin q => P x ∧ ∀ i ∈ K, x i = 0).card := by
  unfold cardOut
  refine Finset.card_nbij' (fun b => glue K 0 b) (fun x i => x i.1) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢
    refine ⟨hb, fun i hi => ?_⟩
    simp [glue, hi]
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [glue_restrict_out K hx.2]
    exact hx.1
  · intro b _
    funext i
    simp [glue, i.2]
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
    exact glue_restrict_out K hx.2

theorem cardIn_eq (K : Finset κ) :
    cardIn P K = (Finset.univ.filter fun x : κ → Fin q => P x ∧ ∀ i, i ∉ K → x i = 0).card := by
  unfold cardIn
  refine Finset.card_nbij' (fun a => glue K a 0) (fun x i => x i.1) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    refine ⟨ha, fun i hi => ?_⟩
    simp [glue, hi]
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [glue_restrict_in K hx.2]
    exact hx.1
  · intro a _
    funext i
    simp [glue, i.2]
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
    exact glue_restrict_in K hx.2

end Code

end B0047
