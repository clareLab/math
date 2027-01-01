module

public import B0179.Gate.Basic
public import B0177.Profile.Polymatroid
public import B0179.Statements.Main

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix PPFormula RankProfile

universe u

namespace Circuit

variable {R : Type u} [Ring R] {ι : Type} [Fintype ι] [DecidableEq ι] {ν : Type} [Fintype ν]
  [DecidableEq ν] {n : ℕ} (L : ι → Matrix ν (Fin n) R) (r : SylvesterRank R)

def spanMatrix (T : Finset ι) : Matrix ν (Σ _ : ι, Fin n) R :=
  Matrix.of fun i p => if p.1 ∈ T then L p.1 i p.2 else 0

def span (T : Finset ι) : PPFormula R ν := PPFormula.map (spanMatrix L T) (top _)

variable {M : Type*} [AddCommGroup M] [Module R M]

omit [Fintype ν] [DecidableEq ν] in
theorem smulVec_spanMatrix (T : Finset ι) (x : (Σ _ : ι, Fin n) → M) :
    smulVec (spanMatrix L T) x = ∑ l ∈ T, smulVec (L l) (fun j => x ⟨l, j⟩) := by
  ext j
  rw [smulVec_apply, Fintype.sum_sigma, Finset.sum_apply]
  rw [← Finset.sum_subset (Finset.subset_univ T) (f := fun l =>
    ∑ k, spanMatrix L T j ⟨l, k⟩ • x ⟨l, k⟩) (by
      intro l _ hl
      simp [spanMatrix, hl])]
  exact Finset.sum_congr rfl fun l hl => by simp [spanMatrix, hl, smulVec_apply]

theorem mem_span {T : Finset ι} {l : ι} (hl : l ∈ T) (x : Fin n → M) :
    smulVec (L l) x ∈ (span L T).sol M := by
  rw [span, mem_map_sol]
  let y : ι → Fin n → M := Pi.single l x
  refine ⟨fun p => y p.1 p.2, mem_top_sol _, ?_⟩
  rw [smulVec_spanMatrix, Finset.sum_eq_single_of_mem l hl]
  · change smulVec (L l) (y l) = _
    rw [show y l = x by simp [y]]
  · intro j _ hj
    change smulVec (L j) (y j) = 0
    rw [show y j = 0 by simp [y, hj], smulVec_zero]

theorem span_implies (T : Finset ι) (φ : PPFormula R ν)
    (h : ∀ (X : Type u) [AddCommGroup X] [Module R X] (l : ι), l ∈ T →
      ∀ x : Fin n → X, smulVec (L l) x ∈ φ.sol X) :
    (span L T).Implies φ := by
  intro X _ _ z hz
  rw [span, mem_map_sol] at hz
  obtain ⟨x, _, rfl⟩ := hz
  rw [smulVec_spanMatrix]
  have hs : ∀ s : Finset ι, s ⊆ T →
      (∑ l ∈ s, smulVec (L l) (fun j => x ⟨l, j⟩)) ∈ φ.sol X := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; rw [Finset.sum_empty]; exact zero_mem_sol _
    | @insert l s hl ih =>
      intro hsub
      rw [Finset.sum_insert hl]
      exact φ.add_mem_sol (h X l (hsub (Finset.mem_insert_self _ _)) _)
        (ih (Finset.subset_insert _ _ |>.trans hsub))
  exact hs T (Finset.Subset.refl _)

theorem dim_span_of_map {κ : Type} [Fintype κ] (T : Finset ι) (P : Matrix ν κ R)
    (h₁ : ∀ (X : Type u) [AddCommGroup X] [Module R X] (l : ι), l ∈ T →
      ∀ x : Fin n → X, ∃ y : κ → X, smulVec (L l) x = smulVec P y)
    (h₂ : ∀ (X : Type u) [AddCommGroup X] [Module R X] (y : κ → X),
      smulVec P y ∈ (span L T).sol X) :
    (span L T).dim r = r.rankOn P := by
  rw [← dim_map_top r P]
  refine le_antisymm (dim_le_of_implies r (span_implies L T _ fun X _ _ l hl x => ?_))
    (dim_le_of_implies r fun X _ _ z hz => ?_)
  · obtain ⟨y, hy⟩ := h₁ X l hl x
    rw [mem_map_sol]
    exact ⟨y, mem_top_sol _, hy.symm⟩
  · rw [mem_map_sol] at hz
    obtain ⟨y, _, rfl⟩ := hz
    exact h₂ X y

theorem dim_map_eq_of_injective {ν' : Type} [Fintype ν'] [DecidableEq ν'] (Q : Matrix ν' ν R)
    (φ : PPFormula R ν)
    (hQ : ∀ (X : Type u) [AddCommGroup X] [Module R X] (y : ν → X), smulVec Q y = 0 → y = 0) :
    (map Q φ).dim r = φ.dim r := by
  have h := dim_eq_kernel_add_map r Q φ
  have hk : (PPFormula.graph Q φ).zeroFiber.dim r = (bot ν : PPFormula R ν).dim r := by
    refine dim_eq_of_sol_eq r fun X _ _ => ?_
    ext y
    rw [mem_kernel_sol, mem_bot_sol]
    constructor
    · exact fun hy => hQ X y hy.2
    · rintro rfl
      exact ⟨zero_mem_sol _, smulVec_zero _⟩
  rw [hk, dim_bot] at h
  linarith

omit [DecidableEq ν] in
theorem rankOn_eq_card_of_injective {κ : Type} [Fintype κ] [DecidableEq κ] (P : Matrix ν κ R)
    (hP : ∀ (X : Type u) [AddCommGroup X] [Module R X] (y : κ → X), smulVec P y = 0 → y = 0) :
    r.rankOn P = Fintype.card κ := by
  have h := dim_ker r P
  have hk : (ker P).dim r = (bot κ : PPFormula R κ).dim r := by
    refine dim_eq_of_sol_eq r fun X _ _ => ?_
    ext y
    rw [mem_ker_sol, mem_bot_sol]
    exact ⟨hP X y, fun hy => by rw [hy, smulVec_zero]⟩
  rw [hk, dim_bot] at h
  linarith

omit [DecidableEq ν] in
theorem rankOn_eq_of_kernel {κ : Type} [Fintype κ] [DecidableEq κ] (P : Matrix ν κ R)
    (Q : Matrix κ (Fin n) R) (Y : RM R n n)
    (hQ : ∀ (X : Type u) [AddCommGroup X] [Module R X] (z : Fin n → X), smulVec Q z = 0 → z = 0)
    (hP : ∀ (X : Type u) [AddCommGroup X] [Module R X] (y : κ → X),
      smulVec P y = 0 ↔ ∃ z, smulVec Y z = 0 ∧ smulVec Q z = y) :
    r.rankOn P = Fintype.card κ - n + r.rank Y := by
  have h := dim_ker r P
  have hk : (ker P).dim r = (map Q (ker Y)).dim r := by
    refine dim_eq_of_sol_eq r fun X _ _ => ?_
    ext y
    rw [mem_ker_sol, mem_map_sol, hP]
    simp only [mem_ker_sol]
  rw [hk, dim_map_eq_of_injective r Q _ hQ, dim_ker, r.rankOn_fin, Fintype.card_fin] at h
  linarith

theorem sumElim_eq_sumElim {α β γ : Type*} {a c : α → γ} {b d : β → γ} :
    Sum.elim a b = Sum.elim c d ↔ a = c ∧ b = d :=
  ⟨fun h => ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩,
    fun h => by rw [h.1, h.2]⟩

theorem dim_span_single (T : Finset ι) {l : ι} (hl : l ∈ T)
    (h : ∀ (X : Type u) [AddCommGroup X] [Module R X] (l' : ι), l' ∈ T →
      ∀ w : Fin n → X, ∃ v, smulVec (L l') w = smulVec (L l) v) :
    (span L T).dim r = r.rankOn (L l) :=
  dim_span_of_map L r T (L l) h fun _ _ _ y => mem_span L hl y

theorem dim_span_pair (T : Finset ι) {l₁ l₂ : ι} (h₁ : l₁ ∈ T) (h₂ : l₂ ∈ T)
    (h : ∀ (X : Type u) [AddCommGroup X] [Module R X] (l : ι), l ∈ T →
      ∀ w : Fin n → X, ∃ u v, smulVec (L l) w = smulVec (L l₁) u + smulVec (L l₂) v) :
    (span L T).dim r = r.rankOn (fromCols (L l₁) (L l₂)) := by
  refine dim_span_of_map L r T _ (fun X _ _ l hl w => ?_) fun X _ _ y => ?_
  · obtain ⟨u, v, huv⟩ := h X l hl w
    exact ⟨Sum.elim u v, by rw [fromCols_smulVec, huv]⟩
  · rw [← Sum.elim_comp_inl_inr y, fromCols_smulVec]
    exact add_mem_sol _ (mem_span L h₁ _) (mem_span L h₂ _)

theorem dim_span_triple (T : Finset ι) {l₁ l₂ l₃ : ι} (h₁ : l₁ ∈ T) (h₂ : l₂ ∈ T)
    (h₃ : l₃ ∈ T)
    (h : ∀ (X : Type u) [AddCommGroup X] [Module R X] (l : ι), l ∈ T →
      ∀ w : Fin n → X, ∃ u v s,
        smulVec (L l) w = smulVec (L l₁) u + smulVec (L l₂) v + smulVec (L l₃) s) :
    (span L T).dim r = r.rankOn (fromCols (fromCols (L l₁) (L l₂)) (L l₃)) := by
  refine dim_span_of_map L r T _ (fun X _ _ l hl w => ?_) fun X _ _ y => ?_
  · obtain ⟨u, v, s, huv⟩ := h X l hl w
    exact ⟨Sum.elim (Sum.elim u v) s, by rw [fromCols_smulVec, fromCols_smulVec, huv]⟩
  · rw [← Sum.elim_comp_inl_inr y, fromCols_smulVec, ← Sum.elim_comp_inl_inr (y ∘ Sum.inl),
      fromCols_smulVec]
    exact add_mem_sol _ (add_mem_sol _ (mem_span L h₁ _) (mem_span L h₂ _)) (mem_span L h₃ _)

omit [DecidableEq ν] in
theorem rankOn_of_injective (P : Matrix ν (Fin n) R)
    (h : ∀ (X : Type u) [AddCommGroup X] [Module R X] (u : Fin n → X), smulVec P u = 0 → u = 0) :
    r.rankOn P = n := by
  rw [rankOn_eq_card_of_injective r P h, Fintype.card_fin]

omit [DecidableEq ν] in
theorem rankOn_fromCols_of_injective (L₁ L₂ : Matrix ν (Fin n) R)
    (h : ∀ (X : Type u) [AddCommGroup X] [Module R X] (u v : Fin n → X),
      smulVec L₁ u + smulVec L₂ v = 0 → u = 0 ∧ v = 0) :
    r.rankOn (fromCols L₁ L₂) = n + n := by
  have hP : ∀ (X : Type u) [AddCommGroup X] [Module R X] (y : Fin n ⊕ Fin n → X),
      smulVec (fromCols L₁ L₂) y = 0 → y = 0 := by
    intro X _ _ y hy
    rw [← Sum.elim_comp_inl_inr y, fromCols_smulVec] at hy
    obtain ⟨h₁, h₂⟩ := h X _ _ hy
    rw [← Sum.elim_comp_inl_inr y, h₁, h₂]
    ext (i | i) <;> rfl
  rw [rankOn_eq_card_of_injective r _ hP]
  simp

omit [DecidableEq ν] in
theorem rankOn_fromCols₃_of_injective (L₁ L₂ L₃ : Matrix ν (Fin n) R)
    (h : ∀ (X : Type u) [AddCommGroup X] [Module R X] (u v s : Fin n → X),
      smulVec L₁ u + smulVec L₂ v + smulVec L₃ s = 0 → u = 0 ∧ v = 0 ∧ s = 0) :
    r.rankOn (fromCols (fromCols L₁ L₂) L₃) = n + n + n := by
  have hP : ∀ (X : Type u) [AddCommGroup X] [Module R X] (y : (Fin n ⊕ Fin n) ⊕ Fin n → X),
      smulVec (fromCols (fromCols L₁ L₂) L₃) y = 0 → y = 0 := by
    intro X _ _ y hy
    rw [← Sum.elim_comp_inl_inr y, fromCols_smulVec, ← Sum.elim_comp_inl_inr (y ∘ Sum.inl),
      fromCols_smulVec] at hy
    obtain ⟨h₁, h₂, h₃⟩ := h X _ _ _ hy
    rw [← Sum.elim_comp_inl_inr y, ← Sum.elim_comp_inl_inr (y ∘ Sum.inl), h₁, h₂, h₃]
    ext ((i | i) | i) <;> rfl
  rw [rankOn_eq_card_of_injective r _ hP]
  simp

omit [DecidableEq ν] in
theorem rankOn_fromCols_of_kernel (L₁ L₂ : Matrix ν (Fin n) R) (Q Y : RM R n n)
    (h : ∀ (X : Type u) [AddCommGroup X] [Module R X] (u v : Fin n → X),
      smulVec L₁ u + smulVec L₂ v = 0 ↔ smulVec Y u = 0 ∧ v = smulVec Q u) :
    r.rankOn (fromCols L₁ L₂) = n + r.rank Y := by
  have hk := rankOn_eq_of_kernel r (fromCols L₁ L₂) (fromRows 1 Q) Y
    (fun X _ _ z hz => by
      rw [fromRows_smulVec, one_smulVec, sumElim_eq_zero] at hz
      exact hz.1)
    (fun X _ _ y => by
      rw [← Sum.elim_comp_inl_inr y, fromCols_smulVec, h]
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨_, h₁, by rw [fromRows_smulVec, one_smulVec, h₂]⟩
      · rintro ⟨z, hz, he⟩
        rw [fromRows_smulVec, one_smulVec, sumElim_eq_sumElim] at he
        obtain ⟨rfl, h₂⟩ := he
        exact ⟨hz, h₂.symm⟩)
  rw [hk]
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  ring

omit [DecidableEq ν] in
theorem rankOn_fromCols₃_of_kernel (L₁ L₂ L₃ : Matrix ν (Fin n) R) (Q₂ Q₃ Y : RM R n n)
    (h : ∀ (X : Type u) [AddCommGroup X] [Module R X] (u v s : Fin n → X),
      smulVec L₁ u + smulVec L₂ v + smulVec L₃ s = 0 ↔
        smulVec Y u = 0 ∧ v = smulVec Q₂ u ∧ s = smulVec Q₃ u) :
    r.rankOn (fromCols (fromCols L₁ L₂) L₃) = n + n + r.rank Y := by
  have hk := rankOn_eq_of_kernel r (fromCols (fromCols L₁ L₂) L₃) (fromRows (fromRows 1 Q₂) Q₃) Y
    (fun X _ _ z hz => by
      rw [fromRows_smulVec, fromRows_smulVec, one_smulVec, sumElim_eq_zero,
        sumElim_eq_zero] at hz
      exact hz.1.1)
    (fun X _ _ y => by
      rw [← Sum.elim_comp_inl_inr y, fromCols_smulVec, ← Sum.elim_comp_inl_inr (y ∘ Sum.inl),
        fromCols_smulVec, h]
      constructor
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨_, h₁, by rw [fromRows_smulVec, fromRows_smulVec, one_smulVec, h₂, h₃]⟩
      · rintro ⟨z, hz, he⟩
        rw [fromRows_smulVec, fromRows_smulVec, one_smulVec, sumElim_eq_sumElim,
          sumElim_eq_sumElim] at he
        obtain ⟨⟨rfl, h₂⟩, h₃⟩ := he
        exact ⟨hz, h₂.symm, h₃.symm⟩)
  rw [hk]
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  ring

variable {C : Circuit} {m : ℕ} (f : Fin m ≃ ν) (L' : C.Label → Matrix ν (Fin n) R)

def configuration : Fin C.size → RM R m n := fun i => (L' (C.index.symm i)).submatrix f id

theorem profile_configuration (T : Finset C.Label) :
    profile r (n := fun _ => n) (configuration f L') (C.labels T) = (span L' T).dim r := by
  rw [← dim_sumImage, sumImage, dim_map_top, span, dim_map_top]
  let g : (Σ _ : Fin C.size, Fin n) ≃ (Σ _ : C.Label, Fin n) :=
    Equiv.sigmaCongrLeft (β := fun _ => Fin n) C.index.symm
  have he : columns (n := fun _ => n) (configuration f L') (C.labels T) =
      (spanMatrix L' T).submatrix f g := by
    ext j p
    simp [columns, spanMatrix, configuration, labels, g, Finset.mem_map_equiv]
  rw [he, r.rankOn_submatrix_equiv]

end Circuit

end B0179
