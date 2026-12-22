module

public import B0047.Statements.Main

@[expose] public section

namespace B0047

section Cut

variable {V : Type} [Fintype V] [DecidableEq V]

def ind (W : Finset V) (u : V) : ℝ := if u ∈ W then 1 else 0

def sep (W : Finset V) (u v : V) : ℝ := if (u ∈ W ↔ v ∈ W) then 0 else 1

theorem sum_mul_ind_compl (W : Finset V) (f : V → ℝ) :
    ∑ v, f v * (1 - ind W v) = ∑ v ∈ Wᶜ, f v := by
  rw [← Finset.sum_add_sum_compl W]
  have h1 : ∑ v ∈ W, f v * (1 - ind W v) = 0 :=
    Finset.sum_eq_zero fun v hv => by simp [ind, hv]
  have h2 : ∑ v ∈ Wᶜ, f v * (1 - ind W v) = ∑ v ∈ Wᶜ, f v :=
    Finset.sum_congr rfl fun v hv => by simp [ind, Finset.mem_compl.mp hv]
  rw [h1, h2, zero_add]

theorem sum_ind_mul (W : Finset V) (f : V → ℝ) : ∑ u, ind W u * f u = ∑ u ∈ W, f u := by
  rw [← Finset.sum_add_sum_compl W]
  have h1 : ∑ u ∈ W, ind W u * f u = ∑ u ∈ W, f u :=
    Finset.sum_congr rfl fun u hu => by simp [ind, hu]
  have h2 : ∑ u ∈ Wᶜ, ind W u * f u = 0 :=
    Finset.sum_eq_zero fun u hu => by simp [ind, Finset.mem_compl.mp hu]
  rw [h1, h2, add_zero]

theorem cutWeight_eq_ind (w : V → V → ℝ) (W : Finset V) :
    cutWeight w W = ∑ u, ∑ v, w u v * (ind W u * (1 - ind W v)) := by
  have h : ∀ u, ∑ v, w u v * (ind W u * (1 - ind W v)) = ind W u * ∑ v ∈ Wᶜ, w u v := by
    intro u
    rw [← sum_mul_ind_compl W, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  simp only [h]
  rw [sum_ind_mul, cutWeight]

omit [Fintype V] in
theorem sep_eq (W : Finset V) (u v : V) :
    sep W u v = ind W u * (1 - ind W v) + ind W v * (1 - ind W u) := by
  by_cases hu : u ∈ W <;> by_cases hv : v ∈ W <;> simp [sep, ind, hu, hv]

theorem two_mul_cutWeight {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) (W : Finset V) :
    2 * cutWeight w W = ∑ u, ∑ v, w u v * sep W u v := by
  have h2 : ∑ u, ∑ v, w u v * (ind W v * (1 - ind W u)) = cutWeight w W := by
    rw [Finset.sum_comm, cutWeight_eq_ind]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by rw [hw]
  have h3 : ∑ u, ∑ v, w u v * sep W u v =
      ∑ u, ∑ v, w u v * (ind W u * (1 - ind W v)) +
        ∑ u, ∑ v, w u v * (ind W v * (1 - ind W u)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sep_eq]
    ring
  rw [h3, h2, ← cutWeight_eq_ind]
  ring

theorem cutWeight_add (w₁ w₂ : V → V → ℝ) (W : Finset V) :
    cutWeight (w₁ + w₂) W = cutWeight w₁ W + cutWeight w₂ W := by
  simp only [cutWeight, Pi.add_apply, Finset.sum_add_distrib]

theorem cutWeight_smul (c : ℝ) (w : V → V → ℝ) (W : Finset V) :
    cutWeight (c • w) W = c * cutWeight w W := by
  simp only [cutWeight, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

variable {V' : Type} [Fintype V'] [DecidableEq V']

def pushWeight (π : V → V') (w : V → V → ℝ) : V' → V' → ℝ := fun x y =>
  ∑ u ∈ Finset.univ.filter (fun u => π u = x), ∑ v ∈ Finset.univ.filter (fun v => π v = y), w u v

omit [DecidableEq V] [Fintype V'] in
theorem pushWeight_symm (π : V → V') {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) (x y : V') :
    pushWeight π w x y = pushWeight π w y x := by
  unfold pushWeight
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => hw u v

omit [DecidableEq V] [Fintype V'] in
theorem pushWeight_nonneg (π : V → V') {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v) (x y : V') :
    0 ≤ pushWeight π w x y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hw _ _

omit [DecidableEq V] in
theorem sum_pushWeight_mul (π : V → V') (w : V → V → ℝ) (c : V' → V' → ℝ) :
    ∑ x, ∑ y, pushWeight π w x y * c x y = ∑ u, ∑ v, w u v * c (π u) (π v) := by
  calc ∑ x, ∑ y, pushWeight π w x y * c x y
      = ∑ x, ∑ y, ∑ u ∈ Finset.univ.filter (fun u => π u = x),
          ∑ v ∈ Finset.univ.filter (fun v => π v = y), w u v * c (π u) (π v) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        simp only [pushWeight, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
        rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
    _ = ∑ x, ∑ u ∈ Finset.univ.filter (fun u => π u = x), ∑ y,
          ∑ v ∈ Finset.univ.filter (fun v => π v = y), w u v * c (π u) (π v) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ u ∈ Finset.univ.filter (fun u => π u = x), ∑ v, w u v * c (π u) (π v) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
        exact Finset.sum_fiberwise Finset.univ π fun v => w u v * c (π u) (π v)
    _ = ∑ u, ∑ v, w u v * c (π u) (π v) :=
        Finset.sum_fiberwise Finset.univ π fun u => ∑ v, w u v * c (π u) (π v)

theorem cutWeight_pushWeight (π : V → V') (w : V → V → ℝ) (W' : Finset V') :
    cutWeight (pushWeight π w) W' = cutWeight w (Finset.univ.filter fun u => π u ∈ W') := by
  have h : ∀ u, ind (Finset.univ.filter fun u => π u ∈ W') u = ind W' (π u) := by
    intro u
    simp [ind]
  rw [cutWeight_eq_ind, cutWeight_eq_ind, sum_pushWeight_mul]
  simp only [h]

end Cut

section MinCut

variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]

noncomputable def minCut (w : L ⊕ X → L ⊕ X → ℝ) (S : Finset L) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun J : Finset X => cutWeight w (S.disjSum J)

theorem inf'_univ_eq_of {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (a : ℝ)
    (h₁ : ∀ x, a ≤ f x) (h₂ : ∃ x, f x = a) : Finset.univ.inf' Finset.univ_nonempty f = a := by
  obtain ⟨x, hx⟩ := h₂
  exact le_antisymm ((Finset.inf'_le f (Finset.mem_univ x)).trans hx.le)
    (Finset.le_inf' _ f fun y _ => h₁ y)

theorem minCut_le (w : L ⊕ X → L ⊕ X → ℝ) (S : Finset L) (J : Finset X) :
    minCut w S ≤ cutWeight w (S.disjSum J) :=
  Finset.inf'_le (fun J : Finset X => cutWeight w (S.disjSum J)) (Finset.mem_univ J)

theorem exists_minCut_eq (w : L ⊕ X → L ⊕ X → ℝ) (S : Finset L) :
    ∃ J : Finset X, cutWeight w (S.disjSum J) = minCut w S := by
  obtain ⟨J, -, hJ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun J : Finset X => cutWeight w (S.disjSum J))
  exact ⟨J, hJ.symm⟩

omit [Fintype L] in
theorem disjSum_filter_inr (S : Finset L) (W : Finset (L ⊕ X))
    (hW : ∀ a, Sum.inl a ∈ W ↔ a ∈ S) :
    S.disjSum (Finset.univ.filter fun x => Sum.inr x ∈ W) = W := by
  ext v
  rcases v with a | x
  · simp [hW a]
  · simp

theorem isLeast_minCut (w : L ⊕ X → L ⊕ X → ℝ) (S : Finset L) :
    IsLeast {c | ∃ W : Finset (L ⊕ X), (∀ a, Sum.inl a ∈ W ↔ a ∈ S) ∧ cutWeight w W = c}
      (minCut w S) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨J, hJ⟩ := exists_minCut_eq w S
    exact ⟨S.disjSum J, fun a => by simp, hJ⟩
  · rintro c ⟨W, hW, rfl⟩
    calc minCut w S ≤ cutWeight w (S.disjSum (Finset.univ.filter fun x => Sum.inr x ∈ W)) :=
          minCut_le w S _
      _ = cutWeight w W := by rw [disjSum_filter_inr S W hW]

def minCutGraph (w : L ⊕ X → L ⊕ X → ℝ) (hs : ∀ u v, w u v = w v u)
    (hn : ∀ u v, 0 ≤ w u v) : BoundaryGraph L where
  V := L ⊕ X
  w := w
  symm := hs
  nonneg := hn
  boundary := ⟨Sum.inl, Sum.inl_injective⟩

theorem isMinCutTable_minCut (w : L ⊕ X → L ⊕ X → ℝ) (hs : ∀ u v, w u v = w v u)
    (hn : ∀ u v, 0 ≤ w u v) : IsMinCutTable (minCut w) :=
  ⟨minCutGraph w hs hn, fun S => isLeast_minCut w S⟩

open Classical in
noncomputable def retract (G : BoundaryGraph L) (v : G.V) : L ⊕ G.V :=
  if h : ∃ a, G.boundary a = v then Sum.inl h.choose else Sum.inr v

omit [DecidableEq L] in
theorem retract_boundary (G : BoundaryGraph L) (a : L) :
    retract G (G.boundary a) = Sum.inl a := by
  unfold retract
  split_ifs with h
  · exact congrArg Sum.inl (G.boundary.injective h.choose_spec)
  · exact absurd ⟨a, rfl⟩ h

omit [DecidableEq L] in
theorem retract_of_not (G : BoundaryGraph L) {v : G.V} (h : ¬ ∃ a, G.boundary a = v) :
    retract G v = Sum.inr v := by
  unfold retract
  simp [h]

theorem IsMinCutTable.exists_minCut {t : Finset L → ℝ} (ht : IsMinCutTable t) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (w : L ⊕ X → L ⊕ X → ℝ),
      (∀ u v, w u v = w v u) ∧ (∀ u v, 0 ≤ w u v) ∧ t = minCut w := by
  obtain ⟨G, hG⟩ := ht
  refine ⟨G.V, inferInstance, inferInstance, pushWeight (retract G) G.w,
    pushWeight_symm _ G.symm, pushWeight_nonneg _ G.nonneg, ?_⟩
  funext S
  obtain ⟨⟨W, hW, hWc⟩, hlow⟩ := hG S
  apply le_antisymm
  · unfold minCut
    refine Finset.le_inf' _ _ fun J _ => ?_
    rw [cutWeight_pushWeight]
    refine hlow ⟨_, fun a => ?_, rfl⟩
    simp [retract_boundary]
  · have hpre : (Finset.univ.filter fun v => retract G v ∈ S.disjSum W) = W := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : ∃ a, G.boundary a = v
      · obtain ⟨a, rfl⟩ := h
        rw [retract_boundary, Finset.inl_mem_disjSum]
        exact (hW a).symm
      · rw [retract_of_not G h, Finset.inr_mem_disjSum]
    calc minCut (pushWeight (retract G) G.w) S
        ≤ cutWeight (pushWeight (retract G) G.w) (S.disjSum W) := minCut_le _ S W
      _ = t S := by rw [cutWeight_pushWeight, hpre, hWc]

end MinCut

end B0047
