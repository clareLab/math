module

public import B0167.Field.SiteRestriction
public import B0167.Exclusion.FieldLaw

@[expose] public section

namespace B0167

open Finset

noncomputable section

variable {n s : ℕ}

def positiveColours (r : Fin s → ℕ) : Finset (Fin s) := univ.filter fun a => 0 < r a

def liftColours (P : Finset (Fin s)) {t : ℕ} (hP : P.card = t) (ρ : Fin n → Fin t) :
    Fin n → Fin s :=
  fun x => P.orderEmbOfFin hP (ρ x)

def liftedCounts (r : Fin s → ℕ) (P : Finset (Fin s)) {t : ℕ} (hP : P.card = t) (j : Fin t) :
    ℕ :=
  r (P.orderEmbOfFin hP j)

def liftedField (A : Fin n → Fin s → ℝ) (P : Finset (Fin s)) {t : ℕ} (hP : P.card = t)
    (x : Fin n) (j : Fin t) : ℝ :=
  A x (P.orderEmbOfFin hP j)

variable {r : Fin s → ℕ} {t : ℕ} (hP : (positiveColours r).card = t)

theorem liftColours_injective :
    Function.Injective (liftColours (n := n) (positiveColours r) hP) := fun _ρ _ρ' h =>
  funext fun x => ((positiveColours r).orderEmbOfFin hP).injective (congrFun h x)

theorem card_filter_liftColours (ρ : Fin n → Fin t) (j : Fin t) :
    (univ.filter fun x => liftColours (positiveColours r) hP ρ x =
      (positiveColours r).orderEmbOfFin hP j).card = (univ.filter fun x => ρ x = j).card :=
  congrArg Finset.card (Finset.filter_congr fun _x _ =>
    ((positiveColours r).orderEmbOfFin hP).injective.eq_iff)

theorem liftColours_mem_positive (ρ : Fin n → Fin t) (x : Fin n) :
    liftColours (positiveColours r) hP ρ x ∈ positiveColours r :=
  (positiveColours r).orderEmbOfFin_mem hP (ρ x)

theorem liftColours_mem_iff (ρ : Fin n → Fin t) :
    liftColours (positiveColours r) hP ρ ∈ colourings r ↔
      ρ ∈ colourings (liftedCounts r (positiveColours r) hP) := by
  constructor
  · intro h
    refine mem_filter.2 ⟨mem_univ _, fun j => ?_⟩
    rw [← card_filter_liftColours hP ρ j]
    exact (mem_filter.1 h).2 _
  · intro h
    refine mem_filter.2 ⟨mem_univ _, fun a => ?_⟩
    by_cases ha : a ∈ positiveColours r
    · obtain ⟨j, rfl⟩ : ∃ j, (positiveColours r).orderEmbOfFin hP j = a :=
        ⟨_, orderEmbOfFin_symm_apply hP ha⟩
      rw [card_filter_liftColours hP ρ j]
      exact (mem_filter.1 h).2 j
    · have h0 : r a = 0 := by
        by_contra h'
        exact ha (mem_filter.2 ⟨mem_univ _, Nat.pos_of_ne_zero h'⟩)
      rw [h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      exact ha (hx ▸ liftColours_mem_positive hP ρ x)

omit hP in
theorem mem_positiveColours_of_mem {σ : Fin n → Fin s} (hσ : σ ∈ colourings r) (x : Fin n) :
    σ x ∈ positiveColours r := by
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [← card_filter_eq_of_mem_colourings hσ (σ x)]
  exact Finset.card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, rfl⟩⟩

theorem exists_liftColours_eq {σ : Fin n → Fin s} (hσ : σ ∈ colourings r) :
    ∃ ρ, liftColours (positiveColours r) hP ρ = σ :=
  ⟨fun x => ((positiveColours r).orderIsoOfFin hP).symm ⟨σ x, mem_positiveColours_of_mem hσ x⟩,
    funext fun _x => orderEmbOfFin_symm_apply hP _⟩

theorem sum_eq_sum_liftColours (F : (Fin n → Fin s) → ℝ) (hF : ∀ σ ∉ colourings r, F σ = 0) :
    ∑ σ, F σ = ∑ ρ, F (liftColours (positiveColours r) hP ρ) := by
  rw [← Finset.sum_image (s := univ) (g := liftColours (positiveColours r) hP) (f := F)
    fun a _ c _ h => liftColours_injective hP h]
  refine (Finset.sum_subset (subset_univ _) fun σ _ hσ => hF σ fun hE => hσ ?_).symm
  obtain ⟨ρ, hρ⟩ := exists_liftColours_eq hP hE
  exact mem_image.2 ⟨ρ, mem_univ _, hρ⟩

theorem fieldLaw_liftColours (A : Fin n → Fin s → ℝ) (ρ : Fin n → Fin t) :
    fieldLaw r A (liftColours (positiveColours r) hP ρ) =
      fieldLaw (liftedCounts r (positiveColours r) hP)
        (liftedField A (positiveColours r) hP) ρ := by
  have hZ : ∑ τ ∈ colourings r, ∏ x, A x (τ x) =
      ∑ ρ' ∈ colourings (liftedCounts r (positiveColours r) hP),
        ∏ x, liftedField A (positiveColours r) hP x (ρ' x) := by
    rw [← Finset.univ_inter (colourings r), ← Finset.sum_ite_mem,
      sum_eq_sum_liftColours hP (fun τ => if τ ∈ colourings r then ∏ x, A x (τ x) else 0)
        fun τ h => ite_eq_right h,
      ← Finset.univ_inter (colourings (liftedCounts r (positiveColours r) hP)),
      ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun ρ' _ => ?_
    by_cases h : ρ' ∈ colourings (liftedCounts r (positiveColours r) hP)
    · rw [ite_eq_left ((liftColours_mem_iff hP ρ').2 h), ite_eq_left h]
      rfl
    · rw [ite_eq_right fun h' => h ((liftColours_mem_iff hP ρ').1 h'), ite_eq_right h]
  unfold fieldLaw
  rw [hZ]
  by_cases h : ρ ∈ colourings (liftedCounts r (positiveColours r) hP)
  · rw [ite_eq_left ((liftColours_mem_iff hP ρ).2 h), ite_eq_left h]
    rfl
  · rw [ite_eq_right fun h' => h ((liftColours_mem_iff hP ρ).1 h'), ite_eq_right h]

theorem ent_fieldLaw_liftColours (A : Fin n → Fin s → ℝ) (F : (Fin n → Fin s) → ℝ) :
    ent (fieldLaw r A) F =
      ent (fieldLaw (liftedCounts r (positiveColours r) hP) (liftedField A (positiveColours r) hP))
        (fun ρ => F (liftColours (positiveColours r) hP ρ)) := by
  unfold ent
  rw [sum_eq_sum_liftColours hP (fun σ => fieldLaw r A σ * (F σ * Real.log (F σ)))
      (fun σ h => by rw [fieldLaw_eq_zero h, zero_mul]),
    sum_eq_sum_liftColours hP (fun σ => fieldLaw r A σ * F σ)
      (fun σ h => by rw [fieldLaw_eq_zero h, zero_mul])]
  simp only [fieldLaw_liftColours hP]

theorem fieldDirichletForm_liftColours (A : Fin n → Fin s → ℝ) (w : Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → Fin s) → ℝ) :
    fieldDirichletForm r A w g =
      fieldDirichletForm (liftedCounts r (positiveColours r) hP)
        (liftedField A (positiveColours r) hP) w
        (fun ρ => g (liftColours (positiveColours r) hP ρ)) := by
  unfold fieldDirichletForm
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x < y
  · rw [ite_eq_left h, ite_eq_left h]
    congr 2
    rw [sum_eq_sum_liftColours hP]
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [fieldLaw_liftColours hP]
      rfl
    · intro σ hσ
      rw [fieldLaw_eq_zero hσ]
      simp
  · rw [ite_eq_right h, ite_eq_right h]

end

end B0167
