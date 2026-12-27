module

public import B0167.Field.ReducedProfile
public import B0167.Permanent.Labelling

@[expose] public section

namespace B0167

open Finset B0118

noncomputable section

variable {n s : ℕ}

def fibre (k : Fin s → ℕ) (B : Finset (Fin n)) (τ : Fin n → Fin s) : Finset (Fin n → Fin s) :=
  (colourings k).filter fun σ => ∀ x ∈ Bᶜ, σ x = τ x

def extendOn (B : Finset (Fin n)) {b : ℕ} (hb : B.card = b) (τ : Fin n → Fin s)
    (ρ : Fin b → Fin s) : Fin n → Fin s :=
  fun x => if h : x ∈ B then ρ ((B.orderIsoOfFin hb).symm ⟨x, h⟩) else τ x

def restrictOn (B : Finset (Fin n)) {b : ℕ} (hb : B.card = b) (σ : Fin n → Fin s) :
    Fin b → Fin s :=
  fun i => σ (B.orderEmbOfFin hb i)

def restrictedCounts (k : Fin s → ℕ) (B : Finset (Fin n)) (τ : Fin n → Fin s) (a : Fin s) : ℕ :=
  k a - (Bᶜ.filter fun x => τ x = a).card

def restrictedField (A : Fin n → Fin s → ℝ) (B : Finset (Fin n)) {b : ℕ} (hb : B.card = b)
    (i : Fin b) (a : Fin s) : ℝ :=
  A (B.orderEmbOfFin hb i) a

variable {B : Finset (Fin n)} {b : ℕ} (hb : B.card = b)

include hb in
theorem orderEmbOfFin_symm_apply {x : Fin n} (h : x ∈ B) :
    B.orderEmbOfFin hb ((B.orderIsoOfFin hb).symm ⟨x, h⟩) = x := by
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

theorem orderIsoOfFin_symm_orderEmbOfFin (i : Fin b) :
    (B.orderIsoOfFin hb).symm ⟨B.orderEmbOfFin hb i, B.orderEmbOfFin_mem hb i⟩ = i := by
  rw [OrderIso.symm_apply_eq]
  exact Subtype.ext (Finset.coe_orderIsoOfFin_apply B hb i).symm

theorem extendOn_orderEmbOfFin (τ : Fin n → Fin s) (ρ : Fin b → Fin s) (i : Fin b) :
    extendOn B hb τ ρ (B.orderEmbOfFin hb i) = ρ i := by
  unfold extendOn
  rw [dite_eq_left (B.orderEmbOfFin_mem hb i), orderIsoOfFin_symm_orderEmbOfFin]

theorem extendOn_of_notMem (τ : Fin n → Fin s) (ρ : Fin b → Fin s) {x : Fin n} (hx : x ∉ B) :
    extendOn B hb τ ρ x = τ x := by
  unfold extendOn
  rw [dite_eq_right hx]

theorem restrictOn_extendOn (τ : Fin n → Fin s) (ρ : Fin b → Fin s) :
    restrictOn B hb (extendOn B hb τ ρ) = ρ :=
  funext fun i => extendOn_orderEmbOfFin hb τ ρ i

theorem extendOn_restrictOn {σ τ : Fin n → Fin s} (hσ : ∀ x ∈ Bᶜ, σ x = τ x) :
    extendOn B hb τ (restrictOn B hb σ) = σ := by
  funext x
  by_cases h : x ∈ B
  · unfold extendOn restrictOn
    rw [dite_eq_left h, orderEmbOfFin_symm_apply]
  · rw [extendOn_of_notMem hb _ _ h, hσ x (Finset.mem_compl.2 h)]

theorem extendOn_injective (τ : Fin n → Fin s) : Function.Injective (extendOn B hb τ) :=
  fun ρ ρ' h => by rw [← restrictOn_extendOn hb τ ρ, h, restrictOn_extendOn]

theorem sum_orderEmbOfFin_eq {M : Type} [AddCommMonoid M] (F : Fin n → M) :
    ∑ i : Fin b, F (B.orderEmbOfFin hb i) = ∑ z ∈ B, F z := by
  rw [← Finset.sum_coe_sort B F, ← (B.orderIsoOfFin hb).toEquiv.sum_comp]
  simp [Finset.coe_orderIsoOfFin_apply]

theorem prod_orderEmbOfFin_eq (F : Fin n → ℝ) :
    ∏ i : Fin b, F (B.orderEmbOfFin hb i) = ∏ z ∈ B, F z := by
  rw [← Finset.prod_coe_sort B F, ← (B.orderIsoOfFin hb).toEquiv.prod_comp]
  simp [Finset.coe_orderIsoOfFin_apply]

theorem sum_eq_sum_orderEmbOfFin_of_zero {F : Fin n → ℝ} (hF : ∀ x ∉ B, F x = 0) :
    ∑ x, F x = ∑ i : Fin b, F (B.orderEmbOfFin hb i) := by
  rw [sum_orderEmbOfFin_eq hb]
  exact (Finset.sum_subset (subset_univ B) fun x _ hx => hF x hx).symm

theorem card_filter_eq_add_restrictOn (σ : Fin n → Fin s) (a : Fin s) :
    (univ.filter fun x => σ x = a).card =
      (Bᶜ.filter fun x => σ x = a).card + (univ.filter fun i => restrictOn B hb σ i = a).card := by
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_sum_compl B, add_comm (∑ x ∈ B, _)]
  congr 1
  exact (sum_orderEmbOfFin_eq hb (fun x => if σ x = a then 1 else 0)).symm

theorem restrictOn_mem {k : Fin s → ℕ} {τ σ : Fin n → Fin s} (hσ : σ ∈ fibre k B τ) :
    restrictOn B hb σ ∈ colourings (restrictedCounts k B τ) := by
  obtain ⟨hσc, hσB⟩ := mem_filter.1 hσ
  refine mem_filter.2 ⟨mem_univ _, fun a => ?_⟩
  have h := card_filter_eq_add_restrictOn hb σ a
  have hf : (Bᶜ.filter fun x => σ x = a) = Bᶜ.filter fun x => τ x = a :=
    Finset.filter_congr fun x hx => by rw [hσB x hx]
  rw [card_filter_eq_of_mem_colourings hσc a, hf] at h
  unfold restrictedCounts
  omega

theorem extendOn_mem {k : Fin s → ℕ} {τ : Fin n → Fin s}
    (hk : ∀ a, (Bᶜ.filter fun x => τ x = a).card ≤ k a) {ρ : Fin b → Fin s}
    (hρ : ρ ∈ colourings (restrictedCounts k B τ)) : extendOn B hb τ ρ ∈ fibre k B τ := by
  have hQ : ∀ x ∈ Bᶜ, extendOn B hb τ ρ x = τ x := fun x hx =>
    extendOn_of_notMem hb τ ρ (Finset.mem_compl.1 hx)
  refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun a => ?_⟩, hQ⟩
  have h := card_filter_eq_add_restrictOn hb (extendOn B hb τ ρ) a
  have hf : (Bᶜ.filter fun x => extendOn B hb τ ρ x = a) = Bᶜ.filter fun x => τ x = a :=
    Finset.filter_congr fun x hx => by rw [hQ x hx]
  rw [hf, restrictOn_extendOn, card_filter_eq_of_mem_colourings hρ a] at h
  unfold restrictedCounts at h
  have := hk a
  omega

theorem extendOn_mem_iff {k : Fin s → ℕ} {τ : Fin n → Fin s}
    (hk : ∀ a, (Bᶜ.filter fun x => τ x = a).card ≤ k a) (ρ : Fin b → Fin s) :
    extendOn B hb τ ρ ∈ fibre k B τ ↔ ρ ∈ colourings (restrictedCounts k B τ) := by
  constructor
  · intro h
    have := restrictOn_mem hb h
    rwa [restrictOn_extendOn] at this
  · exact extendOn_mem hb hk

theorem sum_eq_sum_extendOn {k : Fin s → ℕ} {τ : Fin n → Fin s} (F : (Fin n → Fin s) → ℝ)
    (hF : ∀ σ ∉ fibre k B τ, F σ = 0) : ∑ σ, F σ = ∑ ρ, F (extendOn B hb τ ρ) := by
  rw [← Finset.sum_image (s := univ) (g := extendOn B hb τ) (f := F)
    fun a _ c _ h => extendOn_injective hb τ h]
  refine (Finset.sum_subset (subset_univ _) fun σ _ hσ => hF σ fun hE => hσ ?_).symm
  refine mem_image.2 ⟨restrictOn B hb σ, mem_univ _, ?_⟩
  exact extendOn_restrictOn hb (mem_filter.1 hE).2

theorem prod_extendOn (τ : Fin n → Fin s) (A : Fin n → Fin s → ℝ) (ρ : Fin b → Fin s) :
    ∏ x, A x (extendOn B hb τ ρ x) =
      (∏ x ∈ Bᶜ, A x (τ x)) * ∏ i, restrictedField A B hb i (ρ i) := by
  rw [← Finset.prod_mul_prod_compl B, mul_comm (∏ x ∈ B, _)]
  congr 1
  · exact Finset.prod_congr rfl fun x hx => by
      rw [extendOn_of_notMem hb τ ρ (Finset.mem_compl.1 hx)]
  · rw [← prod_orderEmbOfFin_eq hb]
    exact Finset.prod_congr rfl fun i _ => by
      rw [extendOn_orderEmbOfFin]
      rfl

omit hb in
theorem card_filter_le_of_fibre_nonempty {k : Fin s → ℕ} {τ : Fin n → Fin s}
    (hne : (fibre k B τ).Nonempty) (a : Fin s) : (Bᶜ.filter fun x => τ x = a).card ≤ k a := by
  obtain ⟨σ₀, hσ₀⟩ := hne
  have hf : (Bᶜ.filter fun x => σ₀ x = a) = Bᶜ.filter fun x => τ x = a :=
    Finset.filter_congr fun x hx => by rw [(mem_filter.1 hσ₀).2 x hx]
  rw [← hf, ← card_filter_eq_of_mem_colourings (mem_filter.1 hσ₀).1 a]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (subset_univ _))

theorem sum_fibre_prod_eq {k : Fin s → ℕ} {τ : Fin n → Fin s} (A : Fin n → Fin s → ℝ)
    (hk : ∀ a, (Bᶜ.filter fun x => τ x = a).card ≤ k a) :
    ∑ ρ ∈ fibre k B τ, ∏ x, A x (ρ x) =
      (∏ x ∈ Bᶜ, A x (τ x)) * ∑ σ ∈ colourings (restrictedCounts k B τ),
        ∏ i, restrictedField A B hb i (σ i) := by
  rw [← Finset.univ_inter (fibre k B τ), ← Finset.sum_ite_mem,
    sum_eq_sum_extendOn hb (k := k) (τ := τ)
      (fun ρ => if ρ ∈ fibre k B τ then ∏ x, A x (ρ x) else 0) fun ρ hρ => ite_eq_right hρ,
    Finset.mul_sum, ← Finset.univ_inter (colourings (restrictedCounts k B τ)),
    ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun σ _ => ?_
  show (if extendOn B hb τ σ ∈ fibre k B τ then ∏ x, A x (extendOn B hb τ σ x) else 0) = _
  simp only [extendOn_mem_iff hb hk, prod_extendOn]

theorem condLaw_fieldLaw_extendOn {k : Fin s → ℕ} {τ : Fin n → Fin s}
    {A : Fin n → Fin s → ℝ} (hA : ∀ x a, 0 < A x a) (hne : (fibre k B τ).Nonempty)
    (ρ : Fin b → Fin s) :
    condLaw (fieldLaw k A) (fibre k B τ) (extendOn B hb τ ρ) =
      fieldLaw (restrictedCounts k B τ) (restrictedField A B hb) ρ := by
  have hk := card_filter_le_of_fibre_nonempty hne
  have hcQ : 0 < ∏ x ∈ Bᶜ, A x (τ x) := Finset.prod_pos fun x _ => hA x (τ x)
  have hZ : 0 < ∑ ρ ∈ colourings k, ∏ x, A x (ρ x) := by
    obtain ⟨σ₀, hσ₀⟩ := hne
    exact Finset.sum_pos (fun ρ _ => Finset.prod_pos fun x _ => hA x (ρ x))
      ⟨σ₀, (mem_filter.1 hσ₀).1⟩
  have hZ' : 0 < ∑ σ ∈ colourings (restrictedCounts k B τ),
      ∏ i, restrictedField A B hb i (σ i) := by
    obtain ⟨σ₀, hσ₀⟩ := hne
    exact Finset.sum_pos (fun σ _ => Finset.prod_pos fun i _ => hA _ _)
      ⟨_, restrictOn_mem hb hσ₀⟩
  have hsum : ∑ ρ ∈ fibre k B τ, fieldLaw k A ρ =
      (∑ ρ ∈ fibre k B τ, ∏ x, A x (ρ x)) / ∑ ρ ∈ colourings k, ∏ x, A x (ρ x) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    unfold fieldLaw
    rw [ite_eq_left (mem_filter.1 hρ).1]
  unfold condLaw
  by_cases hσ : ρ ∈ colourings (restrictedCounts k B τ)
  · have hmem := (extendOn_mem_iff hb hk ρ).2 hσ
    rw [ite_eq_left hmem, hsum, sum_fibre_prod_eq hb A hk]
    unfold fieldLaw
    rw [ite_eq_left (mem_filter.1 hmem).1, ite_eq_left hσ, prod_extendOn]
    have h1 := hcQ.ne'
    have h2 := hZ.ne'
    have h3 := hZ'.ne'
    field_simp
  · rw [ite_eq_right fun h => hσ ((extendOn_mem_iff hb hk ρ).1 h)]
    unfold fieldLaw
    rw [ite_eq_right hσ]

omit hb in
theorem condLaw_fieldLaw_eq_zero {k : Fin s → ℕ} {τ : Fin n → Fin s} {A : Fin n → Fin s → ℝ}
    {σ : Fin n → Fin s} (h : σ ∉ fibre k B τ) :
    condLaw (fieldLaw k A) (fibre k B τ) σ = 0 := by
  unfold condLaw
  rw [ite_eq_right h]

theorem ent_condLaw_fieldLaw {k : Fin s → ℕ} {τ : Fin n → Fin s} {A : Fin n → Fin s → ℝ}
    (hA : ∀ x a, 0 < A x a) (hne : (fibre k B τ).Nonempty) (F : (Fin n → Fin s) → ℝ) :
    ent (condLaw (fieldLaw k A) (fibre k B τ)) F =
      ent (fieldLaw (restrictedCounts k B τ) (restrictedField A B hb))
        (fun ρ => F (extendOn B hb τ ρ)) := by
  unfold ent
  rw [sum_eq_sum_extendOn hb (k := k) (τ := τ)
      (fun σ => condLaw (fieldLaw k A) (fibre k B τ) σ * (F σ * Real.log (F σ)))
      (fun σ h => by rw [condLaw_fieldLaw_eq_zero h, zero_mul]),
    sum_eq_sum_extendOn hb (k := k) (τ := τ)
      (fun σ => condLaw (fieldLaw k A) (fibre k B τ) σ * F σ)
      (fun σ h => by rw [condLaw_fieldLaw_eq_zero h, zero_mul])]
  simp only [condLaw_fieldLaw_extendOn hb hA hne]

theorem swap_extendOn (τ : Fin n → Fin s) (ρ : Fin b → Fin s) (i j : Fin b) :
    extendOn B hb τ ρ ∘ Equiv.swap (B.orderEmbOfFin hb i) (B.orderEmbOfFin hb j) =
      extendOn B hb τ (ρ ∘ Equiv.swap i j) := by
  funext x
  simp only [Function.comp_apply]
  by_cases hx : x ∈ B
  · obtain ⟨l, rfl⟩ : ∃ l, B.orderEmbOfFin hb l = x := ⟨_, orderEmbOfFin_symm_apply hb hx⟩
    rw [(B.orderEmbOfFin hb).injective.swap_apply, extendOn_orderEmbOfFin,
      extendOn_orderEmbOfFin]
    rfl
  · have hi : x ≠ B.orderEmbOfFin hb i := fun h => hx (h ▸ B.orderEmbOfFin_mem hb i)
    have hj : x ≠ B.orderEmbOfFin hb j := fun h => hx (h ▸ B.orderEmbOfFin_mem hb j)
    rw [Equiv.swap_apply_of_ne_of_ne hi hj, extendOn_of_notMem hb _ _ hx,
      extendOn_of_notMem hb _ _ hx]

theorem sum_kronReduction_condLaw_eq {k : Fin s → ℕ} {τ : Fin n → Fin s}
    {A : Fin n → Fin s → ℝ} (hA : ∀ x a, 0 < A x a) (hne : (fibre k B τ).Nonempty)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) (f : (Fin n → Fin s) → ℝ) :
    ∑ x, ∑ y, (if x < y then kronReduction w B x y *
      ((∑ σ, condLaw (fieldLaw k A) (fibre k B τ) σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 /
        (A x (σ x) * A y (σ y))) / 2) else 0) =
    fieldDirichletForm (restrictedCounts k B τ) (restrictedField A B hb)
      (reducedWeight w B hb) (fun ρ => f (extendOn B hb τ ρ)) := by
  have hinner : ∀ i j : Fin b, ∑ σ, condLaw (fieldLaw k A) (fibre k B τ) σ *
      (f σ - f (σ ∘ Equiv.swap (B.orderEmbOfFin hb i) (B.orderEmbOfFin hb j))) ^ 2 /
        (A (B.orderEmbOfFin hb i) (σ (B.orderEmbOfFin hb i)) *
          A (B.orderEmbOfFin hb j) (σ (B.orderEmbOfFin hb j))) =
      ∑ ρ, fieldLaw (restrictedCounts k B τ) (restrictedField A B hb) ρ *
        (f (extendOn B hb τ ρ) - f (extendOn B hb τ (ρ ∘ Equiv.swap i j))) ^ 2 /
          (restrictedField A B hb i (ρ i) * restrictedField A B hb j (ρ j)) := by
    intro i j
    rw [sum_eq_sum_extendOn hb (k := k) (τ := τ)]
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [condLaw_fieldLaw_extendOn hb hA hne, swap_extendOn, extendOn_orderEmbOfFin,
        extendOn_orderEmbOfFin]
      rfl
    · intro σ h
      rw [condLaw_fieldLaw_eq_zero h]
      simp
  unfold fieldDirichletForm
  rw [sum_eq_sum_orderEmbOfFin_of_zero hb]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_eq_sum_orderEmbOfFin_of_zero hb]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hinner i j]
      simp only [(B.orderEmbOfFin hb).lt_iff_lt]
      rfl
    · intro y hy
      simp only [kronReduction_eq_zero hw (fun h => hy h.2), zero_mul, ite_self]
  · intro x hx
    exact Finset.sum_eq_zero fun y _ => by
      simp only [kronReduction_eq_zero hw (fun h => hx h.1), zero_mul, ite_self]

end

end B0167
