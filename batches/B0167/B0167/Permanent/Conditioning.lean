module

public import B0167.Permanent.Labelling

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n s : ℕ}

def freeSiteEquiv (Q : Finset (Fin n)) :
    Fin (Fintype.card {x : Fin n // x ∉ Q}) ≃ {x : Fin n // x ∉ Q} :=
  (Fintype.equivFin _).symm

def restrictSites (Q : Finset (Fin n)) (σ : Fin n → Fin s) :
    Fin (Fintype.card {x : Fin n // x ∉ Q}) → Fin s :=
  fun i => σ (freeSiteEquiv Q i).1

def extendSites (Q : Finset (Fin n)) (τ : Fin n → Fin s)
    (σ : Fin (Fintype.card {x : Fin n // x ∉ Q}) → Fin s) : Fin n → Fin s :=
  fun x => if h : x ∈ Q then τ x else σ ((freeSiteEquiv Q).symm ⟨x, h⟩)

def reducedCounts (Q : Finset (Fin n)) (τ : Fin n → Fin s) (k : Fin s → ℕ) (a : Fin s) : ℕ :=
  k a - (Q.filter fun x => τ x = a).card

def restrictField (Q : Finset (Fin n)) (A : Fin n → Fin s → ℝ)
    (i : Fin (Fintype.card {x : Fin n // x ∉ Q})) (a : Fin s) : ℝ :=
  A (freeSiteEquiv Q i).1 a

theorem restrictSites_extendSites (Q : Finset (Fin n)) (τ : Fin n → Fin s)
    (σ : Fin (Fintype.card {x : Fin n // x ∉ Q}) → Fin s) :
    restrictSites Q (extendSites Q τ σ) = σ := by
  funext i
  simp only [restrictSites, extendSites, dite_eq_right (freeSiteEquiv Q i).2, Subtype.coe_eta,
    Equiv.symm_apply_apply]

theorem extendSites_restrictSites (Q : Finset (Fin n)) {τ σ : Fin n → Fin s}
    (hσ : ∀ x ∈ Q, σ x = τ x) : extendSites Q τ (restrictSites Q σ) = σ := by
  funext x
  by_cases h : x ∈ Q
  · simp only [extendSites, dite_eq_left h, hσ x h]
  · simp only [extendSites, dite_eq_right h, restrictSites, Equiv.apply_symm_apply]

theorem extendSites_injective (Q : Finset (Fin n)) (τ : Fin n → Fin s) :
    Function.Injective (extendSites Q τ) := fun σ σ' h => by
  rw [← restrictSites_extendSites Q τ σ, h, restrictSites_extendSites]

theorem sum_eq_sum_add_sum_freeSiteEquiv {M : Type} [AddCommMonoid M] (Q : Finset (Fin n))
    (f : Fin n → M) : ∑ x, f x = ∑ x ∈ Q, f x + ∑ i, f (freeSiteEquiv Q i).1 := by
  rw [← Finset.sum_add_sum_compl Q f]
  congr 1
  rw [Finset.sum_subtype Qᶜ (p := fun x => x ∉ Q) (fun x => Finset.mem_compl) f]
  exact (Equiv.sum_comp (freeSiteEquiv Q) fun y => f y.1).symm

theorem prod_eq_prod_mul_prod_freeSiteEquiv (Q : Finset (Fin n)) (f : Fin n → ℝ) :
    ∏ x, f x = (∏ x ∈ Q, f x) * ∏ i, f (freeSiteEquiv Q i).1 := by
  rw [← Finset.prod_mul_prod_compl Q f]
  congr 1
  rw [Finset.prod_subtype Qᶜ (p := fun x => x ∉ Q) (fun x => Finset.mem_compl) f]
  exact (Equiv.prod_comp (freeSiteEquiv Q) fun y => f y.1).symm

theorem sum_sdiff_eq_sum_freeSiteEquiv (Q : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ x ∈ univ \ Q, f x = ∑ i, f (freeSiteEquiv Q i).1 := by
  rw [← Finset.compl_eq_univ_sdiff,
    Finset.sum_subtype Qᶜ (p := fun x => x ∉ Q) (fun x => Finset.mem_compl) f]
  exact (Equiv.sum_comp (freeSiteEquiv Q) fun y => f y.1).symm

theorem card_filter_eq_add (Q : Finset (Fin n)) (σ : Fin n → Fin s) (a : Fin s) :
    (univ.filter fun x => σ x = a).card =
      (Q.filter fun x => σ x = a).card + (univ.filter fun i => restrictSites Q σ i = a).card := by
  simp only [Finset.card_filter]
  exact sum_eq_sum_add_sum_freeSiteEquiv Q fun x => if σ x = a then 1 else 0

theorem filter_eq_of_agree {Q : Finset (Fin n)} {σ τ : Fin n → Fin s} (hσ : ∀ x ∈ Q, σ x = τ x)
    (a : Fin s) : (Q.filter fun x => σ x = a) = Q.filter fun x => τ x = a :=
  Finset.filter_congr fun x hx => by rw [hσ x hx]

theorem restrictSites_mem {Q : Finset (Fin n)} {τ : Fin n → Fin s} {k : Fin s → ℕ}
    {σ : Fin n → Fin s} (hσ : σ ∈ colourings k) (hQ : ∀ x ∈ Q, σ x = τ x) :
    restrictSites Q σ ∈ colourings (reducedCounts Q τ k) := by
  refine mem_filter.2 ⟨mem_univ _, fun a => ?_⟩
  have h := card_filter_eq_add Q σ a
  rw [card_filter_eq_of_mem_colourings hσ a, filter_eq_of_agree hQ a] at h
  unfold reducedCounts
  omega

theorem extendSites_mem {Q : Finset (Fin n)} {τ : Fin n → Fin s} {k : Fin s → ℕ}
    (hk : ∀ a, (Q.filter fun x => τ x = a).card ≤ k a)
    {σ : Fin (Fintype.card {x : Fin n // x ∉ Q}) → Fin s}
    (hσ : σ ∈ colourings (reducedCounts Q τ k)) :
    extendSites Q τ σ ∈ (colourings k).filter fun ρ => ∀ x ∈ Q, ρ x = τ x := by
  have hQ : ∀ x ∈ Q, extendSites Q τ σ x = τ x := fun x hx => by
    simp only [extendSites, dite_eq_left hx]
  refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun a => ?_⟩, hQ⟩
  have h := card_filter_eq_add Q (extendSites Q τ σ) a
  rw [filter_eq_of_agree hQ a, restrictSites_extendSites,
    card_filter_eq_of_mem_colourings hσ a] at h
  unfold reducedCounts at h
  have := hk a
  omega

theorem sum_eq_sum_extendSites {Q : Finset (Fin n)} {τ : Fin n → Fin s} {k : Fin s → ℕ}
    (F : (Fin n → Fin s) → ℝ)
    (hF : ∀ σ ∉ (colourings k).filter (fun ρ => ∀ x ∈ Q, ρ x = τ x), F σ = 0) :
    ∑ σ, F σ = ∑ σ', F (extendSites Q τ σ') := by
  rw [← Finset.sum_image (s := univ) (g := extendSites Q τ) (f := F)
    fun a _ b _ h => extendSites_injective Q τ h]
  refine (Finset.sum_subset (subset_univ _) fun σ _ hσ => hF σ fun hE => hσ ?_).symm
  refine mem_image.2 ⟨restrictSites Q σ, mem_univ _, ?_⟩
  exact extendSites_restrictSites Q (mem_filter.1 hE).2

theorem prod_extendSites (Q : Finset (Fin n)) (τ : Fin n → Fin s) (A : Fin n → Fin s → ℝ)
    (σ : Fin (Fintype.card {x : Fin n // x ∉ Q}) → Fin s) :
    ∏ x, A x (extendSites Q τ σ x) = (∏ x ∈ Q, A x (τ x)) * ∏ i, restrictField Q A i (σ i) := by
  rw [prod_eq_prod_mul_prod_freeSiteEquiv Q]
  congr 1
  · exact Finset.prod_congr rfl fun x hx => by simp only [extendSites, dite_eq_left hx]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have := congrFun (restrictSites_extendSites Q τ σ) i
    simp only [restrictSites] at this
    simp only [restrictField, this]

theorem card_filter_le_of_nonempty {Q : Finset (Fin n)} {τ : Fin n → Fin s} {k : Fin s → ℕ}
    (hne : ((colourings k).filter fun ρ => ∀ x ∈ Q, ρ x = τ x).Nonempty) (a : Fin s) :
    (Q.filter fun x => τ x = a).card ≤ k a := by
  obtain ⟨σ₀, hσ₀⟩ := hne
  rw [← filter_eq_of_agree (mem_filter.1 hσ₀).2 a,
    ← card_filter_eq_of_mem_colourings (mem_filter.1 hσ₀).1 a]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (subset_univ Q))

theorem extendSites_mem_iff {Q : Finset (Fin n)} {τ : Fin n → Fin s} {k : Fin s → ℕ}
    (hk : ∀ a, (Q.filter fun x => τ x = a).card ≤ k a)
    (σ : Fin (Fintype.card {x : Fin n // x ∉ Q}) → Fin s) :
    extendSites Q τ σ ∈ (colourings k).filter (fun ρ => ∀ x ∈ Q, ρ x = τ x) ↔
      σ ∈ colourings (reducedCounts Q τ k) := by
  constructor
  · intro h
    have := restrictSites_mem (mem_filter.1 h).1 (mem_filter.1 h).2
    rwa [restrictSites_extendSites] at this
  · exact extendSites_mem hk

theorem sum_filter_prod_eq {Q : Finset (Fin n)} {τ : Fin n → Fin s} {k : Fin s → ℕ}
    (A : Fin n → Fin s → ℝ) (hk : ∀ a, (Q.filter fun x => τ x = a).card ≤ k a) :
    ∑ ρ ∈ (colourings k).filter (fun ρ => ∀ x ∈ Q, ρ x = τ x), ∏ x, A x (ρ x) =
      (∏ x ∈ Q, A x (τ x)) * ∑ σ ∈ colourings (reducedCounts Q τ k),
        ∏ i, restrictField Q A i (σ i) := by
  rw [← Finset.univ_inter ((colourings k).filter fun ρ => ∀ x ∈ Q, ρ x = τ x),
    ← Finset.sum_ite_mem,
    sum_eq_sum_extendSites (k := k) (Q := Q) (τ := τ)
      (fun ρ => if ρ ∈ (colourings k).filter (fun ρ => ∀ x ∈ Q, ρ x = τ x) then
        ∏ x, A x (ρ x) else 0) fun ρ hρ => ite_eq_right hρ,
    Finset.mul_sum, ← Finset.univ_inter (colourings (reducedCounts Q τ k)),
    ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun σ _ => ?_
  show (if extendSites Q τ σ ∈ (colourings k).filter (fun ρ => ∀ x ∈ Q, ρ x = τ x) then
    ∏ x, A x (extendSites Q τ σ x) else 0) = _
  simp only [extendSites_mem_iff hk, prod_extendSites]

theorem condLaw_fieldLaw_extendSites {Q : Finset (Fin n)} {τ : Fin n → Fin s} {k : Fin s → ℕ}
    {A : Fin n → Fin s → ℝ} (hA : ∀ x a, 0 < A x a)
    (hne : ((colourings k).filter fun ρ => ∀ x ∈ Q, ρ x = τ x).Nonempty)
    (σ : Fin (Fintype.card {x : Fin n // x ∉ Q}) → Fin s) :
    condLaw (fieldLaw k A) ((colourings k).filter fun ρ => ∀ x ∈ Q, ρ x = τ x)
        (extendSites Q τ σ) =
      fieldLaw (reducedCounts Q τ k) (restrictField Q A) σ := by
  have hk := card_filter_le_of_nonempty hne
  have hcQ : 0 < ∏ x ∈ Q, A x (τ x) := Finset.prod_pos fun x _ => hA x (τ x)
  have hZ : 0 < ∑ ρ ∈ colourings k, ∏ x, A x (ρ x) := by
    obtain ⟨σ₀, hσ₀⟩ := hne
    exact Finset.sum_pos (fun ρ _ => Finset.prod_pos fun x _ => hA x (ρ x))
      ⟨σ₀, (mem_filter.1 hσ₀).1⟩
  have hZ' : 0 < ∑ σ ∈ colourings (reducedCounts Q τ k), ∏ i, restrictField Q A i (σ i) := by
    obtain ⟨σ₀, hσ₀⟩ := hne
    exact Finset.sum_pos (fun σ _ => Finset.prod_pos fun i _ => hA _ _)
      ⟨_, restrictSites_mem (mem_filter.1 hσ₀).1 (mem_filter.1 hσ₀).2⟩
  have hsum : ∑ ρ ∈ (colourings k).filter (fun ρ => ∀ x ∈ Q, ρ x = τ x), fieldLaw k A ρ =
      (∑ ρ ∈ (colourings k).filter (fun ρ => ∀ x ∈ Q, ρ x = τ x), ∏ x, A x (ρ x)) /
        ∑ ρ ∈ colourings k, ∏ x, A x (ρ x) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    unfold fieldLaw
    rw [ite_eq_left (mem_filter.1 hρ).1]
  unfold condLaw
  by_cases hσ : σ ∈ colourings (reducedCounts Q τ k)
  · have hmem := (extendSites_mem_iff hk σ).2 hσ
    rw [ite_eq_left hmem, hsum, sum_filter_prod_eq A hk]
    unfold fieldLaw
    rw [ite_eq_left (mem_filter.1 hmem).1, ite_eq_left hσ, prod_extendSites]
    have h1 := hcQ.ne'
    have h2 := hZ.ne'
    have h3 := hZ'.ne'
    field_simp
  · rw [ite_eq_right fun h => hσ ((extendSites_mem_iff hk σ).1 h)]
    unfold fieldLaw
    rw [ite_eq_right hσ]

theorem siteMarginal_extendSites {Q : Finset (Fin n)} {τ : Fin n → Fin s} {k : Fin s → ℕ}
    {ν : (Fin n → Fin s) → ℝ}
    (hν : ∀ σ ∉ (colourings k).filter (fun ρ => ∀ x ∈ Q, ρ x = τ x), ν σ = 0)
    (i : Fin (Fintype.card {x : Fin n // x ∉ Q})) (a : Fin s) :
    siteMarginal ν (freeSiteEquiv Q i).1 a = siteMarginal (fun σ => ν (extendSites Q τ σ)) i a := by
  unfold siteMarginal
  rw [sum_eq_sum_extendSites (k := k) (Q := Q) (τ := τ)
    (fun σ => if σ (freeSiteEquiv Q i).1 = a then ν σ else 0) fun σ hσ => by
      simp only [hν σ hσ, ite_self]]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have := congrFun (restrictSites_extendSites Q τ σ) i
  simp only [restrictSites] at this
  simp only [this]

theorem site_entropy_colouring_of_rowEntropy (hD : RowEntropyPermanent) :
    SiteEntropyColouring := by
  intro K hK n s k A hA Q τ E hne ν hν hsupp
  simp only [E] at hne hsupp ⊢
  have hApos : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  have hk := card_filter_le_of_nonempty hne
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin n → Fin s) → ℝ,
      μ = condLaw (fieldLaw k A) ((colourings k).filter fun ρ => ∀ x ∈ Q, ρ x = τ x) :=
    ⟨_, rfl⟩
  rw [← hμ]
  obtain ⟨ν', hν'⟩ : ∃ ν' : (Fin (Fintype.card {x : Fin n // x ∉ Q}) → Fin s) → ℝ,
      ν' = fun σ => ν (extendSites Q τ σ) := ⟨_, rfl⟩
  have hν'apply : ∀ σ, ν' σ = ν (extendSites Q τ σ) := fun σ => by rw [hν']
  have hμ' : ∀ σ, μ (extendSites Q τ σ) = fieldLaw (reducedCounts Q τ k) (restrictField Q A) σ :=
    fun σ => by rw [hμ]; exact condLaw_fieldLaw_extendSites hApos hne σ
  have hμsupp : ∀ σ ∉ (colourings k).filter (fun ρ => ∀ x ∈ Q, ρ x = τ x), μ σ = 0 :=
    fun σ hσ => by rw [hμ, condLaw, ite_eq_right hσ]
  have hν'supp : ∀ σ ∉ colourings (reducedCounts Q τ k), ν' σ = 0 := fun σ hσ => by
    rw [hν'apply]
    exact hsupp _ fun h => hσ ((extendSites_mem_iff hk σ).1 h)
  have hν'law : IsLaw ν' := by
    refine ⟨fun σ => by rw [hν'apply]; exact hν.1 _, ?_⟩
    rw [← hν.2, sum_eq_sum_extendSites (k := k) (Q := Q) (τ := τ) ν hsupp]
    exact Finset.sum_congr rfl fun σ _ => hν'apply σ
  have hne' : (colourings (n := Fintype.card {x : Fin n // x ∉ Q})
      (reducedCounts Q τ k)).Nonempty := by
    obtain ⟨σ₀, hσ₀⟩ := hne
    exact ⟨_, restrictSites_mem (mem_filter.1 hσ₀).1 (mem_filter.1 hσ₀).2⟩
  have hred := siteEntropy_colouring_univ hD hK (A := restrictField Q A) (fun i a => hA _ a) hne'
    hν'law hν'supp
  have hleft : ∑ x ∈ univ \ Q, relEntropy (siteMarginal ν x) (siteMarginal μ x) =
      ∑ i, relEntropy (siteMarginal ν' i)
        (siteMarginal (fieldLaw (reducedCounts Q τ k) (restrictField Q A)) i) := by
    rw [sum_sdiff_eq_sum_freeSiteEquiv]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : siteMarginal ν (freeSiteEquiv Q i).1 = siteMarginal ν' i := funext fun a => by
      rw [siteMarginal_extendSites hsupp i a, hν']
    have e2 : siteMarginal μ (freeSiteEquiv Q i).1 =
        siteMarginal (fieldLaw (reducedCounts Q τ k) (restrictField Q A)) i := funext fun a => by
      rw [siteMarginal_extendSites (k := k) (τ := τ) hμsupp i a]
      unfold siteMarginal
      exact Finset.sum_congr rfl fun σ _ => by simp only [hμ' σ]
    rw [e1, e2]
  have hright : relEntropy ν μ =
      relEntropy ν' (fieldLaw (reducedCounts Q τ k) (restrictField Q A)) := by
    unfold relEntropy
    rw [sum_eq_sum_extendSites (k := k) (Q := Q) (τ := τ) (fun σ => ν σ * log (ν σ / μ σ))
      fun σ hσ => by simp only [hsupp σ hσ, zero_mul]]
    exact Finset.sum_congr rfl fun σ _ => by simp only [hμ' σ, hν'apply]
  rw [hleft, hright]
  exact hred

end

end B0167
