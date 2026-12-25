module

public import B0117.Labelling
public import B0117.OrbitCorrection

@[expose] public section

namespace B0117

open B0055

open Finset Function

open scoped Classical

end B0117

namespace B0055.Labelling

open Finset Function

open scoped Classical

variable {Λ : Type} {d : ℕ}

theorem permLabel_one (L : Labelling Λ d) : L.permLabel 1 = L := by
  funext B
  simp only [permLabel]
  congr 1
  ext i
  simp [mem_map_equiv]

theorem permLabel_mul (L : Labelling Λ d) (σ τ : Equiv.Perm (Fin d)) :
    L.permLabel (σ * τ) = (L.permLabel τ).permLabel σ := by
  funext B
  simp only [permLabel]
  congr 1
  ext i
  simp [mem_map_equiv, Equiv.Perm.mul_apply]

theorem permLabel_inv_of_eq {L : Labelling Λ d} {v : Equiv.Perm (Fin d)}
    (h : L.permLabel v = L) : L.permLabel v⁻¹ = L := by
  have := congrArg (Labelling.permLabel v⁻¹) h
  rw [← permLabel_mul, inv_mul_cancel, permLabel_one] at this
  exact this.symm

theorem permLabel_mul_of_eq {L : Labelling Λ d} {v w : Equiv.Perm (Fin d)}
    (hv : L.permLabel v = L) (hw : L.permLabel w = L) : L.permLabel (v * w) = L := by
  rw [permLabel_mul, hw, hv]

theorem apply_map_of_permLabel_eq {L : Labelling Λ d} {u : Equiv.Perm (Fin d)}
    (h : L.permLabel u = L) (B : Finset (Fin d)) : L (B.map u.toEmbedding) = L B := by
  have := congrFun h (B.map u.toEmbedding)
  simp only [permLabel] at this
  rw [Term.map_map_symm] at this
  exact this.symm

theorem mem_supp_map_of_permLabel_eq {L : Labelling Λ d} {u : Equiv.Perm (Fin d)}
    (h : L.permLabel u = L) {B : Finset (Fin d)} (hB : B ∈ L.supp) :
    B.map u.toEmbedding ∈ L.supp := by
  rw [mem_supp, apply_map_of_permLabel_eq h]
  exact mem_supp.1 hB

theorem permLabel_eq_self_of_maps {L : Labelling Λ d} {v : Equiv.Perm (Fin d)}
    (h : ∀ C ∈ L.supp, C.map v.toEmbedding ∈ L.supp ∧ L (C.map v.toEmbedding) = L C) :
    L.permLabel v = L := by
  have himg : L.supp.image (fun C => C.map v.toEmbedding) = L.supp := by
    refine eq_of_subset_of_card_le (fun C hC => ?_) ?_
    · obtain ⟨C₀, hC₀, rfl⟩ := mem_image.1 hC
      exact (h C₀ hC₀).1
    · rw [card_image_of_injective _ fun _ _ hh => Finset.map_injective _ hh]
  funext C
  simp only [permLabel]
  have e : (C.map v.symm.toEmbedding).map v.toEmbedding = C := by
    have := Term.map_map_symm C v.symm
    rwa [Equiv.symm_symm] at this
  by_cases hC₀ : C.map v.symm.toEmbedding ∈ L.supp
  · have := (h _ hC₀).2
    rw [e] at this
    exact this.symm
  · rw [eq_none_of_notMem_supp hC₀]
    refine (eq_none_of_notMem_supp fun hC => ?_).symm
    rw [← himg] at hC
    obtain ⟨C₁, hC₁, hC₁e⟩ := mem_image.1 hC
    have : C₁ = C.map v.symm.toEmbedding := by
      rw [← hC₁e]
      exact (Term.map_map_symm C₁ v).symm
    exact hC₀ (this ▸ hC₁)

end B0055.Labelling

namespace B0117

open B0055

open Finset Function

open scoped Classical

variable {Λ : Type} {d : ℕ}

open B0055.Labelling

def IsBalancedLabelling (L : Labelling Λ d) : Prop :=
  ∃ J : Finset (Fin d), L.supp = {J, Jᶜ} ∧ L J = L Jᶜ ∧ J.card = Jᶜ.card

theorem exists_fixing_factors {L : Labelling Λ d} (hL : IsPartition univ L.supp)
    (h2 : 2 ≤ L.supp.card) (hne : ¬IsBalancedLabelling L) {u : Equiv.Perm (Fin d)}
    (hu : L.permLabel u = L) :
    ∃ v w : Equiv.Perm (Fin d), L.permLabel v = L ∧ L.permLabel w = L ∧ u = v * w ∧
      (∃ l, v l = l) ∧ ∃ l, w l = l := by
  have hdisj : ∀ B ∈ L.supp, ∀ C ∈ L.supp, B ≠ C → ∀ i ∈ C, i ∉ B := fun B hB C hC hBC i hi hiB =>
    disjoint_left.1 (hL.disjoint B hB C hC hBC) hiB hi
  by_cases h1 : ∃ B ∈ L.supp, B.map u.toEmbedding = B
  · obtain ⟨B, hB, hBu⟩ := h1
    obtain ⟨u₁, hu₁B, hu₁c⟩ := exists_perm_restrict (mem_iff_apply_mem_of_map_eq hBu)
    have hv : L.permLabel u₁ = L := by
      refine permLabel_eq_self_of_maps fun C hC => ?_
      have : C.map u₁.toEmbedding = C := by
        by_cases hCB : C = B
        · subst hCB
          exact map_eq_of_forall_mem rfl fun i hi => by
            rw [hu₁B i hi]; exact (mem_iff_apply_mem_of_map_eq hBu i).1 hi
        · exact map_eq_of_fix fun i hi => hu₁c i (hdisj B hB C hC (Ne.symm hCB) i hi)
      rw [this]; exact ⟨hC, rfl⟩
    refine ⟨u₁, u₁⁻¹ * u, hv, permLabel_mul_of_eq (permLabel_inv_of_eq hv) hu,
      (mul_inv_cancel_left u₁ u).symm, ?_, ?_⟩
    · obtain ⟨C, hC, hCB⟩ := exists_mem_ne h2 B
      obtain ⟨i, hi⟩ := hL.nonempty C hC
      exact ⟨i, hu₁c i (hdisj B hB C hC (Ne.symm hCB) i hi)⟩
    · obtain ⟨i, hi⟩ := hL.nonempty B hB
      exact ⟨i, by rw [Equiv.Perm.mul_apply, ← hu₁B i hi]; simp⟩
  simp only [not_exists, not_and] at h1
  by_cases h3 : ∃ B ∈ L.supp, B ∪ B.map u.toEmbedding ≠ univ
  · obtain ⟨B, hB, hBU⟩ := h3
    set B' := B.map u.toEmbedding with hB'def
    have hB' : B' ∈ L.supp := mem_supp_map_of_permLabel_eq hu hB
    have hBB' : B ≠ B' := fun h => h1 B hB h.symm
    have huB : ∀ x ∈ B, u x ∈ B' := fun x hx => mem_map_of_mem _ hx
    have huB' : ∀ x ∈ B', u⁻¹ x ∈ B := fun x hx => by
      rw [hB'def, mem_map_equiv] at hx; exact hx
    have hnB : ∀ x ∈ B', x ∉ B := fun x hx hxB => hdisj B' hB' B hB (Ne.symm hBB') x hxB hx
    let f : Fin d → Fin d := fun x => if x ∈ B then u x else if x ∈ B' then u⁻¹ x else x
    have hf : Involutive f := by
      intro x
      by_cases hx : x ∈ B
      · have h4 := huB x hx
        have h5 := hnB _ h4
        simp only [f, hx, h4, h5, ↓reduceIte, perm_inv_apply]
      · by_cases hx' : x ∈ B'
        · have h4 := huB' x hx'
          simp only [f, hx, hx', h4, ↓reduceIte, perm_apply_inv]
        · simp only [f, hx, hx', ↓reduceIte]
    let ρ := hf.toPerm f
    have hρ : ∀ x, ρ x = f x := fun x => rfl
    have hρρ : ρ * ρ = 1 := by
      ext x; simp only [Equiv.Perm.mul_apply, hρ, Equiv.Perm.one_apply]; exact congrArg _ (hf x)
    have hρL : L.permLabel ρ = L := by
      refine permLabel_eq_self_of_maps fun C hC => ?_
      by_cases hCB : C = B
      · subst hCB
        have : C.map ρ.toEmbedding = B' := map_eq_of_forall_mem (by rw [hB'def, card_map])
          fun i hi => by rw [hρ]; simp only [f, hi, ↓reduceIte]; exact huB i hi
        rw [this]
        exact ⟨hB', apply_map_of_permLabel_eq hu C⟩
      · by_cases hCB' : C = B'
        · rw [hCB']
          have : B'.map ρ.toEmbedding = B := map_eq_of_forall_mem (by rw [hB'def, card_map])
            fun i hi => by rw [hρ]; simp only [f, hnB i hi, hi, ↓reduceIte]; exact huB' i hi
          rw [this]
          exact ⟨hB, (apply_map_of_permLabel_eq hu B).symm⟩
        · have : C.map ρ.toEmbedding = C := map_eq_of_fix fun i hi => by
            rw [hρ]
            simp only [f, hdisj B hB C hC (Ne.symm hCB) i hi,
              hdisj B' hB' C hC (Ne.symm hCB') i hi, ↓reduceIte]
          rw [this]; exact ⟨hC, rfl⟩
    refine ⟨ρ, ρ * u, hρL, permLabel_mul_of_eq hρL hu, by rw [← mul_assoc, hρρ, one_mul],
      ?_, ?_⟩
    · obtain ⟨l, hl⟩ : ∃ l, l ∉ B ∪ B' := by
        by_contra hn
        simp only [not_exists, not_not] at hn
        exact hBU (eq_univ_of_forall hn)
      rw [mem_union, not_or] at hl
      exact ⟨l, by rw [hρ]; simp only [f, hl.1, hl.2, ↓reduceIte]⟩
    · obtain ⟨i, hi⟩ := hL.nonempty B hB
      refine ⟨i, ?_⟩
      rw [Equiv.Perm.mul_apply, hρ]
      simp only [f, hnB _ (huB i hi), huB i hi, ↓reduceIte]
      simp
  simp only [not_exists, not_and, not_not] at h3
  exfalso
  obtain ⟨B, hB⟩ : L.supp.Nonempty := card_pos.1 (by omega)
  have hB' := mem_supp_map_of_permLabel_eq hu hB
  have hBB' : B ≠ B.map u.toEmbedding := fun h => h1 B hB h.symm
  have hcomp : B.map u.toEmbedding = Bᶜ := by
    ext i
    rw [mem_compl]
    constructor
    · intro hi hiB
      exact hdisj _ hB' B hB (Ne.symm hBB') i hiB hi
    · intro hi
      have := h3 B hB ▸ mem_univ i
      rcases mem_union.1 this with h | h
      · exact absurd h hi
      · exact h
  refine hne ⟨B, ?_, ?_, ?_⟩
  · ext C
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hC
      obtain ⟨i, hi⟩ := hL.nonempty C hC
      by_cases hiB : i ∈ B
      · exact Or.inl (hL.eq_of_mem hC hB hi hiB)
      · exact Or.inr (hL.eq_of_mem hC (hcomp ▸ hB') hi (mem_compl.2 hiB))
    · rintro (rfl | rfl)
      · exact hB
      · rw [← hcomp]; exact hB'
  · rw [← hcomp]; exact (apply_map_of_permLabel_eq hu B).symm
  · rw [← hcomp, card_map]

theorem exists_fixing_factors_of_map_eq {L : Labelling Λ d} (hL : IsPartition univ L.supp)
    (h2 : 2 ≤ L.supp.card) {u : Equiv.Perm (Fin d)} (hu : L.permLabel u = L)
    {B : Finset (Fin d)} (hB : B ∈ L.supp) (hBu : B.map u.toEmbedding = B) :
    ∃ v w : Equiv.Perm (Fin d), L.permLabel v = L ∧ L.permLabel w = L ∧ u = v * w ∧
      (∃ l, v l = l) ∧ ∃ l, w l = l := by
  have hdisj : ∀ B ∈ L.supp, ∀ C ∈ L.supp, B ≠ C → ∀ i ∈ C, i ∉ B := fun B hB C hC hBC i hi hiB =>
    disjoint_left.1 (hL.disjoint B hB C hC hBC) hiB hi
  obtain ⟨u₁, hu₁B, hu₁c⟩ := exists_perm_restrict (mem_iff_apply_mem_of_map_eq hBu)
  have hv : L.permLabel u₁ = L := by
    refine permLabel_eq_self_of_maps fun C hC => ?_
    have : C.map u₁.toEmbedding = C := by
      by_cases hCB : C = B
      · subst hCB
        exact map_eq_of_forall_mem rfl fun i hi => by
          rw [hu₁B i hi]; exact (mem_iff_apply_mem_of_map_eq hBu i).1 hi
      · exact map_eq_of_fix fun i hi => hu₁c i (hdisj B hB C hC (Ne.symm hCB) i hi)
    rw [this]; exact ⟨hC, rfl⟩
  refine ⟨u₁, u₁⁻¹ * u, hv, permLabel_mul_of_eq (permLabel_inv_of_eq hv) hu,
    (mul_inv_cancel_left u₁ u).symm, ?_, ?_⟩
  · obtain ⟨C, hC, hCB⟩ := exists_mem_ne h2 B
    obtain ⟨i, hi⟩ := hL.nonempty C hC
    exact ⟨i, hu₁c i (hdisj B hB C hC (Ne.symm hCB) i hi)⟩
  · obtain ⟨i, hi⟩ := hL.nonempty B hB
    exact ⟨i, by rw [Equiv.Perm.mul_apply, ← hu₁B i hi]; simp⟩

variable {K : Type} [Field K]

theorem labelCocycle_self {tab : Fin d → Fin d → Labelling Λ d → K}
    (h1 : ∀ i j l L, tab i j L + tab j l L = tab i l L) (i : Fin d) (L : Labelling Λ d) :
    tab i i L = 0 := by
  have := h1 i i i L
  linear_combination this

theorem labelCocycle_apply_eq_zero_of_fix {tab : Fin d → Fin d → Labelling Λ d → K}
    (h1 : ∀ i j l L, tab i j L + tab j l L = tab i l L)
    (h2 : ∀ (g : Equiv.Perm (Fin d)) i j L, tab (g i) (g j) (L.permLabel g) = tab i j L)
    {L : Labelling Λ d} {v : Equiv.Perm (Fin d)} (hv : L.permLabel v = L) {l : Fin d}
    (hl : v l = l) (j : Fin d) : tab (v j) j L = 0 := by
  have e1 := h1 (v j) l j L
  have e2 := h2 v j l L
  rw [hv, hl] at e2
  have e3 := h1 j l j L
  rw [labelCocycle_self h1] at e3
  linear_combination -e1 + e2 + e3

theorem labelCocycle_apply_eq_zero {tab : Fin d → Fin d → Labelling Λ d → K}
    (h1 : ∀ i j l L, tab i j L + tab j l L = tab i l L)
    (h2 : ∀ (g : Equiv.Perm (Fin d)) i j L, tab (g i) (g j) (L.permLabel g) = tab i j L)
    {L : Labelling Λ d} (hL : IsPartition univ L.supp) (h2L : 2 ≤ L.supp.card)
    (hne : ¬IsBalancedLabelling L) {u : Equiv.Perm (Fin d)} (hu : L.permLabel u = L)
    (j : Fin d) : tab (u j) j L = 0 := by
  obtain ⟨v, w, hv, hw, rfl, ⟨l, hl⟩, ⟨l', hl'⟩⟩ := exists_fixing_factors hL h2L hne hu
  have e := h1 (v (w j)) (w j) j L
  rw [labelCocycle_apply_eq_zero_of_fix h1 h2 hv hl, labelCocycle_apply_eq_zero_of_fix h1 h2 hw hl',
    zero_add] at e
  rw [Equiv.Perm.mul_apply, ← e]

theorem labelCocycle_apply_eq_zero_of_map_eq {tab : Fin d → Fin d → Labelling Λ d → K}
    (h1 : ∀ i j l L, tab i j L + tab j l L = tab i l L)
    (h2 : ∀ (g : Equiv.Perm (Fin d)) i j L, tab (g i) (g j) (L.permLabel g) = tab i j L)
    {L : Labelling Λ d} (hL : IsPartition univ L.supp) (h2L : 2 ≤ L.supp.card)
    {u : Equiv.Perm (Fin d)} (hu : L.permLabel u = L) {B : Finset (Fin d)} (hB : B ∈ L.supp)
    (hBu : B.map u.toEmbedding = B) (j : Fin d) : tab (u j) j L = 0 := by
  obtain ⟨v, w, hv, hw, rfl, ⟨l, hl⟩, ⟨l', hl'⟩⟩ :=
    exists_fixing_factors_of_map_eq hL h2L hu hB hBu
  have e := h1 (v (w j)) (w j) j L
  rw [labelCocycle_apply_eq_zero_of_fix h1 h2 hv hl, labelCocycle_apply_eq_zero_of_fix h1 h2 hw hl',
    zero_add] at e
  rw [Equiv.Perm.mul_apply, ← e]

theorem labelCocycle_apply_eq_zero_of_two_ne_zero {tab : Fin d → Fin d → Labelling Λ d → K}
    (h1 : ∀ i j l L, tab i j L + tab j l L = tab i l L)
    (h2 : ∀ (g : Equiv.Perm (Fin d)) i j L, tab (g i) (g j) (L.permLabel g) = tab i j L)
    {L : Labelling Λ d} (hL : IsPartition univ L.supp) (h2L : 2 ≤ L.supp.card)
    (hK : (2 : K) ≠ 0) {u : Equiv.Perm (Fin d)} (hu : L.permLabel u = L) (j : Fin d) :
    tab (u j) j L = 0 := by
  by_cases hne : IsBalancedLabelling L
  swap
  · exact labelCocycle_apply_eq_zero h1 h2 hL h2L hne hu j
  obtain ⟨J, hJ, -, -⟩ := hne
  have hJm : J ∈ L.supp := by rw [hJ]; exact mem_insert_self _ _
  have hJc : Jᶜ ∈ L.supp := by rw [hJ]; exact mem_insert_of_mem (mem_singleton_self _)
  by_cases hJu : J.map u.toEmbedding = J
  · exact labelCocycle_apply_eq_zero_of_map_eq h1 h2 hL h2L hu hJm hJu j
  have hm1 : J.map u.toEmbedding = Jᶜ := by
    have := mem_supp_map_of_permLabel_eq hu hJm
    rw [hJ, mem_insert, mem_singleton] at this
    exact this.resolve_left hJu
  have hm2 : Jᶜ.map u.toEmbedding = J := by
    have := mem_supp_map_of_permLabel_eq hu hJc
    rw [hJ, mem_insert, mem_singleton] at this
    refine this.resolve_right fun h => ne_compl_of_nonempty (hL.nonempty J hJm) ?_
    exact (Finset.map_injective _ (h.trans hm1.symm)).symm
  have huu : L.permLabel (u * u) = L := permLabel_mul_of_eq hu hu
  have hJuu : J.map (u * u).toEmbedding = J := by
    refine map_eq_of_forall_mem rfl fun i hi => ?_
    have h3 : u i ∈ Jᶜ := by rw [← hm1]; exact mem_map_of_mem _ hi
    rw [Equiv.Perm.mul_apply, ← hm2]
    exact mem_map_of_mem _ h3
  have e1 := labelCocycle_apply_eq_zero_of_map_eq h1 h2 hL h2L huu hJm hJuu j
  have e2 := h2 u (u j) j L
  rw [hu] at e2
  have e3 := h1 (u (u j)) (u j) j L
  rw [Equiv.Perm.mul_apply] at e1
  rw [e1, e2] at e3
  have e4 : (2 : K) * tab (u j) j L = 0 := by linear_combination e3
  exact (mul_eq_zero.1 e4).resolve_left hK

theorem labelCocycle_stabilizer_permLabel {tab : Fin d → Fin d → Labelling Λ d → K}
    (h2 : ∀ (g : Equiv.Perm (Fin d)) i j L, tab (g i) (g j) (L.permLabel g) = tab i j L)
    {L : Labelling Λ d} (hL : ∀ u, L.permLabel u = L → ∀ j, tab (u j) j L = 0)
    (g : Equiv.Perm (Fin d)) :
    ∀ u, (L.permLabel g).permLabel u = L.permLabel g → ∀ j, tab (u j) j (L.permLabel g) = 0 := by
  intro u hu j
  have hu' : L.permLabel (g⁻¹ * u * g) = L := by
    rw [permLabel_mul, permLabel_mul, hu, ← permLabel_mul, inv_mul_cancel, permLabel_one]
  have := hL _ hu' (g⁻¹ j)
  rw [← h2 g] at this
  simp only [Equiv.Perm.mul_apply, perm_apply_inv] at this
  exact this

theorem exists_cocycle_primitive {tab : Fin d → Fin d → Labelling Λ d → K}
    (h1 : ∀ i j l L, tab i j L + tab j l L = tab i l L)
    (h2 : ∀ (g : Equiv.Perm (Fin d)) i j L, tab (g i) (g j) (L.permLabel g) = tab i j L)
    (a b : Fin d) :
    ∃ A : Labelling Λ d → K, (∀ (g : Equiv.Perm (Fin d)) L, g a = a →
      A (L.permLabel g) = A L) ∧
      (∀ L, (∀ g i j, tab i j (L.permLabel g) = 0) → A L = 0) ∧
      (∀ L, ¬(∀ u, L.permLabel u = L → ∀ j, tab (u j) j L = 0) → A L = 0) ∧
      ∀ L, (∀ u, L.permLabel u = L → ∀ j, tab (u j) j L = 0) →
        A L - A (L.permLabel (Equiv.swap a b)) = tab a b L := by
  let orb : Labelling Λ d → Labelling Λ d → Prop := fun L L' => ∃ g, L.permLabel g = L'
  let rep : Labelling Λ d → Labelling Λ d := fun L => Classical.epsilon (orb L)
  have hrep : ∀ L, orb L (rep L) := fun L =>
    Classical.epsilon_spec (p := orb L) ⟨L, 1, permLabel_one L⟩
  have horb : ∀ L g, orb (L.permLabel g) = orb L := by
    intro L g
    funext L'
    apply propext
    constructor
    · rintro ⟨g', rfl⟩; exact ⟨g' * g, permLabel_mul L g' g⟩
    · rintro ⟨g', rfl⟩
      exact ⟨g' * g⁻¹, by rw [← permLabel_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
  have hrep_eq : ∀ L g, rep (L.permLabel g) = rep L := fun L g => by
    simp only [rep, horb]
  let e : Labelling Λ d → Equiv.Perm (Fin d) := fun L => (Classical.choose (hrep L))⁻¹
  have he : ∀ L, (rep L).permLabel (e L) = L := by
    intro L
    have h := Classical.choose_spec (hrep L)
    show (rep L).permLabel (Classical.choose (hrep L))⁻¹ = L
    calc (rep L).permLabel (Classical.choose (hrep L))⁻¹
        = (L.permLabel (Classical.choose (hrep L))).permLabel (Classical.choose (hrep L))⁻¹ := by
          rw [h]
      _ = L := by rw [← permLabel_mul, inv_mul_cancel, permLabel_one]
  let P : Labelling Λ d → Prop := fun L => ∀ u, L.permLabel u = L → ∀ j, tab (u j) j L = 0
  have hP : ∀ L g, P L → P (L.permLabel g) := fun L g hL =>
    labelCocycle_stabilizer_permLabel h2 hL g
  have hPrep : ∀ L, P L → P (rep L) := fun L hL => by
    obtain ⟨g, hg⟩ := hrep L
    rw [← hg]; exact hP L g hL
  let A : Labelling Λ d → K := fun L => if P L then tab ((e L)⁻¹ a) a (rep L) else 0
  have key : ∀ L L' (g : Equiv.Perm (Fin d)), P L → L' = L.permLabel g →
      ∃ u : Equiv.Perm (Fin d), (rep L).permLabel u = rep L ∧ e L' = g * e L * u := by
    intro L L' g _ hL'
    refine ⟨(g * e L)⁻¹ * e L', ?_, by rw [mul_inv_cancel_left]⟩
    have h3 : rep L' = rep L := by rw [hL', hrep_eq]
    calc (rep L).permLabel ((g * e L)⁻¹ * e L')
        = ((rep L).permLabel (e L')).permLabel (g * e L)⁻¹ := permLabel_mul _ _ _
      _ = L'.permLabel (g * e L)⁻¹ := by rw [← h3, he]
      _ = (L.permLabel g).permLabel (g * e L)⁻¹ := by rw [hL']
      _ = L.permLabel ((g * e L)⁻¹ * g) := (permLabel_mul _ _ _).symm
      _ = ((rep L).permLabel (e L)).permLabel ((g * e L)⁻¹ * g) := by rw [he]
      _ = (rep L).permLabel ((g * e L)⁻¹ * g * e L) := (permLabel_mul _ _ _).symm
      _ = rep L := by rw [mul_assoc, inv_mul_cancel, permLabel_one]
  have hshift : ∀ L, P L → ∀ (u : Equiv.Perm (Fin d)), (rep L).permLabel u = rep L →
      ∀ i, tab (u⁻¹ i) a (rep L) = tab i a (rep L) := by
    intro L hL u hu i
    have h0 := hPrep L hL u⁻¹ (permLabel_inv_of_eq hu) i
    have := h1 (u⁻¹ i) i a (rep L)
    rw [h0, zero_add] at this
    exact this.symm
  refine ⟨A, fun g L hg => ?_, fun L hL => ?_, fun L hL => by
    simp only [A]; exact ite_eq_right_iff.2 fun h => absurd h hL,
    fun L hL => ?_⟩
  · have hPg : P (L.permLabel g) ↔ P L := ⟨fun h => by
      have := hP _ g⁻¹ h
      rwa [← permLabel_mul, inv_mul_cancel, permLabel_one] at this, hP L g⟩
    by_cases hPL : P L
    · simp only [A, hPL, hPg, ↓reduceIte, hrep_eq]
      obtain ⟨u, hu, heu⟩ := key L _ g hPL rfl
      rw [heu]
      have : (g * e L * u)⁻¹ a = u⁻¹ ((e L)⁻¹ a) := by
        have hga : g⁻¹ a = a := by rw [Equiv.Perm.inv_eq_iff_eq, hg]
        rw [mul_inv_rev, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hga]
      rw [this, hshift L hPL u hu]
    · simp only [A, hPL, hPg, ↓reduceIte]
  · simp only [A]
    split_ifs
    · obtain ⟨g, hg⟩ := hrep L
      have := hL g ((e L)⁻¹ a) a
      rw [hg] at this
      exact this
    · rfl
  · have hPL : P L := hL
    have hPτ : P (L.permLabel (Equiv.swap a b)) := hP L _ hL
    simp only [A, hPL, hPτ, ↓reduceIte, hrep_eq]
    obtain ⟨u, hu, heu⟩ := key L _ (Equiv.swap a b) hL rfl
    rw [heu]
    have : (Equiv.swap a b * e L * u)⁻¹ a = u⁻¹ ((e L)⁻¹ b) := by
      rw [mul_inv_rev, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_inv,
        Equiv.swap_apply_left]
    rw [this, hshift L hL u hu]
    have e1 := h1 ((e L)⁻¹ a) ((e L)⁻¹ b) a (rep L)
    have e2 := h2 (e L) ((e L)⁻¹ a) ((e L)⁻¹ b) (rep L)
    rw [perm_apply_inv, perm_apply_inv, he] at e2
    linear_combination -e1 - e2

end B0117
