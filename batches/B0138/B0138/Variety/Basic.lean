module

public import B0138.Rank.System
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Card

@[expose] public section

namespace B0138

open Finset B0055 Function

namespace MultilinearSystem

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] {k : ℕ}

theorem mem_variety {Γ : MultilinearSystem K W k} {x : Fin k → W} :
    x ∈ Γ.variety ↔ ∀ j, Γ.form j x = 0 :=
  Iff.rfl

noncomputable def ofFintype {ι : Type} [Fintype ι] (support : ι → Finset (Fin k))
    (form : ι → (Fin k → W) → K) (h : ∀ i, IsMultilinearOn (support i) (form i)) :
    MultilinearSystem K W k where
  size := Fintype.card ι
  support j := support ((Fintype.equivFin ι).symm j)
  form j := form ((Fintype.equivFin ι).symm j)
  isMultilinearOn _ := h _

theorem size_ofFintype {ι : Type} [Fintype ι] (support : ι → Finset (Fin k))
    (form : ι → (Fin k → W) → K) (h : ∀ i, IsMultilinearOn (support i) (form i)) :
    (ofFintype support form h).size = Fintype.card ι :=
  rfl

theorem mem_variety_ofFintype {ι : Type} [Fintype ι] {support : ι → Finset (Fin k)}
    {form : ι → (Fin k → W) → K} {h : ∀ i, IsMultilinearOn (support i) (form i)}
    {x : Fin k → W} : x ∈ (ofFintype support form h).variety ↔ ∀ i, form i x = 0 := by
  constructor
  · intro hx i
    have h1 := hx (Fintype.equivFin ι i)
    simp only [ofFintype, Equiv.symm_apply_apply] at h1
    exact h1
  · intro hx j
    exact hx _

noncomputable def append (Γ Δ : MultilinearSystem K W k) : MultilinearSystem K W k :=
  ofFintype (Sum.elim Γ.support Δ.support) (Sum.elim Γ.form Δ.form) fun i => by
    cases i with
    | inl j => exact Γ.isMultilinearOn j
    | inr j => exact Δ.isMultilinearOn j

theorem size_append (Γ Δ : MultilinearSystem K W k) :
    (Γ.append Δ).size = Γ.size + Δ.size := by
  simp [append, size_ofFintype]

theorem mem_variety_append {Γ Δ : MultilinearSystem K W k} {x : Fin k → W} :
    x ∈ (Γ.append Δ).variety ↔ x ∈ Γ.variety ∧ x ∈ Δ.variety := by
  rw [append, mem_variety_ofFintype]
  constructor
  · intro h
    exact ⟨fun j => h (Sum.inl j), fun j => h (Sum.inr j)⟩
  · rintro ⟨h1, h2⟩ (j | j)
    · exact h1 j
    · exact h2 j

noncomputable def sigma {m : ℕ} (Γ : Fin m → MultilinearSystem K W k) :
    MultilinearSystem K W k :=
  ofFintype (fun j : (i : Fin m) × Fin (Γ i).size => (Γ j.1).support j.2)
    (fun j => (Γ j.1).form j.2) fun j => (Γ j.1).isMultilinearOn j.2

theorem size_sigma {m : ℕ} (Γ : Fin m → MultilinearSystem K W k) :
    (sigma Γ).size = ∑ i, (Γ i).size := by
  simp [sigma, size_ofFintype]

theorem mem_variety_sigma {m : ℕ} {Γ : Fin m → MultilinearSystem K W k} {x : Fin k → W} :
    x ∈ (sigma Γ).variety ↔ ∀ i, x ∈ (Γ i).variety := by
  rw [sigma, mem_variety_ofFintype]
  constructor
  · intro h i j
    exact h ⟨i, j⟩
  · intro h j
    exact h j.1 j.2

theorem form_update_eq_of_notMem (Γ : MultilinearSystem K W k) (z : Fin k → W) {i : Fin k}
    {j : Fin Γ.size} (hj : i ∉ Γ.support j) (u : W) :
    Γ.form j (update z i u) = Γ.form j z :=
  (Γ.isMultilinearOn j).eq_of_eqOn _ _ fun c hc =>
    update_of_ne (fun h => hj (by rw [← h]; exact hc)) _ _

theorem zero_mem_variety_of_mem {Γ : MultilinearSystem K W k} {z : Fin k → W}
    (hz : z ∈ Γ.variety) : (0 : Fin k → W) ∈ Γ.variety := by
  rw [mem_variety] at hz ⊢
  intro j
  rcases (Γ.support j).eq_empty_or_nonempty with h | ⟨c, hc⟩
  · rw [(Γ.isMultilinearOn j).eq_of_eqOn 0 z fun i hi => by simp [h] at hi]
    exact hz j
  · have h1 := (Γ.isMultilinearOn j).map_smul 0 c hc 0 0
    have e : update (0 : Fin k → W) c 0 = 0 := update_eq_self_iff.2 rfl
    rwa [zero_smul, zero_mul, e] at h1

def fibre (Γ : MultilinearSystem K W k) (z : Fin k → W) (i : Fin k) : Submodule K W where
  carrier := {u | ∀ j, i ∈ Γ.support j → Γ.form j (update z i u) = 0}
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    intro j hj
    rw [(Γ.isMultilinearOn j).map_add z i hj u v, hu j hj, hv j hj, add_zero]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro j hj
    have h := (Γ.isMultilinearOn j).map_smul z i hj 0 0
    rwa [zero_smul, zero_mul] at h
  smul_mem' c u hu := by
    simp only [Set.mem_ofPred_eq] at hu ⊢
    intro j hj
    rw [(Γ.isMultilinearOn j).map_smul z i hj c u, hu j hj, mul_zero]

theorem mem_fibre {Γ : MultilinearSystem K W k} {z : Fin k → W} {i : Fin k} {u : W} :
    u ∈ Γ.fibre z i ↔ ∀ j, i ∈ Γ.support j → Γ.form j (update z i u) = 0 :=
  Iff.rfl

theorem mem_fibre_iff {Γ : MultilinearSystem K W k} {z : Fin k → W} (hz : z ∈ Γ.variety)
    {i : Fin k} {u : W} : u ∈ Γ.fibre z i ↔ update z i u ∈ Γ.variety := by
  rw [mem_fibre, mem_variety]
  constructor
  · intro hu j
    by_cases hj : i ∈ Γ.support j
    · exact hu j hj
    · rw [form_update_eq_of_notMem Γ z hj]
      exact hz j
  · intro hu j _
    exact hu j

theorem fibre_update (Γ : MultilinearSystem K W k) (z : Fin k → W) (i : Fin k) (v : W) :
    Γ.fibre (update z i v) i = Γ.fibre z i := by
  ext u
  simp only [mem_fibre, update_idem]

theorem card_le_card_fibre_mul [Fintype K] [Fintype W] (Γ : MultilinearSystem K W k)
    (z : Fin k → W) (i : Fin k) :
    Fintype.card W ≤ Nat.card (Γ.fibre z i) *
      Fintype.card K ^ #(univ.filter fun j => i ∈ Γ.support j) := by
  classical
  let φ : W →ₗ[K] ({j // i ∈ Γ.support j} → K) :=
    { toFun := fun u j => Γ.form j (update z i u)
      map_add' := fun u v => funext fun j => (Γ.isMultilinearOn j).map_add z i j.2 u v
      map_smul' := fun c u => funext fun j => (Γ.isMultilinearOn j).map_smul z i j.2 c u }
  have hker : LinearMap.ker φ = Γ.fibre z i := by
    ext u
    rw [LinearMap.mem_ker, mem_fibre]
    constructor
    · intro h j hj
      exact congr_fun h ⟨j, hj⟩
    · intro h
      funext j
      exact h j j.2
  have h1 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker φ)
  have h2 : Nat.card (W ⧸ LinearMap.ker φ) ≤
      Fintype.card K ^ #(univ.filter fun j => i ∈ Γ.support j) := by
    rw [Nat.card_congr φ.quotKerEquivRange.toEquiv]
    calc Nat.card (LinearMap.range φ) ≤ Nat.card ({j // i ∈ Γ.support j} → K) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_subtype]
  rw [← hker, ← Nat.card_eq_fintype_card (α := W), h1]
  exact Nat.mul_le_mul_left _ h2

theorem card_le_card_fibre_mul_size [Fintype K] [Fintype W] (Γ : MultilinearSystem K W k)
    (z : Fin k → W) (i : Fin k) :
    Fintype.card W ≤ Nat.card (Γ.fibre z i) * Fintype.card K ^ Γ.size := by
  classical
  refine (card_le_card_fibre_mul Γ z i).trans (Nat.mul_le_mul_left _ ?_)
  refine Nat.pow_le_pow_right (Fintype.card_pos (α := K)) ?_
  calc #(univ.filter fun j => i ∈ Γ.support j) ≤ #(univ : Finset (Fin Γ.size)) :=
        card_le_card (filter_subset _ _)
    _ = Γ.size := by rw [card_univ, Fintype.card_fin]

def slice (Γ : MultilinearSystem K W (k + 1)) (i : Fin (k + 1)) (y : W) :
    MultilinearSystem K W k where
  size := Γ.size
  support j := univ.filter fun l => i.succAbove l ∈ Γ.support j
  form j x := Γ.form j (i.insertNth y x)
  isMultilinearOn j :=
    { eq_of_eqOn := fun h h' hh => by
        refine (Γ.isMultilinearOn j).eq_of_eqOn _ _ fun c hc => ?_
        rcases Fin.eq_self_or_eq_succAbove i c with rfl | ⟨l, rfl⟩
        · simp only [Fin.insertNth_apply_same]
        · simp only [Fin.insertNth_apply_succAbove]
          exact hh l (by simpa using hc)
      map_add := fun h l hl a b => by
        simp only [mem_filter, mem_univ, true_and] at hl
        simp only [Fin.insertNth_update]
        exact (Γ.isMultilinearOn j).map_add _ _ hl a b
      map_smul := fun h l hl c a => by
        simp only [mem_filter, mem_univ, true_and] at hl
        simp only [Fin.insertNth_update]
        exact (Γ.isMultilinearOn j).map_smul _ _ hl c a }

theorem size_slice (Γ : MultilinearSystem K W (k + 1)) (i : Fin (k + 1)) (y : W) :
    (Γ.slice i y).size = Γ.size :=
  rfl

theorem mem_variety_slice {Γ : MultilinearSystem K W (k + 1)} {i : Fin (k + 1)} {y : W}
    {x : Fin k → W} : x ∈ (Γ.slice i y).variety ↔ i.insertNth y x ∈ Γ.variety :=
  Iff.rfl

def lift (Γ : MultilinearSystem K W k) (i : Fin (k + 1)) : MultilinearSystem K W (k + 1) where
  size := Γ.size
  support j := (Γ.support j).image i.succAbove
  form j z := Γ.form j (i.removeNth z)
  isMultilinearOn j :=
    { eq_of_eqOn := fun h h' hh => by
        refine (Γ.isMultilinearOn j).eq_of_eqOn _ _ fun l hl => ?_
        simp only [Fin.removeNth_apply]
        exact hh _ (mem_image_of_mem _ hl)
      map_add := fun h c hc a b => by
        obtain ⟨l, hl, rfl⟩ := mem_image.1 hc
        simp only [Fin.removeNth_update_succAbove]
        exact (Γ.isMultilinearOn j).map_add _ _ hl a b
      map_smul := fun h c hc e a => by
        obtain ⟨l, hl, rfl⟩ := mem_image.1 hc
        simp only [Fin.removeNth_update_succAbove]
        exact (Γ.isMultilinearOn j).map_smul _ _ hl e a }

theorem size_lift (Γ : MultilinearSystem K W k) (i : Fin (k + 1)) : (Γ.lift i).size = Γ.size :=
  rfl

theorem mem_variety_lift {Γ : MultilinearSystem K W k} {i : Fin (k + 1)} {z : Fin (k + 1) → W} :
    z ∈ (Γ.lift i).variety ↔ i.removeNth z ∈ Γ.variety :=
  Iff.rfl

theorem notMem_support_lift (Γ : MultilinearSystem K W k) (i : Fin (k + 1)) (j : Fin Γ.size) :
    i ∉ (Γ.lift i).support j := by
  intro h
  obtain ⟨l, _, hl⟩ := mem_image.1 h
  exact Fin.succAbove_ne i l hl

end MultilinearSystem

theorem card_mul_card_le_card_inf_mul {K W : Type} [Field K] [Fintype K] [AddCommGroup W]
    [Module K W] [Fintype W] (S S' : Submodule K W) :
    Nat.card S * Nat.card S' ≤ Nat.card (S ⊓ S' : Submodule K W) * Fintype.card W := by
  classical
  have e : ∀ U : Submodule K W, Nat.card U = Fintype.card K ^ Module.finrank K U := fun U => by
    rw [Nat.card_eq_fintype_card (α := U), Module.card_eq_pow_finrank (K := K) (V := U)]
  have eW : Fintype.card W = Fintype.card K ^ Module.finrank K W := Module.card_eq_pow_finrank
  rw [e, e, e, eW, ← pow_add, ← pow_add]
  refine Nat.pow_le_pow_right (Fintype.card_pos (α := K)) ?_
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S S'
  have h2 := Submodule.finrank_le (S ⊔ S')
  omega

end B0138
