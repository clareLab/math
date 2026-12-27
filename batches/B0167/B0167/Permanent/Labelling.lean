module

public import B0167.Permanent.Block
public import B0167.Permanent.MarginalBound
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace B0167

open Finset

noncomputable section

variable {n s : ℕ}

theorem card_filter_eq_of_mem_colourings {k : Fin s → ℕ} {σ : Fin n → Fin s}
    (hσ : σ ∈ colourings k) (a : Fin s) : (univ.filter fun x => σ x = a).card = k a :=
  (mem_filter.1 hσ).2 a

theorem comp_mem_colourings {k : Fin s → ℕ} {θ : Fin n → Fin s} (hθ : θ ∈ colourings k)
    (π : Equiv.Perm (Fin n)) : θ ∘ π ∈ colourings k := by
  refine mem_filter.2 ⟨mem_univ _, fun a => ?_⟩
  rw [← card_filter_eq_of_mem_colourings hθ a, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (π.subtypeEquiv fun x => Iff.rfl)

theorem exists_perm_comp_eq {k : Fin s → ℕ} {θ σ : Fin n → Fin s} (hθ : θ ∈ colourings k)
    (hσ : σ ∈ colourings k) : ∃ g : Equiv.Perm (Fin n), θ ∘ g = σ := by
  have hcard : ∀ a, Fintype.card {x // σ x = a} = Fintype.card {y // θ y = a} := fun a => by
    rw [Fintype.card_subtype, Fintype.card_subtype, card_filter_eq_of_mem_colourings hσ a,
      card_filter_eq_of_mem_colourings hθ a]
  refine ⟨Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (hcard a), ?_⟩
  funext x
  exact Equiv.ofFiberEquiv_map _ x

def labelFiber (θ σ : Fin n → Fin s) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun π => θ ∘ π = σ

theorem card_labelFiber {k : Fin s → ℕ} {θ σ : Fin n → Fin s} (hθ : θ ∈ colourings k)
    (hσ : σ ∈ colourings k) : (labelFiber θ σ).card = (labelFiber θ θ).card := by
  obtain ⟨g, hg⟩ := exists_perm_comp_eq hθ hσ
  refine Finset.card_equiv (Equiv.mulRight g⁻¹) fun π => ?_
  simp only [labelFiber, mem_filter, mem_univ, true_and, Equiv.coe_mulRight]
  constructor
  · intro h
    funext x
    have h1 := congrFun h (g⁻¹ x)
    have hg' := congrFun hg (g⁻¹ x)
    simp only [Function.comp_apply, perm_apply_inv_self] at h1 hg'
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    rw [h1, ← hg']
  · intro h
    funext x
    have := congrFun h (g x)
    have hg' := congrFun hg x
    simp only [Function.comp_apply, Equiv.Perm.mul_apply, perm_inv_apply_self] at this hg'
    simp only [Function.comp_apply]
    rw [this, hg']

theorem div_div_div_cancel_of_ne {a b c : ℝ} (hc : c ≠ 0) : a / c / (b / c) = a / b := by
  rw [div_div_eq_mul_div, div_mul_cancel₀ _ hc]

theorem sum_comp_perm_eq {k : Fin s → ℕ} {θ : Fin n → Fin s} (hθ : θ ∈ colourings k)
    (f : (Fin n → Fin s) → ℝ) :
    ∑ π : Equiv.Perm (Fin n), f (θ ∘ π) =
      (labelFiber θ θ).card * ∑ σ ∈ colourings k, f σ := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Equiv.Perm (Fin n))))
    (t := colourings k) (g := fun π : Equiv.Perm (Fin n) => θ ∘ π)
    (fun π _ => comp_mem_colourings hθ π), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  refine (Finset.sum_congr rfl fun π hπ => congrArg f (mem_filter.1 hπ).2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  exact congrArg Nat.cast (card_labelFiber hθ hσ)

theorem labelFiber_card_pos (θ : Fin n → Fin s) : 0 < (labelFiber θ θ).card :=
  Finset.card_pos.2 ⟨1, mem_filter.2 ⟨mem_univ _, rfl⟩⟩

def labelMatrix (A : Fin n → Fin s → ℝ) (θ : Fin n → Fin s) : Matrix (Fin n) (Fin n) ℝ :=
  fun x y => A x (θ y)

theorem permanentLaw_labelMatrix {k : Fin s → ℕ} {θ : Fin n → Fin s} (hθ : θ ∈ colourings k)
    {A : Fin n → Fin s → ℝ} (_hA : ∀ x a, 0 < A x a) (π : Equiv.Perm (Fin n)) :
    permanentLaw (labelMatrix A θ) π = fieldLaw k A (θ ∘ π) / (labelFiber θ θ).card := by
  unfold permanentLaw fieldLaw labelMatrix
  rw [ite_eq_left (comp_mem_colourings hθ π)]
  have h := sum_comp_perm_eq hθ fun σ => ∏ x, A x (σ x)
  simp only [Function.comp_apply] at h ⊢
  rw [h, div_div, mul_comm ((labelFiber θ θ).card : ℝ)]

def labelLift (ν : (Fin n → Fin s) → ℝ) (θ : Fin n → Fin s) (π : Equiv.Perm (Fin n)) : ℝ :=
  ν (θ ∘ π) / (labelFiber θ θ).card

theorem isLaw_labelLift {k : Fin s → ℕ} {θ : Fin n → Fin s} (hθ : θ ∈ colourings k)
    {ν : (Fin n → Fin s) → ℝ} (hν : IsLaw ν) (hsupp : ∀ σ ∉ colourings k, ν σ = 0) :
    IsLaw (labelLift ν θ) := by
  have hc : (0 : ℝ) < (labelFiber θ θ).card := by exact_mod_cast labelFiber_card_pos θ
  refine ⟨fun π => div_nonneg (hν.1 _) hc.le, ?_⟩
  unfold labelLift
  rw [← Finset.sum_div, sum_comp_perm_eq hθ ν, mul_div_cancel_left₀ _ hc.ne', ← hν.2]
  exact Finset.sum_subset (subset_univ (colourings k)) fun σ _ hσ => hsupp σ hσ

theorem relEntropy_labelLift {k : Fin s → ℕ} {θ : Fin n → Fin s} (hθ : θ ∈ colourings k)
    {ν μ : (Fin n → Fin s) → ℝ} (hsupp : ∀ σ ∉ colourings k, ν σ = 0) :
    relEntropy (labelLift ν θ) (labelLift μ θ) = relEntropy ν μ := by
  have hc : (0 : ℝ) < (labelFiber θ θ).card := by exact_mod_cast labelFiber_card_pos θ
  unfold relEntropy labelLift
  have h := sum_comp_perm_eq hθ fun σ => ν σ / (labelFiber θ θ).card * Real.log (ν σ / μ σ)
  beta_reduce at h
  have e : ∀ π : Equiv.Perm (Fin n), ν (θ ∘ π) / (labelFiber θ θ).card *
      Real.log (ν (θ ∘ π) / (labelFiber θ θ).card / (μ (θ ∘ π) / (labelFiber θ θ).card)) =
        ν (θ ∘ π) / (labelFiber θ θ).card * Real.log (ν (θ ∘ π) / μ (θ ∘ π)) := fun π => by
    rw [div_div_div_cancel_of_ne hc.ne']
  rw [Finset.sum_congr rfl fun π _ => e π, h, Finset.mul_sum]
  rw [← Finset.sum_subset (subset_univ (colourings k))
    (f := fun σ => ν σ * Real.log (ν σ / μ σ)) fun σ _ hσ => by simp [hsupp σ hσ]]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hc' : ((labelFiber θ θ).card : ℝ) ≠ 0 := hc.ne'
  field_simp

theorem rowMarginal_labelLift_swap {θ : Fin n → Fin s} (ν : (Fin n → Fin s) → ℝ) (x : Fin n)
    {y y' : Fin n} (hyy : θ y = θ y') :
    rowMarginal (labelLift ν θ) x y = rowMarginal (labelLift ν θ) x y' := by
  have hθ : θ ∘ ⇑(Equiv.swap y y') = θ := by
    funext z
    simp only [Function.comp_apply]
    by_cases h1 : z = y
    · rw [h1, Equiv.swap_apply_left, hyy]
    by_cases h2 : z = y'
    · rw [h2, Equiv.swap_apply_right, hyy]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  unfold rowMarginal
  rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap y y'))]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply]
  have hl : labelLift ν θ (Equiv.swap y y' * π) = labelLift ν θ π := by
    unfold labelLift
    congr 2
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hθ]
  rw [hl]
  by_cases h : π x = y'
  · have h1 : Equiv.swap y y' (π x) = y := by rw [h, Equiv.swap_apply_right]
    simp [h]
  · have h1 : Equiv.swap y y' (π x) ≠ y := fun h' => h (by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h'
      exact h')
    simp [h, h1]

theorem sum_rowMarginal_labelLift {k : Fin s → ℕ} {θ : Fin n → Fin s} (hθ : θ ∈ colourings k)
    {ν : (Fin n → Fin s) → ℝ} (hsupp : ∀ σ ∉ colourings k, ν σ = 0) (x : Fin n) (a : Fin s) :
    ∑ y ∈ univ.filter (fun y => θ y = a), rowMarginal (labelLift ν θ) x y = siteMarginal ν x a := by
  have hc : (0 : ℝ) < (labelFiber θ θ).card := by exact_mod_cast labelFiber_card_pos θ
  unfold rowMarginal
  rw [Finset.sum_comm]
  have e : ∀ π : Equiv.Perm (Fin n), ∑ y ∈ univ.filter (fun y => θ y = a),
      (if π x = y then labelLift ν θ π else 0) =
        (if (θ ∘ π) x = a then ν (θ ∘ π) else 0) / (labelFiber θ θ).card := by
    intro π
    rw [Finset.sum_ite_eq]
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply, labelLift]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun π _ => e π, ← Finset.sum_div,
    sum_comp_perm_eq hθ fun σ => if σ x = a then ν σ else 0, mul_div_cancel_left₀ _ hc.ne']
  unfold siteMarginal
  refine Finset.sum_subset (subset_univ _) fun σ _ hσ => ?_
  rw [hsupp σ hσ, ite_self]

theorem rowMarginal_labelLift {k : Fin s → ℕ} {θ : Fin n → Fin s} (hθ : θ ∈ colourings k)
    {ν : (Fin n → Fin s) → ℝ} (hsupp : ∀ σ ∉ colourings k, ν σ = 0) (x y : Fin n) :
    rowMarginal (labelLift ν θ) x y = siteMarginal ν x (θ y) / k (θ y) := by
  have hk : (univ.filter fun z => θ z = θ y).card = k (θ y) :=
    card_filter_eq_of_mem_colourings hθ (θ y)
  have hkpos : (0 : ℝ) < k (θ y) := by
    rw [← hk]
    have hcp : 0 < (univ.filter fun z => θ z = θ y).card := Finset.card_pos.2 ⟨y, by simp⟩
    exact_mod_cast hcp
  rw [← sum_rowMarginal_labelLift hθ hsupp x (θ y), eq_div_iff hkpos.ne']
  rw [Finset.sum_congr rfl fun z hz =>
    rowMarginal_labelLift_swap ν x (y := z) (y' := y) (mem_filter.1 hz).2]
  rw [Finset.sum_const, hk, nsmul_eq_mul, mul_comm]

theorem relEntropy_rowMarginal_labelLift {k : Fin s → ℕ} {θ : Fin n → Fin s}
    (hθ : θ ∈ colourings k) {ν μ : (Fin n → Fin s) → ℝ} (hν : ∀ σ ∉ colourings k, ν σ = 0)
    (hμ : ∀ σ ∉ colourings k, μ σ = 0) (x : Fin n) :
    relEntropy (rowMarginal (labelLift ν θ) x) (rowMarginal (labelLift μ θ) x) =
      relEntropy (siteMarginal ν x) (siteMarginal μ x) := by
  unfold relEntropy
  rw [← Finset.sum_fiberwise univ θ]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hterm : ∀ y ∈ univ.filter (fun y => θ y = a),
      rowMarginal (labelLift ν θ) x y *
        Real.log (rowMarginal (labelLift ν θ) x y / rowMarginal (labelLift μ θ) x y) =
        siteMarginal ν x a / k a * Real.log (siteMarginal ν x a / siteMarginal μ x a) := by
    intro y hy
    have hya := (mem_filter.1 hy).2
    have hkpos : (0 : ℝ) < k a := by
      rw [← card_filter_eq_of_mem_colourings hθ a]
      exact_mod_cast Finset.card_pos.2 ⟨y, hy⟩
    rw [rowMarginal_labelLift hθ hν, rowMarginal_labelLift hθ hμ, hya,
      div_div_div_cancel_of_ne hkpos.ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_eq_of_mem_colourings hθ a,
    nsmul_eq_mul]
  by_cases hk0 : k a = 0
  · have h0 : siteMarginal ν x a = 0 := by
      unfold siteMarginal
      refine Finset.sum_eq_zero fun σ _ => ?_
      split_ifs with h
      · by_cases hσ : σ ∈ colourings k
        · exfalso
          have hc := card_filter_eq_of_mem_colourings hσ a
          rw [hk0] at hc
          have hx : x ∈ univ.filter fun z => σ z = a := mem_filter.2 ⟨mem_univ x, h⟩
          rw [Finset.card_eq_zero.1 hc] at hx
          exact Finset.notMem_empty x hx
        · exact hν σ hσ
      · rfl
    rw [hk0, h0]
    simp
  · have hkpos : (0 : ℝ) < k a := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hkne : (k a : ℝ) ≠ 0 := hkpos.ne'
    field_simp

theorem siteEntropy_colouring_univ (hD : RowEntropyPermanent) {K : ℝ} (hK : 1 ≤ K)
    {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ}
    (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (hne : (colourings (n := n) k).Nonempty)
    {ν : (Fin n → Fin s) → ℝ} (hν : IsLaw ν) (hsupp : ∀ σ ∉ colourings k, ν σ = 0) :
    ∑ x, relEntropy (siteMarginal ν x) (siteMarginal (fieldLaw k A) x) ≤
      (2 * K ^ 2 + 16 * Real.log K + 4) * relEntropy ν (fieldLaw k A) := by
  obtain ⟨θ, hθ⟩ := hne
  have hApos : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  have hμsupp : ∀ σ ∉ colourings k, fieldLaw k A σ = 0 := fun σ hσ => by
    unfold fieldLaw
    rw [ite_eq_right hσ]
  have hlaw : permanentLaw (labelMatrix A θ) = labelLift (fieldLaw k A) θ := by
    funext π
    rw [permanentLaw_labelMatrix hθ hApos]
    rfl
  have hD := hD K hK n (labelMatrix A θ)
    (fun x y => hA x (θ y)) (labelLift ν θ) (isLaw_labelLift hθ hν hsupp)
  rw [hlaw, relEntropy_labelLift hθ hsupp] at hD
  simp only [relEntropy_rowMarginal_labelLift hθ hsupp hμsupp] at hD
  exact hD

end

end B0167
