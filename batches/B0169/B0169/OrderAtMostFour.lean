module

public import B0055.Labelled
public import B0066.Decomposition
public import B0066.Diagonal
public import B0066.Reduction
public import B0066.SymmetricFlattening
public import Mathlib.FieldTheory.Finite.Basic
public import B0169.FixedLength

@[expose] public section

namespace B0169

open Finset Function B0055 B0055.Statements B0169.FixedLength B0055.Labelling

open scoped Classical

theorem SymmetrisedProductsBound.mono {d : ℕ} {f g : ℕ → ℕ} (h : SymmetrisedProductsBound d f)
    (hfg : ∀ r, f r ≤ g r) : SymmetrisedProductsBound d g := by
  intro p _ V _ _ _ T r hTs hT
  obtain ⟨m, M, ℓ, k, S, c, hb, hS, hcl, heq⟩ := h p V T r hTs hT
  exact ⟨m, M, ℓ, k, S, c, hb.trans (hfg r), hS, hcl, heq⟩

section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem exists_dual_of_card_eq_one {d : ℕ} {A : Finset (Fin d)} (hA : A.card = 1)
    (a : (A → V) →ₘₗ[K] K) :
    ∃ (i : Fin d) (ψ : Module.Dual K V), ∀ h : Fin d → V, a (fun j => h j) = ψ (h i) := by
  obtain ⟨i, rfl⟩ := card_eq_one.1 hA
  obtain ⟨ψ, hψ⟩ :=
    IsMultilinearOn.exists_dual_of_singleton (IsMultilinearOn.of_multilinearMap {i} a)
  exact ⟨i, ψ, fun h => hψ h⟩

theorem bilinFormMultilinear_comp_perm (B : LinearMap.BilinForm K V) (hB : ∀ x y, B x y = B y x)
    (σ : Equiv.Perm (Fin 2)) (h : Fin 2 → V) :
    B0066.bilinFormMultilinear B (h ∘ σ) = B0066.bilinFormMultilinear B h := by
  have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by
    revert σ
    decide
  rcases hσ with rfl | rfl
  · rfl
  · show B (h (Equiv.swap 0 1 0)) (h (Equiv.swap 0 1 1)) = B (h 0) (h 1)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hB _ _

end

theorem symmetrisedProductsBound_of_le_three {d : ℕ} (hd : d ≤ 3) :
    SymmetrisedProductsBound d (fun r => r) := by
  intro p _ V _ _ _ T r hTs hT
  obtain ⟨A, a, b, hA, hTe⟩ := hT
  have key : ∀ j, ∃ (i : Fin d) (ψ : Module.Dual (ZMod p) V), ∀ h : Fin d → V,
      ψ (h i) = 0 → a j (fun x => h x) * b j (fun x => h x) = 0 := by
    intro j
    have h1 := (hA j).1.card_pos
    have h2 := (hA j).2.card_pos
    have h3 : (A j)ᶜ.card = d - (A j).card := by rw [card_compl, Fintype.card_fin]
    by_cases h5 : (A j).card = 1
    · obtain ⟨i, ψ, hψ⟩ := exists_dual_of_card_eq_one h5 (a j)
      exact ⟨i, ψ, fun h hh => by rw [hψ, hh, zero_mul]⟩
    · have h6 : (A j)ᶜ.card = 1 := by omega
      obtain ⟨i, ψ, hψ⟩ := exists_dual_of_card_eq_one h6 (b j)
      exact ⟨i, ψ, fun h hh => by rw [hψ, hh, mul_zero]⟩
  choose i ψ hψ using key
  refine ⟨r, 0, ψ, Fin.elim0, fun x => x.elim0, 0, by simp, fun x => x.elim0,
    fun _ x => x.elim0, fun h hh => ?_⟩
  rw [hTe h]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero]
  exact sum_eq_zero fun j _ => hψ j h (hh (i j) j)

def pairBlock : Fin 3 → Finset (Fin 4) := ![{0, 1}, {0, 2}, {0, 3}]

def pairBlockComplement : Fin 3 → Finset (Fin 4) := ![{2, 3}, {1, 3}, {1, 2}]

theorem pairBlockComplement_eq_compl : ∀ k, pairBlockComplement k = (pairBlock k)ᶜ := by decide

theorem pairBlock_ne_pairBlockComplement : ∀ k k', pairBlock k ≠ pairBlockComplement k' := by decide

theorem pairBlock_injective : ∀ k k', pairBlock k = pairBlock k' → k = k' := by decide

theorem card_pairBlock : ∀ k, (pairBlock k).card = 2 := by decide

theorem card_pairBlockComplement : ∀ k, (pairBlockComplement k).card = 2 := by decide

theorem exists_pairBlock_of_card_eq_two :
    ∀ B : Finset (Fin 4), B.card = 2 → ∃ k, B = pairBlock k ∨ B = pairBlockComplement k := by
  decide

noncomputable def pairLabelling {t : ℕ} (k : Fin 3) (i j : Fin t) : Labelling (Fin t) 4 :=
  fun B => if B = pairBlock k then some i else if B = pairBlockComplement k then some j else none

theorem pairLabelling_pairBlock {t : ℕ} (k : Fin 3) (i j : Fin t) :
    pairLabelling k i j (pairBlock k) = some i := by
  simp [pairLabelling]

theorem pairLabelling_pairBlockComplement {t : ℕ} (k : Fin 3) (i j : Fin t) :
    pairLabelling k i j (pairBlockComplement k) = some j := by
  simp [pairLabelling, (pairBlock_ne_pairBlockComplement k k).symm]

theorem pairLabelling_injective {t : ℕ} {k k' : Fin 3} {i j i' j' : Fin t}
    (h : pairLabelling k i j = pairLabelling k' i' j') : k = k' ∧ i = i' ∧ j = j' := by
  have h1 := (congrFun h (pairBlock k)).symm.trans (pairLabelling_pairBlock k i j)
  by_cases hk : pairBlock k = pairBlock k'
  · obtain rfl := pairBlock_injective k k' hk
    rw [pairLabelling_pairBlock] at h1
    have h2 := (congrFun h (pairBlockComplement k)).symm.trans
      (pairLabelling_pairBlockComplement k i j)
    rw [pairLabelling_pairBlockComplement] at h2
    exact ⟨rfl, (Option.some_injective _ h1).symm, (Option.some_injective _ h2).symm⟩
  · have e : pairLabelling k' i' j' (pairBlock k) = none := by
      simp [pairLabelling, hk, pairBlock_ne_pairBlockComplement k k']
    rw [e] at h1
    exact absurd h1 (by simp)

theorem map_symm_eq_iff (σ : Equiv.Perm (Fin 4)) (B X : Finset (Fin 4)) :
    B.map σ.symm.toEmbedding = X ↔ B = X.map σ.toEmbedding := by
  constructor
  · rintro rfl
    ext x
    simp [Finset.mem_map_equiv]
  · rintro rfl
    ext x
    simp [Finset.mem_map_equiv]

theorem map_compl (σ : Equiv.Perm (Fin 4)) (B : Finset (Fin 4)) :
    Bᶜ.map σ.toEmbedding = (B.map σ.toEmbedding)ᶜ := by
  ext x
  simp [Finset.mem_map_equiv]

theorem permLabel_pairLabelling {t : ℕ} (σ : Equiv.Perm (Fin 4)) (k : Fin 3) (i j : Fin t) :
    ∃ k', (pairLabelling k i j).permLabel σ = pairLabelling k' i j ∨
      (pairLabelling k i j).permLabel σ = pairLabelling k' j i := by
  set B₁ := (pairBlock k).map σ.toEmbedding with hB₁
  have hc : B₁.card = 2 := by rw [hB₁, card_map, card_pairBlock]
  have hB₂ : (pairBlockComplement k).map σ.toEmbedding = B₁ᶜ := by
    rw [pairBlockComplement_eq_compl, map_compl]
  have e : (pairLabelling k i j).permLabel σ =
      fun B => if B = B₁ then some i else if B = B₁ᶜ then some j else none := by
    funext B
    simp only [permLabel, pairLabelling, map_symm_eq_iff, ← hB₁, hB₂]
  obtain ⟨k', hk' | hk'⟩ := exists_pairBlock_of_card_eq_two B₁ hc
  · refine ⟨k', Or.inl ?_⟩
    rw [e, hk', ← pairBlockComplement_eq_compl]
    rfl
  · refine ⟨k', Or.inr ?_⟩
    have hne : pairBlock k' ≠ (pairBlock k')ᶜ := by
      rw [← pairBlockComplement_eq_compl]
      exact pairBlock_ne_pairBlockComplement k' k'
    rw [e]
    funext B
    simp only [pairLabelling, hk', pairBlockComplement_eq_compl, compl_compl]
    by_cases h1 : B = pairBlock k'
    · subst h1
      simp [hne]
    · by_cases h2 : B = (pairBlock k')ᶜ <;> simp [h1, h2]

theorem supp_pairLabelling {t : ℕ} (k : Fin 3) (i j : Fin t) :
    (pairLabelling k i j).supp = {pairBlock k, pairBlockComplement k} := by
  ext B
  rw [mem_supp, mem_insert, mem_singleton]
  unfold pairLabelling
  by_cases h1 : B = pairBlock k
  · simp [h1]
  · by_cases h2 : B = pairBlockComplement k
    · simp [h2, (pairBlock_ne_pairBlockComplement k k).symm]
    · simp [h1, h2]

theorem isPartition_pairLabelling {t : ℕ} (k : Fin 3) (i j : Fin t) :
    IsPartition univ (pairLabelling k i j).supp := by
  rw [supp_pairLabelling, pairBlockComplement_eq_compl]
  refine isPartition_pair ?_ ?_
  · exact card_pos.1 (by rw [card_pairBlock]; omega)
  · exact card_pos.1 (by rw [← pairBlockComplement_eq_compl, card_pairBlockComplement]; omega)

theorem weight_pairLabelling {t : ℕ} (k : Fin 3) (i j : Fin t) :
    weight (pairLabelling k i j).supp = 50 := by
  rw [supp_pairLabelling, weight, sum_pair (pairBlock_ne_pairBlockComplement k k)]
  simp [card_pairBlock, card_pairBlockComplement]

theorem pairBlock_zero : pairBlock 0 = {0, 1} := rfl

theorem pairBlock_one : pairBlock 1 = {0, 2} := rfl

theorem pairBlock_two : pairBlock 2 = {0, 3} := rfl

theorem pairBlockComplement_zero : pairBlockComplement 0 = {2, 3} := rfl

theorem pairBlockComplement_one : pairBlockComplement 1 = {1, 3} := rfl

theorem pairBlockComplement_two : pairBlockComplement 2 = {1, 2} := rfl

section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem blockEval_pair (B : LinearMap.BilinForm K V) (hB : ∀ x y, B x y = B y x) {d : ℕ}
    {a b : Fin d} (hab : a ≠ b) (h : Fin d → V) :
    blockEval (⇑(B0066.bilinFormMultilinear B)) {a, b} h = B (h a) (h b) := by
  have hc : ({a, b} : Finset (Fin d)).card = 2 := card_pair hab
  unfold blockEval
  rw [dite_eq_left hc]
  set e := ({a, b} : Finset (Fin d)).orderEmbOfFin hc
  have h0 : e 0 ∈ ({a, b} : Finset (Fin d)) := orderEmbOfFin_mem _ hc 0
  have h1 : e 1 ∈ ({a, b} : Finset (Fin d)) := orderEmbOfFin_mem _ hc 1
  have h01 : e 0 ≠ e 1 := fun h => absurd (e.injective h) (by decide)
  show B (h (e 0)) (h (e 1)) = B (h a) (h b)
  rw [mem_insert, mem_singleton] at h0 h1
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0.trans h1.symm) h01
  · rw [h0, h1]
  · rw [h0, h1, hB]
  · exact absurd (h0.trans h1.symm) h01

noncomputable def pairCoeff {t : ℕ} (c : Matrix (Fin t) (Fin t) K) (L : Labelling (Fin t) 4) : K :=
  ∑ x : Fin 3 × Fin t × Fin t, if L = pairLabelling x.1 x.2.1 x.2.2 then c x.2.1 x.2.2 else 0

theorem pairCoeff_pairLabelling {t : ℕ} (c : Matrix (Fin t) (Fin t) K) (k : Fin 3) (i j : Fin t) :
    pairCoeff c (pairLabelling k i j) = c i j := by
  unfold pairCoeff
  rw [sum_eq_single (k, i, j)]
  · simp
  · intro x _ hx
    rw [ite_eq_right]
    intro h
    obtain ⟨h1, h2, h3⟩ := pairLabelling_injective h
    exact hx (Prod.ext h1.symm (Prod.ext h2.symm h3.symm))
  · simp

theorem pairCoeff_eq_zero {t : ℕ} (c : Matrix (Fin t) (Fin t) K) {L : Labelling (Fin t) 4}
    (hL : ∀ k i j, L ≠ pairLabelling k i j) : pairCoeff c L = 0 :=
  sum_eq_zero fun x _ => ite_eq_right (hL x.1 x.2.1 x.2.2)

theorem exists_coeff_pairing {t : ℕ} (B : Fin t → LinearMap.BilinForm K V)
    (hB : ∀ i x y, B i x y = B i y x) (c : Matrix (Fin t) (Fin t) K) (hc : c.IsSymm) :
    ∃ c' : (Fin t → ℕ) → K, ∀ h : Fin 4 → V,
      ∑ i, ∑ j, c i j * (B i (h 0) (h 1) * B j (h 2) (h 3) +
        B i (h 0) (h 2) * B j (h 1) (h 3) + B i (h 0) (h 3) * B j (h 1) (h 2)) =
      ∑ μ ∈ Fintype.piFinset fun _ : Fin t => range (4 + 1),
        c' μ * symProd (fun i => B0066.bilinFormMultilinear (B i)) μ h := by
  let g : Fin t → Form K V := fun i => ⟨2, ⇑(B0066.bilinFormMultilinear (B i))⟩
  have hinv : ∀ L : Labelling (Fin t) 4, IsPartition univ L.supp →
      ∀ σ : Equiv.Perm (Fin 4), pairCoeff c (L.permLabel σ) = pairCoeff c L := by
    intro L _ σ
    by_cases hL : ∃ k i j, L = pairLabelling k i j
    · obtain ⟨k, i, j, rfl⟩ := hL
      obtain ⟨k', hk' | hk'⟩ := permLabel_pairLabelling σ k i j
      · rw [hk', pairCoeff_pairLabelling, pairCoeff_pairLabelling]
      · rw [hk', pairCoeff_pairLabelling, pairCoeff_pairLabelling, hc.apply]
    · push Not at hL
      rw [pairCoeff_eq_zero c hL, pairCoeff_eq_zero c]
      intro k i j h
      obtain ⟨k', hk' | hk'⟩ := permLabel_pairLabelling σ.symm k i j
      · exact hL k' i j (by rw [← hk', ← h, permLabel_symm])
      · exact hL k' j i (by rw [← hk', ← h, permLabel_symm])
  have hzero : ∀ L : Labelling (Fin t) 4, (¬IsPartition univ L.supp ∨ weight L.supp ≠ 50) →
      pairCoeff c L = 0 := by
    intro L hL
    refine pairCoeff_eq_zero c fun k i j h => ?_
    subst h
    rcases hL with hL | hL
    · exact hL (isPartition_pairLabelling k i j)
    · exact hL (weight_pairLabelling k i j)
  obtain ⟨c', hc'⟩ := sum_coeff_eq_sum_symmetrisedProduct g 50 (pairCoeff c) hinv hzero
  refine ⟨c', fun h => ?_⟩
  have hS : ∀ μ, symProd (fun i => B0066.bilinFormMultilinear (B i)) μ h =
      symmetrisedProduct g μ h := fun μ => symProd_eq _ μ h
  simp only [hS]
  refine Eq.trans ?_ ((hc' h).trans (by convert rfl))
  have hlab : ∀ k i j, labelEval g (pairLabelling k i j) h =
      blockEval (⇑(B0066.bilinFormMultilinear (B i))) (pairBlock k) h *
        blockEval (⇑(B0066.bilinFormMultilinear (B j))) (pairBlockComplement k) h := by
    intro k i j
    rw [labelEval_eq, supp_pairLabelling, prod_pair (pairBlock_ne_pairBlockComplement k k),
      pairLabelling_pairBlock, pairLabelling_pairBlockComplement]
    rfl
  have hsum : ∑ L, pairCoeff c L * labelEval g L h = ∑ x : Fin 3 × Fin t × Fin t,
      c x.2.1 x.2.2 * labelEval g (pairLabelling x.1 x.2.1 x.2.2) h := by
    unfold pairCoeff
    simp only [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, ite_true]
  refine Eq.trans ?_ hsum.symm
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, hlab, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [pairBlock_zero, pairBlock_one, pairBlock_two, pairBlockComplement_zero,
    pairBlockComplement_one, pairBlockComplement_two,
    blockEval_pair (B i) (hB i) (show (0 : Fin 4) ≠ 1 by decide),
    blockEval_pair (B i) (hB i) (show (0 : Fin 4) ≠ 2 by decide),
    blockEval_pair (B i) (hB i) (show (0 : Fin 4) ≠ 3 by decide),
    blockEval_pair (B j) (hB j) (show (2 : Fin 4) ≠ 3 by decide),
    blockEval_pair (B j) (hB j) (show (1 : Fin 4) ≠ 3 by decide),
    blockEval_pair (B j) (hB j) (show (1 : Fin 4) ≠ 2 by decide)]
  ring

end

section

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

theorem two_eq_zero_of_eq_two (hp : p = 2) : (2 : ZMod p) = 0 := by
  have e : ((p : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) := congrArg (fun n : ℕ => (n : ZMod p)) hp
  have h : ((2 : ℕ) : ZMod p) = 0 := by rw [← e]; exact ZMod.natCast_self p
  exact_mod_cast h

theorem mul_self_eq_of_eq_two (hp : p = 2) (c : ZMod p) : c * c = c := by
  have e : c ^ p = c ^ 2 := congrArg (fun n : ℕ => c ^ n) hp
  rw [← sq, ← e]
  exact ZMod.pow_card c

noncomputable def diagonalForm (B : LinearMap.BilinForm (ZMod p) V)
    (hB : ∀ x y, B x y = B y x) : Module.Dual (ZMod p) V :=
  if hp : p = 2 then
    { toFun := fun x => B x x
      map_add' := fun x y => by
        simp only [map_add, LinearMap.add_apply]
        linear_combination (B x y) * two_eq_zero_of_eq_two hp + hB y x
      map_smul' := fun c x => by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        linear_combination (B x x) * mul_self_eq_of_eq_two hp c }
  else 0

theorem diagonalForm_apply (B : LinearMap.BilinForm (ZMod p) V) (hB : ∀ x y, B x y = B y x)
    (hp : p = 2) (x : V) : diagonalForm B hB x = B x x := by
  unfold diagonalForm
  rw [dite_eq_left hp]
  rfl

end

theorem symmetrisedProductsBound_four : SymmetrisedProductsBound 4 (fun r => 4 * r) := by
  intro p _ V _ _ _ T r hTs hT
  obtain ⟨A, a, b, hA, hTe⟩ := hT
  obtain ⟨k, t, ℓ, B, c, hk, ht, hBs, hcs, -, hTeq⟩ :=
    B0066.quarticSymmetricDecomposition (ZMod p) V T r A a b hTs hA hTe
  set l := (univ.filter fun j => (A j).card ≠ 2).card with hl
  set l' := (univ.filter fun j => (A j).card = 2).card with hl'
  have hlm : l + l' = r := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
      (fun j => (A j).card = 2)
    rw [card_univ, Fintype.card_fin] at h
    rw [hl, hl', add_comm]
    exact h
  let δ : Fin t → Module.Dual (ZMod p) V := fun i => diagonalForm (B i) (hBs i)
  let ℓ' : Fin (k + t) → Module.Dual (ZMod p) V := Fin.append ℓ δ
  obtain ⟨π, hπU, hπ⟩ := B0066.exists_projection_onto (B0066.commonKernel ℓ')
  let B' : Fin t → LinearMap.BilinForm (ZMod p) V := fun i => (B i).compl₁₂ π π
  have hB' : ∀ i x y, B' i x y = B' i y x := fun i x y => hBs i (π x) (π y)
  obtain ⟨c', hc'⟩ := exists_coeff_pairing B' hB' c hcs
  refine ⟨k + t, t, ℓ', fun _ => 2, fun i => B0066.bilinFormMultilinear (B' i), c', ?_,
    fun i => ⟨le_refl 2, by norm_num, fun σ h => bilinFormMultilinear_comp_perm _ (hB' i) σ h⟩,
    fun _ i => ?_, fun h hh => ?_⟩
  · show k + t + t ≤ 4 * r
    omega
  · show IsClassical p (B0066.bilinFormMultilinear (B' i))
    intro A' y hA' hy
    have hp2 : p = 2 := by
      have h1 : A'.card ≤ 2 := by simpa using card_le_univ A'
      have h2 := (Fact.out : p.Prime).two_le
      omega
    have hAu : A' = univ := eq_univ_of_card A' (by rw [hA', hp2, Fintype.card_fin])
    have hy01 : y 1 = y 0 := hy 1 (by simp [hAu]) 0 (by simp [hAu])
    have hmem := (B0066.mem_commonKernel.1 (hπU (y 0))) (Fin.natAdd k i)
    simp only [ℓ', Fin.append_right, δ, diagonalForm_apply _ _ hp2] at hmem
    show B' i (y 0) (y 1) = 0
    simp only [B', LinearMap.compl₁₂_apply]
    rw [hy01]
    exact hmem
  · have hU : ∀ j, π (h j) = h j := fun j =>
      hπ _ (B0066.mem_commonKernel.2 fun s => hh j s)
    have hk' : ∀ j s, ℓ s (h j) = 0 := fun j s => by
      have := hh j (Fin.castAdd t s)
      simpa [ℓ', Fin.append_left] using this
    refine (hTeq h hk').trans (Eq.trans ?_ (hc' h))
    simp only [B', LinearMap.compl₁₂_apply, hU]

theorem symmetrisedProductsBound_of_le_four {d : ℕ} (hd : d ≤ 4) :
    SymmetrisedProductsBound d (fun r => 4 * r) := by
  rcases Nat.lt_or_ge d 4 with h | h
  · exact SymmetrisedProductsBound.mono (symmetrisedProductsBound_of_le_three (d := d) (by omega))
      fun r => Nat.le_mul_of_pos_left r (by norm_num)
  · obtain rfl : d = 4 := by omega
    exact symmetrisedProductsBound_four

end B0169
