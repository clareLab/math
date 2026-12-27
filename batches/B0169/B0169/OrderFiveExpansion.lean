module

public import B0169.OrderFiveClassical
public import B0169.OrderFiveSymmetrisedProducts
public import B0169.SubspaceDecomposition

@[expose] public section

namespace B0169

open Module Finset Function B0055 B0055.Statements B0169.FixedLength

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

theorem isClassical_of_lt {k : ℕ} (S : (Fin k → V) →ₘₗ[ZMod p] ZMod p) (hk : k < p) :
    IsClassical p S := by
  intro A h hA _
  have := card_le_univ A
  rw [Fintype.card_fin] at this
  omega

theorem three_eq_zero_of_eq_three (hp : p = 3) : (3 : ZMod p) = 0 := by
  have e : ((p : ℕ) : ZMod p) = ((3 : ℕ) : ZMod p) := congrArg (fun n : ℕ => (n : ZMod p)) hp
  have h : ((3 : ℕ) : ZMod p) = 0 := by rw [← e]; exact ZMod.natCast_self p
  exact_mod_cast h

theorem pow_three_eq_of_eq_three (hp : p = 3) (c : ZMod p) : c ^ 3 = c := by
  have e : c ^ p = c ^ 3 := congrArg (fun n : ℕ => c ^ n) hp
  rw [← e]
  exact ZMod.pow_card c

theorem apply_vec_add_zero (C : (Fin 3 → V) →ₘₗ[ZMod p] ZMod p) (a a' y z : V) :
    C ![a + a', y, z] = C ![a, y, z] + C ![a', y, z] := by
  have e : ∀ x : V, update ![a, y, z] 0 x = ![x, y, z] := fun x => by
    funext i
    fin_cases i <;> rfl
  have h := C.map_update_add ![a, y, z] 0 a a'
  simp only [e] at h
  exact h

theorem apply_vec_add_one (C : (Fin 3 → V) →ₘₗ[ZMod p] ZMod p) (a a' x z : V) :
    C ![x, a + a', z] = C ![x, a, z] + C ![x, a', z] := by
  have e : ∀ y : V, update ![x, a, z] 1 y = ![x, y, z] := fun y => by
    funext i
    fin_cases i <;> rfl
  have h := C.map_update_add ![x, a, z] 1 a a'
  simp only [e] at h
  exact h

theorem apply_vec_add_two (C : (Fin 3 → V) →ₘₗ[ZMod p] ZMod p) (a a' x y : V) :
    C ![x, y, a + a'] = C ![x, y, a] + C ![x, y, a'] := by
  have e : ∀ z : V, update ![x, y, a] 2 z = ![x, y, z] := fun z => by
    funext i
    fin_cases i <;> rfl
  have h := C.map_update_add ![x, y, a] 2 a a'
  simp only [e] at h
  exact h

theorem apply_vec_smul (C : (Fin 3 → V) →ₘₗ[ZMod p] ZMod p) (c : ZMod p) (x : V) :
    C ![c • x, c • x, c • x] = c ^ 3 * C ![x, x, x] := by
  have e : ![c • x, c • x, c • x] = fun _ : Fin 3 => c • x := by
    funext i
    fin_cases i <;> rfl
  have e' : ![x, x, x] = fun _ : Fin 3 => x := by
    funext i
    fin_cases i <;> rfl
  rw [e, e']
  have h := C.map_smul_univ (fun _ : Fin 3 => c) (fun _ => x)
  simp only [prod_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact h

theorem multilinear_comp_perm_eq (C : (Fin 3 → V) →ₘₗ[ZMod p] ZMod p)
    (hC : ∀ ρ, permAction (ZMod p) V 3 ρ C = C) (ρ : Equiv.Perm (Fin 3)) (y : Fin 3 → V) :
    C (y ∘ ρ) = C y := by
  have e := congrArg (fun f : (Fin 3 → V) →ₘₗ[ZMod p] ZMod p => f y) (hC ρ)
  exact e

theorem apply_vec_swap_one_two (C : (Fin 3 → V) →ₘₗ[ZMod p] ZMod p)
    (hC : ∀ ρ, permAction (ZMod p) V 3 ρ C = C) (x y z : V) :
    C ![x, z, y] = C ![x, y, z] := by
  have e : ![x, z, y] = ![x, y, z] ∘ Equiv.swap 1 2 := by
    funext i
    fin_cases i <;> rfl
  rw [e, multilinear_comp_perm_eq C hC]

theorem apply_vec_swap_zero_one (C : (Fin 3 → V) →ₘₗ[ZMod p] ZMod p)
    (hC : ∀ ρ, permAction (ZMod p) V 3 ρ C = C) (x y z : V) :
    C ![y, x, z] = C ![x, y, z] := by
  have e : ![y, x, z] = ![x, y, z] ∘ Equiv.swap 0 1 := by
    funext i
    fin_cases i <;> rfl
  rw [e, multilinear_comp_perm_eq C hC]

noncomputable def cubicForm (C : (Fin 3 → V) →ₘₗ[ZMod p] ZMod p)
    (hC : ∀ ρ, permAction (ZMod p) V 3 ρ C = C) : Dual (ZMod p) V :=
  if hp : p = 3 then
    { toFun := fun x => C ![x, x, x]
      map_add' := fun x y => by
        simp only [apply_vec_add_zero, apply_vec_add_one, apply_vec_add_two]
        have h1 := apply_vec_swap_one_two C hC x x y
        have h2 := apply_vec_swap_zero_one C hC x y x
        have h3 := apply_vec_swap_zero_one C hC x y y
        have h4 := apply_vec_swap_one_two C hC y x y
        linear_combination (C ![x, x, y] + C ![x, y, y]) * three_eq_zero_of_eq_three hp +
          2 * h1 + h2 + 2 * h3 + h4
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [apply_vec_smul, pow_three_eq_of_eq_three hp] }
  else 0

theorem cubicForm_apply (C : (Fin 3 → V) →ₘₗ[ZMod p] ZMod p)
    (hC : ∀ ρ, permAction (ZMod p) V 3 ρ C = C) (hp : p = 3) (x : V) :
    cubicForm C hC x = C ![x, x, x] := by
  unfold cubicForm
  rw [dite_eq_left hp]
  rfl

theorem HasSymmetrisedProducts.of_symmetrisedProduct_kernel {d : ℕ}
    (T : (Fin d → V) →ₘₗ[ZMod p] ZMod p) {e : ℕ} (ℓ : Fin e → Dual (ZMod p) V)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] (k : Λ → ℕ)
    (S : (x : Λ) → (Fin (k x) → V) →ₘₗ[ZMod p] ZMod p)
    (hS : ∀ x, 2 ≤ k x ∧ k x < d ∧
      ∀ (σ : Equiv.Perm (Fin (k x))) (h : Fin (k x) → V), S x (h ∘ σ) = S x h)
    (hcl : IsClassical p T → ∀ x, IsClassical p (S x)) (c : (Λ → ℕ) → ZMod p)
    (hT : ∀ h : Fin d → V, (∀ j t, ℓ t (h j) = 0) →
      T h = ∑ μ ∈ Fintype.piFinset fun _ : Λ => range (d + 1),
        c μ * symmetrisedProduct (fun x => (⟨k x, ⇑(S x)⟩ : Form (ZMod p) V)) μ h) :
    HasSymmetrisedProducts T (e + Fintype.card Λ) := by
  let e' : Fin (Fintype.card Λ) ≃ Λ := (Fintype.equivFin Λ).symm
  refine ⟨e, Fintype.card Λ, ℓ, fun i => k (e' i), fun i => S (e' i),
    fun μ => c (μ ∘ e'.symm), le_rfl, fun i => hS (e' i), fun h i => hcl h (e' i),
    fun h hh => ?_⟩
  rw [hT h hh]
  have hS' : ∀ μ : Fin (Fintype.card Λ) → ℕ, symProd (fun i => S (e' i)) μ h =
      symmetrisedProduct (fun x => (⟨k x, ⇑(S x)⟩ : Form (ZMod p) V)) (μ ∘ e'.symm) h := by
    intro μ
    rw [symProd_eq]
    have := symmetrisedProduct_embedding (d := d) e'.toEmbedding
      (fun x => (⟨k x, ⇑(S x)⟩ : Form (ZMod p) V)) (μ ∘ e'.symm)
      (fun y hy => absurd ⟨e'.symm y, by simp⟩ (not_exists.2 hy))
    rw [this]
    congr 1
    funext x
    simp
  simp only [hS']
  symm
  refine Finset.sum_nbij' (fun μ => μ ∘ e'.symm) (fun ν => ν ∘ e') ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    exact Fintype.mem_piFinset.2 fun x => Fintype.mem_piFinset.1 hμ (e'.symm x)
  · intro ν hν
    exact Fintype.mem_piFinset.2 fun x => Fintype.mem_piFinset.1 hν (e' x)
  · intro μ _
    funext x
    simp
  · intro ν _
    funext x
    simp
  · intro μ _
    rfl

theorem exists_perm_of_ne : ∀ a c : Fin 3, a ≠ c → ∃ ρ : Equiv.Perm (Fin 3), ρ 0 = a ∧ ρ 1 = c := by
  decide

theorem apply_eq_zero_of_two {C : (Fin 3 → V) →ₘₗ[ZMod p] ZMod p}
    (hC : ∀ ρ, permAction (ZMod p) V 3 ρ C = C) {U : Set V}
    (h0 : ∀ x ∈ U, ∀ z ∈ U, C ![x, x, z] = 0) {A : Finset (Fin 3)} (hA : A.card = 2)
    (y : Fin 3 → V) (hy : ∀ i, y i ∈ U) (hAy : ∀ i ∈ A, ∀ j ∈ A, y i = y j) : C y = 0 := by
  obtain ⟨a, c, hac, rfl⟩ := card_eq_two.1 hA
  obtain ⟨ρ, h0', h1'⟩ := exists_perm_of_ne a c hac
  rw [← multilinear_comp_perm_eq C hC ρ]
  have hca := hAy c (by simp) a (by simp)
  have e : y ∘ ρ = ![y a, y a, y (ρ 2)] := by
    funext i
    fin_cases i
    · simp [h0']
    · simp [h1', hca]
    · rfl
  rw [e]
  exact h0 _ (hy a) _ (hy _)

section

variable {b s : ℕ}

theorem hasSymmetrisedProducts_of_expansion (β : Fin b → V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hβs : ∀ i : Fin b, i.val < s → (β i).flip = β i)
    (C : Fin b → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p)
    (hC : ∀ i ρ, permAction (ZMod p) V 3 ρ (C i) = C i) (hCs : ∀ i : Fin b, s ≤ i.val → C i = 0)
    (ν : Fin b → Fin b → Dual (ZMod p) V) (hν : ∀ a c, ν a c = ν c a)
    (hνs : ∀ a c : Fin b, s ≤ a.val ∨ s ≤ c.val → ν a c = 0)
    (T : (Fin 5 → V) →ₘₗ[ZMod p] ZMod p)
    (hT : ∀ h, T h = pairExpansion β (fun _ => C) h + matchingExpansion β (fun _ => ν) h)
    (hcl : p = 2 → IsClassical p T → ∀ i x z,
      (∀ k : Fin b, k.val < s → β k x x = 0) → C i ![x, x, z] = 0) :
    HasSymmetrisedProducts T (5 * b) := by
  let C'' : Fin b → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p :=
    fun i => C i + pairSum β fun _ l => if i < l then ν i l else 0
  have hC'' : ∀ i ρ, permAction (ZMod p) V 3 ρ (C'' i) = C'' i := fun i ρ => by
    show permAction (ZMod p) V 3 ρ (C i + pairSum β fun _ l => if i < l then ν i l else 0) =
      C i + pairSum β fun _ l => if i < l then ν i l else 0
    rw [map_add, hC i ρ, permAction_grouping hβs ν hνs i ρ]
  have hC''s : ∀ i : Fin b, s ≤ i.val → C'' i = 0 := fun i hi => by
    show C i + (pairSum β fun _ l => if i < l then ν i l else 0) = 0
    rw [hCs i hi, grouping_eq_zero ν hνs i hi, add_zero]
  let σ' : Fin b → LinearMap.BilinForm (ZMod p) V := fun i => if i.val < s then β i else 0
  have hσ' : ∀ i x y, σ' i x y = σ' i y x := fun i x y => by
    by_cases hi : i.val < s
    · have e := LinearMap.congr_fun₂ (hβs i hi) y x
      rw [LinearMap.flip_apply] at e
      simp only [σ', hi, ↓reduceIte]
      exact e
    · simp [σ', hi]
  let δ : Fin b → Dual (ZMod p) V := fun i => diagonalForm (σ' i) (hσ' i)
  let κ : Fin b → Dual (ZMod p) V := fun i => cubicForm (C'' i) (hC'' i)
  let ℓ : Fin (b + b + b) → Dual (ZMod p) V := Fin.append (Fin.append (fun k => ν k k) δ) κ
  have hνk : ∀ v ∈ B0066.commonKernel ℓ, ∀ k, ν k k v = 0 := fun v hv k => by
    have := B0066.mem_commonKernel.1 hv (Fin.castAdd b (Fin.castAdd b k))
    simpa only [ℓ, Fin.append_left, Fin.append_right] using this
  have hδk : ∀ v ∈ B0066.commonKernel ℓ, ∀ k, δ k v = 0 := fun v hv k => by
    have := B0066.mem_commonKernel.1 hv (Fin.castAdd b (Fin.natAdd b k))
    simpa only [ℓ, Fin.append_left, Fin.append_right] using this
  have hκk : ∀ v ∈ B0066.commonKernel ℓ, ∀ k, κ k v = 0 := fun v hv k => by
    have := B0066.mem_commonKernel.1 hv (Fin.natAdd (b + b) k)
    simpa only [ℓ, Fin.append_left, Fin.append_right] using this
  obtain ⟨π, hπU, hπ⟩ := B0066.exists_projection_onto (B0066.commonKernel ℓ)
  let σ'' : Fin b → LinearMap.BilinForm (ZMod p) V := fun i => (σ' i).compl₁₂ π π
  have hσ'' : ∀ i x y, σ'' i x y = σ'' i y x := fun i x y => hσ' i (π x) (π y)
  let C''' : Fin b → (Fin 3 → V) →ₘₗ[ZMod p] ZMod p := fun i => (C'' i).compLinearMap fun _ => π
  obtain ⟨c, hc⟩ := exists_coeff_pairExpansion σ'' hσ'' C'''
  refine (HasSymmetrisedProducts.of_symmetrisedProduct_kernel T ℓ productOrder
    (productForm σ'' C''') ?_ ?_ c ?_).mono
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  · intro x
    cases x with
    | inl i =>
      show 2 ≤ 2 ∧ 2 < 5 ∧ ∀ (ρ : Equiv.Perm (Fin 2)) (h : Fin 2 → V),
        B0066.bilinFormMultilinear (σ'' i) (h ∘ ρ) = B0066.bilinFormMultilinear (σ'' i) h
      exact ⟨le_rfl, by decide, fun ρ h => bilinFormMultilinear_comp_perm (σ'' i) (hσ'' i) ρ h⟩
    | inr i =>
      show 2 ≤ 3 ∧ 3 < 5 ∧ ∀ (ρ : Equiv.Perm (Fin 3)) (h : Fin 3 → V),
        C''' i (h ∘ ρ) = C''' i h
      exact ⟨by decide, by decide, fun ρ h =>
        multilinear_comp_perm_eq (C'' i) (hC'' i) ρ fun j => π (h j)⟩
  · intro hTc x
    cases x with
    | inl i =>
      show IsClassical p (B0066.bilinFormMultilinear (σ'' i))
      by_cases hp : 2 < p
      · exact isClassical_of_lt _ hp
      have hp2 : p = 2 := by
        have := (Fact.out : p.Prime).two_le
        omega
      intro A y hA hy
      have hAu : A = univ := eq_univ_of_card A (by simp [hA, hp2])
      have hy01 : y 1 = y 0 := hy 1 (by simp [hAu]) 0 (by simp [hAu])
      show σ'' i (y 0) (y 1) = 0
      rw [hy01]
      show σ' i (π (y 0)) (π (y 0)) = 0
      rw [← diagonalForm_apply (σ' i) (hσ' i) hp2]
      exact hδk _ (hπU _) i
    | inr i =>
      show IsClassical p (C''' i)
      by_cases hp : 3 < p
      · exact isClassical_of_lt _ hp
      have hp23 : p = 2 ∨ p = 3 := by
        have := (Fact.out : p.Prime).two_le
        omega
      rcases hp23 with hp2 | hp3
      · intro A y hA hy
        show (C'' i) (fun j => π (y j)) = 0
        refine apply_eq_zero_of_two (hC'' i) (U := B0066.commonKernel ℓ) (fun x hx z _ => ?_)
          (hA.trans hp2) _ (fun j => hπU _) (fun a' ha c' hc' => congrArg π (hy a' ha c' hc'))
        have hxs : ∀ k : Fin b, k.val < s → β k x x = 0 := fun k hk => by
          have := hδk x hx k
          rw [diagonalForm_apply _ _ hp2] at this
          simpa [σ', hk] using this
        show C i ![x, x, z] + (pairSum β fun _ l => if i < l then ν i l else 0) ![x, x, z] = 0
        rw [hcl hp2 hTc i x z hxs, zero_add]
        refine pairSum_const_diagonal (two_eq_zero_of_eq_two hp2) β _ x z fun l hl => ?_
        by_cases hls : l.val < s
        · exact hxs l hls
        · exfalso
          apply hl
          rw [hνs i l (Or.inr (not_lt.1 hls)), ite_self]
      · intro A y hA hy
        have hAu : A = univ := eq_univ_of_card A (by simp [hA, hp3])
        have hy0 : ∀ j, y j = y 0 := fun j => hy j (by simp [hAu]) 0 (by simp [hAu])
        have e : (fun j => π (y j)) = fun _ => π (y 0) := funext fun j => by rw [hy0 j]
        have e2 : (fun _ : Fin 3 => π (y 0)) = ![π (y 0), π (y 0), π (y 0)] := by
          funext j
          fin_cases j <;> rfl
        show (C'' i) (fun j => π (y j)) = 0
        rw [e, e2, ← cubicForm_apply (C'' i) (hC'' i) hp3]
        exact hκk _ (hπU _) i
  · intro h hh
    have hhk : ∀ j, h j ∈ B0066.commonKernel ℓ := fun j => B0066.mem_commonKernel.2 (hh j)
    have hπh : ∀ j, π (h j) = h j := fun j => hπ _ (hhk j)
    rw [← hc h, hT h,
      pairExpansion_add_matchingExpansion_eq C ν hν h fun a i => hνk _ (hhk i) a]
    simp only [pairExpansion]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    have e : (fun x => π ((h ∘ pairComplement j) x)) = h ∘ pairComplement j :=
      funext fun x => hπh _
    show β i (h (pairFirst j)) (h (pairSecond j)) * C'' i (h ∘ pairComplement j) =
      σ' i (π (h (pairFirst j))) (π (h (pairSecond j))) *
        C'' i (fun x => π ((h ∘ pairComplement j) x))
    rw [e, hπh, hπh]
    by_cases hi : i.val < s
    · simp only [σ', hi, ↓reduceIte]
    · rw [hC''s i (not_lt.1 hi)]
      simp

end

end B0169
