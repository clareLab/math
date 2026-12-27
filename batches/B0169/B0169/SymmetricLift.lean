module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import B0169.Coboundary
public import B0169.Regularisation

@[expose] public section

namespace B0169

open Module Finset

section Transport

variable {F G P U : Type*} [Field F] [Group G] [AddCommGroup P] [Module F P] [AddCommGroup U]
  [Module F U] (ρ : Representation F G U) (Φ : P →ₗ[F] U)
  (hΦ : ∀ σ u, ∃ u', Φ u' = ρ σ (Φ u))

noncomputable def transportFun (σ : G) (u : P) : P := (hΦ σ u).choose

theorem transportFun_spec (σ : G) (u : P) : Φ (transportFun ρ Φ hΦ σ u) = ρ σ (Φ u) :=
  (hΦ σ u).choose_spec

variable (hinj : Function.Injective Φ)

noncomputable def transportRep : Representation F G P where
  toFun σ :=
    { toFun := transportFun ρ Φ hΦ σ
      map_add' := fun u v => hinj (by
        rw [map_add, transportFun_spec, transportFun_spec, transportFun_spec, map_add, map_add])
      map_smul' := fun c u => hinj (by
        rw [map_smul, transportFun_spec, transportFun_spec, RingHom.id_apply, map_smul,
          map_smul]) }
  map_one' := LinearMap.ext fun u => hinj (show Φ (transportFun ρ Φ hΦ 1 u) = Φ u by
    rw [transportFun_spec, map_one]
    rfl)
  map_mul' σ τ := LinearMap.ext fun u => hinj (show Φ (transportFun ρ Φ hΦ (σ * τ) u) =
      Φ (transportFun ρ Φ hΦ σ (transportFun ρ Φ hΦ τ u)) by
    rw [transportFun_spec, transportFun_spec, transportFun_spec, map_mul]
    rfl)

theorem transportRep_spec (σ : G) (u : P) : Φ (transportRep ρ Φ hΦ hinj σ u) = ρ σ (Φ u) :=
  transportFun_spec ρ Φ hΦ σ u

end Transport

def permAction (F W : Type*) [Field F] [AddCommGroup W] [Module F W] (n : ℕ) :
    Representation F (Equiv.Perm (Fin n)) ((Fin n → W) →ₘₗ[F] F) where
  toFun σ :=
    { toFun := fun f => f.domDomCongr σ
      map_add' := fun _ _ => MultilinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => MultilinearMap.ext fun _ => rfl }
  map_one' := LinearMap.ext fun _ => MultilinearMap.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => MultilinearMap.ext fun _ => rfl

theorem permAction_apply {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (f : (Fin n → W) →ₘₗ[F] F) (h : Fin n → W) :
    permAction F W n σ f h = f (h ∘ σ) := rfl

def pairFst : Fin 3 → Fin 3 := ![1, 0, 0]

def pairSnd : Fin 3 → Fin 3 := ![2, 2, 1]

theorem pair_perm : ∀ (σ : Equiv.Perm (Fin 3)) (k : Fin 3),
    (σ (pairFst k) = pairFst (σ k) ∧ σ (pairSnd k) = pairSnd (σ k)) ∨
      (σ (pairFst k) = pairSnd (σ k) ∧ σ (pairSnd k) = pairFst (σ k)) := by
  decide

theorem eq_one_or_eq_swap : ∀ σ : Equiv.Perm (Fin 3), σ 2 = 2 → σ = 1 ∨ σ = Equiv.swap 0 1 := by
  decide

theorem card_stabilizer_two :
    Nat.card (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)) = 2 := by
  have e : ∀ σ : Equiv.Perm (Fin 3),
      σ ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) ↔ σ (2 : Fin 3) = 2 := fun σ => by
    rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
  rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
  decide

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

def pairTerm (β : W →ₗ[F] W →ₗ[F] F) (ℓ : Dual F W) (k : Fin 3) :
    (Fin 3 → W) →ₘₗ[F] F where
  toFun y := β (y (pairFst k)) (y (pairSnd k)) * ℓ (y k)
  map_update_add' := by
    intro inst y i x x'
    obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    fin_cases k <;> fin_cases i <;> simp [pairFst, pairSnd] <;> ring
  map_update_smul' := by
    intro inst y i c x
    obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    fin_cases k <;> fin_cases i <;> simp [pairFst, pairSnd] <;> ring

theorem pairTerm_apply (β : W →ₗ[F] W →ₗ[F] F) (ℓ : Dual F W) (k : Fin 3) (y : Fin 3 → W) :
    pairTerm β ℓ k y = β (y (pairFst k)) (y (pairSnd k)) * ℓ (y k) := rfl

theorem pairTerm_sub_left (β β' : W →ₗ[F] W →ₗ[F] F) (ℓ : Dual F W) (k : Fin 3) :
    pairTerm (β - β') ℓ k = pairTerm β ℓ k - pairTerm β' ℓ k :=
  MultilinearMap.ext fun y => by simp [pairTerm_apply, sub_mul]

theorem pairTerm_add_right (β : W →ₗ[F] W →ₗ[F] F) (ℓ ℓ' : Dual F W) (k : Fin 3) :
    pairTerm β (ℓ + ℓ') k = pairTerm β ℓ k + pairTerm β ℓ' k :=
  MultilinearMap.ext fun y => by simp [pairTerm_apply, mul_add]

theorem pairTerm_smul_right (β : W →ₗ[F] W →ₗ[F] F) (c : F) (ℓ : Dual F W) (k : Fin 3) :
    pairTerm β (c • ℓ) k = c • pairTerm β ℓ k :=
  MultilinearMap.ext fun y => by simp [pairTerm_apply, mul_left_comm]

def pairComponent {b : ℕ} (β : Fin b → W →ₗ[F] W →ₗ[F] F) (k : Fin 3) :
    (Fin b → Dual F W) →ₗ[F] (Fin 3 → W) →ₘₗ[F] F where
  toFun ℓ := ∑ i, pairTerm (β i) (ℓ i) k
  map_add' ℓ ℓ' := by simp [pairTerm_add_right, Finset.sum_add_distrib]
  map_smul' c ℓ := by simp [pairTerm_smul_right, Finset.smul_sum]

def pairSum {b : ℕ} (β : Fin b → W →ₗ[F] W →ₗ[F] F) :
    (Fin 3 → Fin b → Dual F W) →ₗ[F] (Fin 3 → W) →ₘₗ[F] F where
  toFun ℓ := ∑ k, pairComponent β k (ℓ k)
  map_add' ℓ ℓ' := by simp [Finset.sum_add_distrib]
  map_smul' c ℓ := by simp [Finset.smul_sum]

theorem pairSum_apply {b : ℕ} (β : Fin b → W →ₗ[F] W →ₗ[F] F) (ℓ : Fin 3 → Fin b → Dual F W)
    (y : Fin 3 → W) :
    pairSum β ℓ y = ∑ k, ∑ i, β i (y (pairFst k)) (y (pairSnd k)) * ℓ k i (y k) := by
  change (∑ k, ∑ i, pairTerm (β i) (ℓ k i) k) y = _
  simp [pairTerm_apply]

theorem pairSum_single {b : ℕ} (β : Fin b → W →ₗ[F] W →ₗ[F] F) (k : Fin 3)
    (u : Fin b → Dual F W) : pairSum β (Pi.single k u) = pairComponent β k u := by
  classical
  change ∑ j, pairComponent β j ((Pi.single k u : Fin 3 → Fin b → Dual F W) j) = _
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero])
    (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same]

theorem range_pairComponent_le {b : ℕ} (β : Fin b → W →ₗ[F] W →ₗ[F] F) (k : Fin 3) :
    LinearMap.range (pairComponent β k) ≤ LinearMap.range (pairSum β) := by
  classical
  rintro _ ⟨u, rfl⟩
  exact ⟨Pi.single k u, pairSum_single β k u⟩

theorem pairTerm_mem_range {B : Submodule F (W →ₗ[F] W →ₗ[F] F)} {b : ℕ}
    {β : Fin b → W →ₗ[F] W →ₗ[F] F} (hspan : ∀ γ ∈ B, ∃ c : Fin b → F, γ = ∑ i, c i • β i)
    {γ : W →ₗ[F] W →ₗ[F] F} (hγ : γ ∈ B) (ℓ : Dual F W) (k : Fin 3) :
    pairTerm γ ℓ k ∈ LinearMap.range (pairComponent β k) := by
  obtain ⟨c, rfl⟩ := hspan γ hγ
  refine ⟨fun i => c i • ℓ, MultilinearMap.ext fun y => ?_⟩
  simp only [pairComponent, LinearMap.coe_mk, AddHom.coe_mk, sum_apply,
    pairTerm_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem permAction_pairTerm (σ : Equiv.Perm (Fin 3)) (γ : W →ₗ[F] W →ₗ[F] F) (ℓ : Dual F W)
    (k : Fin 3) :
    permAction F W 3 σ (pairTerm γ ℓ k) = pairTerm γ ℓ (σ k) ∨
      permAction F W 3 σ (pairTerm γ ℓ k) = pairTerm γ.flip ℓ (σ k) := by
  rcases pair_perm σ k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine MultilinearMap.ext fun y => ?_
    simp only [permAction_apply, pairTerm_apply, Function.comp_apply, h1, h2]
  · right
    refine MultilinearMap.ext fun y => ?_
    simp only [permAction_apply, pairTerm_apply, Function.comp_apply, h1, h2,
      LinearMap.flip_apply]

theorem permAction_swap_pairTerm (γ : W →ₗ[F] W →ₗ[F] F) (ℓ : Dual F W) :
    permAction F W 3 (Equiv.swap 0 1) (pairTerm γ ℓ 2) = pairTerm γ.flip ℓ 2 :=
  MultilinearMap.ext fun y => by
    simp [permAction_apply, pairTerm_apply, pairFst, pairSnd, Equiv.swap_apply_of_ne_of_ne]

section Lift

variable {B : Submodule F (W →ₗ[F] W →ₗ[F] F)} {b : ℕ} {β : Fin b → W →ₗ[F] W →ₗ[F] F}

theorem sub_flip_mem (hflip : IsFlipStable B) {γ : W →ₗ[F] W →ₗ[F] F} (hγ : γ ∈ B) :
    γ.flip - γ ∈ B := by
  have e : γ.flip - γ = γ.flip + (-1 : F) • γ :=
    LinearMap.ext₂ fun x y => by simp [sub_eq_add_neg]
  rw [e]
  exact B.add_mem (hflip _ hγ) (B.smul_mem _ hγ)

theorem permAction_pairComponent_mem (hflip : IsFlipStable B)
    (hspan : ∀ γ ∈ B, ∃ c : Fin b → F, γ = ∑ i, c i • β i) (hβB : ∀ i, β i ∈ B)
    (σ : Equiv.Perm (Fin 3)) (k : Fin 3) (u : Fin b → Dual F W) :
    permAction F W 3 σ (pairComponent β k u) ∈ LinearMap.range (pairComponent β (σ k)) := by
  change permAction F W 3 σ (∑ i, pairTerm (β i) (u i) k) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases permAction_pairTerm σ (β i) (u i) k with h | h <;> rw [h]
  · exact pairTerm_mem_range hspan (hβB i) _ _
  · exact pairTerm_mem_range hspan (hflip _ (hβB i)) _ _

theorem permAction_pairSum_mem (hflip : IsFlipStable B)
    (hspan : ∀ γ ∈ B, ∃ c : Fin b → F, γ = ∑ i, c i • β i) (hβB : ∀ i, β i ∈ B)
    (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → Fin b → Dual F W) :
    permAction F W 3 σ (pairSum β u) ∈ LinearMap.range (pairSum β) := by
  change permAction F W 3 σ (∑ k, pairComponent β k (u k)) ∈ _
  rw [map_sum]
  exact Submodule.sum_mem _ fun k _ =>
    range_pairComponent_le β (σ k) (permAction_pairComponent_mem hflip hspan hβB σ k (u k))

variable [FiniteDimensional F W]

theorem pairSum_injective {L : ℕ} (hB : HasSlopeGT B L) (hL : 2 ≤ L) (hβB : ∀ i, β i ∈ B)
    (hβ : LinearIndependent F β) : Function.Injective (pairSum β) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ℓ hℓ
  have h : ∀ x y z, ∑ i, (β i x y * ℓ 2 i z + β i x z * ℓ 1 i y + β i y z * ℓ 0 i x) = 0 := by
    intro x y z
    have e : pairSum β ℓ ![x, y, z] = 0 := by
      rw [hℓ]
      rfl
    rw [pairSum_apply, Fin.sum_univ_three] at e
    simp [pairFst, pairSnd] at e
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linear_combination e
  obtain ⟨h0, h1, h2⟩ := eq_zero_of_sum_eq_zero hB hL β hβB hβ (ℓ 0) (ℓ 1) (ℓ 2) h
  funext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

theorem eq_zero_of_mem_pairComponent {L : ℕ} (hB : HasSlopeGT B L) (hL : 2 ≤ L)
    (hβB : ∀ i, β i ∈ B) (hβ : LinearIndependent F β)
    {m₀ m₁ m₂ : (Fin 3 → W) →ₘₗ[F] F}
    (h₀ : m₀ ∈ LinearMap.range (pairComponent β 0)) (h₁ : m₁ ∈ LinearMap.range (pairComponent β 1))
    (h₂ : m₂ ∈ LinearMap.range (pairComponent β 2)) (hs : m₀ + m₁ + m₂ = 0) :
    m₀ = 0 ∧ m₁ = 0 ∧ m₂ = 0 := by
  obtain ⟨u₀, rfl⟩ := h₀
  obtain ⟨u₁, rfl⟩ := h₁
  obtain ⟨u₂, rfl⟩ := h₂
  have hu : (![u₀, u₁, u₂] : Fin 3 → Fin b → Dual F W) = 0 := by
    refine pairSum_injective hB hL hβB hβ ?_
    rw [map_zero, ← hs]
    simp [pairSum, Fin.sum_univ_three]
  have e₀ := congrFun hu 0
  have e₁ := congrFun hu 1
  have e₂ := congrFun hu 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply] at e₀ e₁ e₂
  rw [e₀, e₁, e₂]
  simp

theorem exists_symmetric_of_two_ne_zero {L : ℕ} (hB : HasSlopeGT B L) (hL : 2 ≤ L)
    (hflip : IsFlipStable B) (hβB : ∀ i, β i ∈ B) (hβ : LinearIndependent F β)
    (hspan : ∀ γ ∈ B, ∃ c : Fin b → F, γ = ∑ i, c i • β i) (h2 : (2 : F) ≠ 0)
    (C : (Fin 3 → W) →ₘₗ[F] F)
    (hC : ∀ σ, permAction F W 3 σ C - C ∈ LinearMap.range (pairSum β)) :
    ∃ C' : (Fin 3 → W) →ₘₗ[F] F,
      (∀ σ, permAction F W 3 σ C' = C') ∧ C - C' ∈ LinearMap.range (pairSum β) := by
  classical
  have hinj := pairSum_injective hB hL hβB hβ
  have hΦ : ∀ σ u, ∃ u', pairSum β u' = permAction F W 3 σ (pairSum β u) :=
    fun σ u => permAction_pairSum_mem hflip hspan hβB σ u
  set ρ := transportRep (permAction F W 3) (pairSum β) hΦ hinj
  have hρ : ∀ σ u, pairSum β (ρ σ u) = permAction F W 3 σ (pairSum β u) :=
    transportRep_spec (permAction F W 3) (pairSum β) hΦ hinj
  choose c hc using fun σ => LinearMap.mem_range.1 (hC σ)
  have hcoc : ∀ σ τ, c (σ * τ) = c σ + ρ σ (c τ) := fun σ τ => hinj (by
    simp only [map_add, hρ, hc, map_sub, map_mul, mul_apply_eq_comp]
    abel)
  let π : Fin 3 → (Fin 3 → Fin b → Dual F W) →ₗ[F] (Fin 3 → Fin b → Dual F W) :=
    fun k => LinearMap.single F (fun _ : Fin 3 => Fin b → Dual F W) k ∘ₗ LinearMap.proj k
  have hπ : ∀ k u, π k u = Pi.single k (u k) := fun _ _ => rfl
  have hsum : ∀ u, ∑ k, π k u = u := fun u => by
    simp only [hπ]
    exact Finset.univ_sum_single u
  have horth : ∀ k j u, π k (π j u) = if k = j then π j u else 0 := by
    intro k j u
    by_cases hkj : k = j
    · subst hkj
      simp [hπ]
    · simp [hπ, hkj]
  have hequi : ∀ (g : Equiv.Perm (Fin 3)) k u, π (g • k) (ρ g u) = ρ g (π k u) := by
    intro g k u
    have key : ∀ j, ∃ w, ρ g (Pi.single j (u j)) = Pi.single (g j) w := fun j => by
      obtain ⟨w, hw⟩ := permAction_pairComponent_mem hflip hspan hβB g j (u j)
      exact ⟨w, hinj (by rw [hρ, pairSum_single, pairSum_single, hw])⟩
    choose w hw using key
    have hu : ρ g u = ∑ j, Pi.single (g j) (w j) := by
      conv_lhs => rw [← Finset.univ_sum_single u]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => hw j
    rw [hπ, hπ, hw k, hu, Equiv.Perm.smul_def]
    congr 1
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · exact Pi.single_eq_same _ _
    · intro j _ hj
      exact Pi.single_eq_of_ne (fun h => hj (g.injective h).symm) _
    · intro h
      exact absurd (Finset.mem_univ k) h
  have htrans : ∀ k : Fin 3, ∃ g : Equiv.Perm (Fin 3), g • (2 : Fin 3) = k :=
    fun k => ⟨Equiv.swap 2 k, by rw [Equiv.Perm.smul_def, Equiv.swap_apply_left]⟩
  have hH : (Nat.card (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)) : F) ≠ 0 := by
    rw [card_stabilizer_two]
    exact_mod_cast h2
  obtain ⟨a, ha⟩ := exists_eq_sub_of_cocycle ρ π hsum horth hequi 2 htrans hH c hcoc
  refine ⟨C - pairSum β a, fun σ => ?_, ?_⟩
  · have e : ρ σ a = c σ + a := by
      rw [ha σ]
      abel
    rw [map_sub, ← hρ, e, map_add, hc σ]
    abel
  · rw [sub_sub_cancel]
    exact LinearMap.mem_range_self _ a

theorem exists_symmetric_of_three_ne_zero {L : ℕ} (hB : HasSlopeGT B L) (hL : 2 ≤ L)
    (hflip : IsFlipStable B) (hβB : ∀ i, β i ∈ B) (hβ : LinearIndependent F β)
    (hspan : ∀ γ ∈ B, ∃ c : Fin b → F, γ = ∑ i, c i • β i) (h3 : (3 : F) ≠ 0)
    (C : (Fin 3 → W) →ₘₗ[F] F)
    (hC : ∀ σ, permAction F W 3 σ C - C ∈ LinearMap.range (pairSum β))
    (ℓ₀ ℓ₁ : Fin b → Dual F W) {t : ℕ} (γ : Fin t → W →ₗ[F] W →ₗ[F] F) (hγ : ∀ s, γ s ∈ B)
    (ν : Fin t → Dual F W)
    (hτ : permAction F W 3 (Equiv.swap 0 1) C - C = pairComponent β 0 ℓ₀ +
      pairComponent β 1 ℓ₁ + ∑ s, pairTerm ((γ s).flip - γ s) (ν s) 2) :
    ∃ C' : (Fin 3 → W) →ₘₗ[F] F,
      (∀ σ, permAction F W 3 σ C' = C') ∧ C - C' ∈ LinearMap.range (pairSum β) := by
  classical
  set ρ := permAction F W 3
  set τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  set A := LinearMap.range (pairSum β)
  set c₀ := pairComponent β 0 ℓ₀
  set c₁ := pairComponent β 1 ℓ₁
  set c₂ := ∑ s, pairTerm ((γ s).flip - γ s) (ν s) 2
  have hττ : ∀ f, ρ τ (ρ τ f) = f := fun f => by
    rw [← mul_apply_eq_comp, ← map_mul, Equiv.swap_mul_self, map_one]
    rfl
  have hc₂ : c₂ ∈ LinearMap.range (pairComponent β 2) :=
    Submodule.sum_mem _ fun s _ => pairTerm_mem_range hspan (sub_flip_mem hflip (hγ s)) _ _
  have m₀ : ρ τ c₁ + c₀ ∈ LinearMap.range (pairComponent β 0) :=
    add_mem (permAction_pairComponent_mem hflip hspan hβB τ 1 ℓ₁) (LinearMap.mem_range_self _ _)
  have m₁ : ρ τ c₀ + c₁ ∈ LinearMap.range (pairComponent β 1) :=
    add_mem (permAction_pairComponent_mem hflip hspan hβB τ 0 ℓ₀) (LinearMap.mem_range_self _ _)
  have m₂ : ρ τ c₂ + c₂ ∈ LinearMap.range (pairComponent β 2) := by
    obtain ⟨u, hu⟩ := hc₂
    refine add_mem ?_ ⟨u, hu⟩
    rw [← hu]
    exact permAction_pairComponent_mem hflip hspan hβB τ 2 u
  have hs : (ρ τ c₁ + c₀) + (ρ τ c₀ + c₁) + (ρ τ c₂ + c₂) = 0 := by
    have e : ρ τ (c₀ + c₁ + c₂) = -(c₀ + c₁ + c₂) := by
      rw [← hτ, map_sub, hττ]
      abel
    rw [map_add, map_add] at e
    calc (ρ τ c₁ + c₀) + (ρ τ c₀ + c₁) + (ρ τ c₂ + c₂)
        = (ρ τ c₀ + ρ τ c₁ + ρ τ c₂) + (c₀ + c₁ + c₂) := by abel
      _ = 0 := by rw [e]; abel
  have h01 : ρ τ c₀ = -c₁ :=
    eq_neg_of_add_eq_zero_left (eq_zero_of_mem_pairComponent hB hL hβB hβ m₀ m₁ m₂ hs).2.1
  set a := -c₀ + ∑ s, pairTerm (γ s) (ν s) 2
  have hτa : ρ τ a - a = ρ τ C - C := by
    have e : ρ τ a = c₁ + ∑ s, pairTerm (γ s).flip (ν s) 2 := by
      simp only [a, map_add, map_neg, map_sum, h01, neg_neg]
      exact congrArg _ (Finset.sum_congr rfl fun s _ => permAction_swap_pairTerm _ _)
    rw [e, hτ]
    simp only [a, c₂, pairTerm_sub_left, Finset.sum_sub_distrib]
    abel
  have haA : a ∈ A :=
    add_mem (neg_mem (range_pairComponent_le β 0 (LinearMap.mem_range_self _ _)))
      (Submodule.sum_mem _ fun s _ => range_pairComponent_le β 2 (pairTerm_mem_range hspan (hγ s)
        _ _))
  have hρA : ∀ σ x, x ∈ A → ρ σ x ∈ A := by
    rintro σ _ ⟨u, rfl⟩
    exact permAction_pairSum_mem hflip hspan hβB σ u
  set C₁ := C - a
  have hC₁τ : ρ τ C₁ = C₁ := by
    rw [map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp hτa.symm
  have hC₁ : ∀ σ, ρ σ C₁ - C₁ ∈ A := fun σ => by
    have e : ρ σ C₁ - C₁ = (ρ σ C - C) - (ρ σ a - a) := by
      rw [map_sub]
      simp only [C₁]
      abel
    rw [e]
    exact sub_mem (hC σ) (sub_mem (hρA σ a haA) haA)
  set H := MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)
  let _ : Fintype (Equiv.Perm (Fin 3) ⧸ H) := Fintype.ofFinite _
  have hH : ∀ h ∈ H, ρ h C₁ = C₁ := by
    intro h hh
    rcases eq_one_or_eq_swap h hh with rfl | rfl
    · rw [map_one]
      rfl
    · exact hC₁τ
  have hcard : Fintype.card (Equiv.Perm (Fin 3) ⧸ H) = 3 := by
    have e := Subgroup.index_mul_card H
    rw [card_stabilizer_two, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 3)),
      Fintype.card_perm, Fintype.card_fin] at e
    rw [Fintype.card_eq_nat_card]
    change H.index = 3
    simp only [Nat.factorial] at e
    omega
  have hN := sum_quotient_out_sub_mem ρ H A C₁ hC₁
  rw [hcard] at hN
  refine ⟨(3 : F)⁻¹ • ∑ q : Equiv.Perm (Fin 3) ⧸ H, ρ q.out C₁, fun σ => ?_, ?_⟩
  · rw [map_smul, smul_sum_quotient_out ρ H C₁ hH σ]
  · have e : C - (3 : F)⁻¹ • ∑ q : Equiv.Perm (Fin 3) ⧸ H, ρ q.out C₁ =
        a - (3 : F)⁻¹ • (∑ q : Equiv.Perm (Fin 3) ⧸ H, ρ q.out C₁ - ((3 : ℕ) : F) • C₁) := by
      rw [smul_sub, smul_smul, Nat.cast_ofNat, inv_mul_cancel₀ h3, one_smul]
      simp only [C₁]
      abel
    rw [e]
    exact sub_mem haA (Submodule.smul_mem _ _ hN)

end Lift

end B0169
