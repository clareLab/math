module

public import B0055.SymProd
public import B0066.Reduction
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import B0169.FixedLength

@[expose] public section

namespace B0169

open Module Finset B0055 B0055.Statements B0169.FixedLength

variable {p : ℕ} [Fact p.Prime]

def HasSymmetrisedProducts {d : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (T : (Fin d → V) →ₘₗ[ZMod p] ZMod p) (n : ℕ) : Prop :=
  ∃ (m M : ℕ) (ℓ : Fin m → Module.Dual (ZMod p) V) (k : Fin M → ℕ)
    (S : (i : Fin M) → (Fin (k i) → V) →ₘₗ[ZMod p] ZMod p) (c : (Fin M → ℕ) → ZMod p),
    m + M ≤ n ∧
    (∀ i, 2 ≤ k i ∧ k i < d ∧
      ∀ (σ : Equiv.Perm (Fin (k i))) (h : Fin (k i) → V), S i (h ∘ σ) = S i h) ∧
    (IsClassical p T → ∀ i, IsClassical p (S i)) ∧
    ∀ h : Fin d → V, (∀ j t, ℓ t (h j) = 0) →
      T h = ∑ μ ∈ Fintype.piFinset fun _ : Fin M => range (d + 1), c μ * symProd S μ h

theorem symmetrisedProductsBound_of_forall {d : ℕ} {bound : ℕ → ℕ}
    (h : ∀ (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V]
      [FiniteDimensional (ZMod p) V] (T : (Fin d → V) →ₘₗ[ZMod p] ZMod p) (r : ℕ),
      (∀ (σ : Equiv.Perm (Fin d)) (h : Fin d → V), T (h ∘ σ) = T h) →
        PartitionRankLE (⇑T) r → HasSymmetrisedProducts T (bound r)) :
    SymmetrisedProductsBound d bound :=
  fun p _ V _ _ _ T r hTs hT => h p V T r hTs hT

section

variable {d : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod p) V]

theorem HasSymmetrisedProducts.mono {T : (Fin d → V) →ₘₗ[ZMod p] ZMod p} {n n' : ℕ}
    (h : HasSymmetrisedProducts T n) (hn : n ≤ n') : HasSymmetrisedProducts T n' := by
  obtain ⟨m, M, ℓ, k, S, c, hc, hS, hcl, heq⟩ := h
  exact ⟨m, M, ℓ, k, S, c, hc.trans hn, hS, hcl, heq⟩

theorem blockVal_compLinearMap {W : Type} [AddCommGroup W] [Module (ZMod p) W] {k : ℕ}
    (S : (Fin k → V) →ₘₗ[ZMod p] ZMod p) (π : W →ₗ[ZMod p] V) (B : Finset (Fin d))
    (h : Fin d → W) :
    blockVal (S.compLinearMap fun _ => π) B h = blockVal S B fun j => π (h j) := by
  unfold blockVal
  split_ifs <;> rfl

theorem symProd_compLinearMap {W : Type} [AddCommGroup W] [Module (ZMod p) W] {M : ℕ}
    {k : Fin M → ℕ} (S : (i : Fin M) → (Fin (k i) → V) →ₘₗ[ZMod p] ZMod p)
    (π : W →ₗ[ZMod p] V) (μ : Fin M → ℕ) (h : Fin d → W) :
    symProd (fun i => (S i).compLinearMap fun _ => π) μ h = symProd S μ fun j => π (h j) := by
  unfold symProd
  simp only [blockVal_compLinearMap]

theorem isClassical_compLinearMap {W : Type} [AddCommGroup W] [Module (ZMod p) W] {k : ℕ}
    {S : (Fin k → V) →ₘₗ[ZMod p] ZMod p} (hS : IsClassical p S) (π : W →ₗ[ZMod p] V) :
    IsClassical p (S.compLinearMap fun _ => π) := by
  intro A y hA hy
  exact hS A (fun j => π (y j)) hA fun a ha b hb => by rw [hy a ha b hb]

theorem HasSymmetrisedProducts.of_subspace [FiniteDimensional (ZMod p) V]
    (T : (Fin d → V) →ₘₗ[ZMod p] ZMod p) (U : Submodule (ZMod p) V) {c n : ℕ}
    (hc : finrank (ZMod p) V ≤ finrank (ZMod p) U + c)
    (hU : HasSymmetrisedProducts (T.compLinearMap fun _ => U.subtype) n) :
    HasSymmetrisedProducts T (c + n) := by
  obtain ⟨m, M, ℓ, k, S, c', hcount, hS, hcl, heq⟩ := hU
  let e := Module.finBasis (ZMod p) (V ⧸ U)
  have ha : finrank (ZMod p) (V ⧸ U) ≤ c := by
    have := Submodule.finrank_quotient_add_finrank U
    omega
  obtain ⟨π, hπ⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  have hπU : ∀ u : U, π u = u := fun u => LinearMap.congr_fun hπ u
  refine ⟨finrank (ZMod p) (V ⧸ U) + m, M,
    Fin.append (fun t => e.coord t ∘ₗ U.mkQ) (fun t => ℓ t ∘ₗ π), k,
    fun i => (S i).compLinearMap fun _ => π, c', by omega,
    fun i => ⟨(hS i).1, (hS i).2.1, fun σ h => (hS i).2.2 σ fun j => π (h j)⟩,
    fun hT i => ?_, fun h hh => ?_⟩
  · refine isClassical_compLinearMap (hcl ?_ i) π
    exact isClassical_compLinearMap hT U.subtype
  · have hmem : ∀ j, h j ∈ U := by
      intro j
      have h0 : ∀ t, e.repr (U.mkQ (h j)) t = 0 := fun t => by
        simpa using hh j (Fin.castAdd m t)
      have h1 : e.repr (U.mkQ (h j)) = 0 := Finsupp.ext h0
      rw [LinearEquiv.map_eq_zero_iff] at h1
      exact (Submodule.Quotient.mk_eq_zero U).1 h1
    let w : Fin d → U := fun j => ⟨h j, hmem j⟩
    have hw : ∀ j, π (h j) = w j := fun j => hπU (w j)
    have hker : ∀ j t, ℓ t (w j) = 0 := fun j t => by
      have := hh j (Fin.natAdd (finrank (ZMod p) (V ⧸ U)) t)
      simpa [hw] using this
    have hT1 : T h = (T.compLinearMap fun _ => U.subtype) w := rfl
    rw [hT1, heq w hker]
    refine sum_congr rfl fun μ _ => ?_
    rw [symProd_compLinearMap]
    congr 2
    funext j
    exact (hw j).symm

theorem finrank_le_finrank_commonKernel_add [FiniteDimensional (ZMod p) V] {c : ℕ}
    (ψ : Fin c → Module.Dual (ZMod p) V) :
    finrank (ZMod p) V ≤ finrank (ZMod p) (B0066.commonKernel ψ) + c := by
  have hker : B0066.commonKernel ψ = LinearMap.ker (LinearMap.pi ψ) := by
    ext v
    simp [B0066.mem_commonKernel, funext_iff]
  have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi ψ)
  have h2 : finrank (ZMod p) (LinearMap.range (LinearMap.pi ψ)) ≤ c := by
    have := Submodule.finrank_le (LinearMap.range (LinearMap.pi ψ))
    simpa using this
  rw [hker]
  omega

theorem HasSymmetrisedProducts.of_commonKernel [FiniteDimensional (ZMod p) V]
    (T : (Fin d → V) →ₘₗ[ZMod p] ZMod p) {c n : ℕ} (ψ : Fin c → Module.Dual (ZMod p) V)
    (hU : HasSymmetrisedProducts (T.compLinearMap fun _ => (B0066.commonKernel ψ).subtype) n) :
    HasSymmetrisedProducts T (c + n) :=
  HasSymmetrisedProducts.of_subspace T _ (finrank_le_finrank_commonKernel_add ψ) hU

theorem HasSymmetrisedProducts.of_symmetrisedProduct (T : (Fin d → V) →ₘₗ[ZMod p] ZMod p)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] (k : Λ → ℕ)
    (S : (x : Λ) → (Fin (k x) → V) →ₘₗ[ZMod p] ZMod p)
    (hS : ∀ x, 2 ≤ k x ∧ k x < d ∧
      ∀ (σ : Equiv.Perm (Fin (k x))) (h : Fin (k x) → V), S x (h ∘ σ) = S x h)
    (hcl : IsClassical p T → ∀ x, IsClassical p (S x)) (c : (Λ → ℕ) → ZMod p)
    (hT : ∀ h : Fin d → V, T h = ∑ μ ∈ Fintype.piFinset fun _ : Λ => range (d + 1),
      c μ * symmetrisedProduct (fun x => (⟨k x, ⇑(S x)⟩ : Form (ZMod p) V)) μ h) :
    HasSymmetrisedProducts T (Fintype.card Λ) := by
  let e : Fin (Fintype.card Λ) ≃ Λ := (Fintype.equivFin Λ).symm
  refine ⟨0, Fintype.card Λ, Fin.elim0, fun i => k (e i), fun i => S (e i),
    fun μ => c (μ ∘ e.symm), by omega, fun i => hS (e i), fun h i => hcl h (e i),
    fun h _ => ?_⟩
  rw [hT h]
  have hS' : ∀ μ : Fin (Fintype.card Λ) → ℕ, symProd (fun i => S (e i)) μ h =
      symmetrisedProduct (fun x => (⟨k x, ⇑(S x)⟩ : Form (ZMod p) V)) (μ ∘ e.symm) h := by
    intro μ
    rw [symProd_eq]
    have := symmetrisedProduct_embedding (d := d) e.toEmbedding
      (fun x => (⟨k x, ⇑(S x)⟩ : Form (ZMod p) V)) (μ ∘ e.symm)
      (fun y hy => absurd ⟨e.symm y, by simp⟩ (not_exists.2 hy))
    rw [this]
    congr 1
    funext x
    simp
  simp only [hS']
  symm
  refine Finset.sum_nbij' (fun μ => μ ∘ e.symm) (fun ν => ν ∘ e) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    exact Fintype.mem_piFinset.2 fun x => Fintype.mem_piFinset.1 hμ (e.symm x)
  · intro ν hν
    exact Fintype.mem_piFinset.2 fun x => Fintype.mem_piFinset.1 hν (e x)
  · intro μ _
    funext x
    simp
  · intro ν _
    funext x
    simp
  · intro μ _
    rfl

end

end B0169
