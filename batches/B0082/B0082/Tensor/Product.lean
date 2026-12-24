module

public import B0082.Tensor.Restriction

@[expose] public section

namespace B0082

namespace Tensor

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

def familyProduct {C : Type} [Fintype C] [DecidableEq C] (T : C → Tensor F ι) : Tensor F ι where
  index i := (c : C) → (T c).index i
  entry a := ∏ c, (T c).entry fun i => a i c

omit [Fintype ι] [DecidableEq ι] in
theorem familyProduct_entry_eq_one {C : Type} [Fintype C] [DecidableEq C] (T : C → Tensor F ι)
    (a : (i : ι) → (familyProduct T).index i) (h : ∀ c, (T c).entry (fun i => a i c) = 1) :
    (familyProduct T).entry a = 1 :=
  Finset.prod_eq_one fun c _ => h c

omit [Fintype ι] [DecidableEq ι] in
theorem familyProduct_entry_eq_zero {C : Type} [Fintype C] [DecidableEq C]
    (T : C → Tensor F ι) (a : (i : ι) → (familyProduct T).index i) (c : C)
    (h : (T c).entry (fun i => a i c) = 0) : (familyProduct T).entry a = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ c) h

end Tensor

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem IsSpectralPoint.familyProduct_fin {φ : Tensor F ι → ℝ} (hφ : IsSpectralPoint φ) :
    ∀ (n : ℕ) (T : Fin n → Tensor F ι), φ (Tensor.familyProduct T) = ∏ c, φ (T c)
  | 0, T => by
    rw [Fin.prod_univ_zero]
    refine hφ.eq_one _ (fun i => (Equiv.ofUnique ((c : Fin 0) → (T c).index i) (Fin 1) :)) ?_
    intro a
    show ∏ c : Fin 0, (T c).entry (fun i => a i c) = 1
    exact Fin.prod_univ_zero _
  | n + 1, T => by
    let e : ∀ i, (Tensor.familyProduct T).index i ≃
        ((T 0).tensorProduct (Tensor.familyProduct fun c : Fin n => T c.succ)).index i :=
      fun i => (Fin.consEquiv fun c => (T c).index i).symm
    rw [hφ.eq_of_equiv e, hφ.multiplicative, IsSpectralPoint.familyProduct_fin hφ n,
      Fin.prod_univ_succ]
    intro a
    show ∏ c, (T c).entry (fun i => a i c) =
      (T 0).entry (fun i => a i 0) * ∏ c : Fin n, (T c.succ).entry fun i => a i c.succ
    exact Fin.prod_univ_succ _

theorem IsSpectralPoint.familyProduct {φ : Tensor F ι → ℝ} (hφ : IsSpectralPoint φ)
    {C : Type} [Fintype C] [DecidableEq C] (T : C → Tensor F ι) :
    φ (Tensor.familyProduct T) = ∏ c, φ (T c) := by
  let σ := Fintype.equivFin C
  let e : ∀ i, (Tensor.familyProduct T).index i ≃
      (Tensor.familyProduct fun k => T (σ.symm k)).index i :=
    fun i => Equiv.piCongrLeft' (fun c => (T c).index i) σ
  rw [hφ.eq_of_equiv e, hφ.familyProduct_fin]
  · exact Fintype.prod_equiv σ.symm _ _ fun _ => rfl
  · intro a
    show ∏ c, (T c).entry (fun i => a i c) =
      ∏ k, (T (σ.symm k)).entry fun i => a i (σ.symm k)
    exact (Fintype.prod_equiv σ.symm _ _ fun _ => rfl).symm

theorem IsSpectralPoint.familyProduct_sigma {φ : Tensor F ι → ℝ} (hφ : IsSpectralPoint φ)
    {E : Type} [Fintype E] [DecidableEq E] (m : E → ℕ) (T : E → Tensor F ι) :
    φ (Tensor.familyProduct fun c : (Σ e, Fin (m e)) => T c.1) = ∏ e, φ (T e) ^ m e := by
  rw [hφ.familyProduct, Fintype.prod_sigma]
  simp

end B0082
