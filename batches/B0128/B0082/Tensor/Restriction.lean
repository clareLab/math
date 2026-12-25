module

public import B0082.Statements.Main

@[expose] public section

namespace B0082

namespace Tensor

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_prod_indicator {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (a₀ : (i : ι) → κ i) (f : ((i : ι) → κ i) → F) :
    ∑ a, (∏ i, if a i = a₀ i then (1 : F) else 0) * f a = f a₀ := by
  rw [Finset.sum_eq_single a₀]
  · simp
  · intro a _ ha
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ a₀ i := by
      by_contra hc
      push Not at hc
      exact ha (funext hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), zero_mul]
  · simp

theorem isRestriction_of_equiv {S T : Tensor F ι} (e : ∀ i, S.index i ≃ T.index i)
    (h : ∀ b, S.entry b = T.entry fun i => e i (b i)) : S.IsRestriction T :=
  ⟨fun i b a => if a = e i b then 1 else 0, fun b => by
    rw [sum_prod_indicator (fun i => e i (b i)) T.entry, h]⟩

theorem isRestriction_of_equiv_symm {S T : Tensor F ι} (e : ∀ i, S.index i ≃ T.index i)
    (h : ∀ b, S.entry b = T.entry fun i => e i (b i)) : T.IsRestriction S :=
  isRestriction_of_equiv (fun i => (e i).symm) fun a => by
    rw [h]
    simp

end Tensor

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem IsSpectralPoint.eq_of_equiv {φ : Tensor F ι → ℝ} (hφ : IsSpectralPoint φ)
    {S T : Tensor F ι} (e : ∀ i, S.index i ≃ T.index i)
    (h : ∀ b, S.entry b = T.entry fun i => e i (b i)) : φ S = φ T :=
  le_antisymm (hφ.monotone _ _ (Tensor.isRestriction_of_equiv e h))
    (hφ.monotone _ _ (Tensor.isRestriction_of_equiv_symm e h))

theorem IsSpectralPoint.eq_one {φ : Tensor F ι → ℝ} (hφ : IsSpectralPoint φ)
    (T : Tensor F ι) (e : ∀ i, T.index i ≃ Fin 1) (h : ∀ a, T.entry a = 1) : φ T = 1 := by
  rw [hφ.eq_of_equiv (T := Tensor.unit F 1) e, hφ.normalized]
  · simp
  · intro b
    have hb : ∀ i j, (e i) (b i) = (e j) (b j) := fun i j => Subsingleton.elim _ _
    simp only [Tensor.unit, h]
    exact (ite_eq_left hb).symm

end B0082
