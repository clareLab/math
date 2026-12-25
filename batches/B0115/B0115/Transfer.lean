module

public import B0115.ProductFunction
public import B0115.Statements.Main

@[expose] public section

namespace B0115

open B0057 B0057.Statements Finset Statements
open scoped BigOperators Classical

def tripleEquiv (X Z₁ Z₂ Z₃ : Type*) :
    (X → Z₁ × Z₂ × Z₃) ≃ (X → Z₁) × (X → Z₂) × (X → Z₃) where
  toFun V := (fun x => (V x).1, fun x => (V x).2.1, fun x => (V x).2.2)
  invFun T x := (T.1 x, T.2.1 x, T.2.2 x)
  left_inv _ := rfl
  right_inv _ := rfl

section Triples

variable {X Z₁ Z₂ Z₃ H : Type*} [AddCommGroup Z₁] [AddCommGroup Z₂] [AddCommGroup Z₃]
  [Fintype H] (K : AddSubgroup (X → Z₁ × Z₂ × Z₃)) [Fintype K]
  (S : Finset ((X → Z₁) × (X → Z₂) × (X → Z₃)))

theorem card_eq_card_of_mem_iff (hS : ∀ T, T ∈ S ↔ (tripleEquiv X Z₁ Z₂ Z₃).symm T ∈ K) :
    S.card = Fintype.card K := by
  rw [← card_univ]
  exact card_bij' (fun T hT => ⟨(tripleEquiv X Z₁ Z₂ Z₃).symm T, (hS T).1 hT⟩)
    (fun V _ => tripleEquiv X Z₁ Z₂ Z₃ V) (fun _ _ => mem_univ _)
    (fun V _ => (hS _).2 V.2) (fun _ _ => rfl) (fun _ _ => rfl)

theorem card_filter_eq_card_filter_of_mem_iff
    (hS : ∀ T, T ∈ S ↔ (tripleEquiv X Z₁ Z₂ Z₃).symm T ∈ K)
    (Ψ : ((X → Z₁) × (X → Z₂) × (X → Z₃)) × H → Prop) [DecidablePred Ψ]
    (Φ : K × H → Prop) [DecidablePred Φ]
    (hΨ : ∀ (V : K) (h : H), Ψ (tripleEquiv X Z₁ Z₂ Z₃ V, h) ↔ Φ (V, h)) :
    ((S ×ˢ (univ : Finset H)).filter Ψ).card = (univ.filter Φ).card := by
  refine card_bij' (fun Th hTh => (⟨(tripleEquiv X Z₁ Z₂ Z₃).symm Th.1,
      (hS Th.1).1 (mem_product.1 (mem_filter.1 hTh).1).1⟩, Th.2))
    (fun Vh _ => (tripleEquiv X Z₁ Z₂ Z₃ Vh.1, Vh.2)) (fun Th hTh => ?_) (fun Vh hVh => ?_)
    (fun _ _ => rfl) (fun _ _ => rfl)
  · refine mem_filter.2 ⟨mem_univ _, (hΨ _ _).1 ?_⟩
    exact (mem_filter.1 hTh).2
  · refine mem_filter.2 ⟨mem_product.2 ⟨(hS _).2 Vh.1.2, mem_univ _⟩, (hΨ _ _).2 ?_⟩
    exact (mem_filter.1 hVh).2

end Triples

theorem isNonclassicalPoly_comp_iff {V G G' : Type*} [AddCommGroup V] [AddCommGroup G]
    [AddCommGroup G'] {d : ℕ} {P : V → G} (φ : G →+ G') (hφ : Function.Injective φ) :
    IsNonclassicalPoly d (fun x => φ (P x)) ↔ IsNonclassicalPoly d P := by
  refine ⟨fun h k x => hφ ?_, fun h => h.comp_hom φ⟩
  rw [map_zero, ← h k x, cubeDiff_eq_mixedDiff, cubeDiff_eq_mixedDiff, mixedDiff_comp_hom]

variable {p : ℕ} [hp : Fact p.Prime]

theorem mem_primeFieldTriples_iff (k n : ℕ)
    (T : ((Fin n → ZMod p) → ZMod (p ^ 2)) × ((Fin n → ZMod p) → ZMod p) ×
      ((Fin n → ZMod p) → ZMod (p ^ 2))) :
    T ∈ primeFieldTriples p k n ↔
      (tripleEquiv _ _ _ _).symm T ∈ (PrimeField.polynomialFamily p k).carrier n := by
  have h2 : 2 + (p - 1) = p + 1 := by
    have := hp.out.one_lt
    omega
  rw [primeFieldTriples, mem_filter]
  constructor
  · rintro ⟨-, h1, hY, hW⟩
    refine PrimeField.mem_polynomialFamily.2 ⟨?_, hY, hW⟩
    show IsNonclassicalPoly (2 + (p - 1)) (fun x => toCircleHom (p ^ 2) (T.1 x))
    rw [h2]
    exact h1
  · intro hT
    obtain ⟨h1, hY, hW⟩ := PrimeField.mem_polynomialFamily.1 hT
    have h1' : IsNonclassicalPoly (2 + (p - 1)) (fun x => toCircleHom (p ^ 2) (T.1 x)) := h1
    rw [h2] at h1'
    exact ⟨mem_univ _, h1', hY, hW⟩

theorem mem_primeSquareTriples_iff (k n : ℕ)
    (T : ((Fin n → ZMod (p ^ 2)) → ZMod (p ^ 2)) × ((Fin n → ZMod (p ^ 2)) → ZMod p) ×
      ((Fin n → ZMod (p ^ 2)) → ZMod (p ^ 2))) :
    T ∈ primeSquareTriples p k n ↔
      (tripleEquiv _ _ _ _).symm T ∈ (PrimeSquare.family p k).carrier n := by
  rw [primeSquareTriples, mem_filter]
  constructor
  · rintro ⟨-, h1, hY, hW⟩
    refine (mem_tripleFamily).2 ⟨?_, hY, ?_⟩
    · show IsNonclassicalPoly 1 (fun x => toCircleHom (p ^ 2) (T.1 x))
      exact (isNonclassicalPoly_comp_iff _ toCircle_injective).2 h1
    · show IsNonclassicalPoly k (fun x => toCircleHom (p ^ 2) (T.2.2 x))
      exact (isNonclassicalPoly_comp_iff _ toCircle_injective).2 hW
  · intro hT
    obtain ⟨h1, hY, hW⟩ := (mem_tripleFamily).1 hT
    have h1' : IsNonclassicalPoly 1 (fun x => toCircleHom (p ^ 2) (T.1 x)) := h1
    have hW' : IsNonclassicalPoly k (fun x => toCircleHom (p ^ 2) (T.2.2 x)) := hW
    exact ⟨mem_univ _, (isNonclassicalPoly_comp_iff _ toCircle_injective).1 h1', hY,
      (isNonclassicalPoly_comp_iff _ toCircle_injective).1 hW'⟩

theorem card_fun_fun (M n q : ℕ) [NeZero q] :
    (Fintype.card (Fin M → Fin n → ZMod q) : ℝ) = (q : ℝ) ^ (n * M) := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [pow_mul]

theorem card_fun_fun_sq (M n : ℕ) :
    (Fintype.card (Fin M → Fin n → ZMod (p ^ 2)) : ℝ) = (p : ℝ) ^ (2 * n * M) := by
  rw [card_fun_fun, Nat.cast_pow, ← pow_mul, mul_assoc]

end B0115
