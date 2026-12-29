module

public import B0181.Configuration.TripleDecomposition
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fintype.Option

@[expose] public section

noncomputable section

namespace B0181

open MvPolynomial

variable {ι J K : Type} [Field K]

theorem exists_injective_specialization {Λ : Type} [Finite Λ] [Infinite K]
    (f : Λ → MvPolynomial ι K) (hf : Function.Injective f) (hn : ∀ i, f i ≠ 0) :
    ∃ x : ι → K, Function.Injective (fun i => eval x (f i)) ∧ ∀ i, eval x (f i) ≠ 0 := by
  classical
  let : Fintype Λ := Fintype.ofFinite _
  let s := (Finset.univ : Finset (Λ × Λ)).filter fun z => z.1 ≠ z.2
  let g (z : Λ × Λ) := f z.1 - f z.2
  have hg (z : Λ × Λ) (hz : z ∈ s) : g z ≠ 0 :=
    sub_ne_zero.mpr (hf.ne (Finset.mem_filter.mp hz).2)
  have H := mul_ne_zero ((Finset.prod_ne_zero_iff (s := Finset.univ)).mpr (fun i _ => hn i))
    (Finset.prod_ne_zero_iff.mpr hg)
  let P := (∏ i, f i) * ∏ z ∈ s, g z
  have h : ∃ x : ι → K, eval x P ≠ 0 := by
    by_contra! h
    exact H (MvPolynomial.funext fun x => (h x).trans (map_zero _).symm)
  obtain ⟨x, hx⟩ := h
  unfold P at hx
  rw [map_mul, map_prod, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.prod_ne_zero_iff] at hx
  refine ⟨x, fun i j he => ?_, fun i => hx.1 i (Finset.mem_univ _)⟩
  by_contra hij
  have := hx.2 (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  exact this (by simp [g, he])

abbrev TriplePowerIndex (ι J : Type) := Option ((ι × Fin 3) × J)

abbrev TripleProductIndex (ι J : Type) := TriplePowerIndex ι J × TriplePowerIndex ι Unit

def tripleProduct (x : ι → K) (n : J → ℕ) (u v : ι × Fin 2 → K)
    (a : TripleProductIndex ι J) : K :=
  triplePower x u n a.1 * triplePower x v (fun _ => 1) a.2

theorem tripleProduct_injective [Infinite K] (x : ι → K) {n : J → ℕ}
    (hn : Function.Injective n) (hp : ∀ j, 0 < n j)
    {a b : TripleProductIndex ι J} (h : ∀ u v, tripleProduct x n u v a = tripleProduct x n u v b) :
    a = b := by
  apply Prod.ext
  · obtain ⟨v, h₁, h₂⟩ := exists_triplePower_one_pair x (fun _ : Unit => 1) a.2 b.2
    exact triplePower_injective x hn hp fun u => by
      simpa [tripleProduct, h₁, h₂] using h u v
  · obtain ⟨u, h₁, h₂⟩ := exists_triplePower_one_pair x n a.1 b.1
    exact triplePower_injective x (n := fun _ : Unit => 1)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => by decide) fun v => by
        simpa [tripleProduct, h₁, h₂] using h u v

def triplePolynomial {σ : Type} (x : ι → K) (n : J → ℕ) (e : ι × Fin 2 → σ) :
    TriplePowerIndex ι J → MvPolynomial σ K
  | none => 1
  | some ((i, j), l) =>
    ![X (e (i, 0)), X (e (i, 1)), C (x i) - X (e (i, 0)) - X (e (i, 1))] j ^ n l

theorem eval_triplePolynomial {σ : Type} (x : ι → K) (n : J → ℕ) (e : ι × Fin 2 → σ)
    (a : TriplePowerIndex ι J) (u : σ → K) :
    eval u (triplePolynomial x n e a) = triplePower x (u ∘ e) n a := by
  rcases a with _ | ⟨⟨i, j⟩, l⟩
  · simp [triplePolynomial, triplePower]
  · fin_cases j <;> simp [triplePolynomial, triplePower, tripleEntry]

theorem exists_injective_tripleProduct [Finite ι] [Finite J] [Infinite K]
    (x : ι → K) {n : J → ℕ} (hn : Function.Injective n) (hp : ∀ j, 0 < n j) :
    ∃ u v, Function.Injective (tripleProduct x n u v) ∧ ∀ i, tripleProduct x n u v i ≠ 0 := by
  classical
  let f (z : TripleProductIndex ι J) : MvPolynomial ((ι × Fin 2) ⊕ ι × Fin 2) K :=
    triplePolynomial x n Sum.inl z.1 * triplePolynomial x (fun _ => 1) Sum.inr z.2
  have he (u v : ι × Fin 2 → K) (z : TripleProductIndex ι J) :
      eval (Sum.elim u v) (f z) = tripleProduct x n u v z := by
    rw [show f z = _ * _ from rfl, map_mul, eval_triplePolynomial, eval_triplePolynomial]
    rfl
  have hf : Function.Injective f := by
    intro a b h
    apply tripleProduct_injective x hn hp
    intro u v
    rw [← he, ← he, h]
  have h₀ (a : TripleProductIndex ι J) : f a ≠ 0 := by
    obtain ⟨u, h₁, -⟩ := exists_triplePower_one_pair x n a.1 a.1
    obtain ⟨v, h₂, -⟩ := exists_triplePower_one_pair x (fun _ : Unit => 1) a.2 a.2
    intro h
    have H := he u v a
    simp [h, tripleProduct, h₁, h₂] at H
  obtain ⟨w, hw, hw'⟩ := exists_injective_specialization f hf h₀
  let u := w ∘ Sum.inl
  let v := w ∘ Sum.inr
  have h : Sum.elim u v = w := by ext z; cases z <;> rfl
  simp only [← h, he] at hw hw'
  exact ⟨u, v, hw, hw'⟩

end B0181
