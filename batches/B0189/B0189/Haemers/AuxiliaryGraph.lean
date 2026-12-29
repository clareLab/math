module

public import B0189.Haemers.Coefficient
public import B0189.Haemers.TensorCode

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

open Polynomial

variable {G : Graph} {m n h : ℕ}

theorem exists_map_words (p : Fin m → Fin G.n) (k : ℕ) :
    ∃ f : (Fin k → Fin m) → Fin (strongPower G k).n,
      ∀ a b, (strongPower G k).rel (f a) (f b) → ∀ i, G.rel (p (a i)) (p (b i)) := by
  induction k with
  | zero =>
    rw [strongPower]
    exact ⟨fun _ => (0 : Fin 1), fun _ _ _ i => Fin.elim0 i⟩
  | succ k ih =>
    rw [strongPower]
    obtain ⟨f, hf⟩ := ih
    let e : Fin (strongPower G k).n × Fin G.n ≃ Fin (strongProduct (strongPower G k) G).n :=
      Fintype.equivFin _
    let v := fun a : Fin (k + 1) → Fin m => (f (fun i => a i.succ), p (a 0))
    refine ⟨fun a => e (v a), fun a b hab => ?_⟩
    change (strongPower G k).rel (e.symm (e (v a))).1 (e.symm (e (v b))).1 ∧
      G.rel (e.symm (e (v a))).2 (e.symm (e (v b))).2 at hab
    simp only [Equiv.symm_apply_apply] at hab
    exact Fin.cases hab.2 (hf _ _ hab.1)

theorem exists_auxiliaryGraph (p : Fin m → Fin G.n)
    (A B : Fin m → Fin n → ℂ[X])
    (hab : ∀ a b, G.rel (p a) (p b) →
      ∃ q : ℂ[X], ∑ j, A a j * B b j = X ^ h * q ∧ q.coeff 0 = if a = b then 1 else 0)
    (k : ℕ) :
    ∃ C : Graph, C.n = m ^ k ∧ haemersBound C ≤ (h * (k : ℝ) + 1) * (n : ℝ) ^ k ∧
      ClassicalCohomomorphism (edgeless (m ^ k)) (strongProduct (strongPower G k) C) := by
  classical
  let e : Fin (m ^ k) ≃ (Fin k → Fin m) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let R := fun a b : Fin (m ^ k) => ∀ i, G.rel (p (e a i)) (p (e b i))
  let C : Graph := ⟨m ^ k, fun a b => a = b ∨ ¬ R a b, fun _ => Or.inl rfl,
    fun _ _ h => h.imp Eq.symm fun hn hr => hn fun i => G.symm _ _ (hr i)⟩
  refine ⟨C, rfl, ?_, ?_⟩
  · let U := fun a : Fin (m ^ k) => fun j : Fin k → Fin n => ∏ i, A (e a i) (j i)
    let V := fun b : Fin (m ^ k) => fun j : Fin k → Fin n => ∏ i, B (e b i) (j i)
    have he (a b) (hr : R a b) :
        (∑ j, U a j * V b j).coeff (h * k) = if a = b then 1 else 0 := by
      choose q hq h0 using fun i => hab _ _ (hr i)
      rw [show (∑ j, U a j * V b j).coeff (h * k) = ∏ i, (q i).coeff 0 from
        coeff_prod_sum_mul h (fun i => A (e a i)) (fun i => B (e b i)) q hq]
      by_cases heq : a = b
      · subst b
        simp [h0]
      · have hne : e a ≠ e b := fun he => heq (e.injective he)
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
        rw [ite_eq_right heq]
        exact Finset.prod_eq_zero (Finset.mem_univ i) ((h0 i).trans (ite_eq_right hi))
    have hd (a) : (∑ j, U a j * V a j).coeff (h * k) = 1 := by
      rw [he a a (fun i => G.refl _), ite_eq_left rfl]
    have ho (a b) (hn : ¬ C.rel a b) : (∑ j, U a j * V b j).coeff (h * k) = 0 := by
      have hr : R a b := Classical.byContradiction fun ht => hn (Or.inr ht)
      rw [he a b hr, ite_eq_right (fun ha => hn (Or.inl ha))]
    simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul] using
      haemersBound_le_of_coefficient (G := C) (h * k) U V hd ho
  · obtain ⟨f, hf⟩ := exists_map_words (G := G) p k
    let u : Fin (strongPower G k).n × Fin C.n ≃ Fin (strongProduct (strongPower G k) C).n :=
      Fintype.equivFin _
    let v := fun a : Fin (m ^ k) => (f (e a), a)
    refine ⟨fun i => u (v i), fun i j hij hr => ?_⟩
    change (strongPower G k).rel (u.symm (u (v i))).1 (u.symm (u (v j))).1 ∧
      C.rel (u.symm (u (v i))).2 (u.symm (u (v j))).2 at hr
    simp only [Equiv.symm_apply_apply] at hr
    exact hr.2.elim hij (fun hn => hn (hf _ _ hr.1))

end B0189

end
