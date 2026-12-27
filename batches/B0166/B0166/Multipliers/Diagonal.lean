module

public import B0166.Cone.Dependence
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

noncomputable section

namespace B0166

open MvPolynomial Finset

variable {F : Type*} [Field F]

theorem diagonal_certificate [IsAlgClosed F] {d : ℕ} (E : Finset (MvPolynomial (Fin (d + d)) F))
    (hE : ∀ e ∈ E, ∃ k, e.IsHomogeneous k)
    (hscale : ∀ z h : Fin d → F, Fin.append z h ∈ zeroSet E → ∀ t : F,
      Fin.append z (t • h) ∈ zeroSet E)
    (hdiag : ∀ z : Fin d → F, Fin.append z z ∈ zeroSet E → z = 0) :
    ∃ p : MvPolynomial (Fin d) F, p ≠ 0 ∧
      ∀ z, eval z p ≠ 0 → ∀ h, Fin.append z h ∈ zeroSet E → h = 0 := by
  classical
  let f : Fin d → MvPolynomial (Fin (d + d)) F := fun k =>
    X (Fin.castAdd d k) - X (Fin.natAdd d k)
  have hf : ∀ k, (f k).IsHomogeneous 1 := fun k =>
    (isHomogeneous_X F _).sub (isHomogeneous_X F _)
  have H : ∀ x ∈ zeroSet E, (∀ k, eval x (f k) = 0) → x = 0 := by
    intro x hx hk
    have hzh : (fun k => x (Fin.castAdd d k)) = fun k => x (Fin.natAdd d k) := by
      funext k
      have := hk k
      simp only [f, map_sub, eval_X] at this
      exact sub_eq_zero.mp this
    have hx' : Fin.append (fun k => x (Fin.castAdd d k)) (fun k => x (Fin.castAdd d k)) ∈
        zeroSet E := by
      have e : x = Fin.append (fun k => x (Fin.castAdd d k)) (fun k => x (Fin.natAdd d k)) :=
        (Fin.append_castAdd_natAdd).symm
      rw [e, ← hzh] at hx
      exact hx
    have hz := hdiag _ hx'
    funext l
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l
    · exact congrFun hz k
    · rw [← congrFun hzh k]
      exact congrFun hz k
  have hcert : ∀ j : Fin d, ∃ p : MvPolynomial (Fin d) F, p ≠ 0 ∧
      ∀ z, eval z p ≠ 0 → ∀ h, Fin.append z h ∈ zeroSet E → h j = 0 := by
    intro j
    let hh : Fin (d + 1) → MvPolynomial (Fin (d + d)) F :=
      Fin.cons (X (Fin.natAdd d j)) fun k => X (Fin.castAdd d k)
    obtain ⟨P, hP, hPx⟩ := exists_polynomial_relation E hE f (fun _ => 1) hf (fun _ => le_rfl) H hh
    have hQ : finSuccEquiv F d P ≠ 0 := fun h0 =>
      hP ((finSuccEquiv F d).injective (h0.trans (map_zero _).symm))
    obtain ⟨m, hm⟩ : ∃ m, (finSuccEquiv F d P).coeff m ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hQ (AddMonoidAlgebra.ext (Finsupp.ext fun m => by simp [hno m]))
    refine ⟨(finSuccEquiv F d P).coeff m, hm, fun z hz h hzh => ?_⟩
    by_contra hj
    apply hz
    have hall : ∀ t : F, Polynomial.eval t
        (Polynomial.map (eval z) (finSuccEquiv F d P)) = 0 := by
      intro t
      have hmem := hscale z h hzh (t / h j)
      have := hPx _ hmem
      have key : (fun k => eval (Fin.append z ((t / h j) • h)) (hh k)) = Fin.cons t z := by
        funext l
        refine Fin.cases ?_ (fun k => ?_) l
        · simp only [hh, Fin.cons_zero, eval_X]
          rw [Fin.append_right, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ t hj]
        · simp only [hh, Fin.cons_succ, eval_X]
          rw [Fin.append_left]
      rw [key] at this
      rw [← eval_eq_eval_mv_eval']
      exact this
    have hzero : Polynomial.map (eval z) (finSuccEquiv F d P) = 0 :=
      Polynomial.funext fun t => by rw [hall t, Polynomial.eval_zero]
    have := congrArg (fun p : Polynomial F => p.coeff m) hzero
    simpa [Polynomial.coeff_map] using this
  choose p hp0 hp using hcert
  refine ⟨∏ j, p j, prod_ne_zero_iff.mpr fun j _ => hp0 j, fun z hz h hzh => ?_⟩
  rw [map_prod, prod_ne_zero_iff] at hz
  funext j
  exact hp j z (hz j (mem_univ j)) h hzh

end B0166
