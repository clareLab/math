module

public import B0184.Extraction.Conditional
public import B0184.Length.Power

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω A B U V W : Type} [Fintype Ω] {μ : Ω → ℝ}

namespace Extraction

variable {n : ℕ}

theorem tuple_entropy (hμ : IsLaw μ) (X : Ω → Fin n → A) :
    entropy μ X ≤ ∑ j, entropy μ (fun i => X i j) := by
  induction n with
  | zero =>
    have h : entropy μ X = entropy μ (fun _ => ()) :=
      entropy_congr hμ.1 fun _ _ _ _ => iff_of_true (Subsingleton.elim _ _) rfl
    simp [h, entropy_const hμ]
  | succ n ih =>
    rw [← entropy_comp_injective hμ.1 X (consEquiv n A).injective, Fin.sum_univ_succ]
    exact (entropy_pair_le_add hμ (fun i => X i 0) (fun i => Fin.tail (X i))).trans
      (add_le_add_right (ih (fun i => Fin.tail (X i))) _)

theorem conditional_tuple (hμ : IsLaw μ) (X : Ω → Fin n → A) (R : Ω → U) :
    condEntropy μ X R ≤ ∑ j, condEntropy μ (fun i => X i j) R := by
  simp_rw [← entropy_expected hμ R]
  rw [sum_comm (s := (univ : Finset (Fin n)))]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  rcases (hμ.1 i).eq_or_lt with h | h
  · simp [← h]
  · exact mul_le_mul_of_nonneg_left (tuple_entropy (isLaw_given hμ
      (law_pos hμ.1 R h)) X) h.le

variable [Fintype A] [Fintype B] {P : Table A B}

theorem coordinate_law (hP : IsLaw P) (j : Fin n) :
    law (power P n) (fun z => (z.1 j, z.2 j)) = P := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    let e := ((consEquiv n A).prodCongr (consEquiv n B)).trans
      (tensorEquiv A B (Fin n → A) (Fin n → B))
    have he : power P (n + 1) = fun z => prodWeight P (power P n) (e z) :=
      funext (power_succ P n)
    funext z
    rw [he, law_equiv]
    refine Fin.cases ?_ (fun k => ?_) j
    · show law (prodWeight P (power P n)) (fun w => (fun a : A × B => (a.1, a.2)) w.1) z = P z
      exact (law_prodWeight_fst (isLaw_power hP n) (fun a : A × B => (a.1, a.2)) z).trans
        (congrFun (law_pair_self P) z)
    · show law (prodWeight P (power P n))
        (fun w => (fun a : (Fin n → A) × (Fin n → B) => (a.1 k, a.2 k)) w.2) z = P z
      exact (law_prodWeight_snd (ν := power P n) hP (fun a => (a.1 k, a.2 k)) z).trans
        (congrFun (ih k) z)

variable (r : Extension (power P n))

def coord (j : Fin n) (i : r.Ω) := (r.X i j, r.Y i j)

theorem coord_law (hP : IsLaw P) (j : Fin n) : law r.μ (coord r j) = P := by
  funext z
  exact (r.law_source (fun w => (w.1 j, w.2 j)) z).trans (congrFun (coordinate_law hP j) z)

theorem sum_info (hP : IsLaw P) (R : r.Ω → U) :
    ∑ j, mutualInfo r.μ (coord r j) R ≤ entropy r.μ R := by
  let Z := fun i j => coord r j i
  have he : entropy r.μ Z = n * entropy P id := by
    have hh := Length.H_power hP n
    rw [Alphabet.H_id, Alphabet.H_id] at hh
    refine Eq.trans ?_ ((r.entropy_source (isLaw_power hP n) id).trans hh)
    exact entropy_congr r.isLaw.1 fun i k _ _ => by
      simp only [Z, coord, funext_iff, Prod.mk.injEq, id_eq, forall_and]
  have hc : ∀ j, entropy r.μ (coord r j) = entropy P id := fun j => by
    rw [Alphabet.H_law, coord_law r hP, Alphabet.H_id]
  have ht := conditional_tuple r.isLaw Z R
  have hl := entropy_le_joint (X := Z) (Y := R) r.isLaw
  rw [condEntropy] at ht
  have hi : ∀ j, mutualInfo r.μ (coord r j) R =
      entropy P id - condEntropy r.μ (fun i => Z i j) R := by
    intro j
    unfold mutualInfo condEntropy Z
    rw [hc]
    ring
  simp only [hi, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

end Extraction

end B0184
