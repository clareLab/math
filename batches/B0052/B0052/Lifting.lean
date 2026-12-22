module

public import Mathlib.Algebra.Field.ZMod
public import B0052.Residue
public import B0052.RichLines

@[expose] public section

namespace B0052

open Matrix

variable {p : ℕ} [Fact p.Prime]

def IsLift (X : Finset (Fin 3 → ZMod p)) (n : (Fin 3 → ZMod p) → Fin 3 → ZMod (p ^ 2)) : Prop :=
  (∀ N ∈ X, reduceVec (n N) = N) ∧
    ∀ u : Fin 3 → ZMod p, ∃ y : Fin 3 → ZMod (p ^ 2), reduceVec y = u ∧
      ∀ N ∈ X, N ⬝ᵥ u = 0 → n N ⬝ᵥ y = 0

theorem exists_normal_correction {a y : Fin 3 → ZMod (p ^ 2)} (h : reduce (a ⬝ᵥ y) = 0) :
    ∃ c : ZMod p, ∀ m : Fin 3 → ZMod p, m ⬝ᵥ reduceVec y = -c →
      (a + (p : ZMod (p ^ 2)) • liftVec m) ⬝ᵥ y = 0 := by
  obtain ⟨c, hc⟩ := exists_correction h
  refine ⟨c, fun m hm => ?_⟩
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  apply hc
  rw [reduce_dotProduct, reduceVec_liftVec, hm]

theorem exists_point_correction {a y : Fin 3 → ZMod (p ^ 2)} (h : reduce (a ⬝ᵥ y) = 0) :
    ∃ c : ZMod p, ∀ w : Fin 3 → ZMod p, reduceVec a ⬝ᵥ w = -c →
      a ⬝ᵥ (y + (p : ZMod (p ^ 2)) • liftVec w) = 0 := by
  obtain ⟨c, hc⟩ := exists_correction h
  refine ⟨c, fun w hw => ?_⟩
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  apply hc
  rw [reduce_dotProduct, reduceVec_liftVec, hw]

theorem exists_lift (hp2 : p ≠ 2) (X : Finset (Fin 3 → ZMod p)) :
    X.card ≤ 7 → (∀ N ∈ X, N ≠ 0) → (∀ N ∈ X, ∀ M ∈ X, N ≠ M → N ⨯₃ M ≠ 0) →
      ∃ n, IsLift X n := by
  classical
  induction X using Finset.strongInduction with
  | H X ih =>
  intro hcard h0 hind
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact ⟨liftVec, fun N hN => absurd hN (Finset.notMem_empty N),
      fun u => ⟨liftVec u, reduceVec_liftVec u, fun N hN => absurd hN (Finset.notMem_empty N)⟩⟩
  obtain ⟨P, hP, hsel⟩ := exists_point_on_at_most_two_rich_lines
    (Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])) hne hcard h0 hind
  obtain ⟨n', hn'red, hn'pt⟩ := ih (X.erase P) (Finset.erase_ssubset hP)
    ((Finset.card_le_card (Finset.erase_subset P X)).trans hcard)
    (fun N hN => h0 N (Finset.mem_of_mem_erase hN))
    (fun N hN M hM => hind N (Finset.mem_of_mem_erase hN) M (Finset.mem_of_mem_erase hM))
  choose y hyred hy using hn'pt
  have red : ∀ m : Fin 3 → ZMod p, reduceVec (liftVec P + (p : ZMod (p ^ 2)) • liftVec m) = P :=
    fun m => by rw [reduceVec_add_prime_smul, reduceVec_liftVec]
  have key : ∀ (m r : Fin 3 → ZMod p), r ≠ 0 →
      (liftVec P + (p : ZMod (p ^ 2)) • liftVec m) ⬝ᵥ y r = 0 → ∀ u, u ≠ 0 → r ⨯₃ u = 0 →
      ∃ y', reduceVec y' = u ∧ ∀ N ∈ X, N ⬝ᵥ u = 0 →
        Function.update n' P (liftVec P + (p : ZMod (p ^ 2)) • liftVec m) N ⬝ᵥ y' = 0 := by
    intro m r hr hPr u hu hru
    obtain ⟨t, rfl⟩ := eq_smul_of_cross_eq_zero hr hru
    have ht : t ≠ 0 := by
      rintro rfl
      exact hu (zero_smul _ r)
    refine ⟨lift t • y r, by rw [reduceVec_smul, reduce_lift, hyred], fun N hN hNu => ?_⟩
    rw [dotProduct_smul, smul_eq_mul]
    by_cases hNP : N = P
    · rw [hNP, Function.update_self, hPr, mul_zero]
    · rw [dotProduct_smul, smul_eq_mul] at hNu
      rw [Function.update_of_ne hNP, hy r N (Finset.mem_erase.mpr ⟨hNP, hN⟩)
        ((mul_eq_zero.mp hNu).resolve_left ht), mul_zero]
  have base : ∀ r, P ⬝ᵥ r = 0 → reduce (liftVec P ⬝ᵥ y r) = 0 := by
    intro r hr
    rw [reduce_dotProduct, reduceVec_liftVec, hyred, hr]
  obtain ⟨m, hm⟩ : ∃ m : Fin 3 → ZMod p, ∀ u, IsRichLine X P u → ∃ y', reduceVec y' = u ∧
      ∀ N ∈ X, N ⬝ᵥ u = 0 →
        Function.update n' P (liftVec P + (p : ZMod (p ^ 2)) • liftVec m) N ⬝ᵥ y' = 0 := by
    by_cases hr : ∃ u1, IsRichLine X P u1
    · obtain ⟨u1, hu1⟩ := hr
      obtain ⟨c1, hc1⟩ := exists_normal_correction (base u1 hu1.2.1)
      by_cases hr2 : ∃ u2, IsRichLine X P u2 ∧ u1 ⨯₃ u2 ≠ 0
      · obtain ⟨u2, hu2, h12⟩ := hr2
        obtain ⟨c2, hc2⟩ := exists_normal_correction (base u2 hu2.2.1)
        obtain ⟨m, hm1, hm2⟩ := exists_dotProduct_eq_two h12 (-c1) (-c2)
        refine ⟨m, fun u hu => ?_⟩
        by_cases hu1u : u1 ⨯₃ u = 0
        · exact key m u1 hu1.1 (hc1 m (by rw [hyred]; exact hm1)) u hu.1 hu1u
        · exact key m u2 hu2.1 (hc2 m (by rw [hyred]; exact hm2)) u hu.1
            (hsel u1 u2 u hu1 hu2 hu h12 hu1u)
      · push Not at hr2
        obtain ⟨m, hm1⟩ := exists_dotProduct_eq hu1.1 (-c1)
        exact ⟨m, fun u hu => key m u1 hu1.1 (hc1 m (by rw [hyred]; exact hm1)) u hu.1
          (hr2 u hu)⟩
    · push Not at hr
      exact ⟨0, fun u hu => absurd hu (hr u)⟩
  refine ⟨Function.update n' P (liftVec P + (p : ZMod (p ^ 2)) • liftVec m), ?_, ?_⟩
  · intro N hN
    by_cases hNP : N = P
    · rw [hNP, Function.update_self, red]
    · rw [Function.update_of_ne hNP]
      exact hn'red N (Finset.mem_erase.mpr ⟨hNP, hN⟩)
  intro u
  by_cases hu0 : u = 0
  · exact ⟨0, by rw [hu0, map_zero], fun N _ _ => dotProduct_zero _⟩
  by_cases hPu : P ⬝ᵥ u = 0
  · by_cases hrich : IsRichLine X P u
    · exact hm u hrich
    have hPbase : reduce ((liftVec P + (p : ZMod (p ^ 2)) • liftVec m) ⬝ᵥ liftVec u) = 0 := by
      rw [reduce_dotProduct, red, reduceVec_liftVec, hPu]
    obtain ⟨cP, hcP⟩ := exists_point_correction hPbase
    rw [red] at hcP
    have hlift : ∀ w : Fin 3 → ZMod p,
        reduceVec (liftVec u + (p : ZMod (p ^ 2)) • liftVec w) = u :=
      fun w => by rw [reduceVec_add_prime_smul, reduceVec_liftVec]
    by_cases hone : ∃ N ∈ X.erase P, N ⬝ᵥ u = 0
    · obtain ⟨N, hN, hNu⟩ := hone
      have hNP := Finset.ne_of_mem_erase hN
      have huniq : ∀ N' ∈ X, N' ⬝ᵥ u = 0 → N' = P ∨ N' = N := by
        intro N' hN' hN'u
        by_contra hc
        push Not at hc
        exact hrich ⟨hu0, hPu, N, Finset.mem_of_mem_erase hN, N', hN', hNP, hc.1,
          fun h => hc.2 h.symm, hNu, hN'u⟩
      have hNbase : reduce (n' N ⬝ᵥ liftVec u) = 0 := by
        rw [reduce_dotProduct, hn'red N hN, reduceVec_liftVec, hNu]
      obtain ⟨cN, hcN⟩ := exists_point_correction hNbase
      rw [hn'red N hN] at hcN
      obtain ⟨w, hwN, hwP⟩ := exists_dotProduct_eq_two
        (hind N (Finset.mem_of_mem_erase hN) P hP hNP) (-cN) (-cP)
      refine ⟨liftVec u + (p : ZMod (p ^ 2)) • liftVec w, hlift w, fun N' hN' hN'u => ?_⟩
      rcases huniq N' hN' hN'u with h | h
      · rw [h, Function.update_self]
        exact hcP w (by rw [dotProduct_comm]; exact hwP)
      · rw [h, Function.update_of_ne hNP]
        exact hcN w (by rw [dotProduct_comm]; exact hwN)
    · push Not at hone
      obtain ⟨w, hw⟩ := exists_dotProduct_eq (h0 P hP) (-cP)
      refine ⟨liftVec u + (p : ZMod (p ^ 2)) • liftVec w, hlift w, fun N' hN' hN'u => ?_⟩
      have h : N' = P := by
        by_contra hc
        exact hone N' (Finset.mem_erase.mpr ⟨hc, hN'⟩) hN'u
      rw [h, Function.update_self]
      exact hcP w (by rw [dotProduct_comm]; exact hw)
  · refine ⟨y u, hyred u, fun N hN hNu => ?_⟩
    have hNP : N ≠ P := by
      rintro rfl
      exact hPu hNu
    rw [Function.update_of_ne hNP]
    exact hy u N (Finset.mem_erase.mpr ⟨hNP, hN⟩) hNu

end B0052
