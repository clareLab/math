module

public import B0179.Gate.Assignment
public import B0179.Gate.Term

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix RankProfile

universe u

namespace RingExpr

variable {ι : Type}

def cornerEval {S : Type*} [Ring S] (p : S) (v : ι → S) : RingExpr ι → S
  | var i => v i
  | one => p
  | zero => 0
  | neg t => -cornerEval p v t
  | add s t => cornerEval p v s + cornerEval p v t
  | mul s t => cornerEval p v s * cornerEval p v t

def cost : RingExpr ι → ℕ
  | var _ => 0
  | one => 0
  | zero => 1
  | neg t => cost t + 2
  | add s t => cost s + cost t + 1
  | mul s t => cost s + cost t + 1

end RingExpr

namespace TermSystem

open RingExpr

variable {ι : Type} [DecidableEq ι] {k : ℕ} (E : Fin k → RingExpr ι × RingExpr ι)
  {U : Type u} [Ring U] (r : SylvesterRank U) {m : ℕ}

theorem mulGate_castAdd {t : RingExpr ι} (h : t ∈ support E) :
    (circuit E).mulGate (Fin.castAdd k (index E ⟨t, h⟩)) = mulGateOf E t := by
  simp only [circuit, Fin.addCases_left, Equiv.symm_apply_apply]

theorem mulGate_natAdd (j : Fin k) :
    (circuit E).mulGate (Fin.natAdd (names E) j) = (name E (E j).1, name E one, name E (E j).2) :=
  by simp only [circuit, Fin.addCases_right]

theorem addGate_index {t : RingExpr ι} (h : t ∈ support E) :
    (circuit E).addGate (index E ⟨t, h⟩) = addGateOf E t := by
  simp only [circuit, Equiv.symm_apply_apply]

theorem rankOn_sub_le_three (A B C D : Matrix (Fin m) (Fin m) U) (hA : A = B + C - D) :
    r.rankOn A ≤ r.rankOn B + r.rankOn C + r.rankOn D := by
  rw [hA]
  have h₁ := SylvesterRank.rankOn_sub_le_add r (B + C) 0 D
  simp only [sub_zero, zero_sub, SylvesterRank.rankOn_neg] at h₁
  linarith [r.rankOn_add_le B C]

theorem cornerEval_close (p : Matrix (Fin m) (Fin m) U)
    (x : Fin (names E) → Matrix (Fin m) (Fin m) U)
    (hone : x (name E one) = p) {ρ : ℝ}
    (hmul : ∀ g, r.rankOn (x ((circuit E).mulGate g).2.2 -
      x ((circuit E).mulGate g).2.1 * x ((circuit E).mulGate g).1) ≤ ρ)
    (hadd : ∀ g, r.rankOn (x ((circuit E).addGate g).2.2 - x ((circuit E).addGate g).1 -
      x ((circuit E).addGate g).2.1) ≤ ρ) :
    ∀ t, t ∈ support E → r.rankOn (cornerEval p (fun i => x (name E (var i))) t - x (name E t)) ≤
      cost t * ρ := by
  have hz : r.rankOn (x (name E zero)) ≤ ρ := by
    have h := hadd (index E ⟨zero, zero_mem_support E⟩)
    rw [addGate_index] at h
    simp only [addGateOf, sub_self, zero_sub, SylvesterRank.rankOn_neg] at h
    exact h
  intro t
  induction t with
  | var i => intro _; simp [cornerEval, cost, r.rankOn_zero]
  | one => intro _; simp [cornerEval, cost, hone, r.rankOn_zero]
  | zero =>
    intro _
    simp only [cornerEval, cost, zero_sub, SylvesterRank.rankOn_neg, Nat.cast_one, one_mul]
    exact hz
  | neg s ih =>
    intro h
    have hs := mem_support_of_subterm E h (s := s) (by simp [subterms, mem_subterms_self])
    have hg := hadd (index E ⟨neg s, h⟩)
    rw [addGate_index] at hg
    simp only [addGateOf] at hg
    have := rankOn_sub_le_three r
      (-cornerEval p (fun i => x (name E (var i))) s - x (name E (neg s)))
      (-(cornerEval p (fun i => x (name E (var i))) s - x (name E s)))
      (x (name E zero) - x (name E s) - x (name E (neg s))) (x (name E zero)) (by noncomm_ring)
    rw [SylvesterRank.rankOn_neg] at this
    simp only [cornerEval, cost, Nat.cast_add, Nat.cast_ofNat]
    linarith [ih hs]
  | add s t ihs iht =>
    intro h
    have hs := mem_support_of_subterm E h (s := s) (by simp [subterms, mem_subterms_self])
    have ht := mem_support_of_subterm E h (s := t) (by simp [subterms, mem_subterms_self])
    have hg := hadd (index E ⟨add s t, h⟩)
    rw [addGate_index] at hg
    simp only [addGateOf] at hg
    have := rankOn_sub_le_three r
      (cornerEval p (fun i => x (name E (var i))) s +
        cornerEval p (fun i => x (name E (var i))) t - x (name E (add s t)))
      (cornerEval p (fun i => x (name E (var i))) s - x (name E s))
      (cornerEval p (fun i => x (name E (var i))) t - x (name E t))
      (x (name E (add s t)) - x (name E s) - x (name E t)) (by noncomm_ring)
    simp only [cornerEval, cost, Nat.cast_add, Nat.cast_one]
    linarith [ihs hs, iht ht]
  | mul s t ihs iht =>
    intro h
    have hs := mem_support_of_subterm E h (s := s) (by simp [subterms, mem_subterms_self])
    have ht := mem_support_of_subterm E h (s := t) (by simp [subterms, mem_subterms_self])
    have hg := hmul (Fin.castAdd k (index E ⟨mul s t, h⟩))
    rw [mulGate_castAdd] at hg
    simp only [mulGateOf] at hg
    have := rankOn_sub_le_three r
      (cornerEval p (fun i => x (name E (var i))) s *
        cornerEval p (fun i => x (name E (var i))) t - x (name E (mul s t)))
      ((cornerEval p (fun i => x (name E (var i))) s - x (name E s)) *
        cornerEval p (fun i => x (name E (var i))) t)
      (x (name E s) * (cornerEval p (fun i => x (name E (var i))) t - x (name E t)))
      (x (name E (mul s t)) - x (name E s) * x (name E t)) (by noncomm_ring)
    have m₁ := r.rankOn_mul_le_left (cornerEval p (fun i => x (name E (var i))) s - x (name E s))
      (cornerEval p (fun i => x (name E (var i))) t)
    have m₂ := r.rankOn_mul_le_right (x (name E s))
      (cornerEval p (fun i => x (name E (var i))) t - x (name E t))
    simp only [cornerEval, cost, Nat.cast_add, Nat.cast_one]
    linarith [ihs hs, iht ht]

theorem exists_decoding (hU : IsVonNeumannRegular U) (e : Fin (circuit E).size → RM U m m)
    (he : ∀ i, e i * e i = e i) :
    ∃ (p : Matrix (Fin m) (Fin m) U) (v : ι → Matrix (Fin m) (Fin m) U),
      p * p = p ∧ (∀ i, p * v i = v i ∧ v i * p = v i) ∧
      (∀ j, r.rankOn (cornerEval p v (E j).2 - cornerEval p v (E j).1) ≤
        (cost (E j).1 + cost (E j).2 + 1) * (1000 * (circuit E).defectValue r e)) ∧
      ∀ t ∈ support E, |evaluate ((circuit E).rankForm (name E t))
        (profile r (n := fun _ => m) e) - r.rankOn (cornerEval p v t)| ≤
          (cost t + 1) * (1000 * (circuit E).defectValue r e) := by
  obtain ⟨p, x, hp, hx₁, hcorner, hmul, hadd, hread⟩ := (circuit E).exists_decoding r e hU he
  have hone : x (name E one) = p := hx₁
  have cl := cornerEval_close E r p x hone hmul hadd
  refine ⟨p, fun i => x (name E (var i)), hp, fun i => hcorner _, fun j => ?_, fun t ht => ?_⟩
  · have hm := hmul (Fin.natAdd (names E) j)
    rw [mulGate_natAdd] at hm
    simp only at hm
    rw [hone, (hcorner _).1] at hm
    have h₁ := cl _ (left_mem_support E j)
    have h₂ := cl _ (right_mem_support E j)
    have := rankOn_sub_le_three r
      (cornerEval p (fun i => x (name E (var i))) (E j).2 -
        cornerEval p (fun i => x (name E (var i))) (E j).1)
      (cornerEval p (fun i => x (name E (var i))) (E j).2 - x (name E (E j).2))
      (x (name E (E j).2) - x (name E (E j).1))
      (cornerEval p (fun i => x (name E (var i))) (E j).1 - x (name E (E j).1)) (by abel)
    linarith
  · have h₁ := cl t ht
    have h₂ := hread (name E t)
    have u₁ := Circuit.rankOn_le_add_sub r (cornerEval p (fun i => x (name E (var i))) t)
      (x (name E t))
    have u₂ := Circuit.rankOn_le_add_sub r (x (name E t))
      (cornerEval p (fun i => x (name E (var i))) t)
    rw [SylvesterRank.rankOn_sub_comm r (x (name E t))] at u₂
    rw [abs_le] at h₂ ⊢
    constructor <;> linarith [h₂.1, h₂.2]

end TermSystem

end B0179
