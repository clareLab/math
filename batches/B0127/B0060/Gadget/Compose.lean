module

public import B0060.Basic.Defs

@[expose] public section

namespace B0060

def QComp {G B A : Type} [Fintype B] {𝒞 : Type*} [Ring 𝒞] (P : G → B → 𝒞) (Ψ : B → A → 𝒞) :
    G → A → 𝒞 := fun g a => ∑ b, P g b * Ψ b a

theorem mul_list_prod_eq_zero {R : Type*} [Semiring R] {e : R} :
    ∀ {n : ℕ} {g : Fin n → R}, (∀ k, Commute e (g k)) → ∀ i, e * g i = 0 →
      e * (List.ofFn g).prod = 0
  | 0, _, _, i, _ => i.elim0
  | n + 1, g, hc, i, hi => by
    rw [List.ofFn_succ, List.prod_cons]
    induction i using Fin.cases with
    | zero => rw [← mul_assoc, hi, zero_mul]
    | succ k =>
      rw [← mul_assoc, (hc 0).eq, mul_assoc,
        mul_list_prod_eq_zero (fun k => hc k.succ) k hi, mul_zero]

end B0060

namespace B0060.Statements

variable {σ : Signature} {A G B : Struct σ} {orac : Bool}
variable {𝒞 : Type*} [CStarAlgebra 𝒞]

theorem IsQHom.cooccur {p : G.Dom → A.Dom → 𝒞} (hp : IsQHom true G A p) {R : σ.Sym}
    {t : Fin (σ.arity R) → G.Dom} (ht : t ∈ G.rel R) (i j : Fin (σ.arity R)) (a b : A.Dom)
    (hno : ∀ s ∈ A.rel R, ¬ (s i = a ∧ s j = b)) : p (t i) a * p (t j) b = 0 := by
  have hone : (List.ofFn fun k => ∑ c, p (t k) c).prod = 1 := by
    simp [hp.sum_eq_one]
  have hzero : ∀ s : Fin (σ.arity R) → A.Dom,
      p (t i) a * p (t j) b * (List.ofFn fun k => p (t k) (s k)).prod = 0 := by
    intro s
    by_cases hs : s ∈ A.rel R
    · by_cases hsi : s i = a
      · have hsj : s j ≠ b := fun h => hno s hs ⟨hsi, h⟩
        rw [mul_assoc, mul_list_prod_eq_zero (fun k => hp.comm ht j k b (s k)) j
          (hp.orth (t j) (Ne.symm hsj)), mul_zero]
      · rw [(hp.comm ht i j a b).eq, mul_assoc, mul_list_prod_eq_zero
          (fun k => hp.comm ht i k a (s k)) i (hp.orth (t i) (Ne.symm hsi)), mul_zero]
    · rw [hp.forbid ht hs, mul_zero]
  calc p (t i) a * p (t j) b =
        p (t i) a * p (t j) b * (List.ofFn fun k => ∑ c, p (t k) c).prod := by
        rw [hone, mul_one]
    _ = 0 := by
        rw [prod_ofFn_sum, Finset.mul_sum]
        exact Finset.sum_eq_zero fun s _ => hzero s

theorem IsQHom.comp {P : G.Dom → B.Dom → 𝒞} {Ψ : B.Dom → A.Dom → 𝒞}
    (hP : IsQHom orac G B P) (hΨ : IsQHom orac B A Ψ)
    (hc : ∀ g b b' a, Commute (P g b) (Ψ b' a)) : IsQHom orac G A (QComp P Ψ) := by
  have hswap : ∀ g b g' b' a a', P g b * Ψ b a * (P g' b' * Ψ b' a') =
      P g b * P g' b' * (Ψ b a * Ψ b' a') := by
    intro g b g' b' a a'
    simp only [mul_assoc]
    rw [← mul_assoc (Ψ b a) (P g' b'), ← (hc g' b' b a).eq, mul_assoc]
  refine ⟨fun g a => ?_, fun g => ?_, fun R t ht s hs => ?_, fun ho R t ht i j a a' => ?_⟩
  · refine isStarProjection_sum_of_orth _ _
      (fun b _ => (hP.proj g b).mul (hΨ.proj b a) (hc g b b a)) fun b _ b' _ hbb' => ?_
    rw [hswap, hP.orth g hbb', zero_mul]
  · simp only [QComp]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hΨ.sum_eq_one, mul_one]
    exact hP.sum_eq_one g
  · simp only [QComp]
    rw [prod_ofFn_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [prod_ofFn_mul_of_commute (fun k => P (t k) (c k)) (fun k => Ψ (c k) (s k))
      fun k l => hc _ _ _ _]
    by_cases hcR : c ∈ B.rel R
    · rw [hΨ.forbid hcR hs, mul_zero]
    · rw [hP.forbid ht hcR, zero_mul]
  · simp only [QComp]
    unfold Commute SemiconjBy
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
    have hPP := hP.2.2.2 ho R t ht i j b b'
    rw [hswap, hswap]
    by_cases hco : ∃ s ∈ B.rel R, s i = b ∧ s j = b'
    · obtain ⟨s, hs, hsi, hsj⟩ := hco
      have hΨΨ : Commute (Ψ b a) (Ψ b' a') := by
        rw [← hsi, ← hsj]
        exact hΨ.2.2.2 ho R s hs i j a a'
      rw [hPP.eq, hΨΨ.eq]
    · have hz1 : P (t i) b * P (t j) b' = 0 := by
        subst ho
        exact hP.cooccur ht i j b b' fun s hs h => hco ⟨s, hs, h⟩
      rw [hz1, ← hPP.eq, hz1, zero_mul, zero_mul]

end B0060.Statements
