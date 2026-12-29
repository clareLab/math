module

public import B0181.Configuration.PowerParameters

@[expose] public section

open B0178

namespace B0181

open PowerIndex

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

theorem exists_power_coefficient [IsAlgClosed K] {m : ℕ} (hm : 0 < m)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ a * c ^ p ^ m = c * b := by
  have ht := Nat.one_lt_pow hm.ne' (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (b / a) (Nat.sub_pos_of_lt ht)
  refine ⟨c, ?_, ?_⟩
  · intro h
    rw [h, zero_pow (Nat.sub_pos_of_lt ht).ne'] at hc
    exact div_ne_zero hb ha hc.symm
  · conv_lhs => rw [← Nat.sub_add_cancel ht.le, pow_succ]
    rw [hc, ← mul_assoc, mul_div_cancel₀ _ ha, mul_comm]

theorem GateSystem.IsMonomialSolution.exists_powerSystem
    {Λ A M R : Type} [Finite Λ] [Finite R] [CharP K p] [IsAlgClosed K]
    {S : GateSystem Λ A M} {n : Λ → ℕ} {c : Λ → K}
    (hc : S.IsMonomialSolution p n c) {r : R → Λ} (hr : ∀ s, r s ≠ S.one)
    (hn : ∀ s, n (r s) = 0) (h : ℕ) :
    ∃ (d : Λ ⊕ R × PowerIndex h → ℕ) (v : Λ ⊕ R × PowerIndex h → K),
      (S.powerSystem r h).IsMonomialSolution p d v := by
  classical
  let x := c ∘ r
  have h₀ (s : R) : x s ≠ 0 := hc.ne_zero _
  have h₁ (s : R) : x s ≠ 1 := fun H =>
    hr s (hc.injective _ _ ((hn s).trans hc.one.1.symm) (H.trans hc.one.2.symm))
  obtain ⟨y, hi, hy, hm⟩ := exists_parameters h₀ h₁ hc.ne_zero h
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  let j (s : R) := N + ((Finite.equivFin R) s).val
  let a (s : R) := 3 * j s + 1
  let b (s : R) := 3 * j s + 2
  let t (s : R) := y (s, 0)
  let u (s : R) := t s * x s
  have ht (s : R) : t s ≠ 0 := hy s .parameter
  have hu (s : R) : u s ≠ 0 := hy s .multiple
  have ha (s : R) : 0 < a s := by unfold a; omega
  choose z hz he using fun s => exists_power_coefficient (p := p) (ha s)
    (pow_ne_zero h (pow_ne_zero (p ^ a s) (hu s))) (pow_ne_zero h (pow_ne_zero (p ^ b s) (ht s)))
  let d' (s : R) : PowerIndex h → ℕ
    | .parameter => 0
    | .multiple => 0
    | .left _ => a s
    | .right _ => b s
    | .result => a s + b s
  let v' (s : R) : PowerIndex h → K
    | .parameter => t s
    | .multiple => u s
    | .left i => (u s ^ p ^ a s) ^ i.val
    | .right i => z s * (t s ^ p ^ b s) ^ i.val
    | .result => z s * (t s ^ p ^ b s) ^ h
  let d : Λ ⊕ R × PowerIndex h → ℕ := Sum.elim n fun w => d' w.1 w.2
  let v : Λ ⊕ R × PowerIndex h → K := Sum.elim c fun w => v' w.1 w.2
  have hj (s g : R) (H : j s = j g) : s = g :=
    (Finite.equivFin R).injective (Fin.ext (Nat.add_left_cancel H))
  have hnew (s : R) (i : PowerIndex h) (l : Λ) : d' s i = n l → v' s i ≠ c l := by
    have hl : n l ≤ j s := (hN (Set.mem_range_self l)).trans (Nat.le_add_right _ _)
    cases i
    · exact fun _ => hm s .parameter l
    · exact fun _ => hm s .multiple l
    all_goals simp only [d', a, b]; omega
  have hpow (m : ℕ) (w : K) (i k : Fin (h + 1))
      (H : (w ^ p ^ m) ^ i.val = (w ^ p ^ m) ^ k.val) : w ^ i.val = w ^ k.val := by
    apply (iterateFrobenius K p m).injective
    simp only [iterateFrobenius_def]
    rwa [← pow_mul, ← pow_mul, Nat.mul_comm i.val, Nat.mul_comm k.val, pow_mul, pow_mul]
  have hpair (s g : R) (i k : PowerIndex h)
      (hd : d' s i = d' g k) (hv : v' s i = v' g k) : (s, i) = (g, k) := by
    have haux (l l' : PowerIndex h) (H : value x y s l = value x y g l') :
        (s, l) = (g, l') := hi H
    cases i <;> cases k <;> simp only [d', a, b] at hd
    all_goals try first | omega | exact haux _ _ hv
    all_goals have H : s = g := hj _ _ (by omega)
    all_goals subst g
    · rename_i i k
      have H' := hpow (a s) (u s) i k hv
      exact hi (show value x y s (.left i) = value x y s (.left k) from congrArg
        (y (s, 1) * ·) H')
    · rename_i i k
      have H' := hpow (b s) (t s) i k (mul_left_cancel₀ (hz s) hv)
      exact hi (show value x y s (.right i) = value x y s (.right k) from congrArg
        (y (s, 2) * ·) H')
    · rfl
  refine ⟨d, v, ?_, ?_, hc.one, hc.sum, ?_⟩
  · rintro (l | ⟨s, i⟩) (l' | ⟨g, k⟩) hd hv
    · exact congrArg Sum.inl (hc.injective l l' hd hv)
    · exact (hnew _ _ _ hd.symm hv.symm).elim
    · exact (hnew _ _ _ hd hv).elim
    · exact congrArg Sum.inr (hpair s g i k hd hv)
  · rintro (l | ⟨s, i⟩)
    · exact hc.ne_zero l
    · cases i <;> simp [v, v', hz, hu, ht]
  · rintro (g | ⟨s, i⟩)
    · exact hc.product g
    · cases i <;> simp [GateSystem.powerSystem, v, v', d, d', hn, Fin.val_succ, pow_succ,
        mul_assoc, Nat.add_comm, u, x]
      exact (he s).symm

end B0181
