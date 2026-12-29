module

public import B0177.Discrete.Realization

@[expose] public noncomputable section

namespace B0177

open PPFormula

universe u

namespace SylvesterRank

variable {R : Type u} [Ring R]

def IsDiscreteMultiple (r : SylvesterRank R) (w : ℝ) (F : ∀ {m n}, RM R m n → ℝ) : Prop :=
  0 ≤ w ∧ ∃ (U : Type u) (_ : Ring U) (s : SylvesterRank U) (f : R →+* U),
    (0 < w → IsVonNeumannRegular U) ∧ (∀ d, r.HasDenominator d → s.HasDenominator (d * w)) ∧
      ∀ {m n} (A : RM R m n), F A = w * s.rank (A.map f)

theorem isDiscreteMultiple_zero (r : SylvesterRank R) :
    r.IsDiscreteMultiple 0 (fun _ => 0) := by
  refine ⟨le_rfl, R, inferInstance, r, RingHom.id R, fun h => (lt_irrefl _ h).elim, ?_,
    fun _ => (zero_mul _).symm⟩
  exact fun _ _ _ _ A => ⟨0, by simp⟩

theorem IsDiscreteMultiple.add {r : SylvesterRank R} {a b : ℝ} {F G : ∀ {m n}, RM R m n → ℝ}
    (h : r.IsDiscreteMultiple a F) (k : r.IsDiscreteMultiple b G) :
    r.IsDiscreteMultiple (a + b) (fun A => F A + G A) := by
  obtain ⟨ha, U, _, s, f, hU, hs, hF⟩ := h
  obtain ⟨hb, V, _, t, g, hV, ht, hG⟩ := k
  refine ⟨add_nonneg ha hb, ?_⟩
  rcases ha.eq_or_lt with h0 | h0
  · subst a
    refine ⟨V, inferInstance, t, g, by simpa using hV, ?_, fun A =>
      (congrArg₂ (· + ·) (hF A) (hG A)).trans (by ring)⟩
    simpa using ht
  rcases hb.eq_or_lt with h1 | h1
  · subst b
    refine ⟨U, inferInstance, s, f, by simpa using hU, ?_, fun A =>
      (congrArg₂ (· + ·) (hF A) (hG A)).trans (by ring)⟩
    simpa using hs
  have hp := add_pos h0 h1
  have h₂ := div_nonneg ha hp.le
  have h₃ : a / (a + b) ≤ 1 := (div_le_one hp).2 (le_add_of_nonneg_right hb)
  refine ⟨U × V, inferInstance, (s.comap (RingHom.fst U V)).convexComb
    (t.comap (RingHom.snd U V)) _ h₂ h₃, f.prod g, ?_, ?_, fun A => ?_⟩
  · rintro _ ⟨x, y⟩
    obtain ⟨c, hc⟩ := hU h0 x
    obtain ⟨d, hd⟩ := hV h1 y
    exact ⟨(c, d), Prod.ext hc hd⟩
  · intro d hd
    apply HasDenominator.convex
    · rw [show d * (a + b) * (a / (a + b)) = d * a by field_simp]
      exact HasDenominator.comap (hs d hd) _
    · rw [show d * (a + b) * (1 - a / (a + b)) = d * b by field_simp; ring]
      exact HasDenominator.comap (ht d hd) _
  · refine (congrArg₂ (· + ·) (hF A) (hG A)).trans ?_
    change _ = (a + b) * (a / (a + b) * s.rank (A.map f) +
      (1 - a / (a + b)) * t.rank (A.map g))
    field_simp
    ring

variable (r : SylvesterRank R)

theorem isDiscreteMultiple_restrictedRank (L : PPFormula R Unit) (hL : L.SMulClosed)
    (h : ∀ hp : 0 < L.dim r, (r.restriction L hL hp).HasDiscreteRealization) :
    r.IsDiscreteMultiple (L.dim r) (r.restrictedRank L) := by
  rcases (dim_nonneg r L).eq_or_lt with h0 | h0
  · refine ⟨dim_nonneg _ _, R, inferInstance, r, RingHom.id R, fun hp => (hp.ne h0).elim,
      fun _ _ _ _ A => ⟨0, by rw [← h0]; simp⟩, fun A => ?_⟩
    have := r.restrictedRank_le_cols L A
    rw [← h0, zero_mul]
    rw [← h0, mul_zero] at this
    exact le_antisymm this (r.restrictedRank_nonneg _ _)
  obtain ⟨U, _, t, f, hU, ht, hd⟩ := h h0
  refine ⟨h0.le, U, inferInstance, t, f, fun _ => hU, fun d he => hd _ ?_, fun A => ?_⟩
  · intro m n A
    rw [restriction_rank, IntegralMultiple, mul_assoc, mul_div_cancel₀ _ h0.ne']
    exact he.dim _
  · rw [ht, restriction_rank, mul_div_cancel₀ _ h0.ne']

theorem isDiscreteMultiple_kerSmul {p : ℕ} (hp : p.Prime) :
    r.IsDiscreteMultiple ((kerSmul p).dim r) (r.restrictedRank (kerSmul p)) := by
  refine r.isDiscreteMultiple_restrictedRank _ (kerSmul_sMulClosed p) fun h => ?_
  apply hasDiscreteRealization_of_prime_zero _ hp
  rw [rankOf, restriction_rank, restrictedRank, ← zero_div ((kerSmul p).dim r)]
  congr 1
  rw [← dim_bot r (ν := Fin 1)]
  refine dim_eq_of_sol_eq r fun M _ _ => ?_
  ext z
  rw [mem_map_sol, mem_bot_sol]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [smulVec_fin_one]
    ext j
    exact (mem_kerSmul_sol p (x j)).1 ((mem_pow_sol _ x).1 hx j)
  · rintro rfl
    exact ⟨0, zero_mem_sol _, smulVec_zero _⟩

theorem isDiscreteMultiple_prime_sum (k : ℕ) :
    r.IsDiscreteMultiple (∑ i ∈ Finset.range k, (kerSmul (Nat.nth Nat.Prime i)).dim r)
      (fun A => ∑ i ∈ Finset.range k, r.restrictedRank (kerSmul (Nat.nth Nat.Prime i)) A) := by
  induction k with
  | zero =>
    simp only [Finset.sum_range_zero]
    exact r.isDiscreteMultiple_zero
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (r.isDiscreteMultiple_kerSmul (Nat.prime_nth_prime k))

end SylvesterRank

end B0177
