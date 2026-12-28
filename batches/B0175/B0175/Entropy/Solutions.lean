module

public import B0175.Chains.SolutionLimits

@[expose] public section

namespace B0175

open Filter Topology Module

variable (S : Lueck.Setting)

def gridPolynomials : Submodule S.F (S.G → S.F) where
  carrier := {f | ∀ g, (fun t => f (g * S.u₁ t)) ∈ Lueck.degreeAtMost S.F S.d ∧
    (fun t => f (g * S.u₂ t)) ∈ Lueck.degreeAtMost S.F S.d}
  zero_mem' _ := ⟨zero_mem _, zero_mem _⟩
  add_mem' hf hf' g := ⟨add_mem (hf g).1 (hf' g).1, add_mem (hf g).2 (hf' g).2⟩
  smul_mem' a _ hf g := ⟨Submodule.smul_mem _ a (hf g).1, Submodule.smul_mem _ a (hf g).2⟩

def fixedGridPolynomials (N : Subgroup S.G) : Submodule S.F (S.G → S.F) where
  carrier := {f | f ∈ gridPolynomials S ∧ ∀ n ∈ N, ∀ g, f (n * g) = f g}
  zero_mem' := ⟨zero_mem _, fun _ _ _ => rfl⟩
  add_mem' {f f'} hf hf' := ⟨add_mem hf.1 hf'.1, fun n hn g => by
    simp only [Pi.add_apply, hf.2 n hn g, hf'.2 n hn g]⟩
  smul_mem' a f hf := ⟨Submodule.smul_mem _ a hf.1, fun n hn g => by
    simp only [Pi.smul_apply, hf.2 n hn g]⟩

variable {S}

theorem apply_mul_mem_eq {N : Subgroup S.G} [hN : N.Normal] {f : S.G → S.F}
    (hf : ∀ n ∈ N, ∀ g, f (n * g) = f g) (g : S.G) {n : S.G} (hn : n ∈ N) :
    f (g * n) = f g := by
  have h := hf _ (hN.conj_mem n hn g) g
  rwa [inv_mul_cancel_right] at h

theorem apply_out_eq {N : Subgroup S.G} [N.Normal] {f : S.G → S.F}
    (hf : ∀ n ∈ N, ∀ g, f (n * g) = f g) (g : S.G) : f ((g : S.G ⧸ N).out) = f g := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul N g
  rw [hh]
  exact apply_mul_mem_eq hf g h.2

variable (S) in
theorem fixedGridPolynomials_eq_map (N : Subgroup S.G) [N.Normal] :
    fixedGridPolynomials S N =
      (S.solutions N).map (LinearMap.funLeft S.F S.F (QuotientGroup.mk : S.G → S.G ⧸ N)) := by
  ext f
  rw [Submodule.mem_map]
  constructor
  · intro hf
    refine ⟨fun x => f x.out, fun x => ?_, funext fun g => apply_out_eq hf.2 g⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have e : ∀ u : S.G, f (((g : S.G ⧸ N) * (u : S.G ⧸ N)).out) = f (g * u) := fun u => by
      rw [← QuotientGroup.mk_mul]
      exact apply_out_eq hf.2 _
    exact ⟨by simpa only [e] using (hf.1 g).1, by simpa only [e] using (hf.1 g).2⟩
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨fun g => ⟨?_, ?_⟩, fun n hn g => ?_⟩
    · simpa only [LinearMap.funLeft_apply, QuotientGroup.mk_mul] using (hφ (g : S.G ⧸ N)).1
    · simpa only [LinearMap.funLeft_apply, QuotientGroup.mk_mul] using (hφ (g : S.G ⧸ N)).2
    · simp only [LinearMap.funLeft_apply, QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff n).mpr hn, one_mul]

variable (S) in
theorem natCard_fixedGridPolynomials (N : Subgroup S.G) [N.Normal] [N.FiniteIndex] :
    Nat.card (fixedGridPolynomials S N) = S.q ^ finrank S.F (S.solutions N) := by
  rw [fixedGridPolynomials_eq_map S N,
    ← Nat.card_congr (Submodule.equivMapOfInjective _
      (LinearMap.funLeft_injective_of_surjective S.F S.F _ QuotientGroup.mk_surjective)
        (S.solutions N)).toEquiv,
    Module.natCard_eq_pow_finrank (K := S.F), Nat.card_eq_fintype_card, S.card_F]
  rfl

variable (S) in
theorem log_card_fixedGridPolynomials_div_index (N : Subgroup S.G) [N.Normal] [N.FiniteIndex]
    (hN : N ≤ S.H) :
    Real.log (Nat.card (fixedGridPolynomials S N)) / N.index =
      Real.log S.q * S.ν N / (S.q : ℝ) ^ 2 := by
  have hrel : N.relIndex S.H * S.q ^ 2 = N.index := by
    rw [← Lueck.Setting.index_H]
    exact Subgroup.relIndex_mul_index hN
  have hN0 : N.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  rw [← hrel] at hN0
  have h1 : (N.relIndex S.H : ℝ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hN0
  have hq : (S.q : ℝ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero_iff two_ne_zero).mp (right_ne_zero_of_mul hN0)
  rw [natCard_fixedGridPolynomials, Nat.cast_pow, Real.log_pow, Lueck.Setting.ν, ← hrel]
  push_cast
  field_simp

variable (S) in
theorem tendsto_ν_inf_K_zero {b m : ℕ → ℕ} (hb : Tendsto b atTop atTop) (hm : ∀ j, 2 ≤ m j) :
    Tendsto (fun j => S.ν (S.N (m j) ⊓ S.K (b j))) atTop (𝓝 0) :=
  squeeze_zero (fun _ => ν_nonneg S _)
    (fun j => Lueck.Setting.ν_le (inf_le_left.trans (Lueck.Setting.N_le_H (hm j))) inf_le_right)
    ((Lueck.Setting.tendsto_bound (S := S)).comp hb)

end B0175
