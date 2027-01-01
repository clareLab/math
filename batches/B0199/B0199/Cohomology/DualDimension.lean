module

public import B0199.Cohomology.DimensionIdentity

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}
  {σ τ : IntegralRepresentation p Gal(L/F) m} {P : LinearMap.BilinForm ℚ_[p] (SpaceP p m)}
  (hσ : ContinuousIntegral σ) (hτ : ContinuousIntegral τ) (hP : IsPerfectIntegralPairing σ τ P)
  [NumberField F] [IsAlgClosure F L] {S : Finset (PrimeIdeal F)}

omit [IsAlgClosure F L] in
theorem card_levelConditions_infinite (hp : p ≠ 2) {c : Gal(L/F)} {v : InfinitePlace F}
    (hc : c ∈ decomposition L (.inr v) ∧ c * c = 1 ∧ ∀ g ∈ decomposition L (.inr v), g = 1 ∨ g = c)
    (R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))) (n : ℕ) :
    Nat.card (levelConditions hσ S R n (.inr v)) = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨0, fun x => Subtype.ext ?_⟩
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective x.1
  rw [← hu]
  exact (QuotientAddGroup.eq_zero_iff u).mpr (cocycle_mem_coboundaries_of_two hσ hp hc.1 hc.2.1
    hc.2.2 u)

theorem finrank_rationalSelmer_add_eq (hGW : GreenbergWilesFormula) (hp : p ≠ 2)
    [CompactSpace Gal(L/F)] [∀ v : Place F, CompactSpace (decomposition L v)]
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S)
    (hunσ : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F), σ.toFun g = 1)
    (hunτ : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F), τ.toFun g = 1)
    (R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v))))
    (R' : ∀ v : Place F, Submodule ℚ_[p] (H1P p (τ.restrictTo (decomposition L v))))
    (hRσ : ∀ q ∉ S, R (.inl q) = ⊥) (hRτ : ∀ q ∉ S, R' (.inl q) = ⊥)
    (hinvσ : ∀ x, (∀ g, σ.toFun g x = x) → x = 0) (hinvτ : ∀ x, (∀ g, τ.toFun g x = x) → x = 0)
    (hinvSσ : ∀ q ∈ S, ∀ x, (∀ g : decomposition L (.inl q), σ.toFun g x = x) → x = 0)
    (hinvSτ : ∀ q ∈ S, ∀ x, (∀ g : decomposition L (.inl q), τ.toFun g x = x) → x = 0)
    (hfdSσ : ∀ q ∈ S, FiniteDimensional ℚ_[p] (R (.inl q)))
    (hfdSτ : ∀ q ∈ S, FiniteDimensional ℚ_[p] (R' (.inl q)))
    (c : InfinitePlace F → Gal(L/F))
    (hc : ∀ v, c v ∈ decomposition L (.inr v) ∧ c v * c v = 1 ∧
      ∀ g ∈ decomposition L (.inr v), g = 1 ∨ g = c v)
    (hfrobσ : ∀ q ∉ S, ∀ z : cocyclesP p (σ.restrictTo (decomposition L (.inl q))),
      (∀ g : decomposition L (.inl q), g.1 ∈ (primeAbove L q).inertia Gal(L/F) → z.1 g = 0) →
        (Submodule.Quotient.mk z : H1P p (σ.restrictTo (decomposition L (.inl q)))) = 0)
    (hfrobτ : ∀ q ∉ S, ∀ z : cocyclesP p (τ.restrictTo (decomposition L (.inl q))),
      (∀ g : decomposition L (.inl q), g.1 ∈ (primeAbove L q).inertia Gal(L/F) → z.1 g = 0) →
        (Submodule.Quotient.mk z : H1P p (τ.restrictTo (decomposition L (.inl q)))) = 0)
    [FiniteDimensional ℚ_[p] (rationalSelmer σ R)] [FiniteDimensional ℚ_[p] (rationalSelmer τ R')]
    (hF6 : ∀ n, ∀ q ∉ S, (levelModule σ hσ n).orthogonalClasses p n (levelModule τ hτ n)
      (levelPairing hσ hτ hP n) (.inl q) ((levelModule σ hσ n).unramifiedClasses q) =
        (levelModule τ hτ n).unramifiedClasses q)
    (hdual : ∃ κ : ℕ, ∀ n, ∀ q ∈ S,
      (∀ c ∈ dualConditions hσ hτ hP (S := S) R n (.inl q),
        p ^ κ • c ∈ levelConditions hτ S R' n (.inl q)) ∧
      ∀ c ∈ levelConditions hτ S R' n (.inl q),
        p ^ κ • c ∈ dualConditions hσ hτ hP (S := S) R n (.inl q)) :
    Module.finrank ℚ_[p] (rationalSelmer σ R) +
        ∑ v, Module.finrank ℚ_[p] (LinearMap.ker (σ.toFun (c v) - LinearMap.id)) =
      Module.finrank ℚ_[p] (rationalSelmer τ R') + ∑ q ∈ S, Module.finrank ℚ_[p] (R (.inl q)) := by
  classical
  set s := Module.finrank ℚ_[p] (rationalSelmer σ R)
  set s' := Module.finrank ℚ_[p] (rationalSelmer τ R')
  set rk : InfinitePlace F → ℕ :=
    fun v => Module.finrank ℚ_[p] (LinearMap.ker (σ.toFun (c v) - LinearMap.id))
  set dq : PrimeIdeal F → ℕ := fun q => Module.finrank ℚ_[p] (R (.inl q))
  have hinf' : ∀ v : InfinitePlace F, ∃ c₀ ∈ decomposition L (.inr v), c₀ * c₀ = 1 ∧
      ∀ g ∈ decomposition L (.inr v), g = 1 ∨ g = c₀ :=
    fun v => ⟨c v, (hc v).1, (hc v).2.1, (hc v).2.2⟩
  have hinfσ : ∀ (v : InfinitePlace F) (z : cocyclesP p (σ.restrictTo (decomposition L (.inr v)))),
      (Submodule.Quotient.mk z : H1P p (σ.restrictTo (decomposition L (.inr v)))) = 0 :=
    fun v z => rational_coboundary_of_two (hc v).1 (hc v).2.1 (hc v).2.2 z
  have hinfτ : ∀ (v : InfinitePlace F) (z : cocyclesP p (τ.restrictTo (decomposition L (.inr v)))),
      (Submodule.Quotient.mk z : H1P p (τ.restrictTo (decomposition L (.inr v)))) = 0 :=
    fun v z => rational_coboundary_of_two (hc v).1 (hc v).2.1 (hc v).2.2 z
  have hGWn := fun n => greenbergWiles_levels hσ hτ hP (R := R) hGW hS hunσ n
  have hfinσ : ∀ n, (levelSelmer hσ S R n).Finite := fun n => (hGWn n).1
  have hfinτ : ∀ n, (levelSelmer hτ S R' n).Finite := fun n =>
    (greenbergWiles_levels hτ hσ hP.flip (R := R') hGW hS hunτ n).1
  obtain ⟨b1, hlowσ⟩ := exists_card_levelSelmer_ge hσ hunσ hRσ hinvσ hfinσ
  obtain ⟨b2, hlowτ⟩ := exists_card_levelSelmer_ge hτ hunτ hRτ hinvτ hfinτ
  obtain ⟨K, hK⟩ := exists_dual_selmer_bounds hσ hτ hP hGW hp hS hunτ hinf' hF6 R R' hdual
  have hloc : ∀ q ∈ S, ∃ cq bq : ℕ,
      (∀ n, Nat.card (levelConditions hσ S R n (.inl q)) ≤ p ^ (n * dq q + cq)) ∧
      ∀ n, bq ≤ n → p ^ ((n - bq) * dq q) ≤ Nat.card (levelConditions hσ S R n (.inl q)) := by
    intro q hq
    have := hfdSσ q hq
    obtain ⟨cq, hcq⟩ := exists_card_propagated_le hσ (decomposition L (.inl q)) (hinvSσ q hq)
      (R (.inl q))
    obtain ⟨bq, hbq⟩ := exists_card_propagated_ge hσ (decomposition L (.inl q)) (hinvSσ q hq)
      (R (.inl q))
    have e : ∀ n, levelConditions hσ S R n (.inl q) = propagated hσ n _ (R (.inl q)) := fun n => by
      simp only [levelConditions, hq, ↓reduceIte]
    exact ⟨cq, bq, fun n => (e n) ▸ (hcq n).2, fun n hn => (e n) ▸ hbq n hn⟩
  choose! cq bq hcq hbq using hloc
  have hXq : ∀ q ∈ S, ∃ c₁ : ℕ, ∀ n, Nat.card ((levelModule σ hσ n).invariants
      (decomposition L (.inl q))) ≤ p ^ (c₁ * m) :=
    fun q hq => exists_card_invariants_le hσ _ (hinvSσ q hq)
  choose! cX hcX using hXq
  obtain ⟨c0σ, hc0σ⟩ := exists_card_invariants_le hσ ⊤
    (fun x hx => hinvσ x fun g => hx ⟨g, trivial⟩)
  obtain ⟨c0τ, hc0τ⟩ := exists_card_invariants_le hτ ⊤
    (fun x hx => hinvτ x fun g => hx ⟨g, trivial⟩)
  have hXv := fun v => exists_card_invariants_two hσ hp (hc v).1 (hc v).2.1 (hc v).2.2
  choose bv hbv using hXv
  set B0 := b1 + b2 + ∑ q ∈ S, bq q + ∑ v, bv v
  have hb1 : b1 ≤ B0 := by omega
  have hb2 : b2 ≤ B0 := by omega
  have hbq' : ∀ q ∈ S, bq q ≤ B0 := fun q hq =>
    le_trans (Finset.single_le_sum (fun q _ => Nat.zero_le (bq q)) hq) (by omega)
  have hbv' : ∀ v, bv v ≤ B0 := fun v =>
    le_trans (Finset.single_le_sum (fun v _ => Nat.zero_le (bv v)) (Finset.mem_univ v)) (by omega)
  have hprodCv : ∀ n, ∏ v, Nat.card (levelConditions hσ S R n (.inr v)) = 1 := fun n =>
    Finset.prod_eq_one fun v _ => card_levelConditions_infinite hσ hp (hc v) R n
  set d := ∑ q ∈ S, dq q with hd
  set r := ∑ v, rk v with hr
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hmono : ∀ {x y : ℕ}, x ≤ y → p ^ x ≤ p ^ y := fun h => Nat.pow_le_pow_right hp0 h
  have dir1 : ∀ ε : ℝ, 0 < ε → ((s + r : ℕ) : ℝ) ≤ d + s' + ε := by
    intro ε hε
    obtain ⟨K2, hK2⟩ := exists_card_levelSelmer_le hτ hinvτ hunτ hinvSτ hfdSτ hinfτ hfrobτ
      hfinτ ε hε
    have hnat : ∀ t : ℕ, p ^ (t * (s + r)) ≤ K * Nat.card (levelSelmer hτ S R' (B0 + t)) *
        p ^ (c0σ * m + B0 * d + ∑ q ∈ S, cq q + t * d) := by
      intro t
      set n := B0 + t
      have E := (hGWn n).2.2
      rw [hprodCv n, mul_one] at E
      have hA : p ^ (t * s) ≤ Nat.card (levelSelmer hσ S R n) :=
        (hmono (Nat.mul_le_mul_right _ (by omega))).trans (hlowσ n (by omega))
      have hXv : p ^ ∑ v, t * rk v ≤ ∏ v, Nat.card ((levelModule σ hσ n).invariants
          (decomposition L (.inr v))) :=
        pow_sum_le_prod _ _ _ fun v _ => (hmono (Nat.mul_le_mul_right _ (by
          have := hbv' v; omega))).trans (hbv v n (by have := hbv' v; omega)).1
      have hY0 := one_le_card_invariants hτ n ⊤
      have hXq1 := one_le_prod S (fun q => Nat.card ((levelModule σ hσ n).invariants
        (decomposition L (.inl q)))) fun q _ => one_le_card_invariants hσ n _
      have hCq : ∏ q ∈ S, Nat.card (levelConditions hσ S R n (.inl q)) ≤
          p ^ ∑ q ∈ S, (n * dq q + cq q) := prod_le_pow_sum _ _ _ fun q hq => hcq q hq n
      have hB := (hK n).1
      have hsplit : t * (s + r) = t * s + ∑ v, t * rk v := by
        rw [mul_add, hr, Finset.mul_sum]
      have hexp : c0σ * m + ∑ q ∈ S, (n * dq q + cq q) =
          c0σ * m + B0 * d + ∑ q ∈ S, cq q + t * d := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd]
        ring
      calc p ^ (t * (s + r)) = p ^ (t * s) * p ^ ∑ v, t * rk v := by rw [hsplit, pow_add]
        _ ≤ Nat.card (levelSelmer hσ S R n) * ∏ v, Nat.card ((levelModule σ hσ n).invariants
              (decomposition L (.inr v))) := Nat.mul_le_mul hA hXv
        _ ≤ Nat.card (levelSelmer hσ S R n) * Nat.card ((levelModule τ hτ n).invariants ⊤) *
              (∏ q ∈ S, Nat.card ((levelModule σ hσ n).invariants (decomposition L (.inl q)))) *
              ∏ v, Nat.card ((levelModule σ hσ n).invariants (decomposition L (.inr v))) := by
            refine Nat.mul_le_mul_right _ ?_
            calc Nat.card (levelSelmer hσ S R n) = Nat.card (levelSelmer hσ S R n) * 1 * 1 := by
                  ring
              _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hY0) hXq1
        _ = Nat.card ((levelModule τ hτ n).selmerSubgroup
              (dualConditions hσ hτ hP (S := S) R n)) *
              Nat.card ((levelModule σ hσ n).invariants ⊤) *
              ∏ q ∈ S, Nat.card (levelConditions hσ S R n (.inl q)) := E
        _ ≤ (K * Nat.card (levelSelmer hτ S R' n)) * p ^ (c0σ * m) *
              p ^ ∑ q ∈ S, (n * dq q + cq q) :=
            Nat.mul_le_mul (Nat.mul_le_mul hB (hc0σ n)) hCq
        _ = K * Nat.card (levelSelmer hτ S R' n) *
              p ^ (c0σ * m + B0 * d + ∑ q ∈ S, cq q + t * d) := by
            rw [mul_assoc, ← pow_add, hexp]
    obtain ⟨C, hC⟩ := exists_rpow_bound (p := p) (a := s + r) (b := d) (c := s')
      (e₀ := c0σ * m + B0 * d + ∑ q ∈ S, cq q) (B₀ := B0) (K := K) (K₂ := K2) (ε := ε)
      (fun t => Nat.card (levelSelmer hτ S R' (B0 + t))) hnat (fun t => hK2 (B0 + t))
    exact le_of_forall_rpow_le (N := 0) fun t _ => hC t
  have dir2 : ∀ ε : ℝ, 0 < ε → ((s' + d : ℕ) : ℝ) ≤ r + s + ε := by
    intro ε hε
    obtain ⟨K1, hK1⟩ := exists_card_levelSelmer_le hσ hinvσ hunσ hinvSσ hfdSσ hinfσ hfrobσ
      hfinσ ε hε
    have hnat : ∀ t : ℕ, p ^ (t * (s' + d)) ≤ K * Nat.card (levelSelmer hσ S R (B0 + t)) *
        p ^ (c0τ * m + ∑ q ∈ S, cX q * m + 2 * B0 * r + t * r) := by
      intro t
      set n := B0 + t
      have E := (hGWn n).2.2
      rw [hprodCv n, mul_one] at E
      have hA' : p ^ (t * s') ≤ Nat.card (levelSelmer hτ S R' n) :=
        (hmono (Nat.mul_le_mul_right _ (by omega))).trans (hlowτ n (by omega))
      have hCq : p ^ ∑ q ∈ S, t * dq q ≤ ∏ q ∈ S, Nat.card (levelConditions hσ S R n (.inl q)) :=
        pow_sum_le_prod _ _ _ fun q hq => (hmono (Nat.mul_le_mul_right _ (by
          have := hbq' q hq; omega))).trans (hbq q hq n (by have := hbq' q hq; omega))
      have hX0 := one_le_card_invariants hσ n ⊤
      have hXq : ∏ q ∈ S, Nat.card ((levelModule σ hσ n).invariants (decomposition L (.inl q))) ≤
          p ^ ∑ q ∈ S, cX q * m := prod_le_pow_sum _ _ _ fun q hq => hcX q hq n
      have hXv : ∏ v, Nat.card ((levelModule σ hσ n).invariants (decomposition L (.inr v))) ≤
          p ^ ∑ v, (n + B0) * rk v := prod_le_pow_sum _ _ _ fun v _ =>
        (hbv v n (by have := hbv' v; omega)).2.trans (hmono (Nat.mul_le_mul_right _ (by
          have := hbv' v; omega)))
      have hB := (hK n).2
      have hsplit : t * (s' + d) = t * s' + ∑ q ∈ S, t * dq q := by
        rw [mul_add, hd, Finset.mul_sum]
      have hexp : c0τ * m + ∑ q ∈ S, cX q * m + ∑ v, (n + B0) * rk v =
          c0τ * m + ∑ q ∈ S, cX q * m + 2 * B0 * r + t * r := by
        rw [← Finset.mul_sum, hr]
        ring
      calc p ^ (t * (s' + d)) = p ^ (t * s') * p ^ ∑ q ∈ S, t * dq q := by rw [hsplit, pow_add]
        _ ≤ (K * Nat.card ((levelModule τ hτ n).selmerSubgroup
              (dualConditions hσ hτ hP (S := S) R n))) *
              ∏ q ∈ S, Nat.card (levelConditions hσ S R n (.inl q)) :=
            Nat.mul_le_mul (hA'.trans hB) hCq
        _ ≤ K * (Nat.card ((levelModule τ hτ n).selmerSubgroup
              (dualConditions hσ hτ hP (S := S) R n)) *
              Nat.card ((levelModule σ hσ n).invariants ⊤) *
              ∏ q ∈ S, Nat.card (levelConditions hσ S R n (.inl q))) := by
            rw [mul_assoc]
            refine Nat.mul_le_mul_left _ ?_
            rw [mul_assoc]
            refine Nat.mul_le_mul_left _ ?_
            calc ∏ q ∈ S, Nat.card (levelConditions hσ S R n (.inl q)) =
                  1 * ∏ q ∈ S, Nat.card (levelConditions hσ S R n (.inl q)) := (one_mul _).symm
              _ ≤ _ := Nat.mul_le_mul_right _ hX0
        _ = K * (Nat.card (levelSelmer hσ S R n) * Nat.card ((levelModule τ hτ n).invariants ⊤) *
              (∏ q ∈ S, Nat.card ((levelModule σ hσ n).invariants (decomposition L (.inl q)))) *
              ∏ v, Nat.card ((levelModule σ hσ n).invariants (decomposition L (.inr v)))) := by
            exact congrArg (K * ·) E.symm
        _ ≤ K * (Nat.card (levelSelmer hσ S R n) * p ^ (c0τ * m) * p ^ (∑ q ∈ S, cX q * m) *
              p ^ (∑ v, (n + B0) * rk v)) := by
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left _ (hc0τ n)) hXq) hXv)
        _ = K * Nat.card (levelSelmer hσ S R n) *
              p ^ (c0τ * m + ∑ q ∈ S, cX q * m + 2 * B0 * r + t * r) := by
            rw [← hexp, pow_add, pow_add]
            ring
    obtain ⟨C, hC⟩ := exists_rpow_bound (p := p) (a := s' + d) (b := r) (c := s)
      (e₀ := c0τ * m + ∑ q ∈ S, cX q * m + 2 * B0 * r) (B₀ := B0) (K := K) (K₂ := K1) (ε := ε)
      (fun t => Nat.card (levelSelmer hσ S R (B0 + t))) hnat (fun t => hK1 (B0 + t))
    exact le_of_forall_rpow_le (N := 0) fun t _ => hC t
  have h1 : ((s + r : ℕ) : ℝ) ≤ d + s' := le_of_forall_pos_le_add fun ε hε => by
    have := dir1 ε hε
    linarith
  have h2 : ((s' + d : ℕ) : ℝ) ≤ r + s := le_of_forall_pos_le_add fun ε hε => by
    have := dir2 ε hε
    linarith
  have h3 : ((s + r : ℕ) : ℝ) = ((s' + d : ℕ) : ℝ) := by
    push_cast at h1 h2 ⊢
    linarith
  exact_mod_cast h3

end B0199.Cyclic
