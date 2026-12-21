module

public import B0038.Blocks.Thick

@[expose] public section

namespace B0038

open Module Polynomial Filter

universe u

noncomputable section

section Finite

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem coeff_coeff_swap (f : k[X][X]) (a b : ℕ) :
    ((Bivariate.swap f).coeff a).coeff b = (f.coeff b).coeff a := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n g =>
    induction g using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hma : m = a <;> by_cases hnb : n = b <;> simp [hma, hnb]

theorem natDegree_coeff_le_swap (f : k[X][X]) (b : ℕ) :
    (f.coeff b).natDegree ≤ (Bivariate.swap f).natDegree := by
  by_cases h : f.coeff b = 0
  · rw [h, natDegree_zero]
    exact Nat.zero_le _
  · refine le_natDegree_of_ne_zero fun h0 => ?_
    have := coeff_coeff_swap f ((f.coeff b).natDegree) b
    rw [h0, coeff_zero] at this
    exact h (leadingCoeff_eq_zero.1 this.symm)

theorem boxLE_bideg (f : k[X][X]) : BoxLE (bideg f) f :=
  ⟨by unfold bideg; omega, fun b => (natDegree_coeff_le_swap f b).trans (by unfold bideg; omega)⟩

theorem bideg_eq_zero_of_isUnit {q : k[X][X]} (hq : IsUnit q) : bideg q = 0 := by
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.1 hq
  obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.1 hr
  exact (bideg_eq_zero_iff _ (C_ne_zero.2 (C_ne_zero.2 hc.ne_zero))).2 ⟨c, hc.ne_zero, rfl⟩

theorem rk_one_eq [FiniteDimensional k V] : rk (1 : Module.End k V) = finrank k V := by
  unfold rk
  rw [Module.End.one_eq_id, LinearMap.range_id, finrank_top]

theorem rk_ev2_compress_factor_le [FiniteDimensional k V] {Z C : Submodule k V}
    (h : IsCompl Z C) (A B : Module.End k V) {N : ℕ} {p q' : k[X][X]} (hp : BoxLE N p)
    (hq' : BoxLE N q') :
    rk (ev2 (compress h A) (compress h B) q') ≤ rk (ev2 A B (p * q')) +
      finrank k ↥(LinearMap.ker (ev2 A B p) ⊓ Z) +
      N * (N + 1) ^ 4 * rk (comm (compress h A) (compress h B)) +
      (N + N + 1) * (2 * (N + N) * defect B Z + (N + N + 1) * ((N + N + 1) * defect A Z)) +
      ((N + 1) * ((N + 1) * ((N + 1) * defect A Z) + N * defect B Z) +
        (N + 1) * (2 * N * defect B Z + (N + 1) * ((N + 1) * defect A Z))) := by
  have h1 := rk_le_rk_comp_add (ev2 (compress h A) (compress h B) q')
    (ev2 (compress h A) (compress h B) p)
  rw [← Module.End.mul_eq_comp] at h1
  have h2 := rk_sub_le_rk_sub_add (ev2 (compress h A) (compress h B) p *
    ev2 (compress h A) (compress h B) q') (ev2 (compress h A) (compress h B) (p * q')) 0
  rw [sub_zero, sub_zero] at h2
  have h3 := rk_ev2_mul_sub_le (compress h A) (compress h B) hp hq'
  have h4 := rk_sub_le_rk_sub_add (ev2 (compress h A) (compress h B) (p * q'))
    (compress h (ev2 A B (p * q'))) 0
  rw [sub_zero, sub_zero] at h4
  have h5 := rk_compress_ev2_sub_le h A B (hp.mul hq')
  rw [rk_sub_comm] at h5
  have h6 := rk_compress_le h (ev2 A B (p * q'))
  have h7 := finrank_ker_ev2_compress_le h A B hp
  omega

end Finite

namespace System

variable {σ : Setting.{u}}

theorem fullyRepairable_of_const (S : System σ) (q : σ.PolySeq)
    (h0 : ∀ᶠ i in (σ.ω : Filter ℕ), bideg (q.1 i) = 0)
    (hq : σ.Negl fun i => (rk (ev2 (S.A i) (S.B i) (q.1 i)) : ℝ)) : S.FullyRepairable := by
  obtain ⟨N, hN⟩ := q.2
  refine S.fullyRepairable_of_negl_dim (hq.mono ?_)
  filter_upwards [h0, hN] with i hi hNi
  obtain ⟨c, hc, hqc⟩ := (bideg_eq_zero_iff (q.1 i) hNi.2).1 hi
  have e : ev2 (S.A i) (S.B i) (q.1 i) = c • (1 : Module.End (σ.k i) (S.X i)) := by
    rw [hqc, ← mul_one (C (C c)), ev2_C_C_mul, ev2_one]
  rw [e, rk_smul_eq _ hc, rk_one_eq]

theorem torsion_of_bideg_le (M : ℕ) : ∀ (S : System σ), S.Admissible → ∀ q : σ.PolySeq,
    (∀ᶠ i in (σ.ω : Filter ℕ), bideg (q.1 i) ≤ M) →
    σ.Negl (fun i => (rk (ev2 (S.A i) (S.B i) (q.1 i)) : ℝ)) → S.FullyRepairable := by
  induction M with
  | zero =>
    intro S _ q hM hq
    exact S.fullyRepairable_of_const q (hM.mono fun i hi => by omega) hq
  | succ M ih =>
    intro S hS q hM hq
    classical
    by_cases h0 : ∀ᶠ i in (σ.ω : Filter ℕ), bideg (q.1 i) = 0
    · exact S.fullyRepairable_of_const q h0 hq
    have h1 : ∀ᶠ i in (σ.ω : Filter ℕ), ¬ bideg (q.1 i) = 0 := Ultrafilter.eventually_not.2 h0
    obtain ⟨N, hN⟩ := q.2
    have hfac : ∀ i, ∃ pq : (σ.k i)[X][X] × (σ.k i)[X][X],
        (q.1 i ≠ 0 ∧ bideg (q.1 i) ≠ 0) → Irreducible pq.1 ∧ q.1 i = pq.1 * pq.2 := by
      intro i
      by_cases hh : q.1 i ≠ 0 ∧ bideg (q.1 i) ≠ 0
      · have hu : ¬ IsUnit (q.1 i) := fun hu => hh.2 (bideg_eq_zero_of_isUnit hu)
        obtain ⟨p, hp, hpq⟩ := WfDvdMonoid.exists_irreducible_factor hu hh.1
        obtain ⟨c, hc⟩ := hpq
        exact ⟨(p, c), fun _ => ⟨hp, hc⟩⟩
      · exact ⟨(Polynomial.X, 1), fun h' => absurd h' hh⟩
    choose fac hfac using hfac
    have hgood : ∀ᶠ i in (σ.ω : Filter ℕ), Irreducible (fac i).1 ∧ q.1 i = (fac i).1 * (fac i).2 ∧
        (fac i).1 ≠ 0 ∧ (fac i).2 ≠ 0 ∧ BoxLE (2 * N) (fac i).1 ∧ BoxLE (2 * N) (fac i).2 ∧
        bideg (fac i).2 ≤ M := by
      filter_upwards [hN, h1, hM] with i hNi h1i hMi
      obtain ⟨hirr, hq⟩ := hfac i ⟨hNi.2, h1i⟩
      have hp0 : (fac i).1 ≠ 0 := hirr.ne_zero
      have hq0 : (fac i).2 ≠ 0 := by
        intro h
        apply hNi.2
        rw [hq, h, mul_zero]
      have hb := bideg_mul _ _ hp0 hq0
      rw [← hq] at hb
      have hbq := bideg_le_of_boxLE N _ hNi.1
      have hbp := bideg_pos_of_irreducible _ hirr
      refine ⟨hirr, hq, hp0, hq0, (boxLE_bideg _).mono (by omega),
        (boxLE_bideg _).mono (by omega), by omega⟩
    obtain ⟨p, hpdef⟩ : ∃ p : σ.PolySeq, ∀ i, p.1 i = (fac i).1 :=
      ⟨⟨fun i => (fac i).1, ⟨2 * N, hgood.mono fun i hi => ⟨hi.2.2.2.2.1, hi.2.2.1⟩⟩⟩,
        fun _ => rfl⟩
    obtain ⟨q', hq'def⟩ : ∃ q' : σ.PolySeq, ∀ i, q'.1 i = (fac i).2 :=
      ⟨⟨fun i => (fac i).2, ⟨2 * N, hgood.mono fun i hi => ⟨hi.2.2.2.2.2.1, hi.2.2.2.1⟩⟩⟩,
        fun _ => rfl⟩
    have hpbox : ∀ᶠ i in (σ.ω : Filter ℕ), BoxLE (2 * N) (p.1 i) := by
      filter_upwards [hgood] with i hi
      rw [hpdef]
      exact hi.2.2.2.2.1
    obtain ⟨V, θ, hθ, hVdef, hVdisj, hdec⟩ := S.fitting_decomp
      (fun i => ev2 (S.A i) (S.B i) (p.1 i)) (S.negl_comm_ev2 _ _ hpbox)
    have hAV : σ.Negl fun i => (defect (S.A i) (V i) : ℝ) :=
      (hVdef.left fun _ => Nat.cast_nonneg _).left fun _ => Nat.cast_nonneg _
    have hBV : σ.Negl fun i => (defect (S.B i) (V i) : ℝ) :=
      (hVdef.left fun _ => Nat.cast_nonneg _).right fun _ => Nat.cast_nonneg _
    refine S.fullyRepairable_of_forall fun τ hτ => ?_
    obtain ⟨J, hJ1, hθJ⟩ : ∃ J, 1 ≤ J ∧ θ J < τ / 4 := by
      obtain ⟨J, hJ⟩ := ((hθ.eventually (gt_mem_nhds (show (0 : ℝ) < τ / 4 by positivity))).and
        (eventually_ge_atTop 1)).exists
      exact ⟨J, hJ.2, hJ.1⟩
    obtain ⟨Z, C₀, hZ₁, hV₁, hZeq, hZdef, hC₀⟩ := hdec J hJ1
    have hAZ : σ.Negl fun i => (defect (S.A i) (Z i) : ℝ) := hZdef.left fun _ => Nat.cast_nonneg _
    have hBZ : σ.Negl fun i => (defect (S.B i) (Z i) : ℝ) := hZdef.right fun _ => Nat.cast_nonneg _
    have hRV : (S.restrict V (fun i => Z i ⊔ C₀ i) hV₁ hAV hBV).FullyRepairable := by
      refine ih _ (S.restrict_admissible hS V _ hV₁ hAV hBV) q'
        (hgood.mono fun i hi => by rw [hq'def]; exact hi.2.2.2.2.2.2) ?_
      have hz : σ.Negl fun i => (finrank (σ.k i) ↥(LinearMap.ker (ev2 (S.A i) (S.B i) (p.1 i)) ⊓
          V i) : ℝ) := by
        refine (Setting.negl_zero (σ := σ)).mono ?_
        filter_upwards [hVdisj 1 le_rfl] with i hi
        rw [pow_one, disjoint_iff] at hi
        simp [hi]
      obtain ⟨c₁, hc₁⟩ : ∃ c : ℕ, c = 2 * N * (2 * N + 1) ^ 4 := ⟨_, rfl⟩
      obtain ⟨c₂, hc₂⟩ : ∃ c : ℕ, c = (2 * N + 2 * N + 1) * ((2 * N + 2 * N + 1) *
          (2 * N + 2 * N + 1)) + (2 * N + 1) * ((2 * N + 1) * (2 * N + 1)) +
          (2 * N + 1) * ((2 * N + 1) * (2 * N + 1)) := ⟨_, rfl⟩
      obtain ⟨c₃, hc₃⟩ : ∃ c : ℕ, c = (2 * N + 2 * N + 1) * (2 * (2 * N + 2 * N)) +
          (2 * N + 1) * (2 * N) + (2 * N + 1) * (2 * (2 * N)) := ⟨_, rfl⟩
      have hcV : σ.Negl fun i =>
          (rk (comm (compress (hV₁ i) (S.A i)) (compress (hV₁ i) (S.B i))) : ℝ) :=
        (S.restrict V (fun i => Z i ⊔ C₀ i) hV₁ hAV hBV).comm_negl
      refine ((((hq.add_fun hz).add_fun (hcV.const_mul (c₁ : ℝ) (Nat.cast_nonneg _))).add_fun
        (hAV.const_mul (c₂ : ℝ) (Nat.cast_nonneg _))).add_fun
          (hBV.const_mul (c₃ : ℝ) (Nat.cast_nonneg _))).mono ?_
      filter_upwards [hgood] with i hi
      obtain ⟨-, hqi, -, -, hpi, hq'i, -⟩ := hi
      have := rk_ev2_compress_factor_le (hV₁ i) (S.A i) (S.B i) hpi hq'i
      rw [← hqi, ← hpdef i] at this
      have e : (2 * N + 2 * N + 1) * (2 * (2 * N + 2 * N) * defect (S.B i) (V i) +
          (2 * N + 2 * N + 1) * ((2 * N + 2 * N + 1) * defect (S.A i) (V i))) +
          ((2 * N + 1) * ((2 * N + 1) * ((2 * N + 1) * defect (S.A i) (V i)) +
            2 * N * defect (S.B i) (V i)) + (2 * N + 1) * (2 * (2 * N) * defect (S.B i) (V i) +
              (2 * N + 1) * ((2 * N + 1) * defect (S.A i) (V i)))) =
          c₂ * defect (S.A i) (V i) + c₃ * defect (S.B i) (V i) := by
        rw [hc₂, hc₃]
        ring
      rw [add_assoc _ _ (_ + _), e, hc₁.symm] at this
      show (rk (ev2 (compress (hV₁ i) (S.A i)) (compress (hV₁ i) (S.B i)) (q'.1 i)) : ℝ) ≤ _
      rw [hq'def]
      have h' := (Nat.cast_le (α := ℝ)).2 this
      push_cast at h' ⊢
      linarith
    have hRZ : (S.restrict Z (fun i => V i ⊔ C₀ i) hZ₁ hAZ hBZ).FullyRepairable := by
      refine (S.restrict Z _ hZ₁ hAZ hBZ).thick_blocks (S.restrict_admissible hS Z _ hZ₁ hAZ hBZ) p
        (hgood.mono fun i hi => by rw [hpdef]; exact hi.1) J hJ1 ?_
      have h0 : σ.Negl fun i => (rk (compress (hZ₁ i)
          (ev2 (S.A i) (S.B i) (p.1 i) ^ J)) : ℝ) := by
        refine (Setting.negl_zero (σ := σ)).mono ?_
        filter_upwards [hZeq] with i hi
        have e : compress (hZ₁ i) (ev2 (S.A i) (S.B i) (p.1 i) ^ J) = 0 := by
          refine LinearMap.ext fun z => ?_
          rw [compress_apply, LinearMap.zero_apply]
          have hz : ((z : S.X i) : S.X i) ∈ LinearMap.ker (ev2 (S.A i) (S.B i) (p.1 i) ^ J) := by
            rw [← hi]
            exact z.2
          rw [LinearMap.mem_ker.1 hz, map_zero]
        rw [e, rk_zero]
        simp
      exact S.negl_rk_ev2_compress_pow Z _ hZ₁ S.A S.B hAZ hBZ p.1 _ hpbox J h0
    refine ⟨_, ?_, S.repairable_glue V Z C₀ hV₁ hZ₁ hAV hBV hAZ hBZ (τ / 8) (τ / 8) (θ J + τ / 8)
      (hRV (τ / 8) (by positivity)) (hRZ (τ / 8) (by positivity)) (hC₀ (τ / 8) (by positivity))
        (τ / 8) (by positivity)⟩
    linarith

theorem torsion_blocks (S : System σ) (hS : S.Admissible) (q : σ.PolySeq)
    (hq : σ.Negl fun i => (rk (ev2 (S.A i) (S.B i) (q.1 i)) : ℝ)) : S.FullyRepairable := by
  obtain ⟨N, hN⟩ := q.2
  exact torsion_of_bideg_le (2 * N) S hS q (hN.mono fun i hi => bideg_le_of_boxLE N _ hi.1) hq

end System

end

end B0038
