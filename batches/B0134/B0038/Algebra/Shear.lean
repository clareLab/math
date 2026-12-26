module

public import B0038.Linear.Eval
public import Mathlib.Algebra.Polynomial.Bivariate

@[expose] public section

namespace B0038

open Polynomial

universe u

noncomputable section

variable {k : Type u} [Field k]

def shear (D : ℕ) : k[X][X] →ₐ[k] k[X][X] :=
  aevalAeval (C X + X ^ D) X

def unshear (D : ℕ) : k[X][X] →ₐ[k] k[X][X] :=
  aevalAeval (C X - X ^ D) X

@[simp] theorem shear_CX (D : ℕ) : shear (k := k) D (C X) = C X + X ^ D :=
  aevalAeval_X _ _

@[simp] theorem shear_X (D : ℕ) : shear (k := k) D X = X :=
  aevalAeval_Y _ _

@[simp] theorem shear_C (D : ℕ) (p : k[X]) : shear (k := k) D (C p) = aeval (C X + X ^ D) p :=
  aevalAeval_C _ _ p

@[simp] theorem unshear_CX (D : ℕ) : unshear (k := k) D (C X) = C X - X ^ D :=
  aevalAeval_X _ _

@[simp] theorem unshear_X (D : ℕ) : unshear (k := k) D X = X :=
  aevalAeval_Y _ _

theorem unshear_comp_shear (D : ℕ) : (unshear (k := k) D).comp (shear D) = AlgHom.id k _ := by
  apply Polynomial.algHom_ext'
  · ext
    simp
  · simp

theorem shear_comp_unshear (D : ℕ) : (shear (k := k) D).comp (unshear D) = AlgHom.id k _ := by
  apply Polynomial.algHom_ext'
  · ext
    simp
  · simp

@[simp] theorem unshear_shear (D : ℕ) (f : k[X][X]) : unshear D (shear D f) = f :=
  AlgHom.congr_fun (unshear_comp_shear D) f

def shearEquiv (D : ℕ) : k[X][X] ≃ₐ[k] k[X][X] :=
  AlgEquiv.ofAlgHom (shear D) (unshear D) (shear_comp_unshear D) (unshear_comp_shear D)

theorem shear_dvd_iff (D : ℕ) (p r : k[X][X]) : shear D p ∣ shear D r ↔ p ∣ r := by
  constructor
  · intro h
    have := map_dvd (unshear D) h
    simpa using this
  · exact map_dvd (shear D)

theorem irreducible_shear (D : ℕ) {p : k[X][X]} (hp : Irreducible p) :
    Irreducible (shear D p) :=
  (MulEquiv.irreducible_iff (shearEquiv (k := k) D).toMulEquiv).2 hp

section Lead

def CoeffDegLE (e : ℕ) (Q : k[X][X]) : Prop := ∀ b, (Q.coeff b).natDegree ≤ e

theorem CoeffDegLE.mono {e e' : ℕ} {Q : k[X][X]} (h : CoeffDegLE e Q) (he : e ≤ e') :
    CoeffDegLE e' Q := fun b => (h b).trans he

theorem CoeffDegLE.mul {e e' : ℕ} {Q Q' : k[X][X]} (h : CoeffDegLE e Q) (h' : CoeffDegLE e' Q') :
    CoeffDegLE (e + e') (Q * Q') :=
  natDegree_coeff_mul_le h h'

theorem CoeffDegLE.add {e : ℕ} {Q Q' : k[X][X]} (h : CoeffDegLE e Q) (h' : CoeffDegLE e Q') :
    CoeffDegLE e (Q + Q') := fun b => by
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (h b) (h' b)

theorem CoeffDegLE.sum {ι : Type*} (s : Finset ι) {e : ℕ} {Q : ι → k[X][X]}
    (h : ∀ i ∈ s, CoeffDegLE e (Q i)) : CoeffDegLE e (∑ i ∈ s, Q i) := fun b => by
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi => h i hi b

theorem CoeffDegLE.C_C (c : k) : CoeffDegLE 0 (C (C c) : k[X][X]) := fun b => by
  rw [coeff_C]
  split_ifs <;> simp

theorem CoeffDegLE.X_pow (n : ℕ) : CoeffDegLE 0 (X ^ n : k[X][X]) := fun b => by
  rw [coeff_X_pow]
  split_ifs <;> simp

theorem CoeffDegLE.pow {e : ℕ} {Q : k[X][X]} (h : CoeffDegLE e Q) (n : ℕ) :
    CoeffDegLE (n * e) (Q ^ n) := by
  induction n with
  | zero => simpa using CoeffDegLE.X_pow 0
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]
    exact ih.mul h

theorem coeffDegLE_shearX (D : ℕ) : CoeffDegLE 1 (C X + X ^ D : k[X][X]) := by
  have h1 : CoeffDegLE 1 (C X : k[X][X]) := fun b => by
    rw [coeff_C]
    split_ifs <;> simp
  exact h1.add ((CoeffDegLE.X_pow D).mono (Nat.zero_le 1))

theorem shear_monomial (D a b : ℕ) (c : k) :
    shear D (monomial b (monomial a c) : k[X][X]) = C (C c) * (C X + X ^ D) ^ a * X ^ b := by
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
  simp [map_mul, map_pow]

theorem monic_shearX (D : ℕ) (hD : 1 ≤ D) : (C X + X ^ D : k[X][X]).Monic := by
  rw [add_comm]
  exact monic_X_pow_add_C _ (by omega)

theorem natDegree_shearX (D : ℕ) : (C X + X ^ D : k[X][X]).natDegree = D := by
  rw [add_comm, natDegree_X_pow_add_C]

theorem shear_monomial_lead (D a b : ℕ) (hD : 1 ≤ D) (c : k) (hc : c ≠ 0) :
    (C (C c) * (C X + X ^ D) ^ a * X ^ b : k[X][X]).natDegree = D * a + b ∧
      (C (C c) * (C X + X ^ D) ^ a * X ^ b : k[X][X]).leadingCoeff = C c := by
  have hm : ((C X + X ^ D) ^ a * X ^ b : k[X][X]).Monic :=
    ((monic_shearX D hD).pow a).mul (monic_X_pow b)
  have hdeg : ((C X + X ^ D) ^ a * X ^ b : k[X][X]).natDegree = D * a + b := by
    rw [(( monic_shearX D hD).pow a).natDegree_mul (monic_X_pow b),
      (monic_shearX D hD).natDegree_pow, natDegree_shearX D, natDegree_X_pow, mul_comm]
  have hcc : (C c : k[X]) ≠ 0 := C_ne_zero.2 hc
  rw [mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [natDegree_C_mul hcc, hdeg]
  · rw [leadingCoeff_mul, leadingCoeff_C, hm.leadingCoeff, mul_one]

theorem shear_lead (D N : ℕ) (hD : N < D) (p : k[X][X]) (hp : BoxLE N p) (hp0 : p ≠ 0)
    (hpc : ∀ c : k, p ≠ C (C c)) :
    ∃ c : k, c ≠ 0 ∧ (C (C c) * shear D p).Monic ∧ 1 ≤ (shear D p).natDegree ∧
      (shear D p).natDegree ≤ D * N + N ∧ ∀ b, ((shear D p).coeff b).natDegree ≤ N := by
  classical
  have hD1 : 1 ≤ D := by omega
  set R := Finset.range (N + 1) ×ˢ Finset.range (N + 1) with hR
  let cf : ℕ × ℕ → k := fun ab => (p.coeff ab.2).coeff ab.1
  let T : ℕ × ℕ → k[X][X] := fun ab => C (C (cf ab)) * (C X + X ^ D) ^ ab.1 * X ^ ab.2
  have hexp : shear D p = ∑ ab ∈ R, T ab := by
    have e1 : p = ∑ b ∈ Finset.range (N + 1), monomial b (p.coeff b) :=
      p.as_sum_range' _ hp.natDegree_lt
    have e2 : ∀ b, p.coeff b = ∑ a ∈ Finset.range (N + 1), monomial a ((p.coeff b).coeff a) :=
      fun b => (p.coeff b).as_sum_range' _ (hp.coeff_lt b)
    conv_lhs => rw [e1]
    rw [map_sum, hR, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [e2 b, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact shear_monomial D a b _
  set S := R.filter fun ab => cf ab ≠ 0 with hS
  have hzero : ∀ a b, (a, b) ∉ S → (p.coeff b).coeff a = 0 := by
    intro a b hab
    by_cases hb : b ≤ N
    · by_cases ha : a ≤ N
      · by_contra hne
        exact hab (Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩, hne⟩)
      · exact coeff_eq_zero_of_natDegree_lt (by have := hp.2 b; omega)
    · rw [coeff_eq_zero_of_natDegree_lt (p := p) (by have := hp.1; omega), coeff_zero]
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hp0
    ext b a
    rw [hzero a b (by rw [h]; exact Finset.notMem_empty _), coeff_zero, coeff_zero]
  obtain ⟨ab₀, hab₀, hmax⟩ := Finset.exists_max_image S (fun ab => D * ab.1 + ab.2) hSne
  have hab₀' := Finset.mem_filter.1 hab₀
  have hab₀R := Finset.mem_product.1 hab₀'.1
  set d := D * ab₀.1 + ab₀.2 with hd
  have hmax' : ∀ ab ∈ S, D * ab.1 + ab.2 ≤ d := fun ab hab => hmax ab hab
  have hlead := shear_monomial_lead D ab₀.1 ab₀.2 hD1 (cf ab₀) hab₀'.2
  have hinj : ∀ ab ∈ S, ab ≠ ab₀ → D * ab.1 + ab.2 < d := by
    intro ab hab hne
    have hle := hmax' ab hab
    have habR := Finset.mem_product.1 (Finset.mem_filter.1 hab).1
    have h1 : ab.2 < D := by have := Finset.mem_range.1 habR.2; omega
    have h2 : ab₀.2 < D := by have := Finset.mem_range.1 hab₀R.2; omega
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      apply hne
      have e1 : ab.1 = ab₀.1 := by
        rcases lt_trichotomy ab.1 ab₀.1 with hlt | heq | hgt
        · have h3 : D * (ab.1 + 1) ≤ D * ab₀.1 := Nat.mul_le_mul_left D hlt
          rw [mul_add, mul_one] at h3
          omega
        · exact heq
        · have h3 : D * (ab₀.1 + 1) ≤ D * ab.1 := Nat.mul_le_mul_left D hgt
          rw [mul_add, mul_one] at h3
          omega
      have e2 : ab.2 = ab₀.2 := by rw [e1] at h; omega
      exact Prod.ext e1 e2
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hS0 : ∀ a b, (a, b) ∈ S → a = 0 ∧ b = 0 := by
      intro a b hab
      have h1 : D * a + b ≤ d := hmax' (a, b) hab
      constructor
      · by_contra ha
        have h2 : 1 ≤ D * a := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) ha)
        omega
      · omega
    apply hpc ((p.coeff 0).coeff 0)
    ext b a
    by_cases hb : b = 0
    · subst hb
      by_cases ha : a = 0
      · subst ha
        simp
      · rw [coeff_C_zero, coeff_C]
        simp only [ha, ↓reduceIte]
        exact hzero a 0 (fun h => ha (hS0 a 0 h).1)
    · rw [coeff_C]
      simp only [hb, ↓reduceIte, coeff_zero]
      exact hzero a b (fun h => hb (hS0 a b h).2)
  have hrest : (∑ ab ∈ R.erase ab₀, T ab).natDegree ≤ d - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun ab hab => ?_
    have habR := Finset.mem_of_mem_erase hab
    have hne := Finset.ne_of_mem_erase hab
    by_cases hc : cf ab = 0
    · simp [T, hc]
    · have hS' : ab ∈ S := Finset.mem_filter.2 ⟨habR, hc⟩
      have h1 := hinj ab hS' hne
      rw [(shear_monomial_lead D ab.1 ab.2 hD1 (cf ab) hc).1]
      omega
  have hsplit : shear D p = T ab₀ + ∑ ab ∈ R.erase ab₀, T ab := by
    rw [hexp, Finset.add_sum_erase _ _ hab₀'.1]
  have hdegT : (T ab₀).natDegree = d := hlead.1
  have hlt : (∑ ab ∈ R.erase ab₀, T ab).natDegree < (T ab₀).natDegree := by omega
  have hdeg : (shear D p).natDegree = d := by
    rw [hsplit, natDegree_add_eq_left_of_natDegree_lt hlt, hdegT]
  have hlc : (shear D p).leadingCoeff = C (cf ab₀) := by
    rw [hsplit, leadingCoeff_add_of_degree_lt' (degree_lt_degree hlt)]
    exact hlead.2
  refine ⟨(cf ab₀)⁻¹, inv_ne_zero hab₀'.2, ?_, by omega, ?_, ?_⟩
  · show (C (C (cf ab₀)⁻¹) * shear D p).leadingCoeff = 1
    rw [leadingCoeff_mul, leadingCoeff_C, hlc, ← C_mul, inv_mul_cancel₀ hab₀'.2, C_1]
  · rw [hdeg, hd]
    have h1 := Finset.mem_range.1 hab₀R.1
    have h2 := Finset.mem_range.1 hab₀R.2
    have h3 : D * ab₀.1 ≤ D * N := Nat.mul_le_mul_left _ (by omega)
    omega
  · intro b
    rw [hexp]
    refine CoeffDegLE.sum R (fun ab hab => ?_) b
    have habR := Finset.mem_product.1 hab
    have ha := Finset.mem_range.1 habR.1
    have h := ((CoeffDegLE.C_C (cf ab)).mul ((coeffDegLE_shearX D).pow ab.1)).mul
      (CoeffDegLE.X_pow (k := k) ab.2)
    refine h.mono ?_
    omega

end Lead

theorem irreducible_CX : Irreducible (C X : k[X][X]) := by
  have h : Bivariate.swap (R := k) X = C X := Bivariate.swap_Y
  rw [← h]
  exact (MulEquiv.irreducible_iff (Bivariate.swap (R := k)).toMulEquiv).2 irreducible_X

theorem eq_C_C_mul_of_associated {p q : k[X][X]} (h : Associated q p) :
    ∃ c : k, c ≠ 0 ∧ p = C (C c) * q := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨r, hr, hrv⟩ := Polynomial.isUnit_iff.1 v.isUnit
  obtain ⟨c, hc, hcr⟩ := Polynomial.isUnit_iff.1 hr
  refine ⟨c, hc.ne_zero, ?_⟩
  rw [← hv, ← hrv, ← hcr, mul_comm]

theorem eq_smul_X_of_dvd_X (p : k[X][X]) (hp : Irreducible p) (hdvd : p ∣ C X) :
    ∃ c : k, c ≠ 0 ∧ p = C (C c) * C X := by
  have h := hp.associated_of_dvd irreducible_CX hdvd
  obtain ⟨c, hc, e⟩ := eq_C_C_mul_of_associated h.symm
  exact ⟨c, hc, e⟩

theorem eq_smul_Y_of_dvd_Y (p : k[X][X]) (hp : Irreducible p) (hdvd : p ∣ X) :
    ∃ c : k, c ≠ 0 ∧ p = C (C c) * X := by
  have h := hp.associated_of_dvd irreducible_X hdvd
  obtain ⟨c, hc, e⟩ := eq_C_C_mul_of_associated h.symm
  exact ⟨c, hc, e⟩

def bideg (q : k[X][X]) : ℕ := q.natDegree + (Bivariate.swap q).natDegree

theorem bideg_mul (q q' : k[X][X]) (hq : q ≠ 0) (hq' : q' ≠ 0) :
    bideg (q * q') = bideg q + bideg q' := by
  have hs : Bivariate.swap q ≠ 0 := by simpa using hq
  have hs' : Bivariate.swap q' ≠ 0 := by simpa using hq'
  unfold bideg
  rw [natDegree_mul hq hq', map_mul, natDegree_mul hs hs']
  ring

theorem natDegree_swap_le {q : k[X][X]} {N : ℕ} (h : ∀ b, (q.coeff b).natDegree ≤ N) :
    (Bivariate.swap q).natDegree ≤ N := by
  conv_lhs => rw [q.as_sum_range]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
  rw [Bivariate.swap_monomial]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, add_zero, natDegree_map_eq_of_injective (C_injective)]
  exact h b

theorem bideg_le_of_boxLE (N : ℕ) (q : k[X][X]) (hq : BoxLE N q) : bideg q ≤ 2 * N := by
  have := natDegree_swap_le hq.2
  unfold bideg
  have := hq.1
  omega

theorem bideg_pos_of_irreducible (p : k[X][X]) (hp : Irreducible p) : 1 ≤ bideg p := by
  by_contra h
  have h0 : bideg p = 0 := by omega
  unfold bideg at h0
  have h1 : p.natDegree = 0 := by omega
  have h2 : (Bivariate.swap p).natDegree = 0 := by omega
  rw [natDegree_eq_zero] at h1
  obtain ⟨p₀, rfl⟩ := h1
  rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective, natDegree_eq_zero] at h2
  obtain ⟨c, rfl⟩ := h2
  apply hp.not_isUnit
  have hc : c ≠ 0 := by
    rintro rfl
    exact hp.ne_zero (by simp)
  exact isUnit_C.2 (isUnit_C.2 (isUnit_iff_ne_zero.2 hc))

theorem bideg_eq_zero_iff (q : k[X][X]) (hq : q ≠ 0) :
    bideg q = 0 ↔ ∃ c : k, c ≠ 0 ∧ q = C (C c) := by
  constructor
  · intro h0
    unfold bideg at h0
    have h1 : q.natDegree = 0 := by omega
    have h2 : (Bivariate.swap q).natDegree = 0 := by omega
    rw [natDegree_eq_zero] at h1
    obtain ⟨p₀, rfl⟩ := h1
    rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective, natDegree_eq_zero] at h2
    obtain ⟨c, rfl⟩ := h2
    refine ⟨c, ?_, rfl⟩
    rintro rfl
    exact hq (by simp)
  · rintro ⟨c, _, rfl⟩
    simp [bideg, Bivariate.swap_C_C]

end

end B0038
