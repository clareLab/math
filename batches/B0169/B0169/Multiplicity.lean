module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section

namespace B0169

open MvPolynomial Finset

variable {E : Type*} [Field E] {σ : Type*}

noncomputable def mvTaylor (a : σ → E) : MvPolynomial σ E →ₐ[E] MvPolynomial σ E :=
  aeval fun i => X i + C (a i)

theorem mvTaylor_X (a : σ → E) (i : σ) : mvTaylor a (X i) = X i + C (a i) := by
  simp [mvTaylor]

theorem mvTaylor_C (a : σ → E) (e : E) : mvTaylor a (C e) = C e := by
  simp [mvTaylor]

theorem mvTaylor_neg_mvTaylor (a : σ → E) (f : MvPolynomial σ E) :
    mvTaylor (-a) (mvTaylor a f) = f := by
  have h : (mvTaylor (-a)).comp (mvTaylor a) = AlgHom.id E _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [mvTaylor_X]
  exact congrArg (fun φ : MvPolynomial σ E →ₐ[E] MvPolynomial σ E => φ f) h

theorem mvTaylor_injective (a : σ → E) : Function.Injective (mvTaylor a) :=
  Function.LeftInverse.injective (mvTaylor_neg_mvTaylor a)

theorem mvTaylor_ne_zero {a : σ → E} {f : MvPolynomial σ E} (hf : f ≠ 0) :
    mvTaylor a f ≠ 0 := by
  intro h
  apply hf
  rw [← mvTaylor_neg_mvTaylor a f, h, map_zero]

noncomputable def multiplicityAt (f : MvPolynomial σ E) (a : σ → E) : ℕ :=
  sInf ((fun m : σ →₀ ℕ => m.sum fun _ e => e) '' ((mvTaylor a f).support : Set (σ →₀ ℕ)))

theorem multiplicityAt_le {f : MvPolynomial σ E} {a : σ → E} {m : σ →₀ ℕ}
    (hm : m ∈ (mvTaylor a f).support) : multiplicityAt f a ≤ m.sum fun _ e => e :=
  Nat.sInf_le ⟨m, hm, rfl⟩

theorem exists_mem_support_multiplicityAt {f : MvPolynomial σ E} (hf : f ≠ 0) (a : σ → E) :
    ∃ m ∈ (mvTaylor a f).support, (m.sum fun _ e => e) = multiplicityAt f a := by
  have hs : (mvTaylor a f).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
    exact mvTaylor_ne_zero hf
  obtain ⟨m, hm⟩ := hs
  have hne : ((fun m : σ →₀ ℕ => m.sum fun _ e => e) ''
      ((mvTaylor a f).support : Set (σ →₀ ℕ))).Nonempty := ⟨_, m, hm, rfl⟩
  obtain ⟨m', hm', e⟩ := Nat.sInf_mem hne
  exact ⟨m', hm', e⟩

theorem finSuccEquiv_mvTaylor_cons {n : ℕ} (c : E) (b : Fin n → E)
    (f : MvPolynomial (Fin (n + 1)) E) :
    finSuccEquiv E n (mvTaylor (Fin.cons c b) f) =
      ((finSuccEquiv E n f).map (mvTaylor b).toRingHom).comp
        (Polynomial.X + Polynomial.C (C c)) := by
  let φ : MvPolynomial (Fin (n + 1)) E →+* Polynomial (MvPolynomial (Fin n) E) :=
    (finSuccEquiv E n).toRingHom.comp (mvTaylor (Fin.cons c b)).toRingHom
  let ψ : MvPolynomial (Fin (n + 1)) E →+* Polynomial (MvPolynomial (Fin n) E) :=
    (Polynomial.compRingHom (Polynomial.X + Polynomial.C (C c))).comp
      ((Polynomial.mapRingHom (mvTaylor b).toRingHom).comp (finSuccEquiv E n).toRingHom)
  have h : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro e
      simp [φ, ψ, finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [φ, ψ, mvTaylor_X, finSuccEquiv_apply]
      · simp [φ, ψ, mvTaylor_X, finSuccEquiv_apply]
  exact RingHom.congr_fun h f

theorem coeff_coeff_comp_X_add_C {n : ℕ} (α : Fin n →₀ ℕ) (P : Polynomial (MvPolynomial (Fin n) E))
    (c : E) (r : ℕ) :
    ((P.comp (Polynomial.X + Polynomial.C (C c))).coeff r).coeff α =
      ((∑ j ∈ range (P.natDegree + 1), Polynomial.C ((P.coeff j).coeff α) * Polynomial.X ^ j).comp
        (Polynomial.X + Polynomial.C c)).coeff r := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_pow_comp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_C_pow, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_pow, ← map_natCast (C : E →+* MvPolynomial (Fin n) E), ← map_mul, mul_comm,
    MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]

theorem sum_rootMultiplicity_le [Fintype E] (g : Polynomial E) :
    ∑ c : E, g.rootMultiplicity c ≤ g.natDegree := by
  classical
  calc ∑ c : E, g.rootMultiplicity c = ∑ c : E, g.roots.count c := by
        simp only [Polynomial.count_roots]
    _ = Multiset.card g.roots := Multiset.sum_count_eq_card fun a _ => Finset.mem_univ a
    _ ≤ g.natDegree := Polynomial.card_roots' g

theorem degree_cons {n : ℕ} (r : ℕ) (α : Fin n →₀ ℕ) :
    ((Finsupp.cons r α).sum fun _ e => e) = r + α.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.sum_fintype _ _ fun _ => rfl,
    Fin.sum_univ_succ]
  simp

theorem multiplicityAt_cons_le {n : ℕ} {f : MvPolynomial (Fin (n + 1)) E} (b : Fin n → E)
    (α : Fin n →₀ ℕ) (c : E) (g : Polynomial E)
    (hg : g = ∑ j ∈ range (((finSuccEquiv E n f).map (mvTaylor b).toRingHom).natDegree + 1),
      Polynomial.C ((((finSuccEquiv E n f).map (mvTaylor b).toRingHom).coeff j).coeff α) *
        Polynomial.X ^ j)
    (hg0 : g ≠ 0) :
    multiplicityAt f (Fin.cons c b) ≤ (α.sum fun _ e => e) + g.rootMultiplicity c := by
  set r := g.rootMultiplicity c
  have hcomp : g.comp (Polynomial.X + Polynomial.C c) ≠ 0 := by
    intro h
    apply hg0
    have := congrArg (fun q => q.comp (Polynomial.X - Polynomial.C c)) h
    simpa [Polynomial.comp_assoc] using this
  have hr : (g.comp (Polynomial.X + Polynomial.C c)).coeff r ≠ 0 := by
    rw [show r = (g.comp (Polynomial.X + Polynomial.C c)).natTrailingDegree from
      Polynomial.rootMultiplicity_eq_natTrailingDegree]
    exact mt Polynomial.trailingCoeff_eq_zero.1 hcomp
  have hm : Finsupp.cons r α ∈ (mvTaylor (Fin.cons c b) f).support := by
    rw [MvPolynomial.mem_support_iff, ← finSuccEquiv_coeff_coeff, finSuccEquiv_mvTaylor_cons,
      coeff_coeff_comp_X_add_C, ← hg]
    exact hr
  calc multiplicityAt f (Fin.cons c b) ≤ (Finsupp.cons r α).sum fun _ e => e :=
        multiplicityAt_le hm
    _ = (α.sum fun _ e => e) + r := by rw [degree_cons, add_comm]

theorem card_mul_sum_multiplicityAt_le [Fintype E] : ∀ (n : ℕ) (f : MvPolynomial (Fin n) E),
    f ≠ 0 → Fintype.card E * ∑ a : Fin n → E, multiplicityAt f a ≤
      f.totalDegree * Fintype.card E ^ n
  | 0, f, hf => by
    have h0 : ∀ a : Fin 0 → E, multiplicityAt f a = 0 := by
      intro a
      obtain ⟨m, hm, e⟩ := exists_mem_support_multiplicityAt hf a
      rw [← e, Subsingleton.elim m 0]
      simp
    simp [h0]
  | n + 1, f, hf => by
    set F := finSuccEquiv E n f
    have hF : F ≠ 0 := by
      intro h
      apply hf
      exact (finSuccEquiv E n).injective (h.trans (map_zero _).symm)
    set t := F.natDegree
    have hft : F.coeff t ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hF
    have hdeg : (F.coeff t).totalDegree + t ≤ f.totalDegree :=
      totalDegree_coeff_finSuccEquiv_add_le f t hft
    have IH := card_mul_sum_multiplicityAt_le n (F.coeff t) hft
    set q := Fintype.card E
    have key : ∀ b : Fin n → E,
        ∑ c : E, multiplicityAt f (Fin.cons c b) ≤ q * multiplicityAt (F.coeff t) b + t := by
      intro b
      obtain ⟨α, hα, hαd⟩ := exists_mem_support_multiplicityAt hft b
      set P := F.map (mvTaylor b).toRingHom
      have hP : P.natDegree = t :=
        Polynomial.natDegree_map_eq_of_injective (mvTaylor_injective b) F
      set g : Polynomial E := ∑ j ∈ range (P.natDegree + 1),
        Polynomial.C ((P.coeff j).coeff α) * Polynomial.X ^ j
      have hgt : g.coeff t = (mvTaylor b (F.coeff t)).coeff α := by
        simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single t]
        · simp [P, Polynomial.coeff_map]
        · intro j _ hj
          simp [Ne.symm hj]
        · intro h
          rw [hP] at h
          exact absurd (Finset.self_mem_range_succ t) h
      have hg0 : g ≠ 0 := by
        intro h
        rw [h, Polynomial.coeff_zero] at hgt
        exact (MvPolynomial.mem_support_iff.1 hα) hgt.symm
      have hgd : g.natDegree ≤ t := by
        rw [← hP]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
        refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
        exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hc : ∀ c : E, multiplicityAt f (Fin.cons c b) ≤
          multiplicityAt (F.coeff t) b + g.rootMultiplicity c := by
        intro c
        rw [← hαd]
        exact multiplicityAt_cons_le b α c g rfl hg0
      calc ∑ c : E, multiplicityAt f (Fin.cons c b)
          ≤ ∑ c : E, (multiplicityAt (F.coeff t) b + g.rootMultiplicity c) :=
            Finset.sum_le_sum fun c _ => hc c
        _ = q * multiplicityAt (F.coeff t) b + ∑ c : E, g.rootMultiplicity c := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ q * multiplicityAt (F.coeff t) b + t := by
            have := sum_rootMultiplicity_le g
            omega
    have hsplit : ∑ a : Fin (n + 1) → E, multiplicityAt f a =
        ∑ b : Fin n → E, ∑ c : E, multiplicityAt f (Fin.cons c b) := by
      have hbij : Function.Bijective
          (fun p : E × (Fin n → E) => (Fin.cons p.1 p.2 : Fin (n + 1) → E)) := by
        refine Function.bijective_iff_has_inverse.2 ⟨fun a => (a 0, Fin.tail a), fun p => ?_,
          fun a => ?_⟩
        · simp
        · simp
      calc ∑ a : Fin (n + 1) → E, multiplicityAt f a
          = ∑ p : E × (Fin n → E), multiplicityAt f (Fin.cons p.1 p.2) :=
            (Fintype.sum_bijective _ hbij _ _ fun _ => rfl).symm
        _ = ∑ b : Fin n → E, ∑ c : E, multiplicityAt f (Fin.cons c b) :=
            Fintype.sum_prod_type_right' (fun c b => multiplicityAt f (Fin.cons c b))
    have hsum : ∑ b : Fin n → E, ∑ c : E, multiplicityAt f (Fin.cons c b) ≤
        q * ∑ b : Fin n → E, multiplicityAt (F.coeff t) b + q ^ n * t := by
      calc ∑ b : Fin n → E, ∑ c : E, multiplicityAt f (Fin.cons c b)
          ≤ ∑ b : Fin n → E, (q * multiplicityAt (F.coeff t) b + t) :=
            Finset.sum_le_sum fun b _ => key b
        _ = q * ∑ b : Fin n → E, multiplicityAt (F.coeff t) b + q ^ n * t := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
    rw [hsplit]
    calc q * ∑ b : Fin n → E, ∑ c : E, multiplicityAt f (Fin.cons c b)
        ≤ q * (q * ∑ b : Fin n → E, multiplicityAt (F.coeff t) b + q ^ n * t) :=
          Nat.mul_le_mul_left _ hsum
      _ ≤ q * ((F.coeff t).totalDegree * q ^ n + q ^ n * t) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right IH _)
      _ = ((F.coeff t).totalDegree + t) * q ^ (n + 1) := by ring
      _ ≤ f.totalDegree * q ^ (n + 1) := Nat.mul_le_mul_right _ hdeg

end B0169
