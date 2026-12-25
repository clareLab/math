module

public import B0114.Polynomial.Vanishing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace B0114

open MvPolynomial

variable {F : Type*} [Field F]

theorem translate_comp_translate_neg {σ : Type*} (a : σ → F) :
    (translate (-a)).comp (translate a) = AlgHom.id F (MvPolynomial σ F) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  simp [translate_X]

theorem translate_injective {σ : Type*} (a : σ → F) : Function.Injective (translate a) := by
  intro f g h
  have := congrArg (translate (-a)) h
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, translate_comp_translate_neg, AlgHom.id_apply,
    AlgHom.id_apply] at this

theorem degree_cons {m : ℕ} (e : ℕ) (s : Fin m →₀ ℕ) :
    (Finsupp.cons e s).degree = e + s.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.cons_zero]
  simp [Finsupp.cons_succ]

theorem mapAlgHom_eq {m : ℕ} (T : MvPolynomial (Fin m) F →ₐ[F] MvPolynomial (Fin m) F)
    (p : Polynomial (MvPolynomial (Fin m) F)) :
    Polynomial.mapAlgHom T p = Polynomial.map T.toRingHom p := rfl

theorem finSuccEquiv_C' {m : ℕ} (r : F) :
    finSuccEquiv F m (C r) = Polynomial.C (C r) := by
  rw [finSuccEquiv_apply, eval₂Hom_C]
  rfl

theorem finSuccEquiv_translate {m : ℕ} (a0 : F) (a' : Fin m → F)
    (f : MvPolynomial (Fin (m + 1)) F) :
    finSuccEquiv F m (translate (Fin.cons a0 a') f) =
      Polynomial.aeval (Polynomial.X + Polynomial.C (C a0))
        (Polynomial.mapAlgHom (translate a') (finSuccEquiv F m f)) := by
  have h : (finSuccEquiv F m).toAlgHom.comp (translate (Fin.cons a0 a')) =
      ((Polynomial.aeval (Polynomial.X + Polynomial.C (C a0))).restrictScalars F).comp
        ((Polynomial.mapAlgHom (translate a')).comp (finSuccEquiv F m).toAlgHom) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [translate_X, finSuccEquiv_X_zero, finSuccEquiv_C']
    · simp [translate_X, finSuccEquiv_X_succ, finSuccEquiv_C']
  exact AlgHom.congr_fun h f

noncomputable def coeffPoly {m : ℕ} (Q : Polynomial (MvPolynomial (Fin m) F))
    (i0 : Fin m →₀ ℕ) : Polynomial F :=
  Q.sum fun j c => Polynomial.monomial j (c.coeff i0)

theorem coeffPoly_coeff {m : ℕ} (Q : Polynomial (MvPolynomial (Fin m) F)) (i0 : Fin m →₀ ℕ)
    (j : ℕ) : (coeffPoly Q i0).coeff j = (Q.coeff j).coeff i0 := by
  rw [coeffPoly, Polynomial.sum_def, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · simp [Polynomial.coeff_monomial]
  · intro x _ hx
    simp [Polynomial.coeff_monomial, hx]
  · intro hj
    simp [Polynomial.notMem_support_iff.mp hj]

theorem coeff_aeval_coeffPoly {m : ℕ} (Q : Polynomial (MvPolynomial (Fin m) F))
    (i0 : Fin m →₀ ℕ) (a0 : F) (e : ℕ) :
    ((Polynomial.aeval (Polynomial.X + Polynomial.C (C a0)) Q).coeff e).coeff i0 =
      (Polynomial.aeval (Polynomial.X + Polynomial.C a0) (coeffPoly Q i0)).coeff e := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : coeffPoly (p + q) i0 = coeffPoly p i0 + coeffPoly q i0 := by
      unfold coeffPoly
      exact Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)
    rw [map_add, Polynomial.coeff_add, hadd, map_add, Polynomial.coeff_add, ← hp, ← hq]
    simp
  | monomial j c =>
    have hmono : coeffPoly (Polynomial.monomial j c) i0 = Polynomial.monomial j (c.coeff i0) := by
      unfold coeffPoly
      exact Polynomial.sum_monomial_index _ _ (by simp)
    rw [hmono, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    simp only [Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
    rw [← map_pow, ← map_natCast (C : F →+* MvPolynomial (Fin m) F), ← map_mul,
      mul_comm c, MvPolynomial.coeff_C_mul]
    exact mul_comm _ _

theorem sum_rootMultiplicity_le [Fintype F] (g : Polynomial F) :
    ∑ a, g.rootMultiplicity a ≤ g.natDegree := by
  classical
  calc ∑ a, g.rootMultiplicity a = ∑ a, g.roots.count a :=
        Finset.sum_congr rfl fun a _ => (Polynomial.count_roots g).symm
    _ = ∑ a ∈ g.roots.toFinset, g.roots.count a :=
        (Finset.sum_subset (Finset.subset_univ _) fun a _ ha =>
          Multiset.count_eq_zero.mpr (by simpa using ha)).symm
    _ = Multiset.card g.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ g.natDegree := Polynomial.card_roots' g

theorem coeff_rootMultiplicity_ne_zero (g : Polynomial F) (hg : g ≠ 0) (a0 : F) :
    (Polynomial.aeval (Polynomial.X + Polynomial.C a0) g).coeff (g.rootMultiplicity a0) ≠ 0 := by
  rw [← Polynomial.comp_eq_aeval, Polynomial.rootMultiplicity_eq_natTrailingDegree]
  change (g.comp (Polynomial.X + Polynomial.C a0)).trailingCoeff ≠ 0
  rw [Ne, Polynomial.trailingCoeff_eq_zero]
  intro h0
  apply hg
  have : (g.comp (Polynomial.X + Polynomial.C a0)).comp (Polynomial.X - Polynomial.C a0) = g := by
    rw [Polynomial.comp_assoc]
    simp
  rw [← this, h0, Polynomial.zero_comp]

theorem sum_vanishing_le [Fintype F] {m : ℕ} (f : MvPolynomial (Fin m) F) (hf : f ≠ 0)
    (c : (Fin m → F) → ℕ) (hc : ∀ a, VanishesTo (translate a f) (c a)) :
    Fintype.card F * ∑ a, c a ≤ f.totalDegree * Fintype.card F ^ m := by
  classical
  induction m with
  | zero =>
    have hz : ∀ a, c a = 0 := by
      intro a
      have htr : translate a f = f := by
        have : translate a = AlgHom.id F (MvPolynomial (Fin 0) F) :=
          MvPolynomial.algHom_ext fun i => i.elim0
        rw [this, AlgHom.id_apply]
      obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hf
      have := hc a s (by rw [htr]; exact MvPolynomial.mem_support_iff.mpr hs)
      rw [Finsupp.degree_eq_sum, Finset.univ_eq_empty, Finset.sum_empty] at this
      omega
    simp [hz]
  | succ m ih =>
    set q := Fintype.card F
    set p := finSuccEquiv F m f
    set t := p.natDegree
    have hp : p ≠ 0 := fun h => hf ((finSuccEquiv F m).injective (h.trans (map_zero _).symm))
    have hlc : p.coeff t ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    have hdeg := totalDegree_coeff_finSuccEquiv_add_le f t hlc
    have hT : ∀ a' : Fin m → F, (translate a' (p.coeff t)).support.Nonempty := by
      intro a'
      have hne : translate a' (p.coeff t) ≠ 0 := fun h0 =>
        hlc (translate_injective a' (h0.trans (map_zero _).symm))
      obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hne
      exact ⟨s, MvPolynomial.mem_support_iff.mpr hs⟩
    choose i0 hi0 hmin using fun a' =>
      Finset.exists_min_image _ (fun s : Fin m →₀ ℕ => s.degree) (hT a')
    let μ : (Fin m → F) → ℕ := fun a' => (i0 a').degree
    have hμ : ∀ a', VanishesTo (translate a' (p.coeff t)) (μ a') := fun a' s hs =>
      hmin a' s hs
    have hIH := ih (p.coeff t) hlc μ hμ
    let g : (Fin m → F) → Polynomial F := fun a' =>
      coeffPoly (Polynomial.mapAlgHom (translate a') p) (i0 a')
    have hgcoeff : ∀ a' j, (g a').coeff j = (translate a' (p.coeff j)).coeff (i0 a') := by
      intro a' j
      rw [coeffPoly_coeff, mapAlgHom_eq, Polynomial.coeff_map]
      rfl
    have hgne : ∀ a', g a' ≠ 0 := by
      intro a' h0
      have := hgcoeff a' t
      rw [h0, Polynomial.coeff_zero] at this
      exact (MvPolynomial.mem_support_iff.mp (hi0 a')) this.symm
    have hgdeg : ∀ a', (g a').natDegree ≤ t := by
      intro a'
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hgcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt hN, map_zero]
      simp
    have hpoint : ∀ a0 a', c (Fin.cons a0 a') ≤ μ a' + (g a').rootMultiplicity a0 := by
      intro a0 a'
      have hcoeff : (translate (Fin.cons a0 a') f).coeff
          (Finsupp.cons ((g a').rootMultiplicity a0) (i0 a')) ≠ 0 := by
        rw [← finSuccEquiv_coeff_coeff, finSuccEquiv_translate, coeff_aeval_coeffPoly]
        exact coeff_rootMultiplicity_ne_zero _ (hgne a') a0
      have := hc (Fin.cons a0 a') _ (MvPolynomial.mem_support_iff.mpr hcoeff)
      rw [degree_cons] at this
      change c (Fin.cons a0 a') ≤ (i0 a').degree + _
      omega
    have hsplit : ∑ a : Fin (m + 1) → F, c a = ∑ a' : Fin m → F, ∑ a0 : F, c (Fin.cons a0 a') := by
      rw [← (Fin.consEquiv fun _ : Fin (m + 1) => F).sum_comp, Fintype.sum_prod_type,
        Finset.sum_comm]
      rfl
    have hsum : ∑ a : Fin (m + 1) → F, c a ≤ q * ∑ a', μ a' + q ^ m * t := by
      rw [hsplit]
      calc ∑ a' : Fin m → F, ∑ a0 : F, c (Fin.cons a0 a') ≤
            ∑ a' : Fin m → F, (q * μ a' + t) := by
            refine Finset.sum_le_sum fun a' _ => ?_
            calc ∑ a0 : F, c (Fin.cons a0 a') ≤ ∑ a0 : F, (μ a' + (g a').rootMultiplicity a0) :=
                  Finset.sum_le_sum fun a0 _ => hpoint a0 a'
              _ = q * μ a' + ∑ a0 : F, (g a').rootMultiplicity a0 := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
              _ ≤ q * μ a' + t :=
                  Nat.add_le_add_left ((sum_rootMultiplicity_le _).trans (hgdeg a')) _
        _ = q * ∑ a', μ a' + q ^ m * t := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
    calc q * ∑ a, c a ≤ q * (q * ∑ a', μ a' + q ^ m * t) := Nat.mul_le_mul_left _ hsum
      _ = q * (q * ∑ a', μ a') + q ^ (m + 1) * t := by ring
      _ ≤ q * ((p.coeff t).totalDegree * q ^ m) + q ^ (m + 1) * t :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hIH) _
      _ = ((p.coeff t).totalDegree + t) * q ^ (m + 1) := by ring
      _ ≤ f.totalDegree * q ^ (m + 1) := Nat.mul_le_mul_right _ hdeg

end B0114
