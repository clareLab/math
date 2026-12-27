-- Changed for B0159: ported to Lean v4.36.0 and Mathlib fc4f59e5.
module

public import SelbergOrthogonality.Artin.Split

@[expose] public section

noncomputable section

open NumberField

namespace Selberg.Artin

def gen (I : Ideal O) : O := Submodule.IsPrincipal.generator I

lemma span_gen (I : Ideal O) : Ideal.span {gen I} = I := Ideal.span_singleton_generator I

def ψI (I : Ideal O) : ℂ := ψ (gen I)

lemma ψ_of_associated {a b : O} (h : Associated a b) : ψ a = ψ b := by
  obtain ⟨u, rfl⟩ := h
  rw [mul_comm, ψ_unit_mul]

lemma ψI_span (a : O) : ψI (Ideal.span {a}) = ψ a :=
  ψ_of_associated (Ideal.span_singleton_eq_span_singleton.mp (span_gen _))

lemma ψI_mul (I J : Ideal O) : ψI (I * J) = ψI I * ψI J := by
  rw [← span_gen I, ← span_gen J, Ideal.span_singleton_mul_span_singleton, ψI_span, ψI_span,
    ψI_span, ψ_mul]

lemma ψI_top : ψI ⊤ = 1 := by
  rw [← Ideal.span_singleton_one, ψI_span, ψ_one]

lemma absNorm_eq_nf (I : Ideal O) : (Ideal.absNorm I : ℤ) = nf (gen I) := by
  conv_lhs => rw [← span_gen I]
  rw [absNorm_span, natAbs_nf]

def idealsOfNorm (n : ℕ) : Finset (Ideal O) := (Ideal.finite_setOfPred_absNorm_eq n).toFinset

lemma mem_idealsOfNorm {n : ℕ} {I : Ideal O} : I ∈ idealsOfNorm n ↔ Ideal.absNorm I = n := by
  simp [idealsOfNorm]

def bcoef (n : ℕ) : ℂ := ∑ I ∈ idealsOfNorm n, ψI I

lemma absNorm_natSpan (m : ℕ) : Ideal.absNorm (Ideal.span {(m : O)}) = m ^ 2 := by
  rw [absNorm_span, show (m : O) = ((m : ℤ) : O) by simp, nf_intCast]
  rw [Int.natAbs_pow, Int.natAbs_natCast]

lemma sup_eq_top_of_coprime {I : Ideal O} {m : ℕ} (h : Nat.Coprime m (Ideal.absNorm I)) :
    Ideal.span {(m : O)} ⊔ I = ⊤ := by
  by_contra hne
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
  have h1 : Ideal.absNorm P ∣ m ^ 2 := by
    rw [← absNorm_natSpan]; exact Ideal.absNorm_dvd_absNorm_of_le (le_trans le_sup_left hle)
  have h2 : Ideal.absNorm P ∣ Ideal.absNorm I :=
    Ideal.absNorm_dvd_absNorm_of_le (le_trans le_sup_right hle)
  have h3 : Nat.Coprime (m ^ 2) (Ideal.absNorm I) := Nat.Coprime.pow_left 2 h
  have h4 : Ideal.absNorm P = 1 := Nat.eq_one_of_dvd_coprimes h3 h1 h2
  rw [Ideal.absNorm_eq_one_iff] at h4
  exact hP.ne_top h4

lemma natSpan_le {I : Ideal O} : Ideal.span {((Ideal.absNorm I : ℕ) : O)} ≤ I := by
  rw [Ideal.span_le, Set.singleton_subset_iff]; exact Ideal.absNorm_mem I

lemma mul_sup_left {I J : Ideal O} (h : Nat.Coprime (Ideal.absNorm I) (Ideal.absNorm J)) :
    I * J ⊔ Ideal.span {((Ideal.absNorm I : ℕ) : O)} = I := by
  rw [sup_comm, mul_comm, Ideal.sup_mul_eq_of_coprime_left (sup_eq_top_of_coprime h)]
  exact sup_eq_right.mpr natSpan_le

lemma natSpan_sup_natSpan {m n : ℕ} (h : Nat.Coprime m n) :
    Ideal.span {(m : O)} ⊔ Ideal.span {(n : O)} = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
  have : (1 : O) = ((u : ℤ) : O) * (m : O) + ((v : ℤ) : O) * (n : O) := by
    have := congrArg (Int.cast : ℤ → O) huv
    push_cast at this; rw [← this]
  rw [this]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))

lemma split_ideal {K : Ideal O} {m n : ℕ} (h : Nat.Coprime m n) (hK : Ideal.absNorm K = m * n) :
    (K ⊔ Ideal.span {(m : O)}) * (K ⊔ Ideal.span {(n : O)}) = K ∧
      Ideal.absNorm (K ⊔ Ideal.span {(m : O)}) = m ∧ Ideal.absNorm (K ⊔ Ideal.span {(n : O)}) = n := by
  have hmn : Ideal.span {((m * n : ℕ) : O)} ≤ K := hK ▸ natSpan_le
  have hprod : (K ⊔ Ideal.span {(m : O)}) * (K ⊔ Ideal.span {(n : O)}) = K := by
    apply le_antisymm
    · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      refine sup_le (sup_le Ideal.mul_le_right (Ideal.mul_le_inf.trans inf_le_left))
        (sup_le (Ideal.mul_le_inf.trans inf_le_right) ?_)
      rw [Ideal.span_singleton_mul_span_singleton]
      exact le_trans (le_of_eq (by push_cast; rfl)) hmn
    · calc K = K * ⊤ := (Ideal.mul_top K).symm
        _ = K * (Ideal.span {(m : O)} ⊔ Ideal.span {(n : O)}) := by rw [natSpan_sup_natSpan h]
        _ = K * Ideal.span {(m : O)} ⊔ K * Ideal.span {(n : O)} := Ideal.mul_sup _ _ _
        _ ≤ _ := sup_le
            (by rw [mul_comm]; exact Ideal.mul_mono le_sup_right le_sup_left)
            (Ideal.mul_mono le_sup_left le_sup_right)
  have hnorm := congrArg Ideal.absNorm hprod
  rw [map_mul, hK] at hnorm
  have hm1 : Ideal.absNorm (K ⊔ Ideal.span {(m : O)}) ∣ m := by
    have a1 : Ideal.absNorm (K ⊔ Ideal.span {(m : O)}) ∣ m ^ 2 := by
      rw [← absNorm_natSpan]; exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
    have a2 : Ideal.absNorm (K ⊔ Ideal.span {(m : O)}) ∣ m * n := by
      rw [← hK]; exact Ideal.absNorm_dvd_absNorm_of_le le_sup_left
    have := Nat.dvd_gcd a1 a2
    rwa [pow_two, Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one h, mul_one] at this
  have hn1 : Ideal.absNorm (K ⊔ Ideal.span {(n : O)}) ∣ n := by
    have a1 : Ideal.absNorm (K ⊔ Ideal.span {(n : O)}) ∣ n ^ 2 := by
      rw [← absNorm_natSpan]; exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
    have a2 : Ideal.absNorm (K ⊔ Ideal.span {(n : O)}) ∣ m * n := by
      rw [← hK]; exact Ideal.absNorm_dvd_absNorm_of_le le_sup_left
    have := Nat.dvd_gcd a1 a2
    rwa [mul_comm m n, pow_two, Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one h.symm, mul_one] at this
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    have hn : n = 1 := by simpa using h
    subst hn
    simp at hK ⊢
    subst hK
    simp
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0
    have hm : m = 1 := by simpa using h
    subst hm
    simp at hK ⊢
    subst hK
    simp
  have hA := Nat.le_of_dvd hm0 hm1
  have hB := Nat.le_of_dvd hn0 hn1
  refine ⟨hprod, ?_, ?_⟩
  · by_contra hne
    have := Nat.mul_lt_mul_of_lt_of_le (lt_of_le_of_ne hA hne) hB hn0
    omega
  · by_contra hne
    have := Nat.mul_lt_mul_of_le_of_lt hA (lt_of_le_of_ne hB hne) hm0
    omega

lemma bcoef_mul {m n : ℕ} (h : Nat.Coprime m n) : bcoef (m * n) = bcoef m * bcoef n := by
  have hinj : Set.InjOn (fun x : Ideal O × Ideal O => x.1 * x.2)
      ↑(idealsOfNorm m ×ˢ idealsOfNorm n) := by
    rintro ⟨I, J⟩ hIJ ⟨I', J'⟩ hIJ' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_idealsOfNorm] at hIJ hIJ'
    simp only at heq
    have e1 := mul_sup_left (I := I) (J := J) (by rw [hIJ.1, hIJ.2]; exact h)
    have e2 := mul_sup_left (I := I') (J := J') (by rw [hIJ'.1, hIJ'.2]; exact h)
    have e3 := mul_sup_left (I := J) (J := I) (by rw [hIJ.1, hIJ.2]; exact h.symm)
    have e4 := mul_sup_left (I := J') (J := I') (by rw [hIJ'.1, hIJ'.2]; exact h.symm)
    rw [hIJ.1] at e1; rw [hIJ'.1] at e2; rw [hIJ.2] at e3; rw [hIJ'.2] at e4
    rw [mul_comm] at e3 e4
    refine Prod.ext ?_ ?_
    · rw [← e1, ← e2, heq]
    · rw [← e3, ← e4, heq]
  have himg : (idealsOfNorm m ×ˢ idealsOfNorm n).image (fun x => x.1 * x.2) =
      idealsOfNorm (m * n) := by
    ext K
    simp only [Finset.mem_image, Finset.mem_product, mem_idealsOfNorm, Prod.exists]
    constructor
    · rintro ⟨I, J, ⟨hI, hJ⟩, rfl⟩; rw [map_mul, hI, hJ]
    · intro hK
      obtain ⟨h1, h2, h3⟩ := split_ideal h hK
      exact ⟨_, _, ⟨h2, h3⟩, h1⟩
  rw [bcoef, ← himg, Finset.sum_image hinj, Finset.sum_product, bcoef, bcoef, Finset.sum_mul_sum]
  simp only [ψI_mul]

lemma nf_pow (a : O) (n : ℕ) : nf (a ^ n) = nf a ^ n := by
  induction n with
  | zero => simp only [pow_zero, show (1 : O) = ((1 : ℤ) : O) by simp, nf_intCast]; norm_num
  | succ n ih => rw [pow_succ, nf_mul, ih, pow_succ]

lemma nf_of_associated {a b : O} (h : Associated a b) : nf a = nf b := by
  obtain ⟨u, rfl⟩ := h
  rw [nf_mul, (isUnit_iff_nf _).mp u.isUnit, mul_one]

lemma gen_dvd {I : Ideal O} {n : ℕ} (h : Ideal.absNorm I = n) : gen I ∣ (n : O) := by
  refine ⟨σ (gen I), ?_⟩
  rw [mul_σ, ← absNorm_eq_nf, h]; simp

lemma nf_gen {I : Ideal O} {n : ℕ} (h : Ideal.absNorm I = n) : nf (gen I) = n := by
  rw [← absNorm_eq_nf, h]

lemma eq_span_of_associated {I : Ideal O} {a : O} (h : Associated (gen I) a) :
    I = Ideal.span {a} := by
  rw [← span_gen I]; exact Ideal.span_singleton_eq_span_singleton.mpr h

lemma bcoef_three_pow {k : ℕ} (hk : 1 ≤ k) : bcoef (3 ^ k) = 0 := by
  refine Finset.sum_eq_zero fun I hI => ?_
  rw [mem_idealsOfNorm] at hI
  rw [ψI, ψ_eq_zero, lam_dvd_iff_three_dvd_nf, nf_gen hI]
  exact ⟨3 ^ (k - 1), by push_cast; rw [← pow_succ']; congr 1; omega⟩

lemma ψ_pow (a : O) (n : ℕ) : ψ (a ^ n) = ψ a ^ n := by
  induction n with
  | zero => simp [ψ_one]
  | succ n ih => rw [pow_succ, ψ_mul, ih, pow_succ]

lemma ψ_natCast {p : ℕ} (hp : ¬ 3 ∣ p) : ψ (p : O) = 1 := by
  rw [show (p : O) = ((p : ℤ) : O) by simp]
  exact ψ_intCast (by exact_mod_cast hp)

lemma bcoef_inert {p : ℕ} (hp : p.Prime) (h2 : p % 3 = 2) (k : ℕ) :
    bcoef (p ^ k) = if Even k then 1 else 0 := by
  have hpr := inert_prime hp h2
  have hp2 : 2 ≤ p := hp.two_le
  have key : ∀ I ∈ idealsOfNorm (p ^ k), Even k ∧ I = Ideal.span {(p : O) ^ (k / 2)} := by
    intro I hI
    rw [mem_idealsOfNorm] at hI
    have hd := gen_dvd hI
    rw [Nat.cast_pow] at hd
    obtain ⟨i, -, hi⟩ := (dvd_prime_pow hpr k).mp hd
    have hn := nf_of_associated hi
    rw [nf_gen hI, show ((p : O) ^ i) = (((p : ℤ) ^ i : ℤ) : O) by push_cast; rfl, nf_intCast] at hn
    have hk : k = 2 * i := by
      have : (p : ℤ) ^ k = (p : ℤ) ^ (2 * i) := by rw [pow_mul']; exact_mod_cast hn
      exact Int.pow_right_injective (by omega) this
    refine ⟨⟨i, by omega⟩, ?_⟩
    rw [eq_span_of_associated hi, show k / 2 = i by omega]
  split_ifs with hk
  · obtain ⟨j, hj⟩ := hk
    have hmem : Ideal.span {(p : O) ^ (k / 2)} ∈ idealsOfNorm (p ^ k) := by
      rw [mem_idealsOfNorm, absNorm_span, show ((p : O) ^ (k / 2)) = (((p : ℤ) ^ (k / 2) : ℤ) : O) by
        push_cast; rfl, nf_intCast]
      rw [← pow_mul, Int.natAbs_pow, Int.natAbs_natCast]; congr 1; omega
    have hS : idealsOfNorm (p ^ k) = {Ideal.span {(p : O) ^ (k / 2)}} := by
      ext I; constructor
      · intro hI; rw [Finset.mem_singleton]; exact (key I hI).2
      · intro hI; rw [Finset.mem_singleton] at hI; rw [hI]; exact hmem
    rw [bcoef, hS, Finset.sum_singleton, ψI_span, ψ_pow, ψ_natCast, one_pow]
    intro h3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
    omega
  · refine Finset.sum_eq_zero fun I hI => absurd (key I hI).1 hk

lemma nf_sub_σ (a : O) : nf (a - σ a) = 3 * cy a ^ 2 := by
  simp only [nf, cx_sub, cy_sub, cx_σ, cy_σ]; ring

lemma not_associated_σ {π : O} {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (hπ : nf π = p) :
    ¬ Associated π (σ π) := by
  intro h
  obtain ⟨c, hc⟩ := dvd_sub (dvd_refl π) h.dvd
  have hn := congrArg nf hc
  rw [nf_sub_σ, nf_mul, hπ] at hn
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : (p : ℤ) ∣ 3 * cy π ^ 2 := ⟨nf c, hn⟩
  have h2 : ¬ (p : ℤ) ∣ 3 := by
    intro h
    have : p ∣ 3 := by exact_mod_cast h
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this)
  have h4 : (p : ℤ) ∣ cy π := hpz.dvd_of_dvd_pow ((hpz.dvd_or_dvd h1).resolve_left h2)
  have h5 : (p : ℤ) ∣ cx π := by
    have e : cx π ^ 2 = nf π + cx π * cy π - cy π ^ 2 := by simp only [nf]; ring
    have : (p : ℤ) ∣ cx π ^ 2 := by
      rw [e, hπ]
      exact dvd_sub (dvd_add (dvd_refl _) (dvd_mul_of_dvd_right h4 _)) (dvd_pow h4 two_ne_zero)
    exact hpz.dvd_of_dvd_pow this
  obtain ⟨u, hu⟩ := h5
  obtain ⟨v, hv⟩ := h4
  have h6' : nf π = p * p * (u ^ 2 - u * v + v ^ 2) := by simp only [nf]; rw [hu, hv]; ring
  have h6 : (p : ℤ) * p ∣ p := ⟨u ^ 2 - u * v + v ^ 2, hπ.symm.trans h6'⟩
  have h7 := Int.le_of_dvd (by exact_mod_cast hp.pos) h6
  have := hp.two_le
  nlinarith

lemma prime_of_nf_prime {π : O} {p : ℕ} (hp : p.Prime) (hπ : nf π = p) : Prime π :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_nf_prime hp hπ)

lemma natCast_eq_mul_σ {π : O} {p : ℕ} (hπ : nf π = p) : (p : O) = π * σ π := by
  rw [mul_σ, hπ]; simp

lemma split_classify {p : ℕ} (hp : p.Prime) {π : O} (hπ : nf π = p) {k : ℕ} {I : Ideal O}
    (hI : Ideal.absNorm I = p ^ k) : ∃ i ≤ k, I = Ideal.span {π ^ i * σ π ^ (k - i)} := by
  have hπp := prime_of_nf_prime hp hπ
  have hσp := prime_of_nf_prime hp (by rw [nf_σ, hπ])
  have hd := gen_dvd hI
  rw [Nat.cast_pow, natCast_eq_mul_σ hπ, mul_pow] at hd
  obtain ⟨d₁, d₂, h₁, h₂, hg⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨i, hi, hi'⟩ := (dvd_prime_pow hπp k).mp h₁
  obtain ⟨j, hj, hj'⟩ := (dvd_prime_pow hσp k).mp h₂
  have ha : Associated (gen I) (π ^ i * σ π ^ j) := by rw [hg]; exact hi'.mul_mul hj'
  have hn := nf_of_associated ha
  rw [nf_gen hI, nf_mul, nf_pow, nf_pow, nf_σ, hπ] at hn
  have hk : k = i + j := by
    have : (p : ℤ) ^ k = (p : ℤ) ^ (i + j) := by rw [pow_add]; exact_mod_cast hn
    exact Int.pow_right_injective (by have := hp.two_le; omega) this
  refine ⟨i, hi, ?_⟩
  rw [eq_span_of_associated ha, show k - i = j by omega]

lemma split_inj {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) {π : O} (hπ : nf π = p) (k : ℕ) :
    Set.InjOn (fun i => Ideal.span {π ^ i * σ π ^ (k - i)}) ↑(Finset.range (k + 1)) := by
  have hπp := prime_of_nf_prime hp hπ
  have hσp := prime_of_nf_prime hp (by rw [nf_σ, hπ])
  have hna := not_associated_σ hp h3 hπ
  have key : ∀ i i', i < i' → i' ≤ k →
      ¬ Associated (π ^ i * σ π ^ (k - i)) (π ^ i' * σ π ^ (k - i')) := by
    intro i i' hlt hle hassoc
    have hdvd := hassoc.symm.dvd
    rw [show π ^ i' * σ π ^ (k - i') = π ^ i * (π ^ (i' - i) * σ π ^ (k - i')) by
      rw [← mul_assoc, ← pow_add, show i + (i' - i) = i' by omega]] at hdvd
    have hdvd' := (mul_dvd_mul_iff_left (pow_ne_zero i hπp.ne_zero)).mp hdvd
    have h1 : π ∣ σ π ^ (k - i) :=
      (dvd_mul_of_dvd_left (dvd_pow_self π (by omega)) _).trans hdvd'
    exact hna (hπp.irreducible.associated_of_dvd hσp.irreducible (hπp.dvd_of_dvd_pow h1))
  intro i hi i' hi' heq
  simp only [Finset.coe_range, Set.mem_Iio] at hi hi'
  have hassoc := Ideal.span_singleton_eq_span_singleton.mp heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key i i' h (by omega) hassoc
  · exact key i' i h (by omega) hassoc.symm

lemma bcoef_split {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) {π : O} (hπ : nf π = p) (k : ℕ) :
    bcoef (p ^ k) = ∑ i ∈ Finset.range (k + 1), ψ π ^ i * ψ (σ π) ^ (k - i) := by
  have hS : idealsOfNorm (p ^ k) =
      (Finset.range (k + 1)).image (fun i => Ideal.span {π ^ i * σ π ^ (k - i)}) := by
    ext I
    simp only [Finset.mem_image, Finset.mem_range, mem_idealsOfNorm]
    constructor
    · intro hI
      obtain ⟨i, hi, rfl⟩ := split_classify hp hπ hI
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rw [absNorm_span, nf_mul, nf_pow, nf_pow, nf_σ, hπ, ← pow_add,
        show i + (k - i) = k by omega, Int.natAbs_pow, Int.natAbs_natCast]
  rw [bcoef, hS, Finset.sum_image (split_inj hp h3 hπ k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ψI_span, ψ_mul, ψ_pow, ψ_pow]

end Selberg.Artin
