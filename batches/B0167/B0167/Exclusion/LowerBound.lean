module

public import B0167.Exclusion.ProductTest

@[expose] public section

namespace B0167

open Finset Real
open B0118 (IsWeight)

noncomputable section

variable {n s : ℕ}

theorem one_le_productTest (a : Fin s) {v : Fin n → ℝ} (hv : ∀ z, 1 ≤ v z)
    (σ : Fin n → Fin s) : 1 ≤ productTest a v σ := by
  unfold productTest
  calc (1 : ℝ) = ∏ _z : Fin n, (1 : ℝ) := Finset.prod_const_one.symm
    _ ≤ ∏ z, colourWeight a v z (σ z) := by
        refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun z _ => ?_
        unfold colourWeight
        split_ifs
        · exact hv z
        · exact le_rfl

theorem one_le_sum_fieldLaw_mul_sq {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ}
    (hA0 : ∀ x a, 0 < A x a) (hk : ∑ a, k a = n) {F : (Fin n → Fin s) → ℝ}
    (hF : ∀ σ, 1 ≤ F σ) : 1 ≤ ∑ σ, fieldLaw k A σ * F σ ^ 2 := by
  rw [← sum_fieldLaw hA0 hk]
  refine Finset.sum_le_sum fun σ _ => ?_
  have h1 : 1 ≤ F σ ^ 2 := one_le_pow₀ (hF σ)
  have := fieldLaw_nonneg (k := k) hA0 σ
  calc fieldLaw k A σ = fieldLaw k A σ * 1 := (mul_one _).symm
    _ ≤ fieldLaw k A σ * F σ ^ 2 := mul_le_mul_of_nonneg_left h1 this

theorem selection_ge {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ} (hK : 1 ≤ K)
    (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (a : Fin s) {u : Fin n → ℝ} (hu : ∀ z, 1 ≤ u z)
    (x : Fin n) {T : ℝ} (hT : K ^ 2 * (∑ y, u y) + u x * k a ≤ T) :
    u x * k a * (∑ σ, fieldLaw k A σ * productTest a u σ) ≤
      T * ∑ σ, (if σ x = a then fieldLaw k A σ * productTest a u σ else 0) := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  have h := selection_lower (k := k) hK hA a hu x
  have hm0 : 0 ≤ ∑ σ, (if σ x = a then fieldLaw k A σ * productTest a u σ else 0) :=
    Finset.sum_nonneg fun σ _ => by
      split_ifs
      · exact mul_nonneg (fieldLaw_nonneg hA0 σ)
          (productTest_nonneg a (fun z => zero_le_one.trans (hu z)) σ)
      · exact le_rfl
  have h2 := mul_le_mul_of_nonneg_right hT hm0
  linarith

set_option maxHeartbeats 1000000 in
theorem exchangeConstant_le_of_flat {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (hk : ∑ a, k a = n) (hn : 2 ≤ n)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) (a : Fin s) (hka1 : 1 ≤ k a)
    (hka : 2 * k a ≤ n) {g h : Fin n → ℝ} (hg : 0 < ∑ x, g x ^ 2)
    (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (hb1 : 1 ≤ (univ.filter fun x => 0 < h x).card)
    (hb : ((univ.filter fun x => 0 < h x).card : ℝ) ≤ 64 * ∑ x, h x ^ 2)
    (hD : edgeEnergy w h * ∑ x, g x ^ 2 ≤
      48 * edgeEnergy w g * (univ.filter fun x => 0 < h x).card)
    (hlog : 1024 * K ^ 4 ≤
      log (n / max ((univ.filter fun x => 0 < h x).card : ℝ) (k a : ℝ))) :
    exchangeConstant k A w ≤ 98304 * K ^ 4 * (edgeEnergy w g / ∑ x, g x ^ 2) /
      log (n / max ((univ.filter fun x => 0 < h x).card : ℝ) (k a : ℝ)) := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hK2' : 0 < K ^ 2 := by positivity
  have hKne : K ≠ 0 := hK0.ne'
  have hnne : (n : ℝ) ≠ 0 := hn0.ne'
  set S := univ.filter fun x => 0 < h x with hS
  set b : ℝ := (S.card : ℝ) with hbdef
  set kk : ℝ := (k a : ℝ) with hkk
  have hb0 : 1 ≤ b := by
    rw [hbdef]
    exact_mod_cast hb1
  have hk0 : 1 ≤ kk := by
    rw [hkk]
    exact_mod_cast hka1
  have hkn : 2 * kk ≤ n := by
    rw [hkk]
    exact_mod_cast hka
  have hbn : b ≤ n := by
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    rw [hbdef]
    exact_mod_cast this
  set m := max b kk with hm
  have hmb : b ≤ m := le_max_left b kk
  have hmk : kk ≤ m := le_max_right b kk
  have hm0 : 0 < m := lt_of_lt_of_le (by linarith) hmb
  have hmne : m ≠ 0 := hm0.ne'
  have hmn : m ≤ n := max_le hbn (by linarith)
  set L := (n : ℝ) / m with hL
  have hL1 : 1 ≤ L := by
    rw [hL, le_div_iff₀ hm0, one_mul]
    exact hmn
  have hL0 : 0 ≤ L := by linarith
  have hLb : L * b ≤ n := by
    rw [hL, div_mul_eq_mul_div, div_le_iff₀ hm0]
    exact mul_le_mul_of_nonneg_left hmb hn0.le
  have hLk : L * kk ≤ n := by
    rw [hL, div_mul_eq_mul_div, div_le_iff₀ hm0]
    exact mul_le_mul_of_nonneg_left hmk hn0.le
  set r := b * kk / m with hr
  have hr0 : 0 < r := by
    rw [hr]
    exact div_pos (mul_pos (by linarith) (by linarith)) hm0
  have hrL : kk * L * b / n = r := by
    rw [hr, hL]
    field_simp
  set θ := log L with hθ
  have hθ0 : 0 ≤ θ := Real.log_nonneg hL1
  have hθK : 1024 * K ^ 4 ≤ θ := hlog
  have hθpos : 0 < θ := lt_of_lt_of_le (by positivity) hθK
  set t := √L with ht
  have ht2 : t ^ 2 = L := Real.sq_sqrt hL0
  have ht0 : 0 ≤ t := Real.sqrt_nonneg L
  set v : Fin n → ℝ := fun x => 1 + t * h x with hv
  have hth : ∀ x, 0 ≤ t * h x := fun x => mul_nonneg ht0 (hh x).1
  have hv1 : ∀ x, 1 ≤ v x := fun x => by
    have := hth x
    simp only [hv]
    linarith
  have hthL : ∀ x, (t * h x) ^ 2 = L * h x ^ 2 := fun x => by rw [mul_pow, ht2]
  set u : Fin n → ℝ := fun x => v x ^ 2 with hu
  have hu1 : ∀ x, 1 ≤ u x := fun x => one_le_pow₀ (hv1 x)
  have hsq : ∀ σ, productTest a v σ ^ 2 = productTest a u σ := fun σ => productTest_sq a v σ
  set F := productTest a v with hF
  set Z := ∑ σ, fieldLaw k A σ * F σ ^ 2 with hZ
  have hZ1 : 1 ≤ Z := one_le_sum_fieldLaw_mul_sq hA0 hk (one_le_productTest a hv1)
  have hZ0 : 0 < Z := by linarith
  have hZu : Z = ∑ σ, fieldLaw k A σ * productTest a u σ := by
    rw [hZ]
    simp only [hsq]
  have hh2 : ∀ x, h x ^ 2 ≤ if 0 < h x then 1 else 0 := fun x => by
    obtain ⟨h0, h1⟩ := hh x
    split_ifs with hx
    · exact pow_le_one₀ h0 h1
    · have : h x = 0 := le_antisymm (not_lt.1 hx) h0
      rw [this]
      norm_num
  have hhx1 : ∀ x, h x ^ 2 ≤ 1 := fun x => pow_le_one₀ (hh x).1 (hh x).2
  have hsumh : ∑ x, h x ^ 2 ≤ b := by
    refine (Finset.sum_le_sum fun x _ => hh2 x).trans (le_of_eq ?_)
    rw [Finset.sum_boole]
  have hux : ∀ x, u x ≤ 2 + 2 * L * h x ^ 2 := fun x => by
    have e := hthL x
    have := sq_nonneg (1 - t * h x)
    simp only [hu, hv]
    linarith
  have hsumu : ∑ y, u y ≤ 4 * n := by
    have h3 := mul_le_mul_of_nonneg_left hsumh hL0
    calc ∑ y, u y ≤ ∑ y, (2 + 2 * L * h y ^ 2) := Finset.sum_le_sum fun y _ => hux y
      _ = 2 * n + 2 * (L * ∑ y, h y ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ 4 * n := by linarith
  have hT : ∀ x, K ^ 2 * (∑ y, u y) + u x * kk ≤ 8 * K ^ 2 * n := fun x => by
    have h1 : u x * kk ≤ 3 * n := by
      have e1 := mul_le_mul_of_nonneg_right (hux x) (by linarith : (0 : ℝ) ≤ kk)
      have e2 := mul_le_mul_of_nonneg_left (hhx1 x) hL0
      have e3 := mul_le_mul_of_nonneg_right e2 (by linarith : (0 : ℝ) ≤ kk)
      linarith
    have h2 := mul_le_mul_of_nonneg_left hsumu (sq_nonneg K)
    have h3 : (3 : ℝ) * n ≤ 3 * K ^ 2 * n := by
      have := mul_le_mul_of_nonneg_right hK2 hn0.le
      linarith
    linarith
  have hsel : ∀ x, u x * kk * Z ≤
      8 * K ^ 2 * n * ∑ σ, (if σ x = a then fieldLaw k A σ * F σ ^ 2 else 0) := fun x => by
    have e : ∑ σ, (if σ x = a then fieldLaw k A σ * F σ ^ 2 else 0) =
        ∑ σ, (if σ x = a then fieldLaw k A σ * productTest a u σ else 0) := by
      simp only [hsq]
    rw [e, hZu]
    exact selection_ge hK hA a hu1 x (hT x)
  have huL : ∀ x, L * h x ^ 2 ≤ u x := fun x => by
    have e := hthL x
    have := hth x
    simp only [hu, hv]
    linarith
  set M : Fin n → ℝ := fun x => ∑ σ, (if σ x = a then fieldLaw k A σ * F σ ^ 2 else 0)
    with hMdef
  have hmass : Z * r / (512 * K ^ 2) ≤ ∑ x ∈ S, M x := by
    have hc : 0 < 8 * K ^ 2 * n := by positivity
    have hkZ : 0 ≤ kk * Z := mul_nonneg (by linarith) hZ0.le
    have hsumS : ∑ x, h x ^ 2 = ∑ x ∈ S, h x ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_).symm
      have : ¬ 0 < h x := fun h' => hx (Finset.mem_filter.2 ⟨mem_univ x, h'⟩)
      rw [le_antisymm (not_lt.1 this) (hh x).1]
      ring
    have hpt : ∀ x ∈ S, L * h x ^ 2 * (kk * Z) ≤ 8 * K ^ 2 * n * M x := fun x _ => by
      have e1 := mul_le_mul_of_nonneg_right (huL x) hkZ
      have e2 := hsel x
      simp only [hMdef]
      linarith
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← hsumS] at hsum
    have hb64 : L * (b / 64) * (kk * Z) ≤ L * (∑ x, h x ^ 2) * (kk * Z) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hL0) hkZ
      linarith
    have e : Z * r / (512 * K ^ 2) = L * (b / 64) * (kk * Z) / (8 * K ^ 2 * n) := by
      rw [← hrL]
      (field_simp; ring)
    rw [e, div_le_iff₀ hc, mul_comm _ (8 * K ^ 2 * n)]
    linarith
  have hlaw := isLaw_fieldLaw (k := k) hA0 hk
  have hF2 : ∀ σ, 0 ≤ F σ ^ 2 := fun σ => sq_nonneg _
  have hexp := sum_fieldLaw_mul_exp_le (k := k) hK hA hk a S hθ0
  have hθe : exp θ = L := Real.exp_log (by linarith)
  rw [hθe] at hexp
  have hlogZ : log (∑ σ, fieldLaw k A σ *
      exp (θ * ((S.filter fun x => σ x = a).card : ℝ))) ≤ K ^ 2 * r := by
    have hpos : 0 < ∑ σ, fieldLaw k A σ *
        exp (θ * ((S.filter fun x => σ x = a).card : ℝ)) := by
      obtain ⟨σ₀, hσ₀⟩ := colourings_nonempty (n := n) hk
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun σ _ => mul_nonneg
        (fieldLaw_nonneg hA0 σ) (exp_pos _).le) (mem_univ σ₀))
      refine mul_pos ?_ (exp_pos _)
      unfold fieldLaw
      rw [ite_eq_left hσ₀]
      exact div_pos (prod_field_pos hA0 σ₀)
        (Finset.sum_pos (fun τ _ => prod_field_pos hA0 τ) (colourings_nonempty hk))
    refine (Real.log_le_log hpos hexp).trans ?_
    rw [Real.log_exp, ← hrL]
    have hq : (0 : ℝ) ≤ (S.card : ℝ) * (K ^ 2 * k a / n) := by positivity
    have e : (S.card : ℝ) * (K ^ 2 * k a / n) * L = K ^ 2 * (kk * L * b / n) := by
      simp only [hbdef, hkk]
      ring
    rw [mul_sub, mul_one, e]
    linarith
  have hlhs : ∑ σ, fieldLaw k A σ * F σ ^ 2 *
      (θ * ((S.filter fun x => σ x = a).card : ℝ)) = θ * ∑ x ∈ S, M x := by
    simp only [hMdef]
    rw [← sum_mul_card_filter_eq a S (fun σ => fieldLaw k A σ * F σ ^ 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  have hDV : θ * ∑ x ∈ S, M x ≤ ent (fieldLaw k A) (fun σ => F σ ^ 2) +
      Z * log (∑ σ, fieldLaw k A σ * exp (θ * ((S.filter fun x => σ x = a).card : ℝ))) := by
    have hZ0' : 0 < ∑ σ, fieldLaw k A σ * F σ ^ 2 := by rw [← hZ]; exact hZ0
    have h0 := sum_mul_le_ent_add (μ := fieldLaw k A) (h := fun σ => F σ ^ 2)
      (G := fun σ => θ * ((S.filter fun x => σ x = a).card : ℝ)) hlaw hF2 hZ0'
    beta_reduce at h0
    rw [hlhs, ← hZ] at h0
    exact h0
  have hZr : 0 ≤ Z * r := mul_nonneg hZ0.le hr0.le
  have hent : Z * r * θ / (1024 * K ^ 2) ≤ ent (fieldLaw k A) (fun σ => F σ ^ 2) := by
    have h1 : θ * (Z * r / (512 * K ^ 2)) ≤ ent (fieldLaw k A) (fun σ => F σ ^ 2) +
        Z * (K ^ 2 * r) := by
      refine (mul_le_mul_of_nonneg_left hmass hθ0).trans (hDV.trans ?_)
      linarith [mul_le_mul_of_nonneg_left hlogZ hZ0.le]
    have h2 : Z * (K ^ 2 * r) ≤ Z * r * θ / (1024 * K ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h3 : 1024 * K ^ 4 * (Z * r) ≤ θ * (Z * r) := mul_le_mul_of_nonneg_right hθK hZr
      have e : Z * (K ^ 2 * r) * (1024 * K ^ 2) = 1024 * K ^ 4 * (Z * r) := by ring
      rw [e]
      linarith
    have e : θ * (Z * r / (512 * K ^ 2)) = 2 * (Z * r * θ / (1024 * K ^ 2)) := by
      (field_simp; ring)
    linarith
  set lg := edgeEnergy w g / ∑ x, g x ^ 2 with hlg
  have hlg0 : 0 ≤ lg := div_nonneg (edgeEnergy_nonneg hw.2.2 g) hg.le
  have hDh : edgeEnergy w h ≤ 48 * b * lg := by
    rw [hlg, mul_div_assoc', le_div_iff₀ hg]
    linarith
  have hE : fieldDirichletForm k A w F ≤ 96 * K ^ 2 * r * Z * lg := by
    have h1 := fieldDirichletForm_productTest_le (k := k) hK hA (by omega) hw.2.2 a hka hv1
    rw [← hF, ← hZ, show v = fun x => 1 + t * h x from rfl, edgeEnergy_one_add_mul, ht2] at h1
    rw [← hkk] at h1
    refine h1.trans ?_
    have hc0 : 0 ≤ 2 * K ^ 2 * kk / n * Z * L := by
      have : 0 ≤ 2 * K ^ 2 * kk / n :=
        div_nonneg (mul_nonneg (by positivity) (by linarith : (0 : ℝ) ≤ kk)) hn0.le
      exact mul_nonneg (mul_nonneg this hZ0.le) hL0
    calc 2 * K ^ 2 * kk / n * Z * (L * edgeEnergy w h)
        = 2 * K ^ 2 * kk / n * Z * L * edgeEnergy w h := by ring
      _ ≤ 2 * K ^ 2 * kk / n * Z * L * (48 * b * lg) := mul_le_mul_of_nonneg_left hDh hc0
      _ = 96 * K ^ 2 * (kk * L * b / n) * Z * lg := by ring
      _ = 96 * K ^ 2 * r * Z * lg := by rw [hrL]
  have hbb : 0 < Z * r * θ / (1024 * K ^ 2) :=
    div_pos (mul_pos (mul_pos hZ0 hr0) hθpos) (by positivity)
  have hZne : Z ≠ 0 := hZ0.ne'
  have hrne : r ≠ 0 := hr0.ne'
  have hθne : θ ≠ 0 := hθpos.ne'
  refine (exchangeConstant_le_div hw.2.2 hA0 hbb hE hent).trans_eq ?_
  (field_simp; ring)

theorem exchangeConstant_mul_log_le {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (hk : ∑ a, k a = n) (hn : 2 ≤ n)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) (hc : IsConnectedWeight w) (a : Fin s)
    (hka1 : 1 ≤ k a) (hka : 2 * k a ≤ n) {U : Finset (Fin n)} (h1 : 1 ≤ U.card)
    (h2 : 2 * U.card ≤ n)
    (hlog : 1024 * K ^ 4 ≤ log ((n : ℝ) / max (k a : ℝ) (U.card : ℝ))) :
    exchangeConstant k A w * log ((n : ℝ) / max (k a : ℝ) (U.card : ℝ)) ≤
      98304 * K ^ 4 * dirichletEigenvalue w U := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc8 : 0 < 98304 * K ^ 4 := by positivity
  have hρ0 := exchangeConstant_nonneg (k := k) hw.2.2
    (fun x a => lt_of_lt_of_le one_pos (hA x a).1) (A := A)
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (by omega : 0 < U.card)
  obtain ⟨z, hz⟩ := exists_notMem_of_two_mul_card_le h1 h2
  obtain ⟨C, hC, hCg⟩ := exists_sum_sq_le_edgeEnergy hw hc z
  rw [← div_le_iff₀' hc8]
  refine le_dirichletEigenvalue hx₀ fun g hg hU => ?_
  set g' : Fin n → ℝ := fun x => |g x| with hg'
  have hg'0 : ∀ x, 0 ≤ g' x := fun x => abs_nonneg _
  have hsq : ∑ x, g' x ^ 2 = ∑ x, g x ^ 2 :=
    Finset.sum_congr rfl fun x _ => sq_abs _
  have hg'ne : g' ≠ 0 := by
    intro h0
    apply hg
    funext x
    have := congrFun h0 x
    simpa [hg'] using this
  have hpos := sum_sq_pos hg
  have hpos' : 0 < ∑ x, g' x ^ 2 := by
    rw [hsq]
    exact hpos
  have hD' : 0 < edgeEnergy w g' := by
    have := hCg g' (by simp [hg', hU z hz])
    by_contra hle
    have : C * edgeEnergy w g' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC.le (not_lt.1 hle)
    linarith
  have hDle : edgeEnergy w g' ≤ edgeEnergy w g := edgeEnergy_abs_le hw.2.2 g
  obtain ⟨h, hh, hsupp, hb1, hb, hDh⟩ := exists_flat_test hw.2.2 hg'0 hg'ne hD'
  set S := univ.filter fun x => 0 < h x with hS
  have hSU : S.card ≤ U.card := by
    refine Finset.card_le_card fun x hx => ?_
    have := hsupp x (Finset.mem_filter.1 hx).2
    by_contra hxU
    have h0 : g' x = 0 := by simp [hg', hU x hxU]
    linarith
  have hmax : max (S.card : ℝ) (k a : ℝ) ≤ max (k a : ℝ) (U.card : ℝ) := by
    rw [max_comm (k a : ℝ)]
    exact max_le_max (by exact_mod_cast hSU) le_rfl
  have hSpos : (0 : ℝ) < max (S.card : ℝ) (k a : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast hb1) (le_max_left _ _)
  have hlogS : log ((n : ℝ) / max (k a : ℝ) (U.card : ℝ)) ≤
      log (n / max (S.card : ℝ) (k a : ℝ)) :=
    Real.log_le_log (div_pos hn0 (lt_of_lt_of_le hSpos hmax))
      (div_le_div_of_nonneg_left hn0.le hSpos hmax)
  have hℓ0 : 0 < log ((n : ℝ) / max (k a : ℝ) (U.card : ℝ)) :=
    lt_of_lt_of_le (by positivity) hlog
  have hρ := exchangeConstant_le_of_flat hK hA hk hn hw a hka1 hka hpos' hh hb1 hb hDh
    (hlog.trans hlogS)
  rw [hsq] at hρ
  have hlS : 0 < log (n / max (S.card : ℝ) (k a : ℝ)) := lt_of_lt_of_le hℓ0 hlogS
  rw [le_div_iff₀ hlS] at hρ
  rw [div_le_iff₀' hc8]
  calc exchangeConstant k A w * log ((n : ℝ) / max (k a : ℝ) (U.card : ℝ))
      ≤ exchangeConstant k A w * log (n / max (S.card : ℝ) (k a : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogS hρ0
    _ ≤ 98304 * K ^ 4 * (edgeEnergy w g' / ∑ x, g x ^ 2) := hρ
    _ ≤ 98304 * K ^ 4 * (edgeEnergy w g / ∑ x, g x ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hc8.le
        exact div_le_div_of_nonneg_right hDle hpos.le

theorem exists_minCount (hs : 2 ≤ s) (k : Fin s → ℕ) :
    ∃ a, k a = minCount k ∧ ∀ b, k a ≤ k b := by
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image univ k ⟨⟨0, by omega⟩, mem_univ _⟩
  have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  unfold minCount
  exact ⟨a, le_antisymm (le_ciInf fun b => ha b (mem_univ b))
    (ciInf_le (OrderBot.bddBelow _) a), fun b => ha b (mem_univ b)⟩

theorem two_mul_minCount_le (hs : 2 ≤ s) {k : Fin s → ℕ} (hk : ∑ a, k a = n) {a : Fin s}
    (ha : ∀ b, k a ≤ k b) : 2 * k a ≤ n := by
  have : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.2 hs
  obtain ⟨b, hb⟩ := exists_ne a
  have hsub : ({a, b} : Finset (Fin s)) ⊆ univ := Finset.subset_univ _
  have h2 := Finset.sum_le_sum_of_subset (f := k) hsub
  rw [Finset.sum_pair (Ne.symm hb), hk] at h2
  have := ha b
  omega

theorem two_le_of_sum (hs : 2 ≤ s) {k : Fin s → ℕ} (hk1 : ∀ a, 1 ≤ k a)
    (hk : ∑ a, k a = n) : 2 ≤ n := by
  have h : ∑ _a : Fin s, 1 ≤ ∑ a, k a := Finset.sum_le_sum fun a _ => hk1 a
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hk] at h
  omega

theorem truncatedProfile_mul_exchangeConstant_le {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ}
    {K : ℝ} (hK : 1 ≤ K) (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (hs : 2 ≤ s)
    (hk1 : ∀ a, 1 ≤ k a) (hk : ∑ a, k a = n) {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (hc : IsConnectedWeight w) :
    truncatedProfile w (minCount k) * exchangeConstant k A w ≤
      max (98304 * K ^ 4) (16384 * K ^ 12) := by
  have hn := two_le_of_sum hs hk1 hk
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  obtain ⟨a, hma, hmin⟩ := exists_minCount hs k
  have hka := two_mul_minCount_le hs hk hmin
  have hka1 := hk1 a
  have hρ0 := exchangeConstant_nonneg (k := k) hw.2.2
    (fun x a => lt_of_lt_of_le one_pos (hA x a).1) (A := A)
  rcases hρ0.eq_or_lt with h0 | hρ
  · rw [← h0, mul_zero]
    exact le_trans (by positivity) (le_max_left _ _)
  rw [← le_div_iff₀ hρ]
  refine truncatedProfile_le w (minCount k) hn fun U h1 h2 => ?_
  rw [← hma]
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (by omega : 0 < U.card)
  obtain ⟨z, hz⟩ := exists_notMem_of_two_mul_card_le h1 h2
  have hlam := dirichletEigenvalue_pos hw hc hx₀ hz
  have hℓ0 := log_div_max_nonneg (m := k a) (by omega) h1
  rw [div_le_div_iff₀ hlam hρ, mul_comm (log _)]
  by_cases hbig : 1024 * K ^ 4 ≤ log ((n : ℝ) / max (k a : ℝ) (U.card : ℝ))
  · have h := exchangeConstant_mul_log_le hK hA hk hn hw hc a hka1 hka h1 h2 hbig
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlam.le)
  · have h := exchangeConstant_le_dirichletEigenvalue (A := A) hK hA hk hn hw a hka1 hka h1 h2
    have hsmall : log ((n : ℝ) / max (k a : ℝ) (U.card : ℝ)) ≤ 1024 * K ^ 4 :=
      (not_le.1 hbig).le
    calc exchangeConstant k A w * log ((n : ℝ) / max (k a : ℝ) (U.card : ℝ))
        ≤ 16 * K ^ 8 * dirichletEigenvalue w U * (1024 * K ^ 4) :=
          mul_le_mul h hsmall hℓ0 (mul_nonneg (by positivity) hlam.le)
      _ = 16384 * K ^ 12 * dirichletEigenvalue w U := by ring
      _ ≤ max (98304 * K ^ 4) (16384 * K ^ 12) * dirichletEigenvalue w U :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hlam.le

end

end B0167
