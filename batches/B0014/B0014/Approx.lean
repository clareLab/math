module

public import B0014.Downset

@[expose] public section

namespace B0014

open Finset Module Statements

variable {n : ℕ}

theorem binomSum_succ (n k : ℕ) : binomSum n (k + 1) = binomSum n k + n.choose (k + 1) := by
  unfold binomSum
  rw [sum_range_succ]

theorem binomSum_pos (n k : ℕ) : 0 < binomSum n k := by
  induction k with
  | zero => simp [binomSum]
  | succ k ih =>
    rw [binomSum_succ]
    omega

theorem choose_le_binomSum (n k : ℕ) : n.choose k ≤ binomSum n k := by
  cases k with
  | zero => simp [binomSum]
  | succ k =>
    rw [binomSum_succ]
    omega

theorem binomSum_mono (n : ℕ) {i j : ℕ} (hij : i ≤ j) : binomSum n i ≤ binomSum n j := by
  unfold binomSum
  exact sum_le_sum_of_subset (range_mono (by omega))

theorem restrictRank_le (v : BoolFun n) (k : ℕ) : restrictRank v k ≤ binomSum n k := by
  unfold restrictRank
  exact (Submodule.finrank_map_le _ _).trans (finrank_degLE n k).le

theorem binomSum_le_nat {k : ℕ} (hk : 3 * k ≤ n) : binomSum n k ≤ 2 * n.choose k := by
  induction k with
  | zero => simp [binomSum]
  | succ k ih =>
    rw [binomSum_succ]
    have h1 := ih (by omega)
    have hch := Nat.choose_succ_right_eq n k
    have h2 : 2 * n.choose k ≤ n.choose (k + 1) := by
      refine Nat.le_of_mul_le_mul_right (c := k + 1) ?_ (Nat.succ_pos k)
      calc 2 * n.choose k * (k + 1) = n.choose k * (2 * (k + 1)) := by ring
        _ ≤ n.choose k * (n - k) := Nat.mul_le_mul_left _ (by omega)
        _ = n.choose (k + 1) * (k + 1) := hch.symm
    omega

theorem binomSum_le {k : ℕ} (hk : 3 * k ≤ n) : (binomSum n k : ℝ) ≤ 2 * n.choose k := by
  exact_mod_cast binomSum_le_nat hk

theorem choose_sub_ratio {k w : ℕ} (hw : 2 * w ≤ k) (hk : k ≤ n) :
    ((k : ℝ) / (2 * n)) ^ w * n.choose k ≤ n.choose (k - w) := by
  induction w with
  | zero => simp
  | succ w ih =>
    have ih' := ih (by omega)
    have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    obtain ⟨i, hi⟩ : ∃ i, i = k - (w + 1) := ⟨_, rfl⟩
    have hiw : k - w = i + 1 := by omega
    rw [hiw] at ih'
    rw [← hi]
    have hch := Nat.choose_succ_right_eq n i
    have hkn : k * (n - i) ≤ 2 * n * (i + 1) := by
      calc k * (n - i) ≤ k * n := Nat.mul_le_mul_left _ (Nat.sub_le n i)
        _ ≤ 2 * (i + 1) * n := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * n * (i + 1) := by ring
    have hnat : k * n.choose (i + 1) ≤ 2 * n * n.choose i := by
      refine Nat.le_of_mul_le_mul_right (c := n - i) ?_ (by omega)
      calc k * n.choose (i + 1) * (n - i) = k * (n - i) * n.choose (i + 1) := by ring
        _ ≤ 2 * n * (i + 1) * n.choose (i + 1) := Nat.mul_le_mul_right _ hkn
        _ = 2 * n * (n.choose (i + 1) * (i + 1)) := by ring
        _ = 2 * n * n.choose i * (n - i) := by rw [hch]; ring
    have hx : 0 ≤ (k : ℝ) / (2 * n) := by positivity
    have hreal : (k : ℝ) / (2 * n) * n.choose (i + 1) ≤ n.choose i := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hc : ((k * n.choose (i + 1) : ℕ) : ℝ) ≤ ((2 * n * n.choose i : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hc
      linarith
    calc ((k : ℝ) / (2 * n)) ^ (w + 1) * n.choose k
        = (k : ℝ) / (2 * n) * (((k : ℝ) / (2 * n)) ^ w * n.choose k) := by ring
      _ ≤ (k : ℝ) / (2 * n) * n.choose (i + 1) := mul_le_mul_of_nonneg_left ih' hx
      _ ≤ n.choose i := hreal

theorem degree_one_add_le {w : ℕ} {q : BoolFun n} (hq : degree q ≤ w) : degree (1 + q) ≤ w := by
  have h1 : degree (1 : BoolFun n) = 0 := degree_const 1
  have h := degree_add_le 1 q
  rw [h1] at h
  exact h.trans (max_le (Nat.zero_le _) hq)

theorem exists_get_eq_zero (gs : List (BoolFun n)) (x : Point n) (h : gs.prod x = 0) :
    ∃ j, gs.get j x = 0 := by
  rw [Pi.list_prod_apply, List.prod_eq_zero_iff, List.mem_map] at h
  obtain ⟨f, hf, hfx⟩ := h
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hf
  exact ⟨j, hfx⟩

theorem prod_eq_zero_of_get (gs : List (BoolFun n)) (x : Point n) (j : Fin gs.length)
    (h : gs.get j x = 0) : gs.prod x = 0 := by
  rw [Pi.list_prod_apply]
  exact List.prod_eq_zero (List.mem_map.2 ⟨gs.get j, List.mem_iff_get.2 ⟨j, rfl⟩, h⟩)

theorem finrank_sup_span_singleton {U : Submodule (ZMod 2) (BoolFun n)} {y : BoolFun n}
    (hy : y ∉ U) :
    finrank (ZMod 2) ↥(U ⊔ Submodule.span (ZMod 2) {y}) = finrank (ZMod 2) U + 1 := by
  have hy0 : y ≠ 0 := fun h => hy (h ▸ U.zero_mem)
  have hinf : U ⊓ Submodule.span (ZMod 2) {y} = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨hzU, hzy⟩ := Submodule.mem_inf.1 hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hzy
    rw [Submodule.mem_bot]
    by_cases ha : a = 0
    · rw [ha, zero_smul]
    · exact absurd ((Submodule.smul_mem_iff U ha).1 hzU) hy
  have h := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 2) {y})
  rw [hinf, finrank_bot, finrank_span_singleton hy0] at h
  omega

theorem half_rank {ι : Type} [Fintype ι] (q : ι → BoolFun n) :
    ∀ (d : ℕ) (W : Submodule (ZMod 2) (BoolFun n)), finrank (ZMod 2) W = d →
      (∀ f ∈ W, ∀ x, f x ≠ 0 →
        Fintype.card ι ≤ 2 * (univ.filter fun c => q c x = 1).card) →
      Fintype.card ι * d ≤
        2 * ∑ c, finrank (ZMod 2) (W.map (LinearMap.mulLeft (ZMod 2) (q c))) := by
  intro d
  induction d with
  | zero =>
    intro W _ _
    rw [mul_zero]
    exact Nat.zero_le _
  | succ d ih =>
    intro W hW hx
    have hne : W ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hW
      omega
    obtain ⟨f, hfW, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨x, hx0⟩ : ∃ x, f x ≠ 0 := by
      by_contra h
      push Not at h
      exact hf0 (funext h)
    have hfx : f x = 1 := zmod_two_eq_one_of_ne_zero _ hx0
    set W' := W ⊓ LinearMap.ker (LinearMap.proj x : BoolFun n →ₗ[ZMod 2] ZMod 2) with hW'
    have hmem : ∀ g, g ∈ W' ↔ g ∈ W ∧ g x = 0 := by
      intro g
      rw [hW', Submodule.mem_inf, LinearMap.mem_ker, LinearMap.proj_apply]
    have hfW' : f ∉ W' := fun h => hx0 ((hmem f).1 h).2
    have hsup : W' ⊔ Submodule.span (ZMod 2) {f} = W := by
      refine le_antisymm (sup_le inf_le_left ?_) ?_
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact hfW
      · intro g hg
        rw [Submodule.mem_sup]
        refine ⟨g - g x • f, (hmem _).2 ⟨W.sub_mem hg (W.smul_mem _ hfW), ?_⟩, g x • f,
          Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f), sub_add_cancel g _⟩
        rw [Pi.sub_apply, Pi.smul_apply, hfx, smul_eq_mul, mul_one, sub_self]
    have hdW' : finrank (ZMod 2) W' = d := by
      have h := finrank_sup_span_singleton hfW'
      rw [hsup, hW] at h
      omega
    have hih := ih W' hdW' fun g hg => hx g ((hmem g).1 hg).1
    have hcard := hx f hfW x hx0
    have hstep : ∀ c, finrank (ZMod 2) (W'.map (LinearMap.mulLeft (ZMod 2) (q c))) +
        (if q c x = 1 then 1 else 0) ≤
          finrank (ZMod 2) (W.map (LinearMap.mulLeft (ZMod 2) (q c))) := by
      intro c
      split_ifs with hc
      · have hnot : q c * f ∉ W'.map (LinearMap.mulLeft (ZMod 2) (q c)) := by
          intro h
          obtain ⟨g, hg, hge⟩ := Submodule.mem_map.1 h
          have hgx : g x = 0 := ((hmem g).1 hg).2
          have hv := congrFun hge x
          rw [LinearMap.mulLeft_apply, Pi.mul_apply, Pi.mul_apply, hgx, hc, hfx, mul_zero,
            mul_one] at hv
          exact zero_ne_one hv
        rw [← finrank_sup_span_singleton hnot]
        refine Submodule.finrank_mono (sup_le (Submodule.map_mono inf_le_left) ?_)
        rw [Submodule.span_le, Set.singleton_subset_iff]
        exact Submodule.mem_map_of_mem hfW
      · rw [add_zero]
        exact Submodule.finrank_mono (Submodule.map_mono inf_le_left)
    have hsum := sum_le_sum fun c (_ : c ∈ (univ : Finset ι)) => hstep c
    rw [sum_add_distrib, ← card_filter] at hsum
    calc Fintype.card ι * (d + 1) = Fintype.card ι * d + Fintype.card ι := by ring
      _ ≤ _ := by omega

theorem card_half {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → BoolFun n) (x : Point n)
    {j : ι} (hj : g j x = 1) :
    Fintype.card (ι → ZMod 2) =
      2 * (univ.filter fun c : ι → ZMod 2 => (∑ i, c i • g i) x = 1).card := by
  obtain ⟨e, he⟩ : ∃ e : ι → ZMod 2, e = Pi.single j 1 := ⟨_, rfl⟩
  have hsingle : ∑ i, e i • g i = g j := by
    rw [Fintype.sum_eq_single j]
    · rw [he, Pi.single_eq_same, one_smul]
    · intro i hi
      rw [he, Pi.single_eq_of_ne hi, zero_smul]
  have hval : ∀ c : ι → ZMod 2, (∑ i, (c + e) i • g i) x = (∑ i, c i • g i) x + 1 := by
    intro c
    simp only [Pi.add_apply, add_smul, sum_add_distrib]
    rw [hsingle, hj]
  have hee : ∀ c : ι → ZMod 2, c + e + e = c := by
    intro c
    rw [add_assoc]
    have h0 : e + e = 0 := funext fun i => zmod_two_add_self (e i)
    rw [h0, add_zero]
  have hbij : (univ.filter fun c : ι → ZMod 2 => (∑ i, c i • g i) x = 1).card =
      (univ.filter fun c : ι → ZMod 2 => ¬ (∑ i, c i • g i) x = 1).card := by
    refine card_nbij' (· + e) (· + e) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
      rw [hval, hc]
      decide
    · intro c hc
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
      rw [hval, zmod_two_eq_zero_of_ne_one _ hc, zero_add]
    · intro c _
      exact hee c
    · intro c _
      exact hee c
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (ι → ZMod 2)))
    fun c : ι → ZMod 2 => (∑ i, c i • g i) x = 1
  rw [card_univ] at htot
  omega

theorem one_round {w k : ℕ} (hw : w ≤ k) (gs : List (BoolFun n))
    (hg : ∀ g ∈ gs, degree g ≤ w) (v : BoolFun n) (hv : ∀ x, v x = 1 → gs.prod x = 0) :
    ∃ q : BoolFun n, degree q ≤ w ∧ (∀ x, q x = 1 → gs.prod x = 0) ∧
      (restrictRank (v * (1 + q)) k : ℝ) ≤
        (1 - (binomSum n (k - w) : ℝ) / (2 * binomSum n k)) * restrictRank v k := by
  obtain ⟨qc, hqc⟩ : ∃ qc : (Fin gs.length → ZMod 2) → BoolFun n,
      ∀ c, qc c = ∑ j, c j • (1 + gs.get j) := ⟨_, fun _ => rfl⟩
  have hqcdeg : ∀ c, degree (qc c) ≤ w := by
    intro c
    rw [hqc]
    refine mem_degLE.1 (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
    exact mem_degLE.2 (degree_one_add_le (hg _ (List.mem_iff_get.2 ⟨j, rfl⟩)))
  set W := (degLE n (k - w)).map (LinearMap.mulLeft (ZMod 2) v) with hW
  have hcount : ∀ f ∈ W, ∀ x, f x ≠ 0 → Fintype.card (Fin gs.length → ZMod 2) ≤
      2 * (univ.filter fun c => qc c x = 1).card := by
    intro f hf x hx
    obtain ⟨h, _, rfl⟩ := Submodule.mem_map.1 hf
    have hvx : v x = 1 := by
      refine zmod_two_eq_one_of_ne_zero _ fun h0 => hx ?_
      rw [LinearMap.mulLeft_apply, Pi.mul_apply, h0, zero_mul]
    obtain ⟨j, hj⟩ := exists_get_eq_zero gs x (hv x hvx)
    have hj' : (1 + gs.get j) x = 1 := by
      rw [Pi.add_apply, Pi.one_apply, hj, add_zero]
    have h := card_half (fun j => 1 + gs.get j) x (j := j) hj'
    simp only [← hqc] at h
    exact h.le
  have hhalf := half_rank qc (finrank (ZMod 2) W) W rfl hcount
  obtain ⟨c, hc⟩ : ∃ c, finrank (ZMod 2) W ≤
      2 * finrank (ZMod 2) (W.map (LinearMap.mulLeft (ZMod 2) (qc c))) := by
    by_contra hcon
    push Not at hcon
    have hlt : ∑ c, 2 * finrank (ZMod 2) (W.map (LinearMap.mulLeft (ZMod 2) (qc c))) <
        ∑ _c : Fin gs.length → ZMod 2, finrank (ZMod 2) W :=
      sum_lt_sum_of_nonempty univ_nonempty fun c _ => hcon c
    rw [← mul_sum, sum_const, card_univ, smul_eq_mul] at hlt
    omega
  refine ⟨qc c, hqcdeg c, ?_, ?_⟩
  · intro x hx
    by_contra hne
    have hall : ∀ j, (1 + gs.get j) x = 0 := by
      intro j
      have hj : gs.get j x ≠ 0 := fun h0 => hne (prod_eq_zero_of_get gs x j h0)
      rw [Pi.add_apply, Pi.one_apply, zmod_two_eq_one_of_ne_zero _ hj]
      decide
    have h0 : qc c x = 0 := by
      rw [hqc, Finset.sum_apply]
      refine sum_eq_zero fun j _ => ?_
      rw [Pi.smul_apply, hall, smul_zero]
    rw [h0] at hx
    exact zero_ne_one hx
  · set q := qc c with hq
    set V := (degLE n k).map (LinearMap.mulLeft (ZMod 2) v) with hV
    set U := W.map (LinearMap.mulLeft (ZMod 2) q) with hU
    set φ := LinearMap.mulLeft (ZMod 2) (1 + q) with hφ
    have hqdeg : degree q ≤ w := hqcdeg c
    have hUV : U ≤ V := by
      intro y hy
      obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.1 hy
      obtain ⟨h, hh, rfl⟩ := Submodule.mem_map.1 hf
      refine Submodule.mem_map.2 ⟨q * h, mem_degLE.2 ?_, ?_⟩
      · have hdh := mem_degLE.1 hh
        exact (degree_mul_le q h).trans (by omega)
      · simp only [LinearMap.mulLeft_apply]
        ring
    have hUker : U ≤ LinearMap.ker φ := by
      intro y hy
      obtain ⟨f, _, rfl⟩ := Submodule.mem_map.1 hy
      rw [LinearMap.mem_ker]
      funext x
      simp only [hφ, LinearMap.mulLeft_apply, Pi.mul_apply, Pi.add_apply, Pi.one_apply,
        Pi.zero_apply]
      exact zmod_two_one_add_mul_self (q x) (f x)
    have hrn := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict V)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at hrn
    have hUle : finrank (ZMod 2) U ≤ finrank (ZMod 2) ((LinearMap.ker φ).comap V.subtype) := by
      rw [← LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hUV)]
      exact Submodule.finrank_mono (Submodule.comap_mono hUker)
    have hcomp : LinearMap.mulLeft (ZMod 2) (v * (1 + q)) =
        φ.comp (LinearMap.mulLeft (ZMod 2) v) := by
      refine LinearMap.ext fun f => ?_
      simp only [hφ, LinearMap.comp_apply, LinearMap.mulLeft_apply]
      ring
    have hrk : restrictRank (v * (1 + q)) k = finrank (ZMod 2) (V.map φ) := by
      unfold restrictRank
      rw [hcomp, Submodule.map_comp]
    have hk : restrictRank v k = finrank (ZMod 2) V := rfl
    have hkw : restrictRank v (k - w) = finrank (ZMod 2) W := rfl
    have hratio := restrictRank_ratio_antitone v (Nat.sub_le k w)
    have hHk : (0 : ℝ) < binomSum n k := by exact_mod_cast binomSum_pos n k
    have hHkw : (0 : ℝ) < binomSum n (k - w) := by exact_mod_cast binomSum_pos n (k - w)
    rw [div_le_div_iff₀ hHk hHkw, hk, hkw] at hratio
    rw [hrk, hk]
    have h1 : (finrank (ZMod 2) (V.map φ) : ℝ) + finrank (ZMod 2) U ≤ finrank (ZMod 2) V := by
      exact_mod_cast (by omega : finrank (ZMod 2) (V.map φ) + finrank (ZMod 2) U ≤
        finrank (ZMod 2) V)
    have h2 : (finrank (ZMod 2) W : ℝ) ≤ 2 * finrank (ZMod 2) U := by exact_mod_cast hc
    have key : (binomSum n (k - w) : ℝ) / (2 * binomSum n k) * finrank (ZMod 2) V ≤
        finrank (ZMod 2) W / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    rw [sub_mul, one_mul]
    linarith

theorem product_approx_aux {w k : ℕ} (hw : w ≤ k) (gs : List (BoolFun n))
    (hg : ∀ g ∈ gs, degree g ≤ w) (r : ℕ) :
    ∃ A : BoolFun n, degree A ≤ r * w ∧ (∀ x, (gs.prod + A) x = 1 → gs.prod x = 0) ∧
      (restrictRank (gs.prod + A) k : ℝ) ≤
        (1 - (binomSum n (k - w) : ℝ) / (2 * binomSum n k)) ^ r * binomSum n k := by
  have hHk : (0 : ℝ) < binomSum n k := by exact_mod_cast binomSum_pos n k
  have hle : (binomSum n (k - w) : ℝ) ≤ binomSum n k := by
    exact_mod_cast binomSum_mono n (Nat.sub_le k w)
  have hρ : 0 ≤ 1 - (binomSum n (k - w) : ℝ) / (2 * binomSum n k) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  induction r with
  | zero =>
    refine ⟨1, ?_, ?_, ?_⟩
    · rw [zero_mul]
      exact (degree_const (n := n) 1).le
    · intro x hx
      rw [Pi.add_apply, Pi.one_apply] at hx
      exact zmod_two_eq_zero_of_add_one_eq_one _ hx
    · rw [pow_zero, one_mul]
      exact_mod_cast restrictRank_le _ k
  | succ r ih =>
    obtain ⟨A, hA, hAx, hAr⟩ := ih
    obtain ⟨q, hq, hqx, hqr⟩ := one_round hw gs hg (gs.prod + A) hAx
    have heq : gs.prod + A * (1 + q) = (gs.prod + A) * (1 + q) := by
      funext x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.one_apply]
      by_cases h : q x = 1
      · rw [hqx x h, h]
        ring
      · rw [zmod_two_eq_zero_of_ne_one _ h]
        ring
    refine ⟨A * (1 + q), ?_, ?_, ?_⟩
    · have h := degree_mul_le A (1 + q)
      have h' := degree_one_add_le hq
      rw [add_mul, one_mul]
      omega
    · intro x hx
      rw [heq, Pi.mul_apply] at hx
      exact hAx x (zmod_two_eq_one_of_mul_eq_one _ _ hx)
    · rw [heq]
      calc (restrictRank ((gs.prod + A) * (1 + q)) k : ℝ)
          ≤ (1 - (binomSum n (k - w) : ℝ) / (2 * binomSum n k)) *
              restrictRank (gs.prod + A) k := hqr
        _ ≤ (1 - (binomSum n (k - w) : ℝ) / (2 * binomSum n k)) *
              ((1 - (binomSum n (k - w) : ℝ) / (2 * binomSum n k)) ^ r * binomSum n k) :=
            mul_le_mul_of_nonneg_left hAr hρ
        _ = (1 - (binomSum n (k - w) : ℝ) / (2 * binomSum n k)) ^ (r + 1) * binomSum n k := by
            ring

theorem product_approx {w k : ℕ} (r : ℕ) (hw : 2 * w ≤ k) (hk : 3 * k ≤ n)
    (gs : List (BoolFun n)) (hg : ∀ g ∈ gs, degree g ≤ w) :
    ∃ A : BoolFun n, degree A ≤ r * w ∧
      (restrictRank (gs.prod + A) k : ℝ) ≤
        2 * n.choose k * Real.exp (-((r : ℝ) / 4 * ((k : ℝ) / (2 * n)) ^ w)) := by
  obtain ⟨A, hA, _, hAr⟩ := product_approx_aux (by omega) gs hg r (k := k)
  refine ⟨A, hA, hAr.trans ?_⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (binomSum n (k - w) : ℝ) / (2 * binomSum n k) :=
    ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = ((k : ℝ) / (2 * n)) ^ w := ⟨_, rfl⟩
  rw [← hρdef, ← hβdef]
  have hHk : (0 : ℝ) < binomSum n k := by exact_mod_cast binomSum_pos n k
  have hC : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hβ : 0 ≤ β := by
    rw [hβdef]
    positivity
  have hHle := binomSum_le hk
  have hle : (binomSum n (k - w) : ℝ) ≤ binomSum n k := by
    exact_mod_cast binomSum_mono n (Nat.sub_le k w)
  have hρ1 : ρ ≤ 1 := by
    rw [hρdef, div_le_one (by positivity)]
    linarith
  have hρβ : β / 4 ≤ ρ := by
    rw [hρdef, le_div_iff₀ (by positivity)]
    have hsub := choose_sub_ratio hw (show k ≤ n by omega)
    rw [← hβdef] at hsub
    have hcb : (n.choose (k - w) : ℝ) ≤ binomSum n (k - w) := by
      exact_mod_cast choose_le_binomSum n (k - w)
    calc β / 4 * (2 * binomSum n k) ≤ β / 4 * (2 * (2 * n.choose k)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = β * n.choose k := by ring
      _ ≤ binomSum n (k - w) := hsub.trans hcb
  have hpow : (1 - ρ) ^ r ≤ Real.exp (-((r : ℝ) / 4 * β)) := by
    calc (1 - ρ) ^ r ≤ Real.exp (-ρ) ^ r := by
          refine pow_le_pow_left₀ (by linarith) ?_ r
          linarith [Real.add_one_le_exp (-ρ)]
      _ = Real.exp (r * -ρ) := (Real.exp_nat_mul (-ρ) r).symm
      _ ≤ Real.exp (-((r : ℝ) / 4 * β)) := by
          rw [Real.exp_le_exp]
          have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          nlinarith
  calc (1 - ρ) ^ r * binomSum n k ≤ Real.exp (-((r : ℝ) / 4 * β)) * (2 * n.choose k) :=
        mul_le_mul hpow hHle hHk.le (Real.exp_pos _).le
    _ = 2 * n.choose k * Real.exp (-((r : ℝ) / 4 * β)) := by ring

end B0014
