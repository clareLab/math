module

public import B0037.ByRanks
public import Mathlib.Data.Nat.Cast.Order.Field

@[expose] public section

namespace B0037

open Module Statements Filter Topology

noncomputable section

universe u v w

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]

section Sums

variable {t : ℕ} (A : Fin t → FinMod.{u, v, w} K R) {ι : Type*} [Fintype ι] (τ : ι → Fin t)

open Classical in
def supportedEquiv (S : Finset ι) : supported A τ S ≃ₗ[R] (∀ i : ↥S, (A (τ i.1)).carrier) where
  toFun x i := x.1 i.1
  invFun y := ⟨fun i => if h : i ∈ S then y ⟨i, h⟩ else 0, fun i hi => by simp [hi]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext (funext fun i => by
    by_cases h : i ∈ S
    · simp [h]
    · simp [h, (mem_supported A τ).mp x.2 i h])
  right_inv y := funext fun i => by simp [i.2]

omit [Fintype ι] in
theorem sum_subtype_fiberwise (S : Finset ι) (g : Fin t → ℕ) :
    ∑ i : ↥S, g (τ i.1) = ∑ c, (S.filter fun i => τ i = c).card * g c := by
  classical
  rw [Finset.sum_coe_sort S (fun i => g (τ i)), ← Finset.sum_fiberwise S τ (fun i => g (τ i))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g c) (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
    Finset.sum_const, smul_eq_mul]

omit [Fintype ι] in
theorem rankOn_supported (S : Finset ι) {κ μ : Type*} [Fintype κ] [Fintype μ] (X : Matrix κ μ R) :
    rankOn K (supported A τ S) X =
      ∑ c, (S.filter fun i => τ i = c).card * rankOn K (A c).carrier X := by
  rw [rankOn_congr (supportedEquiv A τ S), rankOn_pi]
  exact sum_subtype_fiberwise τ S (fun c => rankOn K (A c).carrier X)

omit [Fintype ι] in
theorem finrank_supported (S : Finset ι) :
    finrank K (supported A τ S) = ∑ c, (S.filter fun i => τ i = c).card * (A c).dim := by
  rw [((supportedEquiv A τ S).restrictScalars K).finrank_eq, Module.finrank_pi_fintype]
  exact sum_subtype_fiberwise τ S (fun c => (A c).dim)

def sumMod (d : Fin t → ℕ) : FinMod.{u, v, w} K R := ⟨∀ c, Fin (d c) → (A c).carrier⟩

theorem rankOn_sumMod (d : Fin t → ℕ) {κ μ : Type*} [Fintype κ] [Fintype μ] (X : Matrix κ μ R) :
    rankOn K (sumMod A d).carrier X = ∑ c, d c * rankOn K (A c).carrier X := by
  change rankOn K (∀ c, Fin (d c) → (A c).carrier) X = _
  rw [rankOn_pi]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact rankOn_pow (A c).carrier (d c) X

theorem dim_sumMod (d : Fin t → ℕ) : (sumMod A d).dim = ∑ c, d c * (A c).dim := by
  change finrank K (∀ c, Fin (d c) → (A c).carrier) = _
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Module.finrank_pi_fintype]
  simp [FinMod.dim]

end Sums

theorem exists_submodule_normRank_eq [Fintype K] [FiniteDimensional K R]
    (hall : Hyperfinite (Set.univ : Set (FinMod.{u, v, w} K R))) {lam : ℝ} (hlam : 0 < lam)
    (hlam1 : lam < 1) :
    ∃ (s n₁ : ℕ) (Q : Fin s → FinMod.{u, v, w} K R), (∀ j, 0 < (Q j).dim) ∧
      ∀ M : FinMod.{u, v, w} K R, n₁ ≤ M.dim → ∃ (j : Fin s) (C : Submodule R M.carrier),
        (1 - lam) * M.dim ≤ finrank K C ∧ normRank (M.ofSubmodule C) = normRank (Q j) := by
  classical
  obtain ⟨t, L, A, hA, hlist⟩ :=
    Hyperfinite.exists_list (K := K) hall (η := lam / 2) (by positivity)
  obtain ⟨a, ha1, haL⟩ : ∃ a : ℕ, 1 ≤ a ∧ L ≤ a := ⟨max 1 L, le_max_left _ _, le_max_right _ _⟩
  have hAa : ∀ c, (A c).dim ≤ a := fun c => (hA c).trans haL
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = ⌈4 * ((t + 1 : ℕ) : ℝ) * a / lam⌉₊ := ⟨_, rfl⟩
  let Idx := {d : Fin t → Fin (D + 1) // 0 < ∑ c, (d c : ℕ) * (A c).dim}
  let e := Fintype.equivFin Idx
  refine ⟨Fintype.card Idx, D, fun k => sumMod A (fun c => ((e.symm k).1 c : ℕ)), fun k => ?_,
    fun M hM => ?_⟩
  · rw [dim_sumMod]
    exact (e.symm k).2
  obtain ⟨s, τ, j, hj, hjr⟩ := hlist M trivial
  have hDr : 4 * ((t + 1 : ℕ) : ℝ) * a / lam ≤ D := by rw [hDdef]; exact Nat.le_ceil _
  have hMD : (D : ℝ) ≤ M.dim := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M.dim := by
    have : (0 : ℝ) < 4 * ((t + 1 : ℕ) : ℝ) * a / lam := by positivity
    linarith
  obtain ⟨l, hldef⟩ : ∃ l : ℕ, l = ⌊lam * M.dim / (2 * ((t + 1 : ℕ) : ℝ) * a)⌋₊ := ⟨_, rfl⟩
  have hx2 : 2 ≤ lam * M.dim / (2 * ((t + 1 : ℕ) : ℝ) * a) := by
    rw [le_div_iff₀ (by positivity)]
    have : 4 * ((t + 1 : ℕ) : ℝ) * a ≤ lam * M.dim := by
      have h := (div_le_iff₀ hlam).mp (hDr.trans hMD)
      linarith
    linarith
  have hl1 : 1 ≤ l := by
    rw [hldef]
    exact Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl1
  have hlle : (l : ℝ) ≤ lam * M.dim / (2 * ((t + 1 : ℕ) : ℝ) * a) := by
    rw [hldef]
    exact Nat.floor_le (by positivity)
  have hlge : lam * M.dim / (2 * ((t + 1 : ℕ) : ℝ) * a) - 1 ≤ l := by
    rw [hldef]
    exact (Nat.sub_one_lt_floor _).le
  let m : Fin t → ℕ := mult τ
  let d : Fin t → ℕ := fun c => if (A c).dim = 0 then 0 else m c / l
  have hdl : ∀ c, l * d c ≤ m c := by
    intro c
    simp only [d]
    split_ifs
    · simp
    · exact Nat.mul_div_le _ _
  have hBs : finrank K (Bs A τ) = ∑ c, m c * (A c).dim := finrank_Bs_eq A τ
  have hjB : finrank K (LinearMap.range j) = finrank K (Bs A τ) := by
    have := LinearMap.finrank_range_of_inj (f := j.restrictScalars K) hj
    rw [LinearMap.range_restrictScalars] at this
    exact this
  have hBM : finrank K (Bs A τ) ≤ M.dim := by
    rw [← hjB]
    exact finrank_submodule_le (K := K) (LinearMap.range j)
  have hmle : ∀ c, 0 < (A c).dim → m c ≤ M.dim := by
    intro c hc
    have h1 : m c * 1 ≤ m c * (A c).dim := Nat.mul_le_mul_left _ hc
    have h2 : m c * (A c).dim ≤ ∑ c', m c' * (A c').dim :=
      Finset.single_le_sum (f := fun c' => m c' * (A c').dim) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ c)
    omega
  have hdD : ∀ c, d c ≤ D := by
    intro c
    simp only [d]
    split_ifs with h0
    · exact Nat.zero_le _
    · have hm := hmle c (Nat.pos_of_ne_zero h0)
      have h1 : ((m c / l : ℕ) : ℝ) ≤ (m c : ℝ) / l := Nat.cast_div_le
      have h2 : (m c : ℝ) / l ≤ M.dim / l :=
        div_le_div_of_nonneg_right (by exact_mod_cast hm) hlpos.le
      have h3 : (M.dim : ℝ) / l ≤ 4 * ((t + 1 : ℕ) : ℝ) * a / lam := by
        rw [div_le_div_iff₀ hlpos hlam]
        have h4 : lam * M.dim / (2 * ((t + 1 : ℕ) : ℝ) * a) / 2 ≤ l := by linarith
        rw [div_div, div_le_iff₀ (by positivity)] at h4
        nlinarith
      have h5 : ((m c / l : ℕ) : ℝ) ≤ D := by linarith
      exact_mod_cast h5
  have hsel : ∀ c, ∃ Sc ⊆ Finset.univ.filter (fun i => τ i = c), Sc.card = l * d c := by
    intro c
    exact Finset.exists_subset_card_eq (hdl c)
  choose Sc hSc hScard using hsel
  let S : Finset (Fin s) := Finset.univ.biUnion Sc
  have hSfib : ∀ c, S.filter (fun i => τ i = c) = Sc c := by
    intro c
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨c', hc'⟩, rfl⟩
      have := (Finset.mem_filter.mp (hSc c' hc')).2
      rw [this]
      exact hc'
    · intro hi
      exact ⟨⟨c, hi⟩, (Finset.mem_filter.mp (hSc c hi)).2⟩
  let C := (supported A τ S).map j
  have eC : supported A τ S ≃ₗ[R] C := Submodule.equivMapOfInjective j hj (supported A τ S)
  have hCdim : finrank K C = l * ∑ c, d c * (A c).dim := by
    rw [← (eC.restrictScalars K).finrank_eq, finrank_supported, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hSfib, hScard, mul_assoc]
  have hCrank : ∀ X : Mat R,
      rankOn K C X.2.2 = l * ∑ c, d c * rankOn K (A c).carrier X.2.2 := by
    intro X
    rw [← rankOn_congr eC, rankOn_supported, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hSfib, hScard, mul_assoc]
  have hgap : finrank K (Bs A τ) ≤ finrank K C + t * l * a := by
    rw [hBs, hCdim, Finset.mul_sum]
    have hterm : ∀ c, m c * (A c).dim ≤ l * (d c * (A c).dim) + l * a := by
      intro c
      simp only [d]
      split_ifs with h0
      · rw [h0]
        simp
      · have hmod : m c = l * (m c / l) + m c % l := (Nat.div_add_mod _ _).symm
        have hlt : m c % l < l := Nat.mod_lt _ hl1
        have hdim := hAa c
        calc m c * (A c).dim = (l * (m c / l) + m c % l) * (A c).dim := by rw [← hmod]
          _ = l * (m c / l * (A c).dim) + m c % l * (A c).dim := by ring
          _ ≤ l * (m c / l * (A c).dim) + l * a :=
            Nat.add_le_add_left (Nat.mul_le_mul hlt.le hdim) _
    calc ∑ c, m c * (A c).dim ≤ ∑ c, (l * (d c * (A c).dim) + l * a) :=
          Finset.sum_le_sum fun c _ => hterm c
      _ = ∑ c, l * (d c * (A c).dim) + t * l * a := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_assoc]
  have hCbound : (1 - lam) * M.dim ≤ finrank K C := by
    have h1 : (finrank K (Bs A τ) : ℝ) ≤ finrank K C + t * l * a := by exact_mod_cast hgap
    have h2 : (1 - lam / 2) * M.dim ≤ (finrank K (Bs A τ) : ℝ) := hjB ▸ hjr
    have h3 : (t : ℝ) * l * a ≤ lam * M.dim / 2 := by
      have h4 : (l : ℝ) * (2 * ((t + 1 : ℕ) : ℝ) * a) ≤ lam * M.dim :=
        (le_div_iff₀ (by positivity)).mp hlle
      push_cast at h4 ⊢
      nlinarith [mul_nonneg hlpos.le ha0.le]
    linarith
  have hsumpos : 0 < ∑ c, d c * (A c).dim := by
    have h1 : (0 : ℝ) < finrank K C := by nlinarith
    have h2 : 0 < finrank K C := by exact_mod_cast h1
    rw [hCdim] at h2
    exact Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at h2; exact lt_irrefl 0 h2
  let dk : Idx := ⟨fun c => ⟨d c, Nat.lt_succ_of_le (hdD c)⟩, hsumpos⟩
  refine ⟨e dk, C, hCbound, ?_⟩
  funext X
  simp only [Equiv.symm_apply_apply]
  rw [normRank_eq, normRank_eq]
  change (rankOn K C X.2.2 : ℝ) / (finrank K C : ℕ) =
    (rankOn K (sumMod A d).carrier X.2.2 : ℝ) / (sumMod A d).dim
  rw [hCrank, hCdim, rankOn_sumMod, dim_sumMod]
  push_cast
  rw [mul_div_mul_left _ _ hlpos.ne']

theorem stable_testable : Statements.StableTestable.{u, v, w} := by
  intro K R _ _ _ _ _ hall p hp ε hε
  classical
  obtain ⟨-, hiso, hsub, hlim⟩ := hp
  obtain ⟨δ₁, hδ₁, hδ₁p⟩ := hsub (ε / 8) (by positivity)
  obtain ⟨t, T, δ₂', hδ₂', hfin⟩ := epsClose_of_normRank_close hall δ₁ hδ₁
  obtain ⟨δ₂, hδ₂def⟩ : ∃ δ₂ : ℝ, δ₂ = min δ₂' (1 / 2) := ⟨_, rfl⟩
  have hδ₂0 : 0 < δ₂ := by rw [hδ₂def]; exact lt_min hδ₂' (by norm_num)
  have hδ₂le : δ₂ ≤ δ₂' := by rw [hδ₂def]; exact min_le_left _ _
  have hclose : ∀ M N : FinMod.{u, v, w} K R, 0 < N.dim →
      1 - δ₂ ≤ (M.dim : ℝ) / N.dim → (M.dim : ℝ) / N.dim ≤ 1 + δ₂ →
      (∀ i, |normRank M (T i) - normRank N (T i)| < δ₂) → |p M - p N| < ε / 4 := by
    intro M N hN h1 h2 h3
    obtain ⟨P, Q, ⟨φ⟩, hP, hQ⟩ := hfin M trivial N hN (by linarith) (by linarith)
      fun i => lt_of_lt_of_le (h3 i) hδ₂le
    have e1 := hδ₁p M P hP
    have e2 := hδ₁p N Q hQ
    have e3 : p (M.ofSubmodule P) = p (N.ofSubmodule Q) := hiso _ _ ⟨φ⟩
    rw [abs_lt] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  obtain ⟨w, hw1, hwT⟩ : ∃ w : ℕ, 1 ≤ w ∧ ∀ i, (T i).2.1 + 1 ≤ w :=
    ⟨∑ i, ((T i).2.1 + 1) + 1, Nat.le_add_left _ _, fun i => (Finset.single_le_sum
      (f := fun i => (T i).2.1 + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_succ _)⟩
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw1
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = min (1 / 2) (δ₂ / (4 * w)) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by
    rw [hlamdef]
    exact lt_min (by norm_num) (div_pos hδ₂0 (by positivity))
  have hlam1 : lam < 1 := by rw [hlamdef]; exact (min_le_left _ _).trans_lt (by norm_num)
  have hlamw : (w : ℝ) * lam ≤ δ₂ / 4 := by
    have h := mul_le_mul_of_nonneg_left (show lam ≤ δ₂ / (4 * w) by
      rw [hlamdef]; exact min_le_right _ _) hw0.le
    rwa [mul_div_assoc', mul_comm (4 : ℝ) w, mul_div_mul_left _ _ hw0.ne'] at h
  obtain ⟨s, n₁, Q, hQpos, hsubm⟩ := exists_submodule_normRank_eq hall hlam0 hlam1
  choose v hv using fun j => hlim (Q j)
  have hcj : ∀ j, ∃ c : ℕ, ∀ k ≥ c, |p ((Q j).pow k) - v j| < ε / 4 := by
    intro j
    obtain ⟨c, hc⟩ := Metric.tendsto_atTop.mp (hv j) (ε / 4) (by positivity)
    exact ⟨c, fun k hk => by simpa [Real.dist_eq] using hc k hk⟩
  choose cj hcj using hcj
  let n : ℕ := max 1 (max n₁ (max (Finset.univ.sup fun j => ⌈(1 + δ₂) * (Q j).dim / δ₂⌉₊)
    (Finset.univ.sup fun j => (cj j + 1) * (Q j).dim)))
  let F : (Fin t → ℝ) → ℝ := fun x =>
    if h : ∃ j, ∀ i, |x i - normRank (Q j) (T i)| ≤ δ₂ / 2 then v h.choose else 0
  refine ⟨δ₂ / 4, t, T, n, F, div_pos hδ₂0 (by norm_num), le_max_left _ _,
    fun M hM x hx => ?_⟩
  have hn₁ : n₁ ≤ M.dim := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hMpos : 0 < M.dim := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_left _ _) hM)
  have hMd : (0 : ℝ) < M.dim := by exact_mod_cast hMpos
  obtain ⟨j₀, C, hC, hCr⟩ := hsubm M hn₁
  have hCpos : 0 < finrank K C := by
    have : (0 : ℝ) < finrank K C := by nlinarith
    exact_mod_cast this
  have hsubm_close : ∀ i, |normRank M (T i) - normRank (Q j₀) (T i)| ≤ δ₂ / 4 := by
    intro i
    have h := normRank_submodule_sub M C hCpos (T i)
    rw [hCr] at h
    refine h.trans ?_
    have hcol : ((T i).2.1 : ℝ) + 1 ≤ w := by exact_mod_cast hwT i
    have hgap : (M.dim : ℝ) - finrank K C ≤ lam * M.dim := by linarith
    have hgap0 : (0 : ℝ) ≤ (M.dim : ℝ) - finrank K C := by
      have := finrank_submodule_le (K := K) C
      have : (finrank K C : ℝ) ≤ M.dim := by exact_mod_cast this
      linarith
    rw [div_le_iff₀ hMd]
    calc (((T i).2.1 : ℝ) + 1) * ((M.dim : ℝ) - finrank K C) ≤ w * (lam * M.dim) :=
          mul_le_mul hcol hgap hgap0 hw0.le
      _ = (w * lam) * M.dim := by ring
      _ ≤ δ₂ / 4 * M.dim := mul_le_mul_of_nonneg_right hlamw hMd.le
  have hex : ∃ j, ∀ i, |x i - normRank (Q j) (T i)| ≤ δ₂ / 2 := by
    refine ⟨j₀, fun i => ?_⟩
    have h1 := hx i
    have h2 := hsubm_close i
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  set j := hex.choose with hjdef
  have hj := hex.choose_spec
  have hFx : F x = v j := dite_eq_left hex
  have hMQ : ∀ i, |normRank M (T i) - normRank (Q j) (T i)| < δ₂ := by
    intro i
    have h1 := hx i
    have h2 := hj i
    rw [abs_le] at h1 h2
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hQd := hQpos j
  have hQd' : (0 : ℝ) < (Q j).dim := by exact_mod_cast hQd
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ, c = M.dim / (Q j).dim := ⟨_, rfl⟩
  have hc1 : (cj j + 1) * (Q j).dim ≤ M.dim := by
    refine le_trans ?_ hM
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_sup (f := fun j => (cj j + 1) * (Q j).dim) (Finset.mem_univ j)
  have hcj1 : cj j + 1 ≤ c := by
    rw [hcdef]
    exact (Nat.le_div_iff_mul_le hQd).mpr hc1
  have hcpos : 0 < c := lt_of_lt_of_le (Nat.succ_pos _) hcj1
  have hcle : c * (Q j).dim ≤ M.dim := by rw [hcdef]; exact Nat.div_mul_le_self _ _
  have hclt : M.dim < c * (Q j).dim + (Q j).dim := by rw [hcdef]; exact Nat.lt_div_mul_add hQd
  have hratio : (1 + δ₂) * (Q j).dim / δ₂ ≤ M.dim := by
    have h1 : ⌈(1 + δ₂) * (Q j).dim / δ₂⌉₊ ≤ M.dim := by
      refine le_trans ?_ hM
      refine le_trans ?_ (le_max_right _ _)
      refine le_trans ?_ (le_max_right _ _)
      refine le_trans ?_ (le_max_left _ _)
      exact Finset.le_sup (f := fun j => ⌈(1 + δ₂) * (Q j).dim / δ₂⌉₊) (Finset.mem_univ j)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hpow_dim : ((Q j).pow c).dim = c * (Q j).dim := by
    change finrank K (Fin c → (Q j).carrier) = _
    rw [Module.finrank_pi_fintype]
    simp [FinMod.dim]
  have hpow_pos : 0 < ((Q j).pow c).dim := by rw [hpow_dim]; exact Nat.mul_pos hcpos hQd
  have hpow_d : (0 : ℝ) < ((Q j).pow c).dim := by exact_mod_cast hpow_pos
  have hr1 : 1 - δ₂ ≤ (M.dim : ℝ) / ((Q j).pow c).dim := by
    rw [le_div_iff₀ hpow_d, hpow_dim]
    have : ((c * (Q j).dim : ℕ) : ℝ) ≤ M.dim := by exact_mod_cast hcle
    push_cast at this ⊢
    nlinarith [mul_nonneg hδ₂0.le (by positivity : (0 : ℝ) ≤ (c : ℝ) * (Q j).dim)]
  have hr2 : (M.dim : ℝ) / ((Q j).pow c).dim ≤ 1 + δ₂ := by
    rw [div_le_iff₀ hpow_d, hpow_dim]
    have h1 : (M.dim : ℝ) < c * (Q j).dim + (Q j).dim := by exact_mod_cast hclt
    have h2 : (1 + δ₂) * (Q j).dim ≤ δ₂ * M.dim := by
      rw [div_le_iff₀ hδ₂0] at hratio
      linarith
    push_cast
    nlinarith [mul_lt_mul_of_pos_left h1 (by linarith : (0 : ℝ) < 1 + δ₂)]
  have hrk : normRank ((Q j).pow c) = normRank (Q j) := normRank_pow (Q j) hcpos
  have h4 := hclose M ((Q j).pow c) hpow_pos hr1 hr2 fun i => by rw [hrk]; exact hMQ i
  have h5 := hcj j c (by omega)
  rw [hFx]
  rw [abs_lt] at h4 h5
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

end

end B0037
