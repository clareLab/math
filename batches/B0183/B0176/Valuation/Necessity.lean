module

public import B0176.Valuation.Incoherence
public import Mathlib.Data.Fintype.Lattice

@[expose] public section

noncomputable section

namespace B0176

open Finset

universe u v

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)}

theorem mul_inv_mem_integer_iff {x y : K} (hy : y ≠ 0) :
    x * y⁻¹ ∈ integer v ↔ v y ≤ v x := by
  constructor
  · intro h
    have e := v.map_mul (x * y⁻¹) y
    rw [inv_mul_cancel_right₀ hy] at e
    rw [e]
    exact le_add_of_nonneg_left h
  · intro h
    show 0 ≤ v (x * y⁻¹)
    refine nonneg_of_le_mul v (y := y) ((v.ne_top_iff).mpr hy) ?_
    rw [inv_mul_cancel_right₀ hy]
    exact h

theorem ne_zero_of_val_eq {x : K} {γ : Γ} (h : v x = γ) : x ≠ 0 := by
  intro h0
  rw [h0, v.map_zero] at h
  exact WithTop.top_ne_coe h

theorem mem_integer_of_val_eq {x : K} {γ : Γ} (h : v x = γ) (hγ : 0 ≤ γ) : x ∈ integer v := by
  show 0 ≤ v x
  rw [h, ← WithTop.coe_zero, WithTop.coe_le_coe]
  exact hγ

theorem val_le_val_sum {m : ℕ} (C d : Fin m → K) (hd : ∀ l, d l ∈ integer v) {μ : WithTop Γ}
    (hμ : ∀ l, μ ≤ v (C l)) : μ ≤ v (∑ l, C l * d l) := by
  refine v.map_le_sum fun l _ => ?_
  rw [v.map_mul]
  exact le_add_of_le_of_nonneg (hμ l) (hd l)

theorem exists_min_val {m : ℕ} (C : Fin m → K) (hC : ∃ l, C l ≠ 0) :
    ∃ (l : Fin m) (π : Γ), v (C l) = π ∧ ∀ l', (π : WithTop Γ) ≤ v (C l') := by
  obtain ⟨l₀, hl₀⟩ := hC
  have : Nonempty (Fin m) := ⟨l₀⟩
  obtain ⟨l, hl⟩ := Finite.exists_min fun l => v (C l)
  have hne : v (C l) ≠ ⊤ := ne_top_of_le_ne_top ((v.ne_top_iff).mpr hl₀) (hl l₀)
  obtain ⟨π, hπ⟩ := WithTop.ne_top_iff_exists.mp hne
  exact ⟨l, π, hπ.symm, fun l' => hπ ▸ hl l'⟩

theorem interpolationOver_of_finitelyGeneratedInterpolation (hsurj : ∀ γ : Γ, ∃ x, v x = γ)
    (h : FinitelyGeneratedInterpolation v 1) : InterpolationOver Γ ℕ := by
  intro α β hαβ
  let α' : ℕ → Γ := fun i => max (α i) (α 0) - α 0
  let β' : ℕ → Γ := fun j => β j - α 0
  choose y hy using fun i => hsurj (α' i)
  choose z hz using fun j => hsurj (β' j)
  have hle : ∀ i j, α' i ≤ β' j := fun i j => sub_le_sub_right (max_le (hαβ i j) (hαβ 0 j)) _
  have hβ0 : ∀ j, 0 ≤ β' j := fun j => sub_nonneg.mpr (hαβ 0 j)
  have hy0 : ∀ i, y i ≠ 0 := fun i => ne_zero_of_val_eq (hy i)
  have hz0 : ∀ j, z j ≠ 0 := fun j => ne_zero_of_val_eq (hz j)
  have hmem : ∀ i j, z j * (y i)⁻¹ ∈ integer v := fun i j => by
    rw [mul_inv_mem_integer_iff (hy0 i), hy i, hz j, WithTop.coe_le_coe]
    exact hle i j
  obtain ⟨m, C, -, hCl, hd⟩ := h (fun i _ => (y i)⁻¹) (fun j _ => z j)
    (fun j _ => mem_integer_of_val_eq (hz j) (hβ0 j))
    ⟨z 0, hz0 0, mem_integer_of_val_eq (hz 0) (hβ0 0), fun i _ => hmem i 0⟩
    (fun i j => by
      rw [Fin.sum_univ_one, mul_comm]
      exact hmem i j)
  obtain ⟨d₀, hd₀V, hd₀⟩ := hd 0
  have hex : ∃ l, C l 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have e := hd₀ 0
    simp only [hall, zero_mul, Finset.sum_const_zero] at e
    exact hz0 0 e
  obtain ⟨l, π, hπ, hmin⟩ := exists_min_val (v := v) (fun l => C l 0) hex
  refine ⟨π + α 0, fun i => ?_, fun j => ?_⟩
  · have h1 := hCl i l
    rw [Fin.sum_univ_one, mul_comm, mul_inv_mem_integer_iff (hy0 i), hy i, hπ,
      WithTop.coe_le_coe] at h1
    calc α i ≤ max (α i) (α 0) := le_max_left _ _
      _ = α' i + α 0 := (sub_add_cancel _ _).symm
      _ ≤ π + α 0 := add_le_add h1 le_rfl
  · obtain ⟨d, hdV, hdj⟩ := hd j
    have h2 : (π : WithTop Γ) ≤ v (z j) := by
      rw [hdj 0]
      exact val_le_val_sum (fun l => C l 0) d hdV hmin
    rw [hz j, WithTop.coe_le_coe] at h2
    calc π + α 0 ≤ β' j + α 0 := add_le_add h2 le_rfl
      _ = β j := sub_add_cancel _ _

theorem nestedBallsCondition_of_finitelyGeneratedInterpolation (hsurj : ∀ γ : Γ, ∃ x, v x = γ)
    (h : FinitelyGeneratedInterpolation v 2) : NestedBallsCondition v := by
  intro c ρ hanti hbdd hempty
  have hmem : ∀ i j, i ≤ j → (ρ i : WithTop Γ) ≤ v (c j - c i) := by
    intro i j hij
    have hj : c j ∈ closedBall v (c j) (ρ j) := by
      show (ρ j : WithTop Γ) ≤ v (c j - c j)
      rw [sub_self, v.map_zero]
      exact le_top
    exact hanti hij hj
  have hmono : Monotone ρ := by
    intro i j hij
    by_contra hlt
    push Not at hlt
    obtain ⟨t, ht⟩ := hsurj (ρ j)
    have h1 : c j + t ∈ closedBall v (c j) (ρ j) := by
      show (ρ j : WithTop Γ) ≤ v (c j + t - c j)
      rw [add_sub_cancel_left, ht]
    have h2 : (ρ i : WithTop Γ) ≤ v (c j + t - c i) := hanti hij h1
    have h4 := v.map_le_sub h2 (hmem i j hij)
    rw [show c j + t - c i - (c j - c i) = t by ring, ht, WithTop.coe_le_coe] at h4
    exact absurd h4 (not_le.mpr hlt)
  have hnomax : ∀ n, ∃ m, ρ n < ρ m := by
    intro n
    by_contra hn
    push Not at hn
    have hc : c n ∈ ⋂ i, closedBall v (c i) (ρ i) := by
      refine Set.mem_iInter.mpr fun i => ?_
      rcases le_total i n with hin | hni
      · exact hmem i n hin
      · show (ρ i : WithTop Γ) ≤ v (c n - c i)
        rw [v.map_sub_swap]
        exact le_trans (WithTop.coe_le_coe.mpr (hn i)) (hmem n i hni)
    rw [hempty] at hc
    exact hc
  let D : AddSubgroup Γ :=
    { carrier := {γ | ∀ n, ∃ m, |γ| < ρ m - ρ n}
      zero_mem' := fun n => by
        obtain ⟨m, hm⟩ := hnomax n
        exact ⟨m, by rw [abs_zero]; exact sub_pos.mpr hm⟩
      add_mem' := fun {x y} hx hy n => by
        obtain ⟨m, hm⟩ := hx n
        obtain ⟨m', hm'⟩ := hy m
        refine ⟨m', ?_⟩
        calc |x + y| ≤ |x| + |y| := abs_add_le x y
          _ < (ρ m - ρ n) + (ρ m' - ρ m) := add_lt_add hm hm'
          _ = ρ m' - ρ n := by abel
      neg_mem' := fun {x} hx n => by
        rw [abs_neg]
        exact hx n }
  have hD : ∀ γ, γ ∈ D ↔ ∀ n, ∃ m, |γ| < ρ m - ρ n := fun γ => Iff.rfl
  by_cases hA : ∃ N, ∀ n ≥ N, ρ n - ρ N ∈ D
  · obtain ⟨N, hN⟩ := hA
    refine ⟨D, ρ N, N, ⟨fun x hx y hy z hz => ?_⟩, hN, fun d hd => ?_⟩
    · have hx' := (hD x).mp hx
      have hy' := (hD y).mp hy
      refine (hD z).mpr fun n => ?_
      have hz1 : |z| ≤ max |x| |y| := abs_le.mpr
        ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le x) hz.1),
          le_trans hz.2 (le_trans (le_abs_self y) (le_max_right _ _))⟩
      obtain ⟨m1, hm1⟩ := hx' n
      obtain ⟨m2, hm2⟩ := hy' n
      rcases le_total |x| |y| with hxy | hxy
      · exact ⟨m2, lt_of_le_of_lt (hz1.trans (max_eq_right hxy).le) hm2⟩
      · exact ⟨m1, lt_of_le_of_lt (hz1.trans (max_eq_left hxy).le) hm1⟩
    · obtain ⟨m, hm⟩ := (hD d).mp hd N
      refine ⟨m, ?_, ?_⟩
      · by_contra hmN
        push Not at hmN
        have h1 : ρ m - ρ N ≤ 0 := sub_nonpos.mpr (hmono hmN.le)
        exact absurd (lt_of_lt_of_le hm h1) (not_lt.mpr (abs_nonneg d))
      · have h1 : ρ N + |d| ≤ ρ m := by
          have := hm.le
          rw [le_sub_iff_add_le'] at this
          exact this
        exact le_trans (add_le_add le_rfl (le_abs_self d)) h1
  exfalso
  push Not at hA
  choose n hnN hnD using hA
  have hδ : ∀ N, 0 ≤ ρ (n N) - ρ N := fun N => sub_nonneg.mpr (hmono (hnN N))
  have hM : ∀ N, ∃ M, ∀ m, ρ m - ρ M ≤ ρ (n N) - ρ N := by
    intro N
    have h1 := hnD N
    rw [hD] at h1
    push Not at h1
    obtain ⟨M, hM⟩ := h1
    exact ⟨M, fun m => by
      have := hM m
      rwa [abs_of_nonneg (hδ N)] at this⟩
  choose M hMb using hM
  obtain ⟨e, he⟩ := hsurj (-ρ 0)
  have he0 : e ≠ 0 := ne_zero_of_val_eq he
  let c' : ℕ → K := fun i => (c i - c 0) * e
  have hc'v : ∀ i j, i ≤ j → ((ρ i - ρ 0 : Γ) : WithTop Γ) ≤ v (c' j - c' i) := by
    intro i j hij
    rw [show c' j - c' i = (c j - c i) * e by simp only [c']; ring, v.map_mul, he, sub_eq_add_neg,
      WithTop.coe_add]
    exact add_le_add (hmem i j hij) le_rfl
  have hc'V : ∀ i, c' i ∈ integer v := by
    intro i
    show 0 ≤ v ((c i - c 0) * e)
    rw [v.map_mul, he]
    calc (0 : WithTop Γ) = (ρ 0 : WithTop Γ) + ((-ρ 0 : Γ) : WithTop Γ) := by
          rw [← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]
      _ ≤ _ := add_le_add (hmem 0 i (Nat.zero_le i)) le_rfl
  choose b hb using fun i => hsurj (ρ i - ρ 0)
  have hb0 : ∀ i, b i ≠ 0 := fun i => ne_zero_of_val_eq (hb i)
  let ℓ : ℕ → Fin 2 → K := fun i => ![-(c' i) * (b i)⁻¹, (b i)⁻¹]
  have hcrit : ∀ i (w : Fin 2 → K), (∑ k, ℓ i k * w k) ∈ integer v ↔
      ((ρ i - ρ 0 : Γ) : WithTop Γ) ≤ v (w 1 - c' i * w 0) := by
    intro i w
    rw [show ∑ k, ℓ i k * w k = (w 1 - c' i * w 0) * (b i)⁻¹ by
      simp only [ℓ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring, mul_inv_mem_integer_iff (hb0 i), hb i]
  obtain ⟨β, hβ⟩ := hbdd
  have hρβ : ∀ i, ρ i ≤ β := fun i => hβ ⟨i, rfl⟩
  obtain ⟨a, ha⟩ := hsurj (β - ρ 0)
  have ha0 : a ≠ 0 := ne_zero_of_val_eq ha
  choose t ht using fun N => hsurj (ρ (n N) - ρ N)
  have htV : ∀ N, t N ∈ integer v := fun N => mem_integer_of_val_eq (ht N) (hδ N)
  let w : ℕ → Fin 2 → K := fun N => ![t N, c' (M N) * t N]
  have hwV : ∀ N k, w N k ∈ integer v := by
    intro N k
    fin_cases k
    · exact htV N
    · exact Subring.mul_mem _ (hc'V _) (htV N)
  have hℓw : ∀ i N, (∑ k, ℓ i k * w N k) ∈ integer v := by
    intro i N
    rw [hcrit]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show c' (M N) * t N - c' i * t N = (c' (M N) - c' i) * t N by ring, v.map_mul, ht N]
    rcases le_total i (M N) with hiM | hMi
    · exact le_add_of_le_of_nonneg (hc'v i (M N) hiM)
        (by rw [← WithTop.coe_zero, WithTop.coe_le_coe]; exact hδ N)
    · rw [v.map_sub_swap]
      calc ((ρ i - ρ 0 : Γ) : WithTop Γ) ≤ ((ρ (M N) - ρ 0 + (ρ (n N) - ρ N) : Γ) : WithTop Γ) := by
            rw [WithTop.coe_le_coe]
            have := hMb N i
            calc ρ i - ρ 0 = (ρ i - ρ (M N)) + (ρ (M N) - ρ 0) := by abel
              _ ≤ (ρ (n N) - ρ N) + (ρ (M N) - ρ 0) := add_le_add this le_rfl
              _ = _ := add_comm _ _
        _ = ((ρ (M N) - ρ 0 : Γ) : WithTop Γ) + ((ρ (n N) - ρ N : Γ) : WithTop Γ) :=
            WithTop.coe_add _ _
        _ ≤ _ := add_le_add (hc'v (M N) i hMi) le_rfl
  have haV : a ∈ integer v := mem_integer_of_val_eq ha (sub_nonneg.mpr (hρβ 0))
  have haℓ : ∀ i k, a * ℓ i k ∈ integer v := by
    intro i k
    have hle : v (b i) ≤ v a := by
      rw [hb i, ha, WithTop.coe_le_coe]
      exact sub_le_sub_right (hρβ i) _
    fin_cases k
    · show a * (-(c' i) * (b i)⁻¹) ∈ integer v
      rw [show a * (-(c' i) * (b i)⁻¹) = (-(a * c' i)) * (b i)⁻¹ by ring,
        mul_inv_mem_integer_iff (hb0 i), v.map_neg, v.map_mul]
      exact le_trans hle (le_add_of_nonneg_right (hc'V i))
    · show a * (b i)⁻¹ ∈ integer v
      rw [mul_inv_mem_integer_iff (hb0 i)]
      exact hle
  obtain ⟨m, C, hC, hCl, hd⟩ := h ℓ w hwV ⟨a, ha0, haV, haℓ⟩ hℓw
  have hball : ∀ l (π : Γ), v (C l 0) = π → ∃ n₀, ∀ j, ρ j - ρ n₀ ≤ π := by
    intro l π hπ
    by_contra hcon
    push Not at hcon
    have hp0 : C l 0 ≠ 0 := ne_zero_of_val_eq hπ
    have hπ0 : 0 ≤ π := by
      have := hC l 0
      change 0 ≤ v (C l 0) at this
      rw [hπ, ← WithTop.coe_zero, WithTop.coe_le_coe] at this
      exact this
    let x := C l 1 * (C l 0 * e)⁻¹ + c 0
    have hx : x ∈ ⋂ i, closedBall v (c i) (ρ i) := by
      refine Set.mem_iInter.mpr fun i => ?_
      obtain ⟨j, hj⟩ := hcon i
      have hij : i ≤ j := by
        by_contra hji
        push Not at hji
        have := sub_nonpos.mpr (hmono hji.le)
        exact absurd (lt_of_lt_of_le hj this) (not_lt.mpr hπ0)
      have h1 := (hcrit j (C l)).mp (hCl j l)
      have h2 : ((ρ i - ρ 0 + π : Γ) : WithTop Γ) ≤ v (C l 1 - c' i * C l 0) := by
        rw [show C l 1 - c' i * C l 0 = (C l 1 - c' j * C l 0) + (c' j - c' i) * C l 0 by ring]
        refine v.map_le_add (le_trans ?_ h1) ?_
        · rw [WithTop.coe_le_coe]
          calc ρ i - ρ 0 + π ≤ ρ i - ρ 0 + (ρ j - ρ i) := add_le_add le_rfl hj.le
            _ = ρ j - ρ 0 := by abel
        · rw [v.map_mul, hπ, WithTop.coe_add]
          exact add_le_add (hc'v i j hij) le_rfl
      have hpe : v (C l 0 * e) = ((π + -ρ 0 : Γ) : WithTop Γ) := by
        rw [v.map_mul, hπ, he, WithTop.coe_add]
      have hid : (x - c i) * (C l 0 * e) = C l 1 - c' i * C l 0 := by
        simp only [x, c']
        field_simp
        ring
      show (ρ i : WithTop Γ) ≤ v (x - c i)
      have h3 : v (x - c i) + ((π + -ρ 0 : Γ) : WithTop Γ) = v (C l 1 - c' i * C l 0) := by
        rw [← hpe, ← v.map_mul, hid]
      rw [← WithTop.add_le_add_iff_right (WithTop.coe_ne_top (a := π + -ρ 0)), h3,
        ← WithTop.coe_add]
      refine le_trans ?_ h2
      rw [WithTop.coe_le_coe]
      exact le_of_eq (by abel)
    rw [hempty] at hx
    exact hx
  obtain ⟨d₀, hd₀V, hd₀⟩ := hd 0
  have hex : ∃ l, C l 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have e0 := hd₀ 0
    simp only [w, Matrix.cons_val_zero, hall, zero_mul, Finset.sum_const_zero] at e0
    exact ne_zero_of_val_eq (ht 0) e0
  obtain ⟨l, π, hπ, hmin⟩ := exists_min_val (v := v) (fun l => C l 0) hex
  obtain ⟨n₀, hn₀⟩ := hball l π hπ
  obtain ⟨d, hdV, hdj⟩ := hd n₀
  have h2 : (π : WithTop Γ) ≤ v (t n₀) := by
    have e1 := hdj 0
    simp only [w, Matrix.cons_val_zero] at e1
    rw [e1]
    exact val_le_val_sum (fun l => C l 0) d hdV hmin
  rw [ht n₀, WithTop.coe_le_coe] at h2
  obtain ⟨m', hm'⟩ := hnomax (n n₀)
  have := hn₀ m'
  have h3 : ρ m' ≤ ρ (n n₀) := by
    calc ρ m' = (ρ m' - ρ n₀) + ρ n₀ := (sub_add_cancel _ _).symm
      _ ≤ (ρ (n n₀) - ρ n₀) + ρ n₀ := add_le_add (this.trans h2) le_rfl
      _ = ρ (n n₀) := sub_add_cancel _ _
  exact absurd hm' (not_lt.mpr h3)

end B0176
