module

public import B0179.Profile.Extension

@[expose] public noncomputable section

namespace B0179

open B0177

namespace RankProfile

open B0177.RankProfile

open Matrix PPFormula

universe u

variable {N : ℕ}

def scaled (k : ℕ) (a : Form N) : Form N := fun S => k * a S

theorem evaluate_scaled (k : ℕ) (a : Form N) (h : Profile N) :
    evaluate (scaled k a) h = k * evaluate a h := by
  simp only [evaluate, scaled, Int.cast_mul, Int.cast_natCast, Finset.mul_sum, mul_assoc]

theorem ExactRatio.mul {D : Set (Profile N)} {a b : Form N} {α : ℝ} (h : ExactRatio D a b α)
    {k : ℕ} (hk : 0 < k) : ExactRatio D (scaled k a) b (k * α) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  constructor
  · intro t ht
    rw [evaluate_scaled, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.1 t ht) hk'.le
  · intro ε hε
    obtain ⟨t, ht, hb, ha⟩ := h.2 _ (div_pos hε hk')
    refine ⟨t, ht, hb, ?_⟩
    rw [evaluate_scaled]
    have := mul_lt_mul_of_pos_left ha hk'
    rwa [← mul_assoc, mul_add, mul_div_cancel₀ _ hk'.ne'] at this

theorem UpperSemicomputable.div_nat {α : ℝ} (h : UpperSemicomputable α)
    {k : ℕ} (hk : 0 < k) : UpperSemicomputable (α / k) := by
  obtain ⟨s, hs, ha, ht⟩ := h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let t (i : ℕ) := ((s i).1, ((s i).2 + 1) * k - 1)
  have hc : Computable t := by
    have H : Primrec (fun p : ℕ × ℕ => (p.1, (p.2 + 1) * k - 1)) :=
      Primrec.fst.pair (Primrec.nat_sub.comp
        (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) (Primrec.const k))
        (Primrec.const 1))
    exact H.to_comp.comp hs
  have he : (fun i => ((t i).1 : ℝ) / ((t i).2 + 1)) =
      fun i => ((s i).1 : ℝ) / ((s i).2 + 1) / k := by
    funext i
    have hpos : 1 ≤ ((s i).2 + 1) * k := Nat.mul_pos (Nat.succ_pos _) hk
    simp only [t, Nat.cast_sub hpos, Nat.cast_one, sub_add_cancel, Nat.cast_mul,
      Nat.cast_add, div_mul_eq_div_div]
  refine ⟨t, hc, ?_⟩
  dsimp only
  rw [he]
  exact ⟨fun i j hij => div_le_div_of_nonneg_right (ha hij) hk'.le, ht.div_const _⟩

theorem optimalRatio_of_unitInterval
    (H : ∀ α : ℝ, 0 ≤ α → UpperSemicomputable α → α ≤ 1 → HasOptimalRatio.{u} α) :
    ∀ α : ℝ, 0 ≤ α → UpperSemicomputable α → HasOptimalRatio.{u} α := by
  intro α hα hs
  obtain ⟨k, hk⟩ := exists_nat_gt α
  have hk' := hα.trans_lt hk
  have hpos : 0 < k := by exact_mod_cast hk'
  obtain ⟨N, a, b, hg, he⟩ := H (α / k) (div_nonneg hα hk'.le) (hs.div_nat hpos)
    ((div_le_one hk').mpr hk.le)
  refine ⟨N, scaled k a, b, fun h hh => ?_, ?_⟩
  · rw [evaluate_scaled]
    exact ⟨mul_nonneg hk'.le (hg h hh).1, (hg h hh).2⟩
  · simpa only [mul_div_cancel₀ _ hk'.ne'] using he.mul hpos

def total : Form 1 := fun S => if S = Finset.univ then 1 else 0

theorem evaluate_total (h : Profile 1) : evaluate total h = h Finset.univ := by
  simp [evaluate, total, ite_mul]

theorem exists_positive_total_of_field (K : Type u) [Field K] :
    ∃ h ∈ regularProfiles.{u} 1, 0 < evaluate total h := by
  let r := fieldRank K
  let A : Fin 1 → RM K 1 1 := fun _ => 1
  let n : Fin 1 → ℕ := fun _ => 1
  refine ⟨profile r (n := n) A, mem_regularProfiles_of_algebra r (n := n) A K, ?_⟩
  rw [evaluate_total, ← dim_sumImage]
  have hi : (top (Fin 1) : PPFormula K (Fin 1)).Implies (sumImage (n := n) A Finset.univ) := by
    intro M _ _ x _
    have h := mem_sumImage (n := n) A Finset.univ 0 (Finset.mem_univ _) x
    rwa [show A 0 = 1 from rfl, one_smulVec] at h
  have hd := dim_le_of_implies r hi
  rw [dim_top, Fintype.card_fin, Nat.cast_one] at hd
  exact one_pos.trans_le hd

theorem rational_optimalRatio (p q : ℕ) (hq : 0 < q) :
    OptimalRatioAt.{u} ((p : ℝ) / q) 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have he (h : Profile 1) :
      (p : ℝ) / q * evaluate (scaled q total) h = evaluate (scaled p total) h := by
    rw [evaluate_scaled, evaluate_scaled, ← mul_assoc, div_mul_cancel₀ _ hq'.ne']
  unfold OptimalRatioAt
  simp only [regularRankProfiles.{u} 1, and_self]
  refine ⟨scaled p total, scaled q total, fun h hh => ?_, fun h _ => (he h).le, ?_⟩
  · have h0 := hh.2.1 ∅ Finset.univ (Finset.empty_subset _)
    rw [hh.1] at h0
    rw [evaluate_scaled, evaluate_scaled, evaluate_total]
    exact ⟨mul_nonneg (Nat.cast_nonneg _) h0, mul_nonneg hq'.le h0⟩
  · intro ε hε
    let K := ULift.{u} ℚ
    obtain ⟨t, ht, h⟩ := @exists_positive_total_of_field K (Equiv.ulift : K ≃ ℚ).field
    have hp : 0 < evaluate (scaled q total) t := by rw [evaluate_scaled]; exact mul_pos hq' h
    exact ⟨t, ht, hp, by rw [add_mul, he]; exact lt_add_of_pos_right _ (mul_pos hε hp)⟩

theorem OptimalRatioAt.pos {α : ℝ} (h : OptimalRatioAt.{u} α N) : 0 < N := by
  by_contra! hn
  obtain rfl := Nat.eq_zero_of_le_zero hn
  obtain ⟨a, b, _, he, _⟩ := h
  obtain ⟨t, ht, hb, _⟩ := he.2 1 one_pos
  have hz (S : Finset (Fin 0)) : t S = 0 := by
    rw [show S = ∅ from Finset.eq_empty_of_forall_notMem fun i => Fin.elim0 i]
    exact (regularProfiles_polymatroid ht).1
  simp [evaluate, hz] at hb

end RankProfile

end B0179
