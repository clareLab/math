module

public import B0114.Rank.Basic
public import B0114.Statements.Main

@[expose] public section

namespace B0114

open Matrix Module

section Infimum

theorem le_iInf_mul_iInf {ι κ : Type*} [Nonempty ι] [Nonempty κ] (f : ι → ℝ) (g : κ → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) (c : ℝ) (h : ∀ i j, c ≤ f i * g j) :
    c ≤ (⨅ i, f i) * ⨅ j, g j := by
  have hA : 0 ≤ ⨅ i, f i := le_ciInf hf
  have hB : 0 ≤ ⨅ j, g j := le_ciInf hg
  rcases le_or_gt c 0 with hc | hc
  · exact hc.trans (mul_nonneg hA hB)
  have hgpos : ∀ j, 0 < g j := fun j => by
    obtain ⟨i⟩ := ‹Nonempty ι›
    by_contra hj
    have := h i j
    nlinarith [hf i, hg j]
  have h1 : ∀ j, c ≤ (⨅ i, f i) * g j := by
    intro j
    have : c / g j ≤ ⨅ i, f i := le_ciInf fun i => by
      rw [div_le_iff₀ (hgpos j)]
      exact h i j
    rwa [div_le_iff₀ (hgpos j)] at this
  have hApos : 0 < ⨅ i, f i := by
    obtain ⟨j⟩ := ‹Nonempty κ›
    by_contra hA0
    have hA0' : (⨅ i, f i) = 0 := le_antisymm (not_lt.mp hA0) hA
    have := h1 j
    rw [hA0', zero_mul] at this
    linarith
  have : c / (⨅ i, f i) ≤ ⨅ j, g j := le_ciInf fun j => by
    rw [div_le_iff₀ hApos, mul_comm]
    exact h1 j
  rwa [div_le_iff₀ hApos, mul_comm] at this

end Infimum

section Representation

variable {V F : Type*} [Fintype V] [DecidableEq V] [Field F]

omit [Fintype V] in
theorem isRepresentation_one (G : SimpleGraph V) :
    IsRepresentation G 1 (1 : Matrix (V × Fin 1) (V × Fin 1) F) :=
  ⟨fun v i j => by simp [Matrix.one_apply], fun u v h _ i j => by simp [h]⟩

instance (G : SimpleGraph V) : Nonempty (Σ d : ℕ+,
    {M : Matrix (V × Fin d) (V × Fin d) F // IsRepresentation G d M}) :=
  ⟨⟨1, 1, isRepresentation_one G⟩⟩

theorem fractionalHaemers_nonneg (G : SimpleGraph V) : 0 ≤ fractionalHaemers G F :=
  le_ciInf fun _ => by positivity

omit [DecidableEq V] in
theorem fractionalHaemers_le (G : SimpleGraph V) (d : ℕ+)
    (M : Matrix (V × Fin d) (V × Fin d) F) (hM : IsRepresentation G d M) :
    fractionalHaemers G F ≤ (M.rank : ℝ) / (d : ℝ) :=
  ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; positivity⟩
    (⟨d, M, hM⟩ : Σ d : ℕ+, {M : Matrix (V × Fin d) (V × Fin d) F // IsRepresentation G d M})

theorem indepNum_strongPow_mul_le (G : SimpleGraph V) (d : ℕ)
    (M : Matrix (V × Fin d) (V × Fin d) F) (hM : IsRepresentation G d M) (k : ℕ) :
    (strongPow G k).indepNum * d ^ k ≤ M.rank ^ k := by
  classical
  obtain ⟨W, U, hWU⟩ := exists_mul_eq_rank M
  let T : Matrix (Fin k → V × Fin d) (Fin k → V × Fin d) F := fun x y => ∏ t, M (x t) (y t)
  let Wk : Matrix (Fin k → V × Fin d) (Fin k → Fin M.rank) F := fun x c => ∏ t, W (x t) (c t)
  let Uk : Matrix (Fin k → Fin M.rank) (Fin k → V × Fin d) F := fun c y => ∏ t, U (c t) (y t)
  have hT : T = Wk * Uk := by
    refine Matrix.ext fun x y => ?_
    change ∏ t, M (x t) (y t) =
      ∑ c : Fin k → Fin M.rank, (∏ t, W (x t) (c t)) * ∏ t, U (c t) (y t)
    simp_rw [← Finset.prod_mul_distrib]
    have hM' : ∀ a b, M a b = ∑ c, W a c * U c b := fun a b => congrFun (congrFun hWU a) b
    rw [Finset.prod_congr rfl fun t _ => hM' (x t) (y t), Finset.prod_univ_sum,
      Fintype.piFinset_univ]
  have hrank : T.rank ≤ M.rank ^ k := by
    rw [hT]
    refine (rank_mul_le_left _ _).trans ?_
    refine (rank_le_card_width _).trans ?_
    simp
  obtain ⟨s, hs⟩ := (strongPow G k).exists_isNIndepSet_indepNum
  let e : s × (Fin k → Fin d) → (Fin k → V × Fin d) := fun p t => (p.1.1 t, p.2 t)
  have hsub : T.submatrix e e = 1 := by
    refine Matrix.ext fun p q => ?_
    change ∏ t, M (p.1.1 t, p.2 t) (q.1.1 t, q.2 t) = (1 : Matrix _ _ F) p q
    by_cases huv : p.1 = q.1
    · rw [huv]
      simp only [hM.1]
      rw [Matrix.one_apply]
      by_cases hij : p.2 = q.2
      · have : p = q := Prod.ext huv hij
        rw [ite_eq_left this]
        exact Finset.prod_eq_one fun t _ => by rw [hij, ite_eq_left rfl]
      · have hne : p ≠ q := fun h => hij (congrArg Prod.snd h)
        rw [ite_eq_right hne]
        obtain ⟨t, ht⟩ := Function.ne_iff.mp hij
        exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [ite_eq_right ht])
    · have hne : p ≠ q := fun h => huv (congrArg Prod.fst h)
      rw [Matrix.one_apply, ite_eq_right hne]
      have hna : ¬ (strongPow G k).Adj p.1.1 q.1.1 :=
        hs.isIndepSet p.1.2 q.1.2 fun h => huv (Subtype.ext h)
      have hne' : p.1.1 ≠ q.1.1 := fun h => huv (Subtype.ext h)
      have hna' : ¬ (p.1.1 ≠ q.1.1 ∧
          ∀ t, p.1.1 t = q.1.1 t ∨ G.Adj (p.1.1 t) (q.1.1 t)) := hna
      push Not at hna'
      obtain ⟨t, ht1, ht2⟩ := hna' hne'
      exact Finset.prod_eq_zero (Finset.mem_univ t) (hM.2 _ _ ht1 ht2 _ _)
  have hcard : (T.submatrix e e).rank = s.card * d ^ k := by
    rw [hsub, rank_one, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  rw [← hs.card_eq, ← hcard]
  exact (rank_submatrix_le _ _ _).trans hrank

theorem shannonCapacity_le_fractionalHaemers (G : SimpleGraph V) :
    shannonCapacity G ≤ fractionalHaemers G F := by
  unfold fractionalHaemers
  refine le_ciInf fun p => ?_
  obtain ⟨d, M, hM⟩ := p
  dsimp only
  have hd : (0 : ℝ) < (d : ℝ) := by exact_mod_cast d.pos
  refine ciSup_le fun k => ?_
  have h := indepNum_strongPow_mul_le G d M hM (k + 1)
  have h' : ((strongPow G (k + 1)).indepNum : ℝ) ≤ ((M.rank : ℝ) / d) ^ (k + 1) := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast h
  have hexp : (1 : ℝ) / ((k : ℝ) + 1) = (((k + 1 : ℕ) : ℝ))⁻¹ := by
    push_cast
    exact one_div _
  rw [hexp]
  calc ((strongPow G (k + 1)).indepNum : ℝ) ^ (((k + 1 : ℕ) : ℝ))⁻¹ ≤
        (((M.rank : ℝ) / d) ^ (k + 1)) ^ (((k + 1 : ℕ) : ℝ))⁻¹ :=
          Real.rpow_le_rpow (by positivity) h' (by positivity)
    _ = (M.rank : ℝ) / d := Real.pow_rpow_inv_natCast (by positivity) (by omega)

theorem card_mul_le_rank_mul_rank (G : SimpleGraph V) (d e : ℕ)
    (M : Matrix (V × Fin d) (V × Fin d) F) (N : Matrix (V × Fin e) (V × Fin e) F)
    (hM : IsRepresentation G d M) (hN : IsRepresentation Gᶜ e N) :
    Fintype.card V * d * e ≤ M.rank * N.rank := by
  classical
  obtain ⟨W, U, hWU⟩ := exists_mul_eq_rank M
  obtain ⟨W', U', hWU'⟩ := exists_mul_eq_rank N
  let X : Matrix (V × Fin d × Fin e) (Fin M.rank × Fin N.rank) F :=
    fun x c => W (x.1, x.2.1) c.1 * W' (x.1, x.2.2) c.2
  let Y : Matrix (Fin M.rank × Fin N.rank) (V × Fin d × Fin e) F :=
    fun c y => U c.1 (y.1, y.2.1) * U' c.2 (y.1, y.2.2)
  have hQ : X * Y = 1 := by
    refine Matrix.ext fun x y => ?_
    change ∑ c : Fin M.rank × Fin N.rank, W (x.1, x.2.1) c.1 * W' (x.1, x.2.2) c.2 *
      (U c.1 (y.1, y.2.1) * U' c.2 (y.1, y.2.2)) = (1 : Matrix _ _ F) x y
    have hprod : ∑ c : Fin M.rank × Fin N.rank, W (x.1, x.2.1) c.1 * W' (x.1, x.2.2) c.2 *
        (U c.1 (y.1, y.2.1) * U' c.2 (y.1, y.2.2)) =
        M (x.1, x.2.1) (y.1, y.2.1) * N (x.1, x.2.2) (y.1, y.2.2) := by
      have e1 : M (x.1, x.2.1) (y.1, y.2.1) = ∑ a, W (x.1, x.2.1) a * U a (y.1, y.2.1) :=
        congrFun (congrFun hWU _) _
      have e2 : N (x.1, x.2.2) (y.1, y.2.2) = ∑ b, W' (x.1, x.2.2) b * U' b (y.1, y.2.2) :=
        congrFun (congrFun hWU' _) _
      rw [e1, e2, Finset.sum_mul_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hprod, Matrix.one_apply]
    obtain ⟨u, i, j⟩ := x
    obtain ⟨v, i', j'⟩ := y
    dsimp only
    by_cases huv : u = v
    · subst huv
      rw [hM.1, hN.1]
      by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
    · have hne : (u, i, j) ≠ (v, i', j') := fun h => huv (congrArg Prod.fst h)
      rw [ite_eq_right hne]
      by_cases hadj : G.Adj u v
      · have : ¬ Gᶜ.Adj u v := fun h => ((SimpleGraph.compl_adj G u v).mp h).2 hadj
        rw [hN.2 u v huv this, mul_zero]
      · rw [hM.2 u v huv hadj, zero_mul]
  have h1 := rank_mul_le_left X Y
  rw [hQ, rank_one, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h1
  have h2 : X.rank ≤ M.rank * N.rank := (rank_le_card_width X).trans (by simp)
  rw [mul_assoc]
  exact h1.trans h2

theorem fractionalHaemers_duality (G : SimpleGraph V) :
    (Fintype.card V : ℝ) ≤ fractionalHaemers G F * fractionalHaemers Gᶜ F := by
  unfold fractionalHaemers
  refine le_iInf_mul_iInf _ _ (fun _ => by positivity) (fun _ => by positivity) _ ?_
  rintro ⟨d, M, hM⟩ ⟨e, N, hN⟩
  dsimp only
  have hd : (0 : ℝ) < (d : ℝ) := by exact_mod_cast d.pos
  have he : (0 : ℝ) < (e : ℝ) := by exact_mod_cast e.pos
  have h := card_mul_le_rank_mul_rank G d e M N hM hN
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  have : ((Fintype.card V * (d : ℕ) * (e : ℕ) : ℕ) : ℝ) ≤ ((M.rank * N.rank : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at this
  linarith

end Representation

end B0114
