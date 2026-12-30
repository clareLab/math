module

public import B0194.Rank.OrbitComparison
public import B0194.Rank.SelectedMinimum

@[expose] public noncomputable section

namespace B0194.OrbitCoordinates

open Matrix MonoidAlgebra InvariantSubspace

universe u

variable {G V V' : Type*} {ι ρ : Type u} [Group G] [MulAction G V] [MulAction G V']
  {label : ι → V} {row : ρ → V'} (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)
  [Fintype ι] [Fintype ρ] (M : Matrix ρ ι (MonoidAlgebra ℂ G))
  (p : SylvesterRank (MonoidAlgebra ℂ G))

omit [Fintype ι] in
theorem total_sub_le (W X : C.Family) {ε : ℝ} (h : ∀ a, dimDist dim (W a) (X a) ≤ ε) :
    C.total W - C.total X ≤ Fintype.card C.A * ε := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    (isDimension.sub_le_dimDist (W a) (X a)).trans (h a)
  simpa only [total, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] using he

theorem rankOf_le_of_ppClosure (hc : ∀ a, AgreesOnSubgroup p (C.H a))
    (hr : ∀ b, AgreesOnSubgroup p (R.H b))
    (hm : RespectsStabilizers label row (convolveCLM M))
    (W : C.Family) (Y : R.Family) (hw : ∀ a, PPClosure (W a)) (hy : ∀ b, PPClosure (Y b))
    (h : C.MapsTo R (convolveCLM M) W Y) :
    p.rankOf M ≤ Fintype.card ι - C.total W + R.total Y := by
  classical
  choose c ht using fun a b => C.relativeRank_orbitMatrix R M p a b
    (hr b) hm (W a) (Y b) (h a b)
  let k := ∑ t : C.A × R.A, (c t.1 t.2 : ℝ)
  let d := (Fintype.card C.A : ℝ) + Fintype.card R.A + 2 * k
  suffices ∀ ε : ℝ, 0 < ε →
      p.rankOf M ≤ Fintype.card ι - C.total W + R.total Y + d * ε by
    by_contra! h'
    let e := p.rankOf M - (Fintype.card ι - C.total W + R.total Y)
    have he : 0 < e := sub_pos.mpr h'
    have hd : 0 < d + 1 := by unfold d k; positivity
    have ha := this _ (div_pos he hd)
    have hb : (d + 1) * (e / (d + 1)) = e := by field_simp
    unfold e at *
    linarith [div_pos (sub_pos.mpr h') hd]
  intro ε hε
  choose X hx hdX using fun a => hw a ε hε
  choose Z hz hdZ using fun b => hy b ε hε
  unfold IsPP at hx hz
  choose α β instα instβ A B he using hx
  choose γ δ instγ instδ E D hf using hz
  let f (a) : MonoidAlgebra ℂ (C.H a) → MonoidAlgebra ℂ G := mapDomain (C.H a).subtype
  let l (b) : MonoidAlgebra ℂ (R.H b) → MonoidAlgebra ℂ G := mapDomain (R.H b).subtype
  let N := C.orbitMatrix R M
  have hu := p.rankOf_le_of_blocks
    (fun a => (A a).map (f a)) (fun a => (B a).map (f a))
    (fun b => (E b).map (l b)) (fun b => (D b).map (l b)) Finset.univ Prod.fst Prod.snd
    (fun t : C.A × R.A => N.submatrix (Sigma.mk t.2) (Sigma.mk t.1)) N
    (SylvesterRank.block_decomposition N)
  have hw' (a) : p.ppLength ((A a).map (f a)) ((B a).map (f a)) = dim (X a) := by
    rw [he]
    exact (hc a).ppLength _ _
  have hy' (b) : p.ppLength ((E b).map (l b)) ((D b).map (l b)) = dim (Z b) := by
    rw [hf]
    exact (hr b).ppLength _ _
  simp only [hw', hy', N, rankOf_orbitMatrix, Fintype.card_congr C.e] at hu
  refine hu.trans (le_trans (b := Fintype.card ι - C.total X + R.total Z + k * (ε + ε))
    (add_le_add le_rfl ?_) ?_)
  · unfold k
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ => (ht t.1 t.2 (A t.1) (B t.1) (E t.2) (D t.2)).trans ?_
    rw [← he, ← hf, dimDist_comm dim (X t.1), dimDist_comm dim (Z t.2)]
    exact mul_le_mul_of_nonneg_left (add_le_add (hdX _).le (hdZ _).le) (by positivity)
  · have h1 := C.total_sub_le W X fun a => (hdX a).le
    have h2 := R.total_sub_le Z Y fun b => by rw [dimDist_comm]; exact (hdZ b).le
    unfold d
    linarith

end B0194.OrbitCoordinates
