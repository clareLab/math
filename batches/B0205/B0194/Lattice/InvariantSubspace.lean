module

public import B0194.Analysis.Normality
public import B0194.Lattice.SupermodularMaximizer
public import B0194.Rank.Compression
public import B0194.Rank.Modularity

@[expose] public noncomputable section

namespace B0194

open Filter Topology
open scoped InnerProductSpace InnerProduct Classical

section Invariance

variable {ι G : Type*} [Group G]

def IsRightInvariant (V : Submodule ℂ (L2 (ι × G))) : Prop :=
  ∀ (h : G) (v : L2 (ι × G)), v ∈ V → rightTranslate h v ∈ V

theorem IsRightInvariant.inf {V W : Submodule ℂ (L2 (ι × G))} (hV : IsRightInvariant V)
    (hW : IsRightInvariant W) : IsRightInvariant (V ⊓ W) :=
  fun h v hv => ⟨hV h v hv.1, hW h v hv.2⟩

theorem IsRightInvariant.iSup {J : Type*} {V : J → Submodule ℂ (L2 (ι × G))}
    (hV : ∀ j, IsRightInvariant (V j)) : IsRightInvariant (⨆ j, V j) := by
  intro h v hv
  refine Submodule.iSup_induction V (motive := fun x => rightTranslate h x ∈ ⨆ j, V j) hv
    (fun j x hx => Submodule.mem_iSup_of_mem j (hV j h x hx)) ?_ fun x y hx hy => ?_
  · rw [map_zero]
    exact Submodule.zero_mem _
  · rw [map_add]
    exact Submodule.add_mem _ hx hy

theorem IsRightInvariant.sup {V W : Submodule ℂ (L2 (ι × G))} (hV : IsRightInvariant V)
    (hW : IsRightInvariant W) : IsRightInvariant (V ⊔ W) := by
  intro h v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add]
  exact Submodule.add_mem_sup (hV h x hx) (hW h y hy)

theorem IsRightInvariant.closure {V : Submodule ℂ (L2 (ι × G))} (hV : IsRightInvariant V) :
    IsRightInvariant V.topologicalClosure :=
  fun h _ hv => mem_closure_of_invariant hV h hv

theorem IsRightInvariant.orthogonal {V : Submodule ℂ (L2 (ι × G))} (hV : IsRightInvariant V) :
    IsRightInvariant Vᗮ :=
  orthogonal_invariant hV

theorem eq_bot_of_vnDim_eq_zero [Fintype ι] (V : Submodule ℂ (L2 (ι × G)))
    (hc : IsClosed (V : Set (L2 (ι × G)))) (hV : IsRightInvariant V) (h0 : vnDim V = 0) :
    V = ⊥ := by
  have : CompleteSpace V := hc.completeSpace_coe
  have hK : V.topologicalClosure = V := IsClosed.submodule_topologicalClosure_eq hc
  rw [vnDim] at h0
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg
    ‖V.topologicalClosure.starProjection (lp.single 2 (i, (1 : G)) (1 : ℂ))‖).1 h0
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  have hPv := Submodule.starProjection_eq_self_iff.2 hv
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i, g⟩ := p
  have h1 : V.starProjection (lp.single 2 (i, g) (1 : ℂ)) = 0 := by
    rw [← norm_eq_zero, norm_starProjection_single_eq _ hV i g,
      ← starProjection_eq_of_eq hK]
    exact pow_eq_zero_iff two_ne_zero |>.1 (hsum i (Finset.mem_univ i))
  calc (v : ι × G → ℂ) (i, g) = ⟪lp.single 2 (i, g) (1 : ℂ), v⟫_ℂ :=
        (inner_single_one_left _ _).symm
    _ = ⟪lp.single 2 (i, g) (1 : ℂ), V.starProjection v⟫_ℂ := by rw [hPv]
    _ = 0 := by rw [← Submodule.inner_starProjection_left_eq_right, h1, inner_zero_left]
    _ = ((0 : L2 (ι × G)) : ι × G → ℂ) (i, g) := rfl

end Invariance

abbrev InvariantSubspace (ι G : Type*) [Group G] : Type _ :=
  {V : Submodule ℂ (L2 (ι × G)) // IsClosed (V : Set (L2 (ι × G))) ∧ IsRightInvariant V}

namespace InvariantSubspace

variable {ι G : Type*} [Group G]

instance : InfSet (InvariantSubspace ι G) where
  sInf s := ⟨sInf (Subtype.val '' s), by
      rw [Submodule.coe_sInf]
      exact isClosed_biInter fun V hV => by
        obtain ⟨W, _, rfl⟩ := hV
        exact W.2.1,
    fun h v hv => by
      rw [Submodule.mem_sInf] at hv ⊢
      rintro _ ⟨W, hW, rfl⟩
      exact W.2.2 h v (hv _ ⟨W, hW, rfl⟩)⟩

instance : CompleteLattice (InvariantSubspace ι G) :=
  completeLatticeOfInf _ fun s =>
    ⟨fun a ha => show sInf (Subtype.val '' s) ≤ a.1 from sInf_le ⟨a, ha, rfl⟩,
      fun b hb => show b.1 ≤ sInf (Subtype.val '' s) from le_sInf (by
        rintro _ ⟨a, ha, rfl⟩
        exact hb ha)⟩

theorem le_iff (a b : InvariantSubspace ι G) : a ≤ b ↔ a.1 ≤ b.1 :=
  Iff.rfl

theorem val_inf (a b : InvariantSubspace ι G) : (a ⊓ b).1 = a.1 ⊓ b.1 := by
  let c : InvariantSubspace ι G := ⟨a.1 ⊓ b.1, by rw [Submodule.coe_inf]; exact a.2.1.inter b.2.1,
    a.2.2.inf b.2.2⟩
  have h1 : c ≤ a ⊓ b := le_inf (show a.1 ⊓ b.1 ≤ a.1 from inf_le_left)
    (show a.1 ⊓ b.1 ≤ b.1 from inf_le_right)
  have h2 : a ⊓ b ≤ c := show (a ⊓ b).1 ≤ a.1 ⊓ b.1 from
    le_inf (inf_le_left : a ⊓ b ≤ a) (inf_le_right : a ⊓ b ≤ b)
  exact congrArg Subtype.val (le_antisymm h2 h1)

theorem val_sup (a b : InvariantSubspace ι G) : (a ⊔ b).1 = (a.1 ⊔ b.1).topologicalClosure := by
  let c : InvariantSubspace ι G := ⟨(a.1 ⊔ b.1).topologicalClosure,
    Submodule.isClosed_topologicalClosure _, (a.2.2.sup b.2.2).closure⟩
  have h1 : a ⊔ b ≤ c := sup_le
    (show a.1 ≤ (a.1 ⊔ b.1).topologicalClosure from le_sup_left.trans
      (Submodule.le_topologicalClosure _))
    (show b.1 ≤ (a.1 ⊔ b.1).topologicalClosure from le_sup_right.trans
      (Submodule.le_topologicalClosure _))
  have h2 : c ≤ a ⊔ b := show (a.1 ⊔ b.1).topologicalClosure ≤ (a ⊔ b).1 from
    Submodule.topologicalClosure_minimal _
      (sup_le (le_sup_left : a ≤ a ⊔ b) (le_sup_right : b ≤ a ⊔ b)) (a ⊔ b).2.1
  exact congrArg Subtype.val (le_antisymm h1 h2)

theorem val_iSup {J : Type*} (f : J → InvariantSubspace ι G) :
    (⨆ j, f j).1 = (⨆ j, (f j).1).topologicalClosure := by
  let c : InvariantSubspace ι G := ⟨(⨆ j, (f j).1).topologicalClosure,
    Submodule.isClosed_topologicalClosure _,
    (IsRightInvariant.iSup fun j => (f j).2.2).closure⟩
  have h1 : (⨆ j, f j) ≤ c := iSup_le fun j =>
    show (f j).1 ≤ (⨆ j, (f j).1).topologicalClosure from
      (le_iSup (fun j => (f j).1) j).trans (Submodule.le_topologicalClosure _)
  have h2 : c ≤ ⨆ j, f j := show (⨆ j, (f j).1).topologicalClosure ≤ (⨆ j, f j).1 from
    Submodule.topologicalClosure_minimal _ (iSup_le fun j => (le_iSup f j : f j ≤ ⨆ j, f j))
      (⨆ j, f j).2.1
  exact congrArg Subtype.val (le_antisymm h1 h2)

theorem val_iInf {J : Type*} (f : J → InvariantSubspace ι G) :
    (⨅ j, f j).1 = ⨅ j, (f j).1 := by
  let c : InvariantSubspace ι G := ⟨⨅ j, (f j).1, by
      rw [Submodule.coe_iInf]
      exact isClosed_iInter fun j => (f j).2.1,
    fun h v hv => by
      rw [Submodule.mem_iInf] at hv ⊢
      exact fun j => (f j).2.2 h v (hv j)⟩
  have h1 : c ≤ ⨅ j, f j := le_iInf fun j => show ⨅ j, (f j).1 ≤ (f j).1 from iInf_le _ j
  have h2 : (⨅ j, f j) ≤ c := show (⨅ j, f j).1 ≤ ⨅ j, (f j).1 from
    le_iInf fun j => (iInf_le f j : (⨅ j, f j) ≤ f j)
  exact congrArg Subtype.val (le_antisymm h2 h1)

variable [Fintype ι]

def dim (a : InvariantSubspace ι G) : ℝ :=
  vnDim a.1

theorem eq_of_le_of_dim_le (a b : InvariantSubspace ι G) (hab : a ≤ b) (hba : dim b ≤ dim a) :
    a = b := by
  have : CompleteSpace a.1 := a.2.1.completeSpace_coe
  set C := b.1 ⊓ a.1ᗮ with hC
  have hCc : IsClosed (C : Set (L2 (ι × G))) := by
    rw [hC, Submodule.coe_inf]
    exact b.2.1.inter (Submodule.isClosed_orthogonal _)
  have hCi : IsRightInvariant C := b.2.2.inf a.2.2.orthogonal
  have hb : b.1 = a.1 ⊔ C := by
    apply le_antisymm
    · intro v hv
      refine Submodule.mem_sup.2 ⟨a.1.starProjection v, a.1.starProjection_apply_mem v,
        v - a.1.starProjection v, ⟨?_, a.1.sub_starProjection_mem_orthogonal v⟩, add_sub_cancel _ _⟩
      exact Submodule.sub_mem _ hv (hab (a.1.starProjection_apply_mem v))
    · exact sup_le hab inf_le_left
  have hdim : vnDim b.1 = vnDim a.1 + vnDim C := by
    rw [hb]
    exact vnDim_sup ((Submodule.le_orthogonal_orthogonal a.1).trans
      (Submodule.orthogonal_le inf_le_right))
  have hC0 : vnDim C = 0 := le_antisymm (by unfold dim at hba; linarith) (vnDim_nonneg C)
  have hbot := eq_bot_of_vnDim_eq_zero C hCc hCi hC0
  rw [hbot, sup_bot_eq] at hb
  exact Subtype.ext hb.symm

theorem isDimension : IsDimension (dim : InvariantSubspace ι G → ℝ) where
  mono _ _ hab := vnDim_mono hab
  modular a b := by
    have : CompleteSpace a.1 := a.2.1.completeSpace_coe
    have : CompleteSpace b.1 := b.2.1.completeSpace_coe
    rw [dim, dim, dim, dim, val_sup, val_inf, vnDim_closure]
    exact vnDim_sup_add_vnDim_inf a.1 b.1 a.2.2 b.2.2
  eq_of_le_of_le := eq_of_le_of_dim_le
  tendsto_iSup a ha := by
    have h := tendsto_vnDim_iSup (fun n => (a n).1) fun _ _ hmn => ha hmn
    rw [← vnDim_closure, ← val_iSup] at h
    exact h
  tendsto_iInf a ha := by
    have hb : Monotone fun n => (a n).1ᗮ := fun _ _ hmn => Submodule.orthogonal_le (ha hmn)
    have h1 := (tendsto_vnDim_iSup (fun n => (a n).1ᗮ) hb).const_sub (Fintype.card ι : ℝ)
    have h2 : ∀ n, (Fintype.card ι : ℝ) - vnDim (a n).1ᗮ = dim (a n) := fun n => by
      have := vnDim_orthogonal (a n).1
      unfold dim
      linarith
    have e : ⨅ n, (a n).1 = (⨆ n, (a n).1ᗮ)ᗮ := by
      rw [← Submodule.iInf_orthogonal]
      refine iInf_congr fun n => ?_
      have : CompleteSpace (a n).1 := (a n).2.1.completeSpace_coe
      exact (Submodule.orthogonal_orthogonal (a n).1).symm
    have h3 : dim (⨅ n, a n) = (Fintype.card ι : ℝ) - vnDim (⨆ n, (a n).1ᗮ) := by
      have := vnDim_orthogonal (⨆ n, (a n).1ᗮ)
      rw [dim, val_iInf, e]
      linarith
    rw [h3]
    exact h1.congr h2

end InvariantSubspace

end B0194
