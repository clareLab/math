module

public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

namespace B0199.Moment

open scoped BigOperators

theorem card_quotient_range_eq_card_ker {V : Type} [AddCommGroup V] [Finite V] (f : V →+ V) :
    Nat.card (V ⧸ f.range) = Nat.card f.ker := by
  have h1 := AddSubgroup.index_mul_card f.range
  have h2 := AddSubgroup.card_ker_mul_card_range f
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  rw [AddSubgroup.index] at h1
  exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)

theorem exists_functional_aux {Y : Type} [AddCommGroup Y] (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) Y] (W : AddSubgroup Y) (hW : W ≠ ⊤) :
    ∃ f : Y →+ ZMod p, f ≠ 0 ∧ ∀ y ∈ W, f y = 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let W' : Submodule (ZMod p) Y :=
    { carrier := W
      add_mem' := W.add_mem
      zero_mem' := W.zero_mem
      smul_mem' := fun c y hy => by
        rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
        exact W.nsmul_mem hy _ }
  have hW' : W' ≠ ⊤ := fun h => hW (eq_top_iff.2 fun y _ => by
    have hy : y ∈ W' := h ▸ Submodule.mem_top
    exact hy)
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top W' (lt_top_iff_ne_top.2 hW')
  refine ⟨f.toAddMonoidHom, fun h => hf0 (LinearMap.ext fun y => ?_), fun y hy => hle hy⟩
  exact DFunLike.congr_fun h y

theorem exists_functional_of_not_surjective {Y : Type} [AddCommGroup Y] (p : ℕ)
    [Fact p.Prime] (hp : ∀ y : Y, p • y = 0) (W : AddSubgroup Y) (hW : W ≠ ⊤) :
    ∃ f : Y →+ ZMod p, f ≠ 0 ∧ ∀ y ∈ W, f y = 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : Module (ZMod p) Y := AddCommGroup.zmodModule hp
  exact exists_functional_aux p W hW

set_option linter.deprecated false in
theorem card_affine_labels_le_p {P V : Type} [Fintype P] [AddCommGroup V] [Finite V] (p : ℕ)
    [Fact p.Prime] (hpV : ∀ x : V, p • x = 0) (split small : P → Prop) [DecidableEq P]
    [DecidablePred split] [DecidablePred small]
    (Sol : P → Set V) (w : P → ℕ)
    (hSol : ∀ q, ¬ split q → (Sol q).ncard ≤ w q)
    (hsplit : ∀ q, split q → w q = Nat.card V) (H : P → AddSubgroup V)
    (hw : ∀ t, small t → Nat.card (V ⧸ H t) = w t)
    (g : P → (P → V) → V) (B : P → P → V →+ V)
    (hg : ∀ t, small t → ∀ m m' : P → V, (∀ q, ¬ split q → m q = m' q) →
      g t m - g t m' = ∑ i ∈ Finset.univ.filter split, B t i (m i - m' i))
    (hrank : ∀ l : P → V →+ ZMod p, (∀ t, small t → ∀ h ∈ H t, l t h = 0) →
      (∀ i, split i → ∀ s, ∑ t ∈ Finset.univ.filter small, l t (B t i s) = 0) →
      ∀ t, small t → l t = 0) :
    ({m : P → V | (∀ q, m q ∈ Sol q) ∧ ∀ t, small t → g t m ∈ H t}.ncard : ℝ) *
      ∏ t ∈ Finset.univ.filter small, (w t : ℝ) ≤ ∏ q, (w q : ℝ) := by
  have : Fintype V := Fintype.ofFinite V
  set T := {m : P → V | (∀ q, m q ∈ Sol q) ∧ ∀ t, small t → g t m ∈ H t}

  let Abar : ({i // split i} → V) →+ (∀ t : {t // small t}, V ⧸ H t.1) :=
    { toFun := fun x t => QuotientAddGroup.mk (∑ i, B t.1 i.1 (x i))
      map_zero' := by
        funext t
        show QuotientAddGroup.mk (∑ i, B t.1 i.1 ((0 : {i // split i} → V) i)) = (0 : V ⧸ H t.1)
        simp
      map_add' := fun x y => by
        funext t
        show QuotientAddGroup.mk (∑ i, B t.1 i.1 ((x + y) i)) =
          (QuotientAddGroup.mk (∑ i, B t.1 i.1 (x i)) : V ⧸ H t.1) +
            QuotientAddGroup.mk (∑ i, B t.1 i.1 (y i))
        rw [← QuotientAddGroup.mk_add, ← Finset.sum_add_distrib]
        simp only [Pi.add_apply, map_add] }
  have hAbar : ∀ x t, Abar x t = QuotientAddGroup.mk (∑ i, B t.1 i.1 (x i)) := fun _ _ => rfl
  have hsum : ∀ (t : P) (x : P → V), ∑ i ∈ Finset.univ.filter split, B t i (x i) =
      ∑ i : {i // split i}, B t i.1 (x i.1) := fun t x =>
    Finset.sum_subtype (p := split) _ (fun i => by simp) (fun i => B t i (x i))
  have hpY : ∀ y : (∀ t : {t // small t}, V ⧸ H t.1), p • y = 0 := by
    intro y
    funext t
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (y t)
    rw [Pi.smul_apply, ← hv, ← QuotientAddGroup.mk_nsmul, hpV]
    rfl
  have hsurj : Function.Surjective Abar := by
    by_contra hns
    have hne : Abar.range ≠ ⊤ := fun h => hns (AddMonoidHom.range_eq_top.1 h)
    obtain ⟨f, hf0, hf⟩ := exists_functional_of_not_surjective p hpY Abar.range hne
    let l : P → V →+ ZMod p := fun t => if ht : small t then
      f.comp ((AddMonoidHom.single (fun t : {t // small t} => V ⧸ H t.1) ⟨t, ht⟩).comp
        (QuotientAddGroup.mk' (H t))) else 0
    have hl : ∀ (t : {t // small t}) v, l t.1 v =
        f (Pi.single t (QuotientAddGroup.mk v : V ⧸ H t.1)) := by
      intro t v
      simp only [l, dif_pos t.2]
      rfl
    have hfy : ∀ y : (∀ t : {t // small t}, V ⧸ H t.1),
        f y = ∑ t : {t // small t}, f (Pi.single t (y t)) := by
      intro y
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
    have h0 := hrank l (fun t ht h hh => by
        rw [hl ⟨t, ht⟩, (QuotientAddGroup.eq_zero_iff h).2 hh, Pi.single_zero, map_zero])
      (fun i hi s => by
        have hy := hf (Abar (Pi.single ⟨i, hi⟩ s)) ⟨_, rfl⟩
        rw [hfy] at hy
        rw [← hy, Finset.sum_subtype (p := small) (Finset.univ.filter small) (fun t => by simp)
          (fun t => l t (B t i s))]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hl t, hAbar]
        congr 2
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp
        · intro j _ hj
          rw [Pi.single_eq_of_ne hj, map_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h)
    apply hf0
    refine AddMonoidHom.ext fun y => ?_
    rw [hfy, AddMonoidHom.zero_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (y t)
    rw [← hv, ← hl t, h0 t.1 t.2, AddMonoidHom.zero_apply]
  have hker : (Nat.card Abar.ker : ℝ) * ∏ t ∈ Finset.univ.filter small, (w t : ℝ) =
      Nat.card ({i // split i} → V) := by
    have h := AddSubgroup.card_ker_mul_card_of_surjective hsurj
    have hY : Nat.card (∀ t : {t // small t}, V ⧸ H t.1) = ∏ t ∈ Finset.univ.filter small, w t := by
      rw [Nat.card_pi, Finset.prod_subtype (p := small) (Finset.univ.filter small)
        (fun t => by simp) w]
      exact Finset.prod_congr rfl fun t _ => hw t.1 t.2
    rw [hY] at h
    exact_mod_cast h
  let R := ∀ q : {q // ¬ split q}, V
  let Rset : Set R := {r | ∀ q, r q ∈ Sol q.1}
  have hRfin : Rset.ncard ≤ ∏ q : {q // ¬ split q}, w q.1 := by
    have e : Rset = ↑(Fintype.piFinset fun q : {q // ¬ split q} =>
        (Set.toFinite (Sol q.1)).toFinset) := by
      ext r
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      simp only [Set.Finite.mem_toFinset]
      exact Iff.rfl
    rw [e, Set.ncard_coe_finset, Fintype.card_piFinset]
    exact Finset.prod_le_prod' fun q _ => by
      rw [← Set.ncard_eq_toFinset_card]
      exact hSol q.1 q.2
  let restr : (P → V) → R := fun m q => m q.1
  let part : (P → V) → ({i // split i} → V) := fun m i => m i.1
  have hfib : ∀ r ∈ restr '' T, ∃ m₀ ∈ T, restr m₀ = r := by
    rintro r ⟨m, hm, rfl⟩
    exact ⟨m, hm, rfl⟩
  choose! m₀ hm₀T hm₀r using hfib
  let φ : (P → V) → R × ({i // split i} → V) := fun m => (restr m, part m - part (m₀ (restr m)))
  have hmaps : ∀ m ∈ T, φ m ∈ Rset ×ˢ (Abar.ker : Set ({i // split i} → V)) := by
    intro m hm
    have hr : restr m ∈ restr '' T := ⟨m, hm, rfl⟩
    refine ⟨fun q => hm.1 q.1, ?_⟩
    show Abar (part m - part (m₀ (restr m))) = 0
    have hm0 := hm₀T _ hr
    have hagree : ∀ q, ¬ split q → m q = m₀ (restr m) q := fun q hq => by
      have := congrFun (hm₀r _ hr) ⟨q, hq⟩
      exact this.symm
    funext t
    rw [hAbar, Pi.zero_apply, QuotientAddGroup.eq_zero_iff]
    have e := hg t.1 t.2 m (m₀ (restr m)) hagree
    rw [hsum] at e
    have hmem : g t.1 m - g t.1 (m₀ (restr m)) ∈ H t.1 :=
      sub_mem (hm.2 t.1 t.2) (hm0.2 t.1 t.2)
    rw [e] at hmem
    have hpt : ∀ i, (part m - part (m₀ (restr m))) i = m i.1 - m₀ (restr m) i.1 := fun i => rfl
    simp only [hpt]
    exact hmem
  have hinj : Set.InjOn φ T := by
    intro m hm m' hm' e
    have e1 : restr m = restr m' := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [φ, e1] at e2
    have e3 : part m = part m' := sub_left_injective e2
    funext q
    by_cases hq : split q
    · exact congrFun e3 ⟨q, hq⟩
    · exact congrFun e1 ⟨q, hq⟩
  have hT : T.ncard ≤ Rset.ncard * Nat.card Abar.ker := by
    have h1 := Set.ncard_le_ncard_of_injOn φ hmaps hinj (Set.toFinite _)
    have hk : ((Abar.ker : Set ({i // split i} → V))).ncard = Nat.card Abar.ker :=
      (Nat.card_coe_set_eq _).symm
    rw [Set.ncard_prod, hk] at h1
    exact h1
  have hX : (Nat.card ({i // split i} → V) : ℝ) = ∏ i : {i // split i}, (w i.1 : ℝ) := by
    rw [Nat.card_pi]
    push_cast
    exact Finset.prod_congr rfl fun i _ => by rw [hsplit i.1 i.2]
  have hsplitprod : ∏ q, (w q : ℝ) =
      (∏ q : {q // ¬ split q}, (w q.1 : ℝ)) * ∏ i : {i // split i}, (w i.1 : ℝ) := by
    rw [← Finset.prod_subtype (p := fun q => ¬ split q) (Finset.univ.filter fun q => ¬ split q)
      (fun q => by simp) fun q => (w q : ℝ),
      ← Finset.prod_subtype (p := split) (Finset.univ.filter split) (fun q => by simp)
        fun q => (w q : ℝ), mul_comm,
      Finset.prod_filter_mul_prod_filter_not]
  have hprod0 : 0 ≤ ∏ t ∈ Finset.univ.filter small, (w t : ℝ) :=
    Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  calc (T.ncard : ℝ) * ∏ t ∈ Finset.univ.filter small, (w t : ℝ) ≤
      ((Rset.ncard : ℝ) * Nat.card Abar.ker) * ∏ t ∈ Finset.univ.filter small, (w t : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hprod0
    _ = (Rset.ncard : ℝ) * Nat.card ({i // split i} → V) := by rw [mul_assoc, hker]
    _ ≤ (∏ q : {q // ¬ split q}, (w q.1 : ℝ)) * Nat.card ({i // split i} → V) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hRfin) (Nat.cast_nonneg _)
    _ = ∏ q, (w q : ℝ) := by rw [hX, hsplitprod]

end B0199.Moment
