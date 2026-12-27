module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0169

open Module Submodule

variable {E : Type*} [Field E]

def IsAdapted {ι V : Type*} [AddCommGroup V] [Module E V] (f : ι → V) (U : Submodule E V) :
    Prop :=
  U ≤ span E (f '' {i | f i ∈ U})

theorem isAdapted_comp_equiv {ι κ V : Type*} [AddCommGroup V] [Module E V] (f : ι → V)
    (e : κ ≃ ι) (U : Submodule E V) (h : IsAdapted f U) : IsAdapted (f ∘ e) U := by
  have hs : (f ∘ e) '' {k | (f ∘ e) k ∈ U} = f '' {i | f i ∈ U} := by
    ext y
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨e k, hk, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨e.symm i, by simpa using hi, by simp⟩
  unfold IsAdapted at h ⊢
  rw [hs]
  exact h

theorem exists_least_of_isChain {V : Type*} [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {S : Set (Submodule E V)} (hS : IsChain (· ≤ ·) S)
    (hne : S.Nonempty) : ∃ U ∈ S, ∀ U' ∈ S, U ≤ U' := by
  classical
  have hex : ∃ k, ∃ U ∈ S, finrank E U = k := ⟨_, hne.some, hne.some_mem, rfl⟩
  obtain ⟨U, hU, hk⟩ := Nat.find_spec hex
  refine ⟨U, hU, fun U' hU' => ?_⟩
  rcases eq_or_ne U U' with h | h
  · exact h.le
  rcases hS hU hU' h with h1 | h1
  · exact h1
  · have h2 := Nat.find_min' hex ⟨U', hU', rfl⟩
    rw [← hk] at h2
    exact (Submodule.eq_of_le_of_finrank_le h1 h2).ge

theorem exists_least_mem_map {V : Type*} [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {S : Set (Submodule E V)} (hS : IsChain (· ≤ ·) S)
    (N : Submodule E V) (y : V ⧸ N) :
    ∃ A : Submodule E V, (A ∈ S ∨ A = ⊤) ∧ y ∈ A.map N.mkQ ∧
      ∀ U ∈ S, y ∈ U.map N.mkQ → A ≤ U := by
  by_cases h : ∃ U ∈ S, y ∈ U.map N.mkQ
  · obtain ⟨A, ⟨hA, hyA⟩, hleast⟩ := exists_least_of_isChain
      (hS.mono (fun U hU => hU.1) : IsChain (· ≤ ·) {U | U ∈ S ∧ y ∈ U.map N.mkQ}) h
    exact ⟨A, Or.inl hA, hyA, fun U hU hyU => hleast U ⟨hU, hyU⟩⟩
  · push Not at h
    refine ⟨⊤, Or.inr rfl, ?_, fun U hU hyU => absurd hyU (h U hU)⟩
    rw [Submodule.map_top, Submodule.range_mkQ]
    exact Submodule.mem_top

theorem exists_basis_isAdapted_aux (d : ℕ) : ∀ (V : Type*) [AddCommGroup V] [Module E V]
    [FiniteDimensional E V], finrank E V = d → ∀ (S T : Set (Submodule E V)),
    IsChain (· ≤ ·) S → IsChain (· ≤ ·) T →
    ∃ f : Basis (Fin (finrank E V)) E V, ∀ U ∈ S ∪ T, IsAdapted f U := by
  induction d with
  | zero =>
    intro V _ _ _ hd S T _ _
    refine ⟨Module.finBasis E V, fun U _ x hx => ?_⟩
    have hU : U = ⊥ := by
      have h1 := Submodule.finrank_le U
      exact Submodule.finrank_eq_zero.1 (by omega)
    rw [hU] at hx
    rw [(Submodule.mem_bot E).1 hx]
    exact Submodule.zero_mem _
  | succ d ih =>
    intro V _ _ _ hd S T hS hT
    have hpos : 0 < finrank E V := by omega
    have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨v, hv0, hv⟩ : ∃ v : V, v ≠ 0 ∧ ∀ W ∈ T, v ∉ W → W = ⊥ := by
      by_cases hT' : ∃ W ∈ T, W ≠ ⊥
      · obtain ⟨B₀, ⟨_, hB₀⟩, hleast⟩ := exists_least_of_isChain
          (hT.mono (fun W hW => hW.1) : IsChain (· ≤ ·) {W | W ∈ T ∧ W ≠ ⊥}) hT'
        obtain ⟨v, hvB, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB₀
        refine ⟨v, hv0, fun W hW hvW => ?_⟩
        by_contra hW0
        exact hvW (hleast W ⟨hW, hW0⟩ hvB)
      · push Not at hT'
        obtain ⟨v, hv0⟩ := exists_ne (0 : V)
        exact ⟨v, hv0, fun W hW _ => hT' W hW⟩
    set N : Submodule E V := E ∙ v
    have hN : finrank E N = 1 := finrank_span_singleton hv0
    have hQ : finrank E (V ⧸ N) = d := by
      have := N.finrank_quotient_add_finrank
      omega
    have hSq : IsChain (· ≤ ·) (Submodule.map N.mkQ '' S) :=
      hS.image_of_map_rel _ _ _ fun _ _ h => Submodule.map_mono h
    have hTq : IsChain (· ≤ ·) (Submodule.map N.mkQ '' T) :=
      hT.image_of_map_rel _ _ _ fun _ _ h => Submodule.map_mono h
    obtain ⟨g, hg⟩ := ih (V ⧸ N) hQ _ _ hSq hTq
    choose A hA using fun k => exists_least_mem_map hS N (g k)
    choose B hB using fun k => exists_least_mem_map hT N (g k)
    have hAB : ∀ k, g k ∈ (A k ⊓ B k).map N.mkQ := by
      intro k
      obtain ⟨a, ha, hak⟩ := Submodule.mem_map.1 (hA k).2.1
      obtain ⟨b, hb, hbk⟩ := Submodule.mem_map.1 (hB k).2.1
      by_cases hvB : v ∈ B k
      · have hab : a - b ∈ N := by
          rw [Submodule.mkQ_apply] at hak hbk
          exact (Submodule.Quotient.eq N).1 (hak.trans hbk.symm)
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hab
        have haB : a ∈ B k := by
          have e : a = b + c • v := by rw [hc]; abel
          rw [e]
          exact (B k).add_mem hb ((B k).smul_mem c hvB)
        exact Submodule.mem_map.2 ⟨a, ⟨ha, haB⟩, hak⟩
      · have hBT : B k ∈ T := by
          rcases (hB k).1 with h | h
          · exact h
          · exact absurd (h ▸ Submodule.mem_top) hvB
        have hb0 : b = 0 := by
          have := hv (B k) hBT hvB
          rw [this] at hb
          exact (Submodule.mem_bot E).1 hb
        rw [← hbk, hb0, map_zero]
        exact Submodule.zero_mem _
    choose u hu hu' using fun k => Submodule.mem_map.1 (hAB k)
    let F : Option (Fin (finrank E (V ⧸ N))) → V := fun o => o.elim v u
    have hvN : N.mkQ v = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_span_singleton_self v
    have hli : LinearIndependent E F := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fintype.sum_option] at hc
      have h1 : ∑ k, c (some k) • g k = 0 := by
        have := congrArg N.mkQ hc
        simp only [map_add, map_sum, map_smul, map_zero, F, Option.elim_none, Option.elim_some,
          hvN, smul_zero, zero_add, hu'] at this
        exact this
      have h2 := Fintype.linearIndependent_iff.1 g.linearIndependent _ h1
      have h3 : c none • v = 0 := by
        have h4 := hc
        simp only [F, Option.elim_none, Option.elim_some, h2, zero_smul, Finset.sum_const_zero,
          add_zero] at h4
        exact h4
      intro o
      cases o with
      | none => exact (smul_eq_zero.1 h3).resolve_right hv0
      | some k => exact h2 k
    have hcard : Fintype.card (Option (Fin (finrank E (V ⧸ N)))) = finrank E V := by
      rw [Fintype.card_option, Fintype.card_fin]
      omega
    let f₀ : Basis (Option (Fin (finrank E (V ⧸ N)))) E V :=
      basisOfLinearIndependentOfCardEqFinrank' F hli hcard
    have hadapt : ∀ U ∈ S ∪ T, IsAdapted F U := by
      intro U hU x hx
      have hmem : ∀ k, g k ∈ U.map N.mkQ → u k ∈ U := by
        intro k hk
        rcases hU with hU | hU
        · exact (hA k).2.2 U hU hk (hu k).1
        · exact (hB k).2.2 U hU hk (hu k).2
      have hUq : U.map N.mkQ ∈ (Submodule.map N.mkQ '' S) ∪ (Submodule.map N.mkQ '' T) := by
        rcases hU with hU | hU
        · exact Or.inl ⟨U, hU, rfl⟩
        · exact Or.inr ⟨U, hU, rfl⟩
      have hx' := hg _ hUq (Submodule.mem_map_of_mem hx)
      set I := {k | g k ∈ U.map N.mkQ}
      have himg : g '' I = N.mkQ '' (u '' I) := by
        rw [Set.image_image]
        exact Set.image_congr fun k _ => (hu' k).symm
      rw [himg, ← Submodule.map_span] at hx'
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 hx'
      have hyU : span E (u '' I) ≤ U := by
        rw [Submodule.span_le]
        rintro _ ⟨k, hk, rfl⟩
        exact hmem k hk
      have hyF : span E (u '' I) ≤ span E (F '' {o | F o ∈ U}) := by
        apply Submodule.span_mono
        rintro _ ⟨k, hk, rfl⟩
        exact ⟨some k, hmem k hk, rfl⟩
      have hxy : x - y ∈ N := by
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply] at hyx
        exact (Submodule.Quotient.eq N).1 hyx.symm
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hxy
      have hxe : x = y + c • v := by rw [hc]; abel
      by_cases hvU : v ∈ U
      · rw [hxe]
        refine Submodule.add_mem _ (hyF hy) (Submodule.smul_mem _ c ?_)
        exact Submodule.subset_span ⟨none, hvU, rfl⟩
      · have hc0 : c = 0 := by
          by_contra hc0
          apply hvU
          have h1 : c • v ∈ U := by
            rw [hc]
            exact U.sub_mem hx (hyU hy)
          have h2 := U.smul_mem c⁻¹ h1
          rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h2
        rw [hxe, hc0, zero_smul, add_zero]
        exact hyF hy
    let ε := Fintype.equivFinOfCardEq hcard
    refine ⟨f₀.reindex ε, fun U hU => ?_⟩
    rw [Basis.coe_reindex]
    have hf₀ : (f₀ : Option (Fin (finrank E (V ⧸ N))) → V) = F :=
      coe_basisOfLinearIndependentOfCardEqFinrank' F hli hcard
    rw [hf₀]
    exact isAdapted_comp_equiv F ε.symm U (hadapt U hU)

theorem exists_basis_isAdapted {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (S T : Set (Submodule E V)) (hS : IsChain (· ≤ ·) S) (hT : IsChain (· ≤ ·) T) :
    ∃ f : Basis (Fin (finrank E V)) E V, ∀ U ∈ S ∪ T, IsAdapted f U :=
  exists_basis_isAdapted_aux _ V rfl S T hS hT

def lowerSpan {ι V : Type*} [AddCommGroup V] [Module E V] (f : ι → V) (x : ι → ℝ) (s : ℝ) :
    Submodule E V :=
  span E (f '' {i | x i < s})

def closedLowerSpan {ι V : Type*} [AddCommGroup V] [Module E V] (f : ι → V) (x : ι → ℝ)
    (s : ℝ) : Submodule E V :=
  span E (f '' {i | x i ≤ s})

theorem lowerSpan_mono {ι V : Type*} [AddCommGroup V] [Module E V] (f : ι → V) (x : ι → ℝ)
    {s s' : ℝ} (h : s ≤ s') : lowerSpan (E := E) f x s ≤ lowerSpan f x s' := by
  apply Submodule.span_mono
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, lt_of_lt_of_le hi h, rfl⟩

theorem isChain_range_lowerSpan {ι V : Type*} [AddCommGroup V] [Module E V] (f : ι → V)
    (x : ι → ℝ) : IsChain (· ≤ ·) (Set.range (lowerSpan (E := E) f x)) := by
  rintro _ ⟨s, rfl⟩ _ ⟨s', rfl⟩ _
  rcases le_total s s' with h | h
  · exact Or.inl (lowerSpan_mono f x h)
  · exact Or.inr (lowerSpan_mono f x h)

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module E V]

theorem finrank_lowerSpan {f : ι → V} (hf : LinearIndependent E f) (x : ι → ℝ) (s : ℝ) :
    finrank E (lowerSpan (E := E) f x s) = Fintype.card {i // x i < s} := by
  classical
  have h := finrank_span_eq_card (hf.comp (Subtype.val : {i // x i < s} → ι)
    Subtype.val_injective)
  rw [← h]
  unfold lowerSpan
  rw [Set.range_comp, Subtype.range_coe_subtype]

theorem exists_lt_iff_le (x x' : ι → ℝ) (s : ℝ) :
    ∃ s' : ℝ, ∀ i, (x i < s' ↔ x i ≤ s) ∧ (x' i < s' ↔ x' i ≤ s) := by
  classical
  set D : Finset ℝ := insert 1 (((Finset.univ.filter fun i => s < x i).image fun i => x i - s) ∪
    ((Finset.univ.filter fun i => s < x' i).image fun i => x' i - s))
  have hD : D.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  set δ := D.min' hD
  have hδ : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with h | h
    · rw [h]; exact one_pos
    · rcases Finset.mem_union.1 h with h | h
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
        have := (Finset.mem_filter.1 hi).2
        linarith
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
        have := (Finset.mem_filter.1 hi).2
        linarith
  refine ⟨s + δ, fun i =>
    ⟨⟨fun h => ?_, fun h => by linarith⟩, ⟨fun h => ?_, fun h => by linarith⟩⟩⟩
  · by_contra hc
    push Not at hc
    have hmem : x i - s ∈ D := Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, rfl⟩))
    have := Finset.min'_le D _ hmem
    linarith
  · by_contra hc
    push Not at hc
    have hmem : x' i - s ∈ D := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, rfl⟩))
    have := Finset.min'_le D _ hmem
    linarith

theorem card_le_eq_of_lowerSpan_eq {f f' : ι → V} (hf : LinearIndependent E f)
    (hf' : LinearIndependent E f') {x x' : ι → ℝ}
    (h : ∀ s, lowerSpan (E := E) f x s = lowerSpan f' x' s) (s : ℝ) :
    Fintype.card {i // x i ≤ s} = Fintype.card {i // x' i ≤ s} := by
  obtain ⟨s', hs'⟩ := exists_lt_iff_le x x' s
  have h1 := finrank_lowerSpan hf x s'
  have h2 := finrank_lowerSpan hf' x' s'
  rw [h s'] at h1
  rw [h1] at h2
  have e1 : Fintype.card {i // x i < s'} = Fintype.card {i // x i ≤ s} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i => (hs' i).1)
  have e2 : Fintype.card {i // x' i < s'} = Fintype.card {i // x' i ≤ s} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i => (hs' i).2)
  omega

theorem card_eq_eq_of_lowerSpan_eq {f f' : ι → V} (hf : LinearIndependent E f)
    (hf' : LinearIndependent E f') {x x' : ι → ℝ}
    (h : ∀ s, lowerSpan (E := E) f x s = lowerSpan f' x' s) (v : ℝ) :
    Fintype.card {i // x i = v} = Fintype.card {i // x' i = v} := by
  classical
  have hle := card_le_eq_of_lowerSpan_eq hf hf' h v
  have hlt : Fintype.card {i // x i < v} = Fintype.card {i // x' i < v} := by
    rw [← finrank_lowerSpan hf x v, ← finrank_lowerSpan hf' x' v, h v]
  have split : ∀ y : ι → ℝ, Fintype.card {i // y i ≤ v} =
      Fintype.card {i // y i < v} + Fintype.card {i // y i = v} := by
    intro y
    simp only [Fintype.card_subtype]
    rw [← Finset.card_union_eq_card_add_card.2]
    · congr 1
      ext i
      simp [le_iff_lt_or_eq]
    · rw [Finset.disjoint_left]
      intro i hi hi'
      simp only [Finset.mem_filter] at hi hi'
      exact absurd hi'.2 (ne_of_lt hi.2)
  have := split x
  have := split x'
  omega

theorem exists_equiv_of_lowerSpan_eq {f f' : ι → V} (hf : LinearIndependent E f)
    (hf' : LinearIndependent E f') {x x' : ι → ℝ}
    (h : ∀ s, lowerSpan (E := E) f x s = lowerSpan f' x' s) :
    ∃ π : ι ≃ ι, ∀ i, x' (π i) = x i := by
  classical
  let e : ∀ v, {i // x i = v} ≃ {i // x' i = v} := fun v =>
    Fintype.equivOfCardEq (card_eq_eq_of_lowerSpan_eq hf hf' h v)
  exact ⟨Equiv.ofFiberEquiv e, fun i => Equiv.ofFiberEquiv_map e i⟩

theorem sum_eq_of_lowerSpan_eq {f f' : ι → V} (hf : LinearIndependent E f)
    (hf' : LinearIndependent E f') {x x' : ι → ℝ}
    (h : ∀ s, lowerSpan (E := E) f x s = lowerSpan f' x' s) (φ : ℝ → ℝ) :
    ∑ i, φ (x i) = ∑ i, φ (x' i) := by
  obtain ⟨π, hπ⟩ := exists_equiv_of_lowerSpan_eq hf hf' h
  rw [← Equiv.sum_comp π fun i => φ (x' i)]
  simp only [hπ]

theorem forall_of_lowerSpan_eq {f f' : ι → V} (hf : LinearIndependent E f)
    (hf' : LinearIndependent E f') {x x' : ι → ℝ}
    (h : ∀ s, lowerSpan (E := E) f x s = lowerSpan f' x' s) (P : ℝ → Prop)
    (hP : ∀ i, P (x i)) : ∀ i, P (x' i) := by
  obtain ⟨π, hπ⟩ := exists_equiv_of_lowerSpan_eq hf hf' h
  intro i
  have := hP (π.symm i)
  rwa [← hπ, Equiv.apply_symm_apply] at this

noncomputable def levelOf (f : ι → V) (x : ι → ℝ) (w : V) : ℝ := by
  classical
  exact if h : ((Finset.univ.image x).filter fun v => w ∈ closedLowerSpan (E := E) f x v).Nonempty
    then ((Finset.univ.image x).filter fun v => w ∈ closedLowerSpan (E := E) f x v).min' h else 0

theorem mem_lowerSpan_iff_levelOf_lt {f : ι → V} (x : ι → ℝ) {w : V}
    (hw : w ∈ span E (Set.range f)) (hw0 : w ≠ 0) (s : ℝ) :
    w ∈ lowerSpan (E := E) f x s ↔ levelOf (E := E) f x w < s := by
  classical
  set S := (Finset.univ.image x).filter fun v => w ∈ closedLowerSpan (E := E) f x v
  have hne : S.Nonempty := by
    have hι : (Finset.univ : Finset ι).Nonempty := by
      by_contra hι
      rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hι
      apply hw0
      have := hι
      rw [Set.range_eq_empty f, Submodule.span_empty] at hw
      exact (Submodule.mem_bot E).1 hw
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image Finset.univ x hι
    refine ⟨x i₀, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem x hi₀, ?_⟩⟩
    have : Set.range f = f '' {i | x i ≤ x i₀} := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, hmax i (Finset.mem_univ _), rfl⟩
      · rintro ⟨i, _, rfl⟩
        exact ⟨i, rfl⟩
    unfold closedLowerSpan
    rwa [← this]
  have hlev : levelOf (E := E) f x w = S.min' hne := by
    unfold levelOf
    rw [dite_eq_left_of_eq_true (eq_true hne)]
  rw [hlev]
  constructor
  · intro hws
    have hA : (Finset.univ.filter fun i => x i < s).Nonempty := by
      by_contra hA
      rw [Finset.not_nonempty_iff_eq_empty] at hA
      apply hw0
      have : f '' {i | x i < s} = ∅ := by
        ext y
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨i, hi, _⟩
        have : i ∈ Finset.univ.filter fun i => x i < s :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
        rw [hA] at this
        exact Finset.notMem_empty _ this
      unfold lowerSpan at hws
      rw [this, Submodule.span_empty] at hws
      exact (Submodule.mem_bot E).1 hws
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image _ x hA
    have hi₀s : x i₀ < s := (Finset.mem_filter.1 hi₀).2
    have hmemS : x i₀ ∈ S := by
      refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem x (Finset.mem_univ _), ?_⟩
      have : f '' {i | x i < s} = f '' {i | x i ≤ x i₀} := by
        congr 1
        ext i
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hi
          exact hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        · intro hi
          exact lt_of_le_of_lt hi hi₀s
      unfold lowerSpan at hws
      unfold closedLowerSpan
      rwa [← this]
    exact lt_of_le_of_lt (Finset.min'_le S _ hmemS) hi₀s
  · intro hlt
    have hmem := Finset.min'_mem S hne
    have hw' := (Finset.mem_filter.1 hmem).2
    refine Submodule.span_mono ?_ hw'
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, lt_of_le_of_lt hi hlt, rfl⟩

theorem lowerSpan_levelOf (f : ι → V) (x : ι → ℝ) (g : Basis ι E V)
    (hf : span E (Set.range f) = ⊤) (hg : ∀ s, IsAdapted g (lowerSpan (E := E) f x s)) (s : ℝ) :
    lowerSpan (E := E) g (fun k => levelOf (E := E) f x (g k)) s = lowerSpan f x s := by
  have key : ∀ k, g k ∈ lowerSpan (E := E) f x s ↔ levelOf (E := E) f x (g k) < s := fun k =>
    mem_lowerSpan_iff_levelOf_lt x (by rw [hf]; exact Submodule.mem_top) (g.ne_zero k) s
  apply le_antisymm
  · rw [lowerSpan, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    exact (key k).2 hk
  · refine (hg s).trans (Submodule.span_mono ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, (key k).1 hk, rfl⟩

variable [FiniteDimensional E V]

theorem exists_common_basis (e e' : Basis ι E V) (x x' : ι → ℝ) :
    ∃ (f : Basis ι E V) (y y' : ι → ℝ), (∀ s, lowerSpan (E := E) f y s = lowerSpan e x s) ∧
      ∀ s, lowerSpan (E := E) f y' s = lowerSpan e' x' s := by
  obtain ⟨g, hg⟩ := exists_basis_isAdapted (Set.range (lowerSpan (E := E) e x))
    (Set.range (lowerSpan (E := E) e' x')) (isChain_range_lowerSpan e x)
    (isChain_range_lowerSpan e' x')
  have hcard : Fintype.card ι = finrank E V := (Module.finrank_eq_card_basis e).symm
  let eq : ι ≃ Fin (finrank E V) := Fintype.equivFinOfCardEq hcard
  let f := g.reindex eq.symm
  have hf : ∀ U ∈ Set.range (lowerSpan (E := E) e x) ∪ Set.range (lowerSpan (E := E) e' x'),
      IsAdapted f U := by
    intro U hU
    have : (f : ι → V) = g ∘ eq := by
      rw [Basis.coe_reindex, Equiv.symm_symm]
    rw [this]
    exact isAdapted_comp_equiv g eq U (hg U hU)
  refine ⟨f, fun k => levelOf (E := E) e x (f k), fun k => levelOf (E := E) e' x' (f k), ?_, ?_⟩
  · exact lowerSpan_levelOf e x f e.span_eq (fun s => hf _ (Or.inl ⟨s, rfl⟩))
  · exact lowerSpan_levelOf e' x' f e'.span_eq (fun s => hf _ (Or.inr ⟨s, rfl⟩))

end B0169
