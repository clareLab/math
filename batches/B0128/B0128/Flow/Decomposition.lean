module

public import B0128.Statements.Main
public import B0082.Statements.Main

@[expose] public section

namespace B0128

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network

variable {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
  (tail head : α → V)

def IsArcWalk : V → V → List α → Prop
  | s, t, [] => s = t
  | s, t, a :: L => tail a = s ∧ IsArcWalk (head a) t L

def arcNetOut (φ : α → ℝ) (v : V) : ℝ :=
  ∑ a, φ a * ((if tail a = v then 1 else 0) - (if head a = v then 1 else 0))

variable {tail head}

omit [Fintype V] in
theorem arcNetOut_count {s t : V} :
    ∀ L : List α, IsArcWalk tail head s t L → ∀ v,
      arcNetOut tail head (fun a => (L.count a : ℝ)) v =
        (if s = v then 1 else 0) - (if t = v then 1 else 0) := by
  intro L
  induction L generalizing s with
  | nil =>
    intro hst v
    simp only [IsArcWalk] at hst
    subst hst
    simp [arcNetOut]
  | cons a L ih =>
    intro hw v
    obtain ⟨ha, hL⟩ := hw
    have h1 := ih hL v
    unfold arcNetOut at h1 ⊢
    have e : ∀ b, ((a :: L).count b : ℝ) = (L.count b : ℝ) + (if b = a then 1 else 0) := by
      intro b
      rw [List.count_cons]
      push_cast
      split_ifs with h1 h2 h2 <;> simp_all
    simp only [e, add_mul, Finset.sum_add_distrib, h1, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ha]
    ring

omit [DecidableEq α] [Fintype V] in
theorem arcNetOut_sub (φ ψ : α → ℝ) (c : ℝ) (v : V) :
    arcNetOut tail head (fun a => φ a - c * ψ a) v =
      arcNetOut tail head φ v - c * arcNetOut tail head ψ v := by
  unfold arcNetOut
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

omit [DecidableEq α] in
theorem exists_walk_of_netOut {φ : α → ℝ} (hφ : ∀ a, 0 ≤ φ a) {s t : V} {r : ℝ} (hr : 0 < r)
    (hcons : ∀ v, arcNetOut tail head φ v =
      (if v = s then r else 0) - (if v = t then r else 0)) (hst : s ≠ t) :
    ∃ L : List α, IsArcWalk tail head s t L ∧ L ≠ [] ∧ ∀ a ∈ L, 0 < φ a := by
  classical
  let R : Finset V := Finset.univ.filter fun v =>
    ∃ L : List α, IsArcWalk tail head s v L ∧ ∀ a ∈ L, 0 < φ a
  have hsR : s ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ _, [], rfl, by simp⟩
  by_cases htR : t ∈ R
  · obtain ⟨L, hL, hpos⟩ := (Finset.mem_filter.1 htR).2
    refine ⟨L, hL, fun h0 => ?_, hpos⟩
    rw [h0] at hL
    exact hst hL
  · exfalso
    have hclosed : ∀ a, 0 < φ a → tail a ∈ R → head a ∈ R := by
      intro a ha htail
      obtain ⟨L, hL, hpos⟩ := (Finset.mem_filter.1 htail).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, L ++ [a], ?_, ?_⟩
      · have key : ∀ (L : List α) (u : V), IsArcWalk tail head u (tail a) L →
            IsArcWalk tail head u (head a) (L ++ [a]) := by
          intro L
          induction L with
          | nil =>
            intro u hu
            simp only [IsArcWalk] at hu
            exact ⟨hu.symm, rfl⟩
          | cons b L ih =>
            intro u hu
            exact ⟨hu.1, ih _ hu.2⟩
        exact key L s hL
      · intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact hpos b hb
        · rw [List.mem_singleton.1 hb]
          exact ha
    have hsum : ∑ v ∈ R, arcNetOut tail head φ v = r := by
      rw [Finset.sum_congr rfl fun v _ => hcons v, Finset.sum_sub_distrib,
        Finset.sum_ite_eq' R s, Finset.sum_ite_eq' R t, ite_eq_left hsR, ite_eq_right htR, sub_zero]
    have hle : ∑ v ∈ R, arcNetOut tail head φ v ≤ 0 := by
      unfold arcNetOut
      rw [Finset.sum_comm]
      refine Finset.sum_nonpos fun a _ => ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      by_cases hpa : 0 < φ a
      · by_cases htail : tail a ∈ R
        · rw [ite_eq_left htail, ite_eq_left (hclosed a hpa htail), sub_self, mul_zero]
        · rw [ite_eq_right htail]
          split_ifs <;> nlinarith [hφ a]
      · have h0 : φ a = 0 := le_antisymm (not_lt.1 hpa) (hφ a)
        rw [h0, zero_mul]
    linarith

theorem exists_walk_decomposition {s t : V} (hst : s ≠ t) :
    ∀ (n : ℕ) (φ : α → ℝ) (r : ℝ), (Finset.univ.filter fun a => 0 < φ a).card ≤ n →
      (∀ a, 0 ≤ φ a) → 0 ≤ r →
      (∀ v, arcNetOut tail head φ v = (if v = s then r else 0) - (if v = t then r else 0)) →
      ∃ D : List (List α × ℝ), (∀ x ∈ D, IsArcWalk tail head s t x.1 ∧ 0 < x.2) ∧
        (D.map Prod.snd).sum = r ∧ ∀ a, (D.map fun x => x.2 * (x.1.count a : ℝ)).sum ≤ φ a := by
  classical
  intro n
  induction n with
  | zero =>
    intro φ r hcard hφ hr hcons
    rcases hr.lt_or_eq with hr | hr
    · obtain ⟨L, _, hLne, hpos⟩ := exists_walk_of_netOut hφ hr hcons hst
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil L hLne
      have : a ∈ Finset.univ.filter fun a => 0 < φ a :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos a ha⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)] at this
      simp at this
    · exact ⟨[], by simp, by simp [hr], fun a => by simp [hφ a]⟩
  | succ n ih =>
    intro φ r hcard hφ hr hcons
    rcases hr.lt_or_eq with hr | hr
    · obtain ⟨L, hL, hLne, hpos⟩ := exists_walk_of_netOut hφ hr hcons hst
      have hTne : L.toFinset.Nonempty := List.toFinset_nonempty_iff L |>.2 hLne
      set μ₀ := L.toFinset.inf' hTne fun a => φ a / L.count a with hμ₀
      have hμ₀pos : 0 < μ₀ := by
        rw [hμ₀, Finset.lt_inf'_iff]
        intro a ha
        have ha' := List.mem_toFinset.1 ha
        exact div_pos (hpos a ha') (by exact_mod_cast List.count_pos_iff.2 ha')
      set μ := min r μ₀ with hμ
      have hμpos : 0 < μ := lt_min hr hμ₀pos
      have hμle : ∀ a, μ * (L.count a : ℝ) ≤ φ a := by
        intro a
        by_cases ha : a ∈ L
        · have hc : (0 : ℝ) < L.count a := by exact_mod_cast List.count_pos_iff.2 ha
          have h1 : μ ≤ φ a / L.count a :=
            (min_le_right _ _).trans (Finset.inf'_le _ (List.mem_toFinset.2 ha))
          rw [le_div_iff₀ hc] at h1
          linarith
        · rw [List.count_eq_zero_of_not_mem ha]
          simp [hφ a]
      set φ' : α → ℝ := fun a => φ a - μ * (L.count a : ℝ) with hφ'
      have hφ'nn : ∀ a, 0 ≤ φ' a := fun a => by
        simp only [hφ']
        linarith [hμle a]
      have hcons' : ∀ v, arcNetOut tail head φ' v =
          (if v = s then r - μ else 0) - (if v = t then r - μ else 0) := by
        intro v
        rw [hφ', arcNetOut_sub, hcons v, arcNetOut_count L hL v]
        by_cases h1 : v = s
        · subst h1
          simp only [ite_true, ite_eq_right hst, ite_eq_right (Ne.symm hst)]
          ring
        · by_cases h2 : v = t
          · subst h2
            simp only [ite_true, ite_eq_right h1, ite_eq_right (Ne.symm h1)]
            ring
          · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right (Ne.symm h1),
              ite_eq_right (Ne.symm h2)]
            ring
      by_cases hμr : μ = r
      · refine ⟨[(L, r)], ?_, by simp, fun a => ?_⟩
        · intro x hx
          rw [List.mem_singleton.1 hx]
          exact ⟨hL, hr⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [← hμr]
          exact hμle a
      · have hμlt : μ < r := lt_of_le_of_ne (min_le_left _ _) hμr
        have hμeq : μ = μ₀ := by
          rcases min_cases r μ₀ with h | h
          · exact absurd h.1 hμr
          · exact h.1
        obtain ⟨a₀, ha₀, ha₀eq⟩ := Finset.exists_mem_eq_inf' hTne fun a => φ a / L.count a
        have ha₀L := List.mem_toFinset.1 ha₀
        have hc₀ : (0 : ℝ) < L.count a₀ := by exact_mod_cast List.count_pos_iff.2 ha₀L
        have hφ'a₀ : φ' a₀ = 0 := by
          simp only [hφ']
          rw [hμeq, hμ₀, ha₀eq, div_mul_cancel₀ _ hc₀.ne', sub_self]
        have hsub : (Finset.univ.filter fun a => 0 < φ' a) ⊆
            (Finset.univ.filter fun a => 0 < φ a).erase a₀ := by
          intro a ha
          have ha' := (Finset.mem_filter.1 ha).2
          refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
          · rw [h, hφ'a₀] at ha'
            exact lt_irrefl _ ha'
          · have := hμle a
            simp only [hφ'] at ha'
            have h2 : 0 ≤ μ * (L.count a : ℝ) := mul_nonneg hμpos.le (Nat.cast_nonneg _)
            linarith
        have hcard' : (Finset.univ.filter fun a => 0 < φ' a).card ≤ n := by
          have h1 := Finset.card_le_card hsub
          have h2 : a₀ ∈ Finset.univ.filter fun a => 0 < φ a :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos a₀ ha₀L⟩
          rw [Finset.card_erase_of_mem h2] at h1
          omega
        obtain ⟨D, hD1, hD2, hD3⟩ := ih φ' (r - μ) hcard' hφ'nn (by linarith) hcons'
        refine ⟨(L, μ) :: D, ?_, ?_, fun a => ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with hx | hx
          · rw [hx]
            exact ⟨hL, hμpos⟩
          · exact hD1 x hx
        · simp only [List.map_cons, List.sum_cons, hD2]
          ring
        · simp only [List.map_cons, List.sum_cons]
          have := hD3 a
          simp only [hφ'] at this
          linarith
    · exact ⟨[], by simp, by simp [hr], fun a => by simp [hφ a]⟩

end B0128
