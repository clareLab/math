module

public import B0073.Graph.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace B0073

open Finset

variable {V A : Type*}

inductive IsWalk (ends : A → V × V) : V → List (A × V) → V → Prop
  | nil (u : V) : IsWalk ends u [] u
  | cons {u w z : V} {a : A} {s : List (A × V)} :
      Joins ends a u w → IsWalk ends w s z → IsWalk ends u ((a, w) :: s) z

def walkVertices (u : V) (s : List (A × V)) : List V :=
  u :: s.map Prod.snd

def walkLength (l : A → ℝ) (s : List (A × V)) : ℝ :=
  (s.map fun p => l p.1).sum

variable {ends : A → V × V}

theorem walkLength_nonneg {l : A → ℝ} (hl : ∀ a, 0 < l a) (s : List (A × V)) :
    0 ≤ walkLength l s := by
  induction s with
  | nil => simp [walkLength]
  | cons p s ih =>
    simp only [walkLength, List.map_cons, List.sum_cons] at ih ⊢
    exact add_nonneg (hl p.1).le ih

theorem walkLength_append (l : A → ℝ) (s t : List (A × V)) :
    walkLength l (s ++ t) = walkLength l s + walkLength l t := by
  simp [walkLength]

theorem walkLength_le_of_prefix {l : A → ℝ} (hl : ∀ a, 0 < l a) {s t : List (A × V)}
    (h : t <+: s) : walkLength l t ≤ walkLength l s := by
  obtain ⟨r, rfl⟩ := h
  rw [walkLength_append]
  linarith [walkLength_nonneg hl r]

theorem IsWalk.exists_prefix {u z w : V} {s : List (A × V)} (h : IsWalk ends u s z)
    (hw : w ∈ walkVertices u s) : ∃ t, IsWalk ends u t w ∧ t <+: s := by
  induction h with
  | nil u =>
    simp only [walkVertices, List.map_nil, List.mem_singleton] at hw
    exact ⟨[], by rw [hw]; exact IsWalk.nil u, List.nil_prefix⟩
  | @cons u w' z a s ha hs ih =>
    by_cases hwu : w = u
    · exact ⟨[], by rw [hwu]; exact IsWalk.nil u, List.nil_prefix⟩
    · have hw' : w ∈ walkVertices w' s := by
        simpa [walkVertices, hwu] using hw
      obtain ⟨t, ht, hts⟩ := ih hw'
      exact ⟨(a, w') :: t, IsWalk.cons ha ht, List.cons_prefix_cons.2 ⟨rfl, hts⟩⟩

theorem IsWalk.append_step {u z w : V} {a : A} {s : List (A × V)} (h : IsWalk ends u s z)
    (ha : Joins ends a z w) : IsWalk ends u (s ++ [(a, w)]) w := by
  induction h with
  | nil u => exact IsWalk.cons ha (IsWalk.nil w)
  | cons hb _ ih => exact IsWalk.cons hb (ih ha)

theorem walkVertices_length (u : V) (s : List (A × V)) :
    (walkVertices u s).length = s.length + 1 := by
  simp [walkVertices]

theorem IsWalk.joins_getElem {u z : V} {s : List (A × V)} (h : IsWalk ends u s z) (i : ℕ)
    (hi : i < s.length) :
    Joins ends s[i].1 ((walkVertices u s)[i]'(by simp [walkVertices]; omega))
      ((walkVertices u s)[i + 1]'(by simp [walkVertices]; omega)) := by
  induction h generalizing i with
  | nil u => simp at hi
  | @cons u w z a s ha hs ih =>
    cases i with
    | zero => simpa [walkVertices] using ha
    | succ i =>
      have hi' : i < s.length := by simpa using hi
      simpa [walkVertices] using ih i hi'

theorem IsWalk.getElem_last {u z : V} {s : List (A × V)} (h : IsWalk ends u s z) :
    (walkVertices u s)[s.length]'(by simp [walkVertices]) = z := by
  induction h with
  | nil u => simp [walkVertices]
  | cons _ _ ih => simpa [walkVertices] using ih

theorem exists_cycle_of_walk (l : A → ℝ) {e : A} {x y : V} {s : List (A × V)}
    (he : ends e = (x, y)) (h : IsWalk ends y s x) (hnd : (walkVertices y s).Nodup)
    (hne : ∀ p ∈ s, p.1 ≠ e) :
    ∃ (n : ℕ) (c : Fin (n + 1) → A) (v : Fin (n + 1) → V), IsCycle ends c v ∧
      (∃ i, c i = e) ∧ ∑ k, l (c k) = walkLength l s + l e := by
  have hlen := walkVertices_length y s
  let v : Fin (s.length + 1) → V := fun i => (walkVertices y s)[i.val]'(by omega)
  let c : Fin (s.length + 1) → A := fun i => if hi : i.val < s.length then s[i.val].1 else e
  have hv : Function.Injective v := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hij)
  have hvv : ∀ i j : ℕ, (hi : i < s.length + 1) → (hj : j < s.length + 1) →
      (walkVertices y s)[i]'(by omega) = (walkVertices y s)[j]'(by omega) → i = j :=
    fun i j _ _ hij => (List.Nodup.getElem_inj_iff hnd).1 hij
  have hc : Function.Injective c := by
    intro i j hij
    simp only [c] at hij
    by_cases hi : i.val < s.length <;> by_cases hj : j.val < s.length <;>
      simp only [hi, hj, dite_true, dite_false] at hij
    · have h1 := h.joins_getElem i.val hi
      have h2 := h.joins_getElem j.val hj
      rw [hij] at h1
      apply Fin.ext
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;>
        simp only [Prod.mk.injEq] at h2
      · exact hvv _ _ (by omega) (by omega) h2.1
      · have := hvv _ _ (by omega) (by omega) h2.1
        have := hvv _ _ (by omega) (by omega) h2.2
        omega
      · have := hvv _ _ (by omega) (by omega) h2.1
        have := hvv _ _ (by omega) (by omega) h2.2
        omega
      · exact hvv _ _ (by omega) (by omega) h2.2
    · exact absurd hij (hne _ (List.getElem_mem _))
    · exact absurd hij.symm (hne _ (List.getElem_mem _))
    · exact Fin.ext (by omega)
  refine ⟨s.length, c, v, ⟨hc, hv, fun i => ?_⟩, ⟨Fin.last _, by simp [c]⟩, ?_⟩
  · by_cases hi : i.val < s.length
    · have hsucc : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add_one_of_lt (by simpa [Fin.lt_def] using hi)]
      have h1 := h.joins_getElem i.val hi
      simp only [c, v, hi, dite_true, hsucc]
      exact h1
    · have hil : i = Fin.last _ := Fin.ext (by simp; omega)
      subst hil
      simp only [c, v, Fin.val_last, lt_irrefl, dite_false, Fin.last_add_one, Fin.val_zero]
      rw [he, h.getElem_last]
      left
      rfl
  · rw [Fin.sum_univ_castSucc]
    simp only [c, Fin.val_castSucc, Fin.is_lt, dite_true, Fin.val_last, lt_irrefl, dite_false]
    rw [walkLength, ← Fin.sum_univ_fun_getElem]

theorem exists_potential {l γ : A → ℝ} (hl : ∀ a, 0 < l a)
    (hcyc : ∀ (n : ℕ) (c : Fin (n + 1) → A) (v : Fin (n + 1) → V), IsCycle ends c v →
      ∀ i, γ (c i) ≤ ∑ k, l (c k))
    (e : A) (hle : l e < γ e) :
    ∃ π : V → ℝ, π (ends e).1 - π (ends e).2 = γ e - l e ∧
      ∀ a, a ≠ e → |π (ends a).2 - π (ends a).1| ≤ l a := by
  set x := (ends e).1
  set y := (ends e).2
  have he : ends e = (x, y) := rfl
  set c := γ e - l e with hcdef
  have hc : 0 < c := by linarith
  let P : V → Set ℝ := fun z => insert c {r | ∃ s, IsWalk ends y s z ∧
    (walkVertices y s).Nodup ∧ (∀ p ∈ s, p.1 ≠ e) ∧ r = walkLength l s}
  have hlow : ∀ z, ∀ r ∈ P z, 0 ≤ r := by
    rintro z r (rfl | ⟨s, -, -, -, rfl⟩)
    · exact hc.le
    · exact walkLength_nonneg hl s
  have hbdd : ∀ z, BddBelow (P z) := fun z => ⟨0, hlow z⟩
  have hne : ∀ z, (P z).Nonempty := fun z => ⟨c, Set.mem_insert _ _⟩
  let π : V → ℝ := fun z => sInf (P z)
  have hle' : ∀ z, ∀ r ∈ P z, π z ≤ r := fun z r hr => csInf_le (hbdd z) hr
  have hge : ∀ z t, (∀ r ∈ P z, t ≤ r) → t ≤ π z := fun z t ht => le_csInf (hne z) ht
  have hy : π y = 0 := by
    refine le_antisymm (hle' y 0 (Or.inr ⟨[], IsWalk.nil y, by simp [walkVertices],
      by simp, by simp [walkLength]⟩)) (hge y 0 (hlow y))
  have hx : π x = c := by
    refine le_antisymm (hle' x c (Set.mem_insert _ _)) (hge x c ?_)
    rintro r (rfl | ⟨s, hs, hnd, hav, rfl⟩)
    · exact le_rfl
    · obtain ⟨n, cy, v, hcy, ⟨i, hi⟩, hsum⟩ := exists_cycle_of_walk l he hs hnd hav
      have := hcyc n cy v hcy i
      rw [hi, hsum] at this
      linarith
  have hstep : ∀ a u w, a ≠ e → Joins ends a u w → π w ≤ π u + l a := by
    intro a u w hae ha
    have : π w - l a ≤ π u := by
      refine hge u _ ?_
      rintro r (rfl | ⟨s, hs, hnd, hav, rfl⟩)
      · linarith [hle' w c (Set.mem_insert _ _), hl a]
      · by_cases hw : w ∈ walkVertices y s
        · obtain ⟨t, ht, hts⟩ := hs.exists_prefix hw
          have hnd' : (walkVertices y t).Nodup :=
            hnd.sublist (List.IsPrefix.sublist (by
              simpa [walkVertices] using hts.map Prod.snd))
          have hav' : ∀ p ∈ t, p.1 ≠ e := fun p hp => hav p (hts.subset hp)
          have h1 := hle' w _ (Or.inr ⟨t, ht, hnd', hav', rfl⟩)
          have h2 := walkLength_le_of_prefix hl hts
          linarith [hl a]
        · have hw' : IsWalk ends y (s ++ [(a, w)]) w := hs.append_step ha
          have hnd' : (walkVertices y (s ++ [(a, w)])).Nodup := by
            have : walkVertices y (s ++ [(a, w)]) = walkVertices y s ++ [w] := by
              simp [walkVertices]
            rw [this, List.nodup_append]
            refine ⟨hnd, List.nodup_singleton w, ?_⟩
            intro b hb b' hb' hbb
            rw [List.mem_singleton.1 hb'] at hbb
            exact hw (hbb ▸ hb)
          have hav' : ∀ p ∈ s ++ [(a, w)], p.1 ≠ e := by
            intro p hp
            rcases List.mem_append.1 hp with hp | hp
            · exact hav p hp
            · rw [List.mem_singleton.1 hp]
              exact hae
          have h1 := hle' w _ (Or.inr ⟨_, hw', hnd', hav', rfl⟩)
          have hla : walkLength l [(a, w)] = l a := by simp [walkLength]
          rw [walkLength_append, hla] at h1
          linarith
    linarith
  refine ⟨π, by rw [hx, hy, sub_zero], fun a hae => ?_⟩
  rw [abs_sub_le_iff]
  constructor
  · linarith [hstep a _ _ hae (joins_ends ends a)]
  · linarith [hstep a _ _ hae (joins_ends ends a).symm]

theorem norm_le_of_cycles [Fintype V] [Fintype A] [DecidableEq A] [DecidableEq V]
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] {l γ : A → ℝ} (hl : ∀ a, 0 < l a)
    (hcyc : ∀ (n : ℕ) (c : Fin (n + 1) → A) (v : Fin (n + 1) → V), IsCycle ends c v →
      ∀ i, γ (c i) ≤ ∑ k, l (c k))
    {m : A → M} (hm : IsCirculation ends m) (e : A) :
    γ e * ‖m e‖ ≤ ∑ a, l a * ‖m a‖ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  by_cases hle : γ e ≤ l e
  · have := Finset.sum_nonneg fun a (_ : a ∈ univ.erase e) =>
      mul_nonneg (hl a).le (norm_nonneg (m a))
    nlinarith [norm_nonneg (m e)]
  · replace hle := not_le.1 hle
    obtain ⟨π, hπe, hπ⟩ := exists_potential hl hcyc e hle
    have h := norm_le_of_potential hm l π e (fun a ha => hπ a (Finset.ne_of_mem_erase ha))
      (by rw [hπe]; linarith)
    rw [hπe] at h
    nlinarith [norm_nonneg (m e)]

end B0073
