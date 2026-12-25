module

public import B0126.LogRatio.Construction.Core
public import B0073.Graph.Basic
public import B0126.LogRatio.Routing.Bound

@[expose] public section

namespace B0126.LogRatio

open B0073

section Cyclic

variable {V A : Type*} {n : ℕ}

def cyclicVertex (v : Fin (n + 1) → V) (t : ℕ) : V :=
  v ⟨t % (n + 1), Nat.mod_lt _ n.succ_pos⟩

theorem cyclicVertex_mod (v : Fin (n + 1) → V) (t : ℕ) :
    cyclicVertex v (t % (n + 1)) = cyclicVertex v t := by
  unfold cyclicVertex
  simp only [Nat.mod_mod]

theorem cyclicVertex_add (v : Fin (n + 1) → V) (t : ℕ) :
    cyclicVertex v (t + (n + 1)) = cyclicVertex v t := by
  unfold cyclicVertex
  simp only [Nat.add_mod_right]

theorem exists_ends_cyclicVertex {ends : A → V × V} {c : Fin (n + 1) → A}
    {v : Fin (n + 1) → V} (h : IsCycle ends c v) (t : ℕ) :
    ∃ a, ends a = (cyclicVertex v t, cyclicVertex v (t + 1)) ∨
      ends a = (cyclicVertex v (t + 1), cyclicVertex v t) := by
  have e : (⟨t % (n + 1), Nat.mod_lt _ n.succ_pos⟩ + 1 : Fin (n + 1)) =
      ⟨(t + 1) % (n + 1), Nat.mod_lt _ n.succ_pos⟩ := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', ← Nat.add_mod]
  have := h.2.2 ⟨t % (n + 1), Nat.mod_lt _ n.succ_pos⟩
  rw [e] at this
  exact ⟨_, this⟩

theorem cyclicVertex_ne {ends : A → V × V} {c : Fin (n + 1) → A} {v : Fin (n + 1) → V}
    (h : IsCycle ends c v) {s t : ℕ} (hst : s < t) (ht : t < s + (n + 1)) :
    cyclicVertex v s ≠ cyclicVertex v t := by
  intro he
  have hm : t % (n + 1) = s % (n + 1) := congrArg Fin.val (h.2.1 he).symm
  have h0 := Nat.sub_mod_eq_zero_of_mod_eq hm
  rw [Nat.mod_eq_of_lt (by omega)] at h0
  omega

end Cyclic

namespace Construction

open Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

theorem pathVertex_eq_interior {π π' : PathIndex p k} {t : ℕ} {s : Fin (pathLength k - 1)}
    (h : pathVertex p k π t = .inr (.inr (.inl (π', s)))) : π = π' ∧ t = s.val + 1 := by
  unfold pathVertex at h
  split_ifs at h with h0 h1 <;>
    simp only [reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, by show t = t - 1 + 1; omega⟩

theorem height_le (v : Vertex p k) : height p k v ≤ pathLength k := by
  rcases v with x | u | ⟨π, t⟩ | ⟨d, b⟩
  · exact Nat.zero_le _
  · exact le_rfl
  · have := t.isLt
    show t.val + 1 ≤ pathLength k
    omega
  · exact Nat.zero_le _

theorem eq_interior_of_height (v : Vertex p k) (h0 : 0 < height p k v)
    (h1 : height p k v < pathLength k) :
    ∃ π s, v = .inr (.inr (.inl (π, s))) ∧ height p k v = s.val + 1 := by
  rcases v with x | u | ⟨π, s⟩ | ⟨d, b⟩
  · exact absurd h0 (lt_irrefl 0)
  · exact absurd h1 (lt_irrefl _)
  · exact ⟨π, s, rfl, rfl⟩
  · exact absurd h0 (lt_irrefl 0)

theorem eq_hub_of_height (hk : 2 ≤ k) (v : Vertex p k) (h : height p k v = pathLength k) :
    v = hub p k := by
  have hL := three_le_pathLength hk
  rcases v with x | u | ⟨π, s⟩ | ⟨d, b⟩
  · change 0 = pathLength k at h
    omega
  · rfl
  · have := s.isLt
    change s.val + 1 = pathLength k at h
    omega
  · change 0 = pathLength k at h
    omega

variable (p k) in
def AugmentedAdj (x y : Vertex p k) : Prop :=
  x ≠ y ∧ height p k x ≤ height p k y + 1 ∧
    (height p k x = 0 → height p k y = 0 →
      ∃ a b, x = .inl a ∧ y = .inl b ∧ (lazebnikUstimenko (codingField p k) k).Adj a b) ∧
    ∀ π s, x = .inr (.inr (.inl (π, s))) →
      y = pathVertex p k π s.val ∨ y = pathVertex p k π (s.val + 2)

theorem augmentedAdj_ends (a : (coreNetwork p k).E ⊕ (coreNetwork p k).S) :
    AugmentedAdj p k ((coreNetwork p k).augmentedEnds a).1 ((coreNetwork p k).augmentedEnds a).2 ∧
      AugmentedAdj p k ((coreNetwork p k).augmentedEnds a).2
        ((coreNetwork p k).augmentedEnds a).1 := by
  rcases a with (x | ⟨π, t⟩) | d
  · show AugmentedAdj p k (.inl (.inl x.1.1)) (.inl (.inr (baseRight p k x.1))) ∧
      AugmentedAdj p k (.inl (.inr (baseRight p k x.1))) (.inl (.inl x.1.1))
    exact ⟨⟨by simp, by simp [height],
      fun _ _ => ⟨_, _, rfl, rfl, adj_rightNeighborVertex x.1.1 _⟩, fun π s h => by simp at h⟩,
      ⟨by simp, by simp [height], fun _ _ => ⟨_, _, rfl, rfl,
        (adj_rightNeighborVertex x.1.1 _).symm⟩, fun π s h => by simp at h⟩⟩
  · have ht := t.isLt
    show AugmentedAdj p k (pathVertex p k π t.val) (pathVertex p k π (t.val + 1)) ∧
      AugmentedAdj p k (pathVertex p k π (t.val + 1)) (pathVertex p k π t.val)
    have h0 := height_pathVertex π (t := t.val) (by omega)
    have h1 := height_pathVertex π (t := t.val + 1) (by omega)
    refine ⟨⟨fun he => ?_, by omega, fun _ hy => absurd hy (by omega), fun π' s hs => ?_⟩,
      ⟨fun he => ?_, by omega, fun hx _ => absurd hx (by omega), fun π' s hs => ?_⟩⟩
    · have := congrArg (height p k) he
      omega
    · obtain ⟨rfl, hts⟩ := pathVertex_eq_interior hs
      right
      rw [show s.val + 2 = t.val + 1 by omega]
    · have := congrArg (height p k) he
      omega
    · obtain ⟨rfl, hts⟩ := pathVertex_eq_interior hs
      left
      rw [show s.val = t.val by omega]
  · show AugmentedAdj p k (.inl (earlyEnd p k d)) (.inl (lateEnd p k d)) ∧
      AugmentedAdj p k (.inl (lateEnd p k d)) (.inl (earlyEnd p k d))
    have hadj := adj_earlyEnd_lateEnd d
    exact ⟨⟨fun he => hadj.ne (Sum.inl_injective he), by simp [height],
      fun _ _ => ⟨_, _, rfl, rfl, hadj⟩, fun π s h => by simp at h⟩,
      ⟨fun he => hadj.ne (Sum.inl_injective he).symm, by simp [height],
        fun _ _ => ⟨_, _, rfl, rfl, hadj.symm⟩, fun π s h => by simp at h⟩⟩

theorem augmentedAdj_of_ends {a : (coreNetwork p k).E ⊕ (coreNetwork p k).S} {x y : Vertex p k}
    (h : (coreNetwork p k).augmentedEnds a = (x, y) ∨
      (coreNetwork p k).augmentedEnds a = (y, x)) : AugmentedAdj p k x y := by
  rcases h with h | h
  · have := (augmentedAdj_ends a).1
    rw [h] at this
    exact this
  · have := (augmentedAdj_ends a).2
    rw [h] at this
    exact this

theorem baseEdge_eq_of_sym2 {x y : LeftVertex p k × Fin (fieldOrder p k)}
    (h : s((.inl x.1 : BaseVertex p k), .inr (baseRight p k x)) =
      s(.inl y.1, .inr (baseRight p k y))) : x = y := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩
  · have hg : colorIndex p k (.inr (baseRight p k x)) =
        colorIndex p k (.inr (baseRight p k y)) := by
      rw [h2]
    have hx : colorIndex p k (.inr (baseRight p k x)) = x.2 :=
      colorIndex_inr_rightNeighborVertex x.1 x.2
    have hy : colorIndex p k (.inr (baseRight p k y)) = y.2 :=
      colorIndex_inr_rightNeighborVertex y.1 y.2
    exact Prod.ext (Sum.inl_injective h1) (hx.symm.trans (hg.trans hy))
  · simp at h1

theorem sym2_inl_iff {x y x' y' : BaseVertex p k} :
    s((.inl x : Vertex p k), .inl y) = s(.inl x', .inl y') ↔ s(x, y) = s(x', y') := by
  simp

theorem demand_ne_core (d : Demand p k) (e : CoreEdge p k)
    (h : s(((coreNetwork p k).augmentedEnds (.inl e)).1,
      ((coreNetwork p k).augmentedEnds (.inl e)).2) =
      s(((coreNetwork p k).augmentedEnds (.inr d)).1,
        ((coreNetwork p k).augmentedEnds (.inr d)).2)) : False := by
  rcases e with x | ⟨π, t⟩
  · change s((.inl (.inl x.1.1) : Vertex p k), .inl (.inr (baseRight p k x.1))) =
      s(.inl (earlyEnd p k d), .inl (lateEnd p k d)) at h
    rw [sym2_inl_iff, sym2_earlyEnd_lateEnd] at h
    exact x.2 ((baseEdge_eq_of_sym2 h) ▸ d.2)
  · have ht := t.isLt
    change s(pathVertex p k π t.val, pathVertex p k π (t.val + 1)) =
      s(.inl (earlyEnd p k d), .inl (lateEnd p k d)) at h
    have h1 := height_pathVertex π (t := t.val + 1) (by omega)
    rw [Sym2.eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
    · rw [h] at h1
      exact absurd h1 (by simp [height])

theorem eq_of_augmentedEnds (hk : 2 ≤ k) {a b : (coreNetwork p k).E ⊕ (coreNetwork p k).S}
    (h : s(((coreNetwork p k).augmentedEnds a).1, ((coreNetwork p k).augmentedEnds a).2) =
      s(((coreNetwork p k).augmentedEnds b).1, ((coreNetwork p k).augmentedEnds b).2)) :
    a = b := by
  rcases a with e | d <;> rcases b with f | d'
  · have h' : edgeOfCore p k e = edgeOfCore p k f :=
      eq_of_sym2_ends (p := p) hk (e := edgeOfCore p k e) (f := edgeOfCore p k f) h
    rcases e with x | y <;> rcases f with x' | y' <;>
      simp only [edgeOfCore, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h' <;> subst h' <;> rfl
  · exact (demand_ne_core d' e h).elim
  · exact (demand_ne_core d f h.symm).elim
  · change Demand p k at d d'
    change s((.inl (earlyEnd p k d) : Vertex p k), .inl (lateEnd p k d)) =
      s(.inl (earlyEnd p k d'), .inl (lateEnd p k d')) at h
    rw [sym2_inl_iff, sym2_earlyEnd_lateEnd, sym2_earlyEnd_lateEnd] at h
    exact congrArg Sum.inr (Subtype.ext (baseEdge_eq_of_sym2 h))

theorem le_of_isCycle (hk : 2 ≤ k) {n : ℕ}
    {c : Fin (n + 1) → (coreNetwork p k).E ⊕ (coreNetwork p k).S}
    {v : Fin (n + 1) → Vertex p k} (h : IsCycle (coreNetwork p k).augmentedEnds c v) :
    k + 4 ≤ n + 1 := by
  have hL := three_le_pathLength hk
  have hL2 := le_two_mul_pathLength (k := k)
  have hF : ∀ t, AugmentedAdj p k (cyclicVertex v t) (cyclicVertex v (t + 1)) := fun t => by
    obtain ⟨a, ha⟩ := exists_ends_cyclicVertex h t
    exact augmentedAdj_of_ends ha
  have hF' : ∀ t, AugmentedAdj p k (cyclicVertex v (t + 1)) (cyclicVertex v t) := fun t => by
    obtain ⟨a, ha⟩ := exists_ends_cyclicVertex h t
    exact augmentedAdj_of_ends ha.symm
  have h3 : 3 ≤ n + 1 := by
    by_contra hlt
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact (hF 0).1 (congrArg v (Fin.ext rfl))
    · have e0 := h.2.2 0
      have e1 := h.2.2 1
      rw [show (0 + 1 : Fin (1 + 1)) = 1 from rfl] at e0
      rw [show (1 + 1 : Fin (1 + 1)) = 0 from rfl] at e1
      have hs : s(((coreNetwork p k).augmentedEnds (c 0)).1,
          ((coreNetwork p k).augmentedEnds (c 0)).2) =
          s(((coreNetwork p k).augmentedEnds (c 1)).1,
            ((coreNetwork p k).augmentedEnds (c 1)).2) := by
        rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1 <;> rw [e0, e1] <;>
          exact Sym2.eq_swap
      exact absurd (h.1 (eq_of_augmentedEnds hk hs)) (by decide)
  by_cases hall : ∀ t, height p k (cyclicVertex v t) = 0
  · have hbase : ∀ t, ∃ a, cyclicVertex v t = .inl a := fun t => by
      obtain ⟨a, b, ha, -, -⟩ := (hF t).2.2.1 (hall t) (hall (t + 1))
      exact ⟨a, ha⟩
    obtain ⟨x₀, -⟩ := hbase 0
    let u : ℕ → BaseVertex p k := fun t => Sum.elim id (fun _ => x₀) (cyclicVertex v t)
    have hu : ∀ t, cyclicVertex v t = .inl (u t) := fun t => by
      obtain ⟨a, ha⟩ := hbase t
      show cyclicVertex v t = .inl (Sum.elim id (fun _ => x₀) (cyclicVertex v t))
      rw [ha]
      rfl
    have hadj : ∀ t, (lazebnikUstimenko (codingField p k) k).Adj (u t) (u (t + 1)) := by
      intro t
      obtain ⟨a, b, ha, hb, hab⟩ := (hF t).2.2.1 (hall t) (hall (t + 1))
      rw [hu t] at ha
      rw [hu (t + 1)] at hb
      rw [Sum.inl_injective ha, Sum.inl_injective hb]
      exact hab
    have hper : ∀ t, u (t + (n + 1)) = u t := by
      intro t
      have := cyclicVertex_add v t
      rw [hu, hu] at this
      exact Sum.inl_injective this
    have hnb : ∀ t, u t ≠ u (t + 2) := by
      intro t he
      have he' : cyclicVertex v t = cyclicVertex v (t + 2) := by
        rw [hu t, hu (t + 2), he]
      exact cyclicVertex_ne h (s := t) (t := t + 2) (by omega) (by omega) he'
    have key := le_of_periodic hk (n := n + 1) (by omega) u hadj hper hnb
    omega
  · simp only [not_forall] at hall
    obtain ⟨t₀, ht₀⟩ := hall
    have hadd : ∀ t, height p k (cyclicVertex v (t + (n + 1))) =
        height p k (cyclicVertex v t) := fun t => by rw [cyclicVertex_add]
    have hlip : ∀ a d, height p k (cyclicVertex v a) ≤
        height p k (cyclicVertex v (a + d)) + d ∧
        height p k (cyclicVertex v (a + d)) ≤ height p k (cyclicVertex v a) + d := by
      intro a d
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 := (hF (a + d)).2.1
        have h2 := (hF' (a + d)).2.1
        rw [show a + (d + 1) = a + d + 1 by omega]
        constructor <;> omega
    obtain ⟨t₁, ht₁, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1))
      (fun t => height p k (cyclicVertex v t)) ⟨0, by simp⟩
    have hmax' : ∀ t, height p k (cyclicVertex v t) ≤ height p k (cyclicVertex v t₁) := by
      intro t
      rw [← cyclicVertex_mod v t]
      exact hmax _ (Finset.mem_range.mpr (Nat.mod_lt _ n.succ_pos))
    obtain ⟨t₂, ht₂, hmin⟩ := Finset.exists_min_image (Finset.range (n + 1))
      (fun t => height p k (cyclicVertex v t)) ⟨0, by simp⟩
    have hmin' : ∀ t, height p k (cyclicVertex v t₂) ≤ height p k (cyclicVertex v t) := by
      intro t
      rw [← cyclicVertex_mod v t]
      exact hmin _ (Finset.mem_range.mpr (Nat.mod_lt _ n.succ_pos))
    have hneighbor : ∀ t π s, cyclicVertex v t = .inr (.inr (.inl (π, s))) →
        ∃ t', cyclicVertex v t' = pathVertex p k π s.val ∧
          ∃ t'', cyclicVertex v t'' = pathVertex p k π (s.val + 2) := by
      intro t π s hs
      have hc : cyclicVertex v (t + n + 1) = .inr (.inr (.inl (π, s))) := by
        rw [show t + n + 1 = t + (n + 1) by omega, cyclicVertex_add]
        exact hs
      have h1 := (hF (t + n + 1)).2.2.2 π s hc
      have h2 := (hF' (t + n)).2.2.2 π s hc
      have hne : cyclicVertex v (t + n) ≠ cyclicVertex v (t + n + 1 + 1) :=
        cyclicVertex_ne h (by omega) (by omega)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h2.trans h1.symm) hne
      · exact ⟨_, h1, _, h2⟩
      · exact ⟨_, h2, _, h1⟩
      · exact absurd (h2.trans h1.symm) hne
    have hM : height p k (cyclicVertex v t₁) = pathLength k := by
      by_contra hne
      have hlt := lt_of_le_of_ne (height_le _) hne
      have hpos : 0 < height p k (cyclicVertex v t₁) :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero ht₀) (hmax' t₀)
      obtain ⟨π, s, hs, hhs⟩ := eq_interior_of_height _ hpos hlt
      obtain ⟨-, -, t'', ht''⟩ := hneighbor t₁ π s hs
      have := hmax' t''
      rw [ht'', height_pathVertex π (by omega), hhs] at this
      omega
    have hm : height p k (cyclicVertex v t₂) = 0 := by
      by_contra hne
      by_cases hlt : height p k (cyclicVertex v t₂) < pathLength k
      · obtain ⟨π, s, hs, hhs⟩ := eq_interior_of_height _ (Nat.pos_of_ne_zero hne) hlt
        obtain ⟨t', ht', -⟩ := hneighbor t₂ π s hs
        have := hmin' t'
        rw [ht', height_pathVertex π (by omega), hhs] at this
        omega
      · have hall : ∀ t, cyclicVertex v t = hub p k := fun t =>
          eq_hub_of_height hk _ (le_antisymm (height_le _) (by
            have := hmin' t
            omega))
        exact cyclicVertex_ne h (s := 0) (t := 1) (by omega) (by omega) ((hall 0).trans
          (hall 1).symm)
    have ht12 : t₁ ≠ t₂ := by
      intro he
      rw [he, hm] at hM
      omega
    have ht₁' := Finset.mem_range.mp ht₁
    have ht₂' := Finset.mem_range.mp ht₂
    rcases lt_or_gt_of_ne ht12 with hlt | hgt
    · have e1 := (hlip t₁ (t₂ - t₁)).1
      rw [Nat.add_sub_cancel' hlt.le] at e1
      have e2 := (hlip t₂ (t₁ + (n + 1) - t₂)).2
      rw [Nat.add_sub_cancel' (by omega), hadd] at e2
      omega
    · have e1 := (hlip t₁ (t₂ + (n + 1) - t₁)).1
      rw [Nat.add_sub_cancel' (by omega), hadd] at e1
      have e2 := (hlip (t₂ + (n + 1)) (t₁ + (n + 1) - (t₂ + (n + 1)))).2
      rw [Nat.add_sub_cancel' (by omega), hadd, hadd] at e2
      omega

end

end Construction

end B0126.LogRatio
