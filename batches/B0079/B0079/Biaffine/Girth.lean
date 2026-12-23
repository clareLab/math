module

public import B0079.Biaffine.Pairing
public import B0079.Biaffine.Network
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Girth

@[expose] public section

namespace B0079

open SimpleGraph

noncomputable section

section Cycle

variable {V : Type*} {G : SimpleGraph V} {u : V} {w : G.Walk u u}

theorem isCycle_exists_adj_ne (hw : w.IsCycle) {x : V} (hx : x ∈ w.support) (y : V) :
    ∃ z, w.toSubgraph.Adj x z ∧ z ≠ y := by
  obtain ⟨p, q, hpq, he⟩ := Set.ncard_eq_two.mp (hw.ncard_neighborSet_toSubgraph_eq_two hx)
  have hp : p ∈ w.toSubgraph.neighborSet x := by rw [he]; simp
  have hq : q ∈ w.toSubgraph.neighborSet x := by rw [he]; simp
  by_cases hpy : p = y
  · exact ⟨q, hq, fun h => hpq (hpy.trans h.symm)⟩
  · exact ⟨p, hp, hpy⟩

theorem mem_support_of_toSubgraph_adj {x z : V} (h : w.toSubgraph.Adj x z) : z ∈ w.support :=
  w.mem_verts_toSubgraph.mp h.snd_mem

theorem isCycle_mem_support_of_neighbours (hw : w.IsCycle) {x y₁ y₂ : V} (hx : x ∈ w.support)
    (hN : ∀ z, G.Adj x z → z = y₁ ∨ z = y₂) : y₁ ∈ w.support ∧ y₂ ∈ w.support := by
  obtain ⟨z₁, h₁, hz₁⟩ := isCycle_exists_adj_ne hw hx y₂
  obtain ⟨z₂, h₂, hz₂⟩ := isCycle_exists_adj_ne hw hx y₁
  have e₁ : z₁ = y₁ := (hN z₁ h₁.adj_sub).resolve_right hz₁
  have e₂ : z₂ = y₂ := (hN z₂ h₂.adj_sub).resolve_left hz₂
  exact ⟨e₁ ▸ mem_support_of_toSubgraph_adj h₁, e₂ ▸ mem_support_of_toSubgraph_adj h₂⟩

theorem isCycle_length_le_length (hw : w.IsCycle) (L : List V) (hL : L.Nodup)
    (h : ∀ x ∈ L, x ∈ w.support) : L.length ≤ w.length := by
  have h3 := hw.three_le_length
  have hnil : ¬ w.Nil := fun hn => by rw [← Walk.length_eq_zero_iff] at hn; omega
  have hsub : L ⊆ w.support.tail := by
    intro x hx
    rcases (Walk.mem_support_iff w).mp (h x hx) with rfl | hx'
    · exact Walk.end_mem_tail_support hnil
    · exact hx'
  have := (hL.subperm hsub).length_le
  rwa [List.length_tail, Walk.length_support, Nat.add_sub_cancel] at this

theorem nodup_six {α : Type*} {a b c d e f : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (haf : a ≠ f) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    [a, b, c, d, e, f].Nodup := by
  simp [hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef]

end Cycle

variable (K : Type) [Field K] [Fintype K] [DecidableEq K] (s : ℕ) (lab : Fin (s * s) ≃ K)

def fullRel : BiaffineVertex (s * s) K → BiaffineVertex (s * s) K → Prop
  | .base a i c, .base a' j c' => a' = !a ∧ c + c' = incidenceSum K s lab a i j
  | .base a i c, .path a' i' c' j p => p = false ∧ a' = a ∧ i' = i ∧ c' = c ∧ IsPathPair s i j
  | .path a i c j p, .path a' i' c' j' p' =>
      p = false ∧ p' = true ∧ a' = a ∧ i' = i ∧ c' = c ∧ j' = j ∧ IsPathPair s i j
  | .path _ i _ j p, .hub => p = true ∧ IsPathPair s i j
  | _, _ => False

abbrev fullGraph : SimpleGraph (BiaffineVertex (s * s) K) := SimpleGraph.fromRel (fullRel K s lab)

omit [Fintype K] [DecidableEq K] in
theorem fullGraph_adj_base {a a' : Bool} {i j : Fin (s * s)} {c c' : K} :
    (fullGraph K s lab).Adj (.base a i c) (.base a' j c') ↔
      a' = !a ∧ c + c' = incidenceSum K s lab a i j := by
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · obtain ⟨h1, h2⟩ := h
      subst h1
      refine ⟨by simp, ?_⟩
      rw [add_comm, h2, incidenceSum_comm]
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => ?_, Or.inl ⟨h1, h2⟩⟩
    cases h
    cases a <;> simp at h1

omit [Fintype K] [DecidableEq K] in
theorem fullGraph_adj_hub {z : BiaffineVertex (s * s) K} (h : (fullGraph K s lab).Adj .hub z) :
    ∃ a i c j, z = .path a i c j true := by
  obtain ⟨-, h | h⟩ := h
  · cases z <;> exact h.elim
  · cases z with
    | path a i c j p =>
      obtain ⟨rfl, -⟩ := h
      exact ⟨a, i, c, j, rfl⟩
    | _ => exact h.elim

omit [Fintype K] [DecidableEq K] in
theorem fullGraph_adj_path_true {a : Bool} {i j : Fin (s * s)} {c : K}
    {z : BiaffineVertex (s * s) K} (h : (fullGraph K s lab).Adj (.path a i c j true) z) :
    z = .hub ∨ z = .path a i c j false := by
  obtain ⟨-, h | h⟩ := h
  · cases z with
    | hub => exact Or.inl rfl
    | path a' i' c' j' p' => exact absurd h.1 (by simp)
    | base _ _ _ => exact h.elim
  · cases z with
    | path a' i' c' j' p' =>
      obtain ⟨rfl, -, rfl, rfl, rfl, rfl, -⟩ := h
      exact Or.inr rfl
    | base _ _ _ => exact absurd h.1 (by simp)
    | hub => exact h.elim

omit [Fintype K] [DecidableEq K] in
theorem fullGraph_adj_path_false {a : Bool} {i j : Fin (s * s)} {c : K}
    {z : BiaffineVertex (s * s) K} (h : (fullGraph K s lab).Adj (.path a i c j false) z) :
    z = .base a i c ∨ z = .path a i c j true := by
  obtain ⟨-, h | h⟩ := h
  · cases z with
    | path a' i' c' j' p' =>
      obtain ⟨-, rfl, rfl, rfl, rfl, rfl, -⟩ := h
      exact Or.inr rfl
    | hub => exact absurd h.1 (by simp)
    | base _ _ _ => exact h.elim
  · cases z with
    | base a' i' c' =>
      obtain ⟨-, rfl, rfl, rfl, -⟩ := h
      exact Or.inl rfl
    | path a' i' c' j' p' => exact absurd h.2.1 (by simp)
    | hub => exact h.elim

def sideOf : BiaffineVertex (s * s) K → Bool
  | .base a _ _ => a
  | _ => false

def IsBase : BiaffineVertex (s * s) K → Prop
  | .base _ _ _ => True
  | _ => False

omit [DecidableEq K] in
theorem incidenceLabel_injective (hK : IsFrobeniusSquare K s) (a : Bool) :
    Function.Injective (incidenceLabel K s lab a) := by
  intro i j h
  cases a
  · exact lab.injective (hK.pow_injective h)
  · exact lab.injective h

omit [DecidableEq K] in
theorem no_four_cycle (hK : IsFrobeniusSquare K s) {x z y y' : BiaffineVertex (s * s) K}
    (hx : IsBase K s x) (hz : IsBase K s z) (hy : IsBase K s y) (hy' : IsBase K s y')
    (hxz : x ≠ z) (hyy : y ≠ y') (h1 : (fullGraph K s lab).Adj x y)
    (h2 : (fullGraph K s lab).Adj x y') (h3 : (fullGraph K s lab).Adj z y)
    (h4 : (fullGraph K s lab).Adj z y') : False := by
  cases x with
  | base a i c =>
    cases z with
    | base a₂ i₂ c₂ =>
      cases y with
      | base b j d =>
        cases y' with
        | base b' j' d' =>
          rw [fullGraph_adj_base] at h1 h2 h3 h4
          obtain ⟨rfl, e1⟩ := h1
          obtain ⟨rfl, e2⟩ := h2
          obtain ⟨h5, e3⟩ := h3
          obtain ⟨-, e4⟩ := h4
          have ha : a = a₂ := by cases a <;> cases a₂ <;> simp_all
          subst ha
          simp only [incidenceSum] at e1 e2 e3 e4
          have key : (incidenceLabel K s lab a i - incidenceLabel K s lab a i₂) *
              (incidenceLabel K s lab (!a) j - incidenceLabel K s lab (!a) j') = 0 := by
            linear_combination e2 - e1 + e3 - e4
          rcases mul_eq_zero.mp key with h | h
          · have hi : i = i₂ := incidenceLabel_injective K s lab hK a (sub_eq_zero.mp h)
            subst hi
            have hc : c = c₂ := by linear_combination e1 - e3
            exact hxz (by rw [hc])
          · have hj : j = j' := incidenceLabel_injective K s lab hK (!a) (sub_eq_zero.mp h)
            subst hj
            have hd : d = d' := by linear_combination e1 - e2
            exact hyy (by rw [hd])
        | _ => exact hy'.elim
      | _ => exact hy.elim
    | _ => exact hz.elim
  | _ => exact hx.elim
omit [Fintype K] [DecidableEq K] in
theorem sideOf_adj {x y : BiaffineVertex (s * s) K} (hx : IsBase K s x) (hy : IsBase K s y)
    (h : (fullGraph K s lab).Adj x y) : sideOf K s y = !sideOf K s x := by
  cases x with
  | base a i c =>
    cases y with
    | base b j d =>
      rw [fullGraph_adj_base] at h
      exact h.1
    | _ => exact hy.elim
  | _ => exact hx.elim

omit [Field K] [Fintype K] [DecidableEq K] in
theorem ne_of_sideOf {x y : BiaffineVertex (s * s) K} (h : sideOf K s x ≠ sideOf K s y) :
    x ≠ y :=
  fun e => h (congrArg _ e)

omit [DecidableEq K] in
theorem full_egirth (hK : IsFrobeniusSquare K s) : 6 ≤ (fullGraph K s lab).egirth := by
  rw [SimpleGraph.le_egirth]
  intro u w hw
  suffices h : 6 ≤ w.length by exact_mod_cast h
  by_cases hg : ∃ x ∈ w.support, ¬ IsBase K s x
  · obtain ⟨x, hx, hxb⟩ := hg
    have hhub : (BiaffineVertex.hub : BiaffineVertex (s * s) K) ∈ w.support := by
      cases x with
      | base _ _ _ => exact absurd trivial hxb
      | hub => exact hx
      | path a i c j p =>
        cases p with
        | true =>
          exact (isCycle_mem_support_of_neighbours hw hx
            (fun z hz => fullGraph_adj_path_true K s lab hz)).1
        | false =>
          have h1 := (isCycle_mem_support_of_neighbours hw hx
            (fun z hz => fullGraph_adj_path_false K s lab hz)).2
          exact (isCycle_mem_support_of_neighbours hw h1
            (fun z hz => fullGraph_adj_path_true K s lab hz)).1
    obtain ⟨z₁, hz₁, -⟩ := isCycle_exists_adj_ne hw hhub .hub
    obtain ⟨z₂, hz₂, hne⟩ := isCycle_exists_adj_ne hw hhub z₁
    have m₁ := mem_support_of_toSubgraph_adj hz₁
    have m₂ := mem_support_of_toSubgraph_adj hz₂
    obtain ⟨a₁, i₁, c₁, j₁, rfl⟩ := fullGraph_adj_hub K s lab hz₁.adj_sub
    obtain ⟨a₂, i₂, c₂, j₂, rfl⟩ := fullGraph_adj_hub K s lab hz₂.adj_sub
    have p₁ := (isCycle_mem_support_of_neighbours hw m₁
      (fun z hz => fullGraph_adj_path_true K s lab hz)).2
    have p₂ := (isCycle_mem_support_of_neighbours hw m₂
      (fun z hz => fullGraph_adj_path_true K s lab hz)).2
    have b₁ := (isCycle_mem_support_of_neighbours hw p₁
      (fun z hz => fullGraph_adj_path_false K s lab hz)).1
    have hne' : (BiaffineVertex.path a₁ i₁ c₁ j₁ false : BiaffineVertex (s * s) K) ≠
        .path a₂ i₂ c₂ j₂ false := by
      intro h
      cases h
      exact hne rfl
    have hL : [BiaffineVertex.hub, .path a₁ i₁ c₁ j₁ true, .path a₂ i₂ c₂ j₂ true,
        .path a₁ i₁ c₁ j₁ false, .path a₂ i₂ c₂ j₂ false, .base a₁ i₁ c₁].Nodup :=
      nodup_six (by simp) (by simp) (by simp) (by simp) (by simp) hne.symm (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) hne' (by simp) (by simp)
    have := isCycle_length_le_length hw _ hL (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption)
    simpa using this
  · push Not at hg
    have hu := w.start_mem_support
    obtain ⟨y₁, hy₁, -⟩ := isCycle_exists_adj_ne hw hu u
    obtain ⟨y₂, hy₂, hy12⟩ := isCycle_exists_adj_ne hw hu y₁
    have my₁ := mem_support_of_toSubgraph_adj hy₁
    have my₂ := mem_support_of_toSubgraph_adj hy₂
    obtain ⟨z₁, hz₁, hz₁u⟩ := isCycle_exists_adj_ne hw my₁ u
    obtain ⟨z₂, hz₂, hz₂u⟩ := isCycle_exists_adj_ne hw my₂ u
    have mz₁ := mem_support_of_toSubgraph_adj hz₁
    have mz₂ := mem_support_of_toSubgraph_adj hz₂
    obtain ⟨w₁, hw₁, hw₁y⟩ := isCycle_exists_adj_ne hw mz₁ y₁
    have mw₁ := mem_support_of_toSubgraph_adj hw₁
    have bu := hg u hu
    have by₁ := hg y₁ my₁
    have by₂ := hg y₂ my₂
    have bz₁ := hg z₁ mz₁
    have bz₂ := hg z₂ mz₂
    have bw₁ := hg w₁ mw₁
    have sy₁ := sideOf_adj K s lab bu by₁ hy₁.adj_sub
    have sy₂ := sideOf_adj K s lab bu by₂ hy₂.adj_sub
    have sz₁ := sideOf_adj K s lab by₁ bz₁ hz₁.adj_sub
    have sz₂ := sideOf_adj K s lab by₂ bz₂ hz₂.adj_sub
    have sw₁ := sideOf_adj K s lab bz₁ bw₁ hw₁.adj_sub
    have hz12 : z₁ ≠ z₂ := by
      intro h
      subst h
      exact no_four_cycle K s lab hK bu bz₁ by₁ by₂ hz₁u.symm hy12.symm hy₁.adj_sub hy₂.adj_sub
        hz₁.adj_sub.symm hz₂.adj_sub.symm
    have hw₁y₂ : y₂ ≠ w₁ := by
      intro h
      subst h
      exact no_four_cycle K s lab hK bu bz₁ by₁ by₂ hz₁u.symm hy12.symm hy₁.adj_sub hy₂.adj_sub
        hz₁.adj_sub.symm hw₁.adj_sub
    have nb : ∀ b : Bool, b ≠ (!b) := by decide
    have nb' : ∀ b : Bool, (!b) ≠ b := by decide
    have hside : ∀ x y : BiaffineVertex (s * s) K,
        (sideOf K s x = sideOf K s u ∧ sideOf K s y = !sideOf K s u) ∨
          (sideOf K s x = !sideOf K s u ∧ sideOf K s y = sideOf K s u) → x ≠ y := by
      rintro x y (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> apply ne_of_sideOf K s <;> rw [h1, h2]
      · exact nb _
      · exact nb' _
    have tu : sideOf K s u = sideOf K s u := rfl
    have tz₁ : sideOf K s z₁ = sideOf K s u := by rw [sz₁, sy₁, Bool.not_not]
    have tz₂ : sideOf K s z₂ = sideOf K s u := by rw [sz₂, sy₂, Bool.not_not]
    have tw₁ : sideOf K s w₁ = !sideOf K s u := by rw [sw₁, tz₁]
    have hL : [u, y₁, y₂, z₁, z₂, w₁].Nodup :=
      nodup_six (hside _ _ (Or.inl ⟨tu, sy₁⟩)) (hside _ _ (Or.inl ⟨tu, sy₂⟩))
      hz₁u.symm hz₂u.symm (hside _ _ (Or.inl ⟨tu, tw₁⟩)) hy12.symm
      (hside _ _ (Or.inr ⟨sy₁, tz₁⟩)) (hside _ _ (Or.inr ⟨sy₁, tz₂⟩)) hw₁y.symm
      (hside _ _ (Or.inr ⟨sy₂, tz₁⟩)) (hside _ _ (Or.inr ⟨sy₂, tz₂⟩)) hw₁y₂ hz12
      (hside _ _ (Or.inl ⟨tz₁, tw₁⟩)) (hside _ _ (Or.inl ⟨tz₂, tw₁⟩))
    have := isCycle_length_le_length hw _ hL (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption)
    simpa using this

omit [Fintype K] [DecidableEq K] in
theorem biaffineRel_le {u v : BiaffineVertex (s * s) K} (h : biaffineRel K s lab u v) :
    fullRel K s lab u v := by
  cases u <;> cases v <;> simp only [biaffineRel, fullRel] at h ⊢ <;> tauto

def vertexIndex : BiaffineVertex (s * s) K → ℕ
  | .base _ i _ => i.val
  | _ => 0

def vertexCoord : BiaffineVertex (s * s) K → K
  | .base _ _ c => c
  | _ => 0

theorem augmentedGirthAtLeast_six (hK : IsFrobeniusSquare K s) (hs : 2 ≤ s) :
    (biaffineNetwork K s lab hs).AugmentedGirthAtLeast 6 := by
  have hA := blockSize_lt s hs
  refine ⟨fun σ => ⟨?_, ?_⟩, fun σ τ h => ?_, ?_⟩
  · intro h
    have := congrArg (sideOf K s) h
    cases hσ : σ.1 <;> simp [biaffineNetwork, sessionSource, sessionTerminal, sideOf, hσ] at this
  · rintro ⟨-, h | h⟩
    · exact h.2.2 (isDemandCell_session K s hs σ)
    · exact h.2.2 ((isDemandCell_comm s _ _).mp (isDemandCell_session K s hs σ))
  · obtain ⟨a, ⟨i, l⟩, c⟩ := σ
    obtain ⟨a', ⟨i', l'⟩, c'⟩ := τ
    have hl := l.2
    have hl' := l'.2
    have hi1 := i.2
    have hi2 := i'.2
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 := congrArg (sideOf K s) h1
      have e2 := congrArg (vertexIndex K s) h1
      have e3 := congrArg (vertexCoord K s) h1
      have e4 := congrArg (vertexIndex K s) h2
      simp only [biaffineNetwork, sessionSource, sessionTerminal, sideOf, vertexIndex,
        vertexCoord, lowIndex, highIndex] at e1 e2 e3 e4
      subst e1 e3
      have hi : i = i' := Fin.ext e2
      subst hi
      have hl2 : l = l' := Fin.ext (by omega)
      subst hl2
      rfl
    · have e2 := congrArg (vertexIndex K s) h1
      simp only [biaffineNetwork, sessionSource, sessionTerminal, vertexIndex, lowIndex,
        highIndex] at e2
      omega
  · have hle : (biaffineNetwork K s lab hs).graph ⊔ (biaffineNetwork K s lab hs).demandGraph ≤
        fullGraph K s lab := by
      refine sup_le (fun u v h => ⟨h.1, h.2.imp (biaffineRel_le K s lab) (biaffineRel_le K s lab)⟩)
        (fun u v h => ⟨h.1, ?_⟩)
      rcases h.2 with ⟨σ, rfl, rfl⟩ | ⟨σ, rfl, rfl⟩
      · exact Or.inl ⟨rfl, by simp⟩
      · exact Or.inr ⟨rfl, by simp⟩
    calc ((6 : ℕ) : ℕ∞) = 6 := rfl
      _ ≤ (fullGraph K s lab).egirth := full_egirth K s lab hK
      _ ≤ _ := SimpleGraph.egirth_anti hle

end

end B0079
