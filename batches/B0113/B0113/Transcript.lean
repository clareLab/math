module

public import B0113.BatchedMap

@[expose] public section

namespace B0113

open Finset

section Override

variable {Ω : Type} [DecidableEq Ω]

theorem override_comm (G G' : Finset Ω) (w : G → Bool) (w' : G' → Bool) (y : Word Ω) :
    override G w (override G' w' y) =
      override G' (fun i => if hi : (i : Ω) ∈ G then w ⟨i, hi⟩ else w' i) (override G w y) := by
  funext i
  by_cases hG : i ∈ G <;> by_cases hG' : i ∈ G' <;> simp [override, hG, hG']

theorem BatchedMap.mono_budget {β : Type} {k q q' : ℕ} {F : Word Ω → β} (hq : q ≤ q')
    (hF : BatchedMap k q F) : BatchedMap k q' F := by
  induction k generalizing q q' F with
  | zero =>
    obtain ⟨U, hU, hd⟩ := hF
    exact ⟨U, hU.trans hq, hd⟩
  | succ k ih =>
    obtain ⟨G, hG, hres⟩ := hF
    exact ⟨G, hG.trans hq, fun w => ih (Nat.sub_le_sub_right hq _) (hres w)⟩

theorem BatchedMap.precomp_override {β : Type} {k q : ℕ} {F : Word Ω → β}
    (hF : BatchedMap k q F) (G : Finset Ω) (w : G → Bool) :
    BatchedMap k q (fun y => F (override G w y)) := by
  induction k generalizing q F with
  | zero =>
    obtain ⟨U, hU, hd⟩ := hF
    refine ⟨U, hU, fun x y hxy => hd _ _ fun i hi => ?_⟩
    by_cases hiG : i ∈ G
    · rw [override_of_mem _ _ hiG, override_of_mem _ _ hiG]
    · rw [override_of_notMem _ _ hiG, override_of_notMem _ _ hiG]
      exact hxy i hi
  | succ k ih =>
    obtain ⟨G', hG', hres⟩ := hF
    refine ⟨G', hG', fun w' => ?_⟩
    show BatchedMap k (q - G'.card) (fun x => F (override G w (override G' w' x)))
    have e : (fun x => F (override G w (override G' w' x))) = fun x =>
        (fun y => F (override G' (fun i => if hi : (i : Ω) ∈ G then w ⟨i, hi⟩ else w' i) y))
          (override G w x) := by
      funext x
      exact congrArg F (override_comm G G' w w' x)
    rw [e]
    exact ih (hres _)

end Override

theorem robust_comp_equiv {Ω Ω' : Type} [Fintype Ω] [DecidableEq Ω] [Fintype Ω']
    [DecidableEq Ω'] (e : Ω ≃ Ω') {f : Word Ω → Bool} {h r : ℕ} (hf : Robust f h r) :
    Robust (fun x : Word Ω' => f fun i => x (e i)) h r := by
  intro S hS c
  obtain ⟨z, hz⟩ := hf (S.map e.symm.toEmbedding) (by rwa [card_map]) c
  refine ⟨fun i => z (e.symm i), fun x hx => hz _ (le_trans ?_ hx)⟩
  unfold distOff
  apply card_le_card_of_injOn e
  · intro i hi
    rw [mem_coe] at hi ⊢
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    refine ⟨fun hm => hi.1 (mem_map.mpr ⟨e i, hm, by simp⟩), by simpa using hi.2⟩
  · intro i _ j _ hij
    exact e.injective hij

section Transcript

variable {h w : ℕ} {P : Type}

def batchStep (b : ℕ → ℕ) (ga : Fin h → Word (Fin h) → P) (k : ℕ) (u : Word (Fin h))
    (y : Word ((Fin h ⊕ Fin w) × P)) : Word (Fin h) :=
  fun ν => if b k ≤ ν.val ∧ ν.val < b (k + 1) then y (Sum.inl ν, ga ν u) else u ν

def batchRun (b : ℕ → ℕ) (ga : Fin h → Word (Fin h) → P) (y : Word ((Fin h ⊕ Fin w) × P)) :
    ℕ → ℕ → Word (Fin h) → Word (Fin h)
  | _, 0, u => u
  | k, n + 1, u => batchRun b ga y (k + 1) n (batchStep b ga k u y)

def batchState (b : ℕ → ℕ) (ga : Fin h → Word (Fin h) → P) (y : Word ((Fin h ⊕ Fin w) × P))
    (n : ℕ) : Word (Fin h) :=
  batchRun b ga y 0 n fun _ => false

def batchSet (h : ℕ) (b : ℕ → ℕ) (k n : ℕ) : Finset (Fin h) :=
  univ.filter fun ν => b k ≤ ν.val ∧ ν.val < b (k + n)

theorem batchStep_congr (b : ℕ → ℕ) (ga : Fin h → Word (Fin h) → P) (k : ℕ) (u : Word (Fin h))
    {y y' : Word ((Fin h ⊕ Fin w) × P)}
    (hy : ∀ ν ∈ batchSet h b k 1, y (Sum.inl ν, ga ν u) = y' (Sum.inl ν, ga ν u)) :
    batchStep b ga k u y = batchStep b ga k u y' := by
  funext ν
  unfold batchStep
  split_ifs with hν
  · exact hy ν (by simpa [batchSet] using hν)
  · rfl

theorem batchRun_succ (b : ℕ → ℕ) (ga : Fin h → Word (Fin h) → P)
    (y : Word ((Fin h ⊕ Fin w) × P)) (n : ℕ) :
    ∀ k u, batchRun b ga y k (n + 1) u = batchStep b ga (k + n) (batchRun b ga y k n u) y := by
  induction n with
  | zero => intro k u; rfl
  | succ n ih =>
    intro k u
    show batchRun b ga y (k + 1) (n + 1) (batchStep b ga k u y) =
      batchStep b ga (k + (n + 1)) (batchRun b ga y (k + 1) n (batchStep b ga k u y)) y
    rw [ih, show k + 1 + n = k + (n + 1) by omega]

theorem batchState_succ (b : ℕ → ℕ) (ga : Fin h → Word (Fin h) → P)
    (y : Word ((Fin h ⊕ Fin w) × P)) (n : ℕ) :
    batchState b ga y (n + 1) = batchStep b ga n (batchState b ga y n) y := by
  unfold batchState
  rw [batchRun_succ, Nat.zero_add]

theorem batchState_stable {b : ℕ → ℕ} (hb : Monotone b) (ga : Fin h → Word (Fin h) → P)
    (y : Word ((Fin h ⊕ Fin w) × P)) {n m : ℕ} (hnm : n ≤ m) (ν : Fin h) (hν : ν.val < b n) :
    batchState b ga y m ν = batchState b ga y n ν := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [batchState_succ]
    unfold batchStep
    have := hb hnm
    rw [ite_eq_right (fun hc => by omega), ih]

theorem batchState_fixed {b : ℕ → ℕ} (hb0 : b 0 = 0) (hb : Monotone b) {s : ℕ}
    (hs : h ≤ b s) (ga : Fin h → Word (Fin h) → P)
    (hdep : ∀ k (ν : Fin h), b k ≤ ν.val → ν.val < b (k + 1) → ∀ u u' : Word (Fin h),
      (∀ μ : Fin h, μ.val < b k → u μ = u' μ) → ga ν u = ga ν u')
    (y : Word ((Fin h ⊕ Fin w) × P)) (ν : Fin h) :
    batchState b ga y s ν = y (Sum.inl ν, ga ν (batchState b ga y s)) := by
  have hν := ν.isLt
  have hs1 : 1 ≤ s := by
    by_contra hc
    rw [show s = 0 by omega, hb0] at hs
    omega
  have hex : ∃ k, ν.val < b (k + 1) := ⟨s - 1, by rw [Nat.sub_add_cancel hs1]; omega⟩
  obtain ⟨k, hk1, hk0, hks⟩ : ∃ k, ν.val < b (k + 1) ∧ b k ≤ ν.val ∧ k + 1 ≤ s := by
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_, ?_⟩
    · rcases hk : Nat.find hex with _ | k'
      · rw [hb0]
        exact Nat.zero_le _
      · have := Nat.find_min hex (show k' < Nat.find hex by omega)
        push Not at this
        exact this
    · have := Nat.find_min' hex
        (show ν.val < b (s - 1 + 1) by rw [Nat.sub_add_cancel hs1]; omega)
      omega
  calc batchState b ga y s ν = batchState b ga y (k + 1) ν := batchState_stable hb ga y hks ν hk1
    _ = y (Sum.inl ν, ga ν (batchState b ga y k)) := by
      rw [batchState_succ]
      unfold batchStep
      rw [ite_eq_left ⟨hk0, hk1⟩]
    _ = y (Sum.inl ν, ga ν (batchState b ga y s)) := by
      rw [hdep k ν hk0 hk1 _ _ fun μ hμ =>
        (batchState_stable hb ga y (n := k) (m := s) (by omega) μ hμ).symm]

theorem batchedMap_batchRun [DecidableEq P] {b : ℕ → ℕ} (hb : Monotone b)
    (ga : Fin h → Word (Fin h) → P) {β : Type} (Φ : Word (Fin h) → β) (n : ℕ) :
    ∀ k u, BatchedMap n (batchSet h b k (n + 1)).card
      (fun y : Word ((Fin h ⊕ Fin w) × P) => Φ (batchRun b ga y k (n + 1) u)) := by
  induction n with
  | zero =>
    intro k u
    refine ⟨(batchSet h b k 1).image fun ν => ((Sum.inl ν : Fin h ⊕ Fin w), ga ν u),
      card_image_le, fun y y' hyy => ?_⟩
    show Φ (batchStep b ga k u y) = Φ (batchStep b ga k u y')
    rw [batchStep_congr b ga k u fun ν hν => hyy _ (mem_image_of_mem _ hν)]
  | succ n ih =>
    intro k u
    set G := (batchSet h b k 1).image fun ν => ((Sum.inl ν : Fin h ⊕ Fin w), ga ν u) with hG
    have hGc : G.card ≤ (batchSet h b k 1).card := card_image_le
    have hsplit : (batchSet h b k 1).card + (batchSet h b (k + 1) (n + 1)).card ≤
        (batchSet h b k (n + 1 + 1)).card := by
      rw [← card_union_of_disjoint ?_]
      · apply card_le_card
        intro ν hν
        simp only [batchSet, mem_union, mem_filter, mem_univ, true_and] at hν ⊢
        have h1 := hb (show k + 1 ≤ k + (n + 1 + 1) by omega)
        have h2 := hb (show k ≤ k + 1 by omega)
        rw [show k + 1 + (n + 1) = k + (n + 1 + 1) by omega] at hν
        omega
      · rw [disjoint_left]
        intro ν h1 h2
        simp only [batchSet, mem_filter, mem_univ, true_and] at h1 h2
        omega
    refine ⟨G, hGc.trans (by omega), fun wv => ?_⟩
    have hstep : ∀ y, batchStep b ga k u (override G wv y) =
        batchStep b ga k u (override G wv fun _ => false) := fun y =>
      batchStep_congr b ga k u fun ν hν => by
        have hm : ((Sum.inl ν : Fin h ⊕ Fin w), ga ν u) ∈ G := mem_image_of_mem _ hν
        rw [override_of_mem _ _ hm, override_of_mem _ _ hm]
    show BatchedMap n _ (fun y => Φ (batchRun b ga (override G wv y) k (n + 1 + 1) u))
    have e : (fun y => Φ (batchRun b ga (override G wv y) k (n + 1 + 1) u)) = fun y =>
        (fun y' => Φ (batchRun b ga y' (k + 1) (n + 1)
          (batchStep b ga k u (override G wv fun _ => false)))) (override G wv y) := by
      funext y
      show Φ (batchRun b ga (override G wv y) (k + 1) (n + 1)
        (batchStep b ga k u (override G wv y))) = _
      rw [hstep]
    rw [e]
    exact ((ih (k + 1) _).precomp_override G wv).mono_budget (by omega)

variable [DecidableEq P]

def HasAssignment (ga : Fin h → Word (Fin h) → P) (va : Fin w → Word (Fin h) → P)
    (S : Finset ((Fin h ⊕ Fin w) × P)) : Prop :=
  ∃ F : Fin h → P → Bool, ∀ x : Word (Fin h),
    (univ.filter fun j => ((Sum.inr j : Fin h ⊕ Fin w), va j x) ∈ S).card ≤
      (univ.filter fun ν =>
        ((Sum.inl ν : Fin h ⊕ Fin w), ga ν x) ∉ S ∧ F ν (ga ν x) ≠ x ν).card

theorem robust_batchedMajority [Fintype P] {r s : ℕ} {b : ℕ → ℕ} (hb0 : b 0 = 0)
    (hb : Monotone b) (hs : h ≤ b s) (ga : Fin h → Word (Fin h) → P)
    (va : Fin (2 * r + 1) → Word (Fin h) → P)
    (hdep : ∀ k (ν : Fin h), b k ≤ ν.val → ν.val < b (k + 1) → ∀ u u' : Word (Fin h),
      (∀ μ : Fin h, μ.val < b k → u μ = u' μ) → ga ν u = ga ν u')
    (hassign : ∀ S, S.card ≤ h → HasAssignment ga va S) :
    Robust (fun y => majority univ r fun j => y (Sum.inr j, va j (batchState b ga y s))) h r := by
  intro S hS c
  obtain ⟨F, hF⟩ := hassign S hS
  refine ⟨fun i => Sum.elim (fun ν => F ν i.2) (fun _ => c) i.1, fun y hy => ?_⟩
  have hx : ∀ ν, batchState b ga y s ν = y (Sum.inl ν, ga ν (batchState b ga y s)) :=
    batchState_fixed hb0 hb hs ga hdep y
  set x := batchState b ga y s with hxdef
  refine majority_eq (by simp) ?_
  show (univ.filter fun j => y (Sum.inr j, va j x) ≠ c).card ≤ r
  set D := univ.filter fun ν : Fin h =>
    ((Sum.inl ν : Fin h ⊕ Fin (2 * r + 1)), ga ν x) ∉ S ∧ F ν (ga ν x) ≠ x ν with hD
  set WT := univ.filter fun j : Fin (2 * r + 1) =>
    ((Sum.inr j : Fin h ⊕ Fin (2 * r + 1)), va j x) ∉ S ∧ y (Sum.inr j, va j x) ≠ c with hWT
  have h1 : (univ.filter fun j => y (Sum.inr j, va j x) ≠ c).card ≤
      (univ.filter fun j => ((Sum.inr j : Fin h ⊕ Fin (2 * r + 1)), va j x) ∈ S).card +
        WT.card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro j hj
    simp only [hWT, mem_filter, mem_univ, true_and, mem_union] at hj ⊢
    by_cases hjS : ((Sum.inr j : Fin h ⊕ Fin (2 * r + 1)), va j x) ∈ S
    · exact Or.inl hjS
    · exact Or.inr ⟨hjS, hj⟩
  have h2 : D.card + WT.card ≤ r := by
    rw [← card_disjSum]
    refine le_trans ?_ hy
    unfold distOff
    apply card_le_card_of_injOn
      (fun σ => (σ, Sum.elim (fun ν => ga ν x) (fun j => va j x) σ))
    · intro σ hσ
      rw [mem_coe] at hσ ⊢
      simp only [mem_filter, mem_univ, true_and]
      rcases σ with ν | j
      · rw [inl_mem_disjSum] at hσ
        simp only [hD, mem_filter, mem_univ, true_and] at hσ
        refine ⟨hσ.1, ?_⟩
        simp only [Sum.elim_inl]
        rw [← hx ν]
        exact fun he => hσ.2 he.symm
      · rw [inr_mem_disjSum] at hσ
        simp only [hWT, mem_filter, mem_univ, true_and] at hσ
        exact hσ
    · intro σ _ σ' _ he
      exact congrArg Prod.fst he
  have h3 : (univ.filter fun j =>
      ((Sum.inr j : Fin h ⊕ Fin (2 * r + 1)), va j x) ∈ S).card ≤ D.card := hF x
  omega

theorem feasible_of_assignment [Fintype P] {r s : ℕ} {b : ℕ → ℕ} (hb0 : b 0 = 0)
    (hb : Monotone b) (hs : h ≤ b s) (hs1 : 1 ≤ s) (ga : Fin h → Word (Fin h) → P)
    (va : Fin (2 * r + 1) → Word (Fin h) → P)
    (hdep : ∀ k (ν : Fin h), b k ≤ ν.val → ν.val < b (k + 1) → ∀ u u' : Word (Fin h),
      (∀ μ : Fin h, μ.val < b k → u μ = u' μ) → ga ν u = ga ν u')
    (hassign : ∀ S, S.card ≤ h → HasAssignment ga va S) :
    Feasible (s + 1) h r ((h + (2 * r + 1)) * Fintype.card P) := by
  have hcard : Fintype.card ((Fin h ⊕ Fin (2 * r + 1)) × P) =
      (h + (2 * r + 1)) * Fintype.card P := by
    simp [Fintype.card_prod, Fintype.card_sum]
  let e : (Fin h ⊕ Fin (2 * r + 1)) × P ≃ Fin ((h + (2 * r + 1)) * Fintype.card P) :=
    (Fintype.equivFin _).trans (finCongr hcard)
  have hmap : BatchedMap (s - 1) h
      (fun y : Word ((Fin h ⊕ Fin (2 * r + 1)) × P) => batchState b ga y s) := by
    have := batchedMap_batchRun (w := 2 * r + 1) hb ga id (s - 1) 0 fun _ => false
    rw [Nat.sub_add_cancel hs1] at this
    have hset : batchSet h b 0 s = univ := by
      ext ν
      simp only [batchSet, mem_filter, mem_univ, true_and, iff_true, hb0, Nat.zero_add]
      exact ⟨Nat.zero_le _, lt_of_lt_of_le ν.isLt hs⟩
    rw [hset, card_univ, Fintype.card_fin] at this
    exact this
  have hbat := batched_of_batchedMap (w := 2 * r + 1)
    (fun X j => e (Sum.inr j, va j X)) (fun _ v => majority univ r v) (hmap.precomp e.injective)
  rw [Nat.sub_add_cancel hs1] at hbat
  refine ⟨fun x => majority univ r fun j =>
    x (e (Sum.inr j, va j (batchState b ga (fun i => x (e i)) s))), ?_,
    robust_comp_equiv e (robust_batchedMajority hb0 hb hs ga va hdep hassign)⟩
  rw [Nat.add_sub_cancel, show h + 2 * r + 1 = h + (2 * r + 1) by ring]
  exact hbat

end Transcript

end B0113
