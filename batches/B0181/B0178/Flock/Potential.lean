module

public import B0178.Flock.ProjectionRank

@[expose] public section

noncomputable section

namespace B0178

open Module

variable {K α : Type} [Field K]

theorem coordinateProjection_empty : coordinateProjection K (∅ : Set α) = 0 :=
  LinearMap.ext fun w => funext fun j => by simp [coordinateProjection_apply]

theorem coordinateProjection_univ :
    coordinateProjection K (Set.univ : Set α) = LinearMap.id :=
  LinearMap.ext fun w => funext fun j => by simp [coordinateProjection_apply]

theorem coordinateProjection_singleton [DecidableEq α] (i : α) :
    coordinateProjection K ({i} : Set α) =
      (LinearMap.single K (fun _ : α => K) i).comp (LinearMap.proj i) := by
  refine LinearMap.ext fun w => funext fun j => ?_
  rw [coordinateProjection_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

theorem finrank_map_coordinateProjection_add_finrank_inf_ker [Finite α] (J : Set α)
    (W : Submodule K (α → K)) :
    finrank K (W.map (coordinateProjection K J)) +
      finrank K (W ⊓ LinearMap.ker (coordinateProjection K J) : Submodule K (α → K)) =
        finrank K W := by
  have h := (coordinateProjection K J).rank_map_add_rank_inf_ker W
  rw [← finrank_eq_rank, ← finrank_eq_rank, ← finrank_eq_rank] at h
  exact_mod_cast h

theorem bijective_restrictTo_of_finrank [Fintype α] {W : Submodule K (α → K)} {B : Finset α}
    (h₁ : finrank K (W.map (coordinateProjection K (B : Set α))) = finrank K W)
    (h₂ : finrank K W = B.card) : Function.Bijective (restrictTo W (B : Set α)) := by
  classical
  have hker : W ⊓ LinearMap.ker (coordinateProjection K (B : Set α)) = ⊥ := by
    have h := finrank_map_coordinateProjection_add_finrank_inf_ker (B : Set α) W
    rw [h₁] at h
    exact Submodule.finrank_eq_zero.1 (by omega)
  have hinj : Function.Injective (restrictTo W (B : Set α)) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have hmem : (x : α → K) ∈ W ⊓ LinearMap.ker (coordinateProjection K (B : Set α)) := by
      refine ⟨x.2, ?_⟩
      show coordinateProjection K (B : Set α) (x : α → K) = 0
      funext j
      rw [coordinateProjection_apply]
      split_ifs with hj
      · exact congr_fun hx ⟨j, hj⟩
      · rfl
    rw [hker, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  refine ⟨hinj, ?_⟩
  have hdim : finrank K W = finrank K (↥(B : Set α) → K) := by
    rw [Module.finrank_fintype_fun_eq_card, h₂]
    simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj

theorem bijective_restrictTo_add_single [DecidableEq α] [Fintype α]
    {W W' : Submodule K (α → K)} {B : Set α} {i : α} (hi : i ∈ B)
    (h : W ⊓ LinearMap.ker (LinearMap.proj i) = W'.map (zeroAt K i))
    (hW : Function.Bijective (restrictTo W B)) (hr : finrank K W' = finrank K W) :
    Function.Bijective (restrictTo W' B) := by
  have hinj : Function.Injective (restrictTo W' B) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have hxB : ∀ j : B, (x : α → K) j = 0 := fun j => congr_fun hx j
    have hz : zeroAt K i (x : α → K) ∈ W ⊓ LinearMap.ker (LinearMap.proj i) := by
      rw [h]
      exact ⟨x, x.2, rfl⟩
    have hz0 : restrictTo W B ⟨_, hz.1⟩ = 0 := by
      funext j
      change zeroAt K i (x : α → K) j = 0
      rw [zeroAt_apply]
      split_ifs
      · rfl
      · exact hxB j
    have hzero : zeroAt K i (x : α → K) = 0 := by
      have := hW.1 (hz0.trans (map_zero _).symm)
      exact congr_arg Subtype.val this
    refine Subtype.ext (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      exact hxB ⟨j, hi⟩
    · have := congr_fun hzero j
      simp only [zeroAt_apply, hj, ↓reduceIte] at this
      exact this
  refine ⟨hinj, ?_⟩
  have hdim : finrank K W' = finrank K (B → K) := by
    rw [hr, (LinearEquiv.ofBijective _ hW).finrank_eq]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj

variable [Fintype α] [DecidableEq α]

def projectionRank (V : (α → ℤ) → Submodule K (α → K)) (a : α → ℤ) (J : Finset α) : ℕ :=
  finrank K ((V a).map (coordinateProjection K (J : Set α)))

variable {V : (α → ℤ) → Submodule K (α → K)}

omit [DecidableEq α] in
theorem projectionRank_empty (a : α → ℤ) : projectionRank V a ∅ = 0 := by
  simp [projectionRank, coordinateProjection_empty]

omit [DecidableEq α] in
theorem projectionRank_univ (a : α → ℤ) :
    projectionRank V a Finset.univ = finrank K (V a) := by
  rw [projectionRank, Finset.coe_univ, coordinateProjection_univ, Submodule.map_id]

omit [DecidableEq α] in
theorem projectionRank_le (a : α → ℤ) (J : Finset α) :
    projectionRank V a J ≤ finrank K (V a) :=
  Submodule.finrank_map_le _ _

omit [Fintype α] in
theorem projectionRank_singleton (a : α → ℤ) (i : α) :
    projectionRank V a {i} = finrank K ((V a).map (LinearMap.proj i)) := by
  rw [projectionRank, Finset.coe_singleton, coordinateProjection_singleton, Submodule.map_comp]
  refine (Submodule.equivMapOfInjective _ (fun x y hxy => ?_) _).finrank_eq.symm
  simpa using congr_fun hxy i

omit [Fintype α] in
theorem projectionRank_singleton_le (a : α → ℤ) (i : α) : projectionRank V a {i} ≤ 1 := by
  rw [projectionRank_singleton]
  exact (Submodule.finrank_le _).trans (Module.finrank_self K).le

theorem projectionRank_singleton_eq_one {a : α → ℤ} {i : α} {w : α → K} (hw : w ∈ V a)
    (hwi : w i ≠ 0) : projectionRank V a {i} = 1 := by
  refine le_antisymm (projectionRank_singleton_le a i) ?_
  rw [projectionRank_singleton, Nat.one_le_iff_ne_zero]
  intro h
  rw [Submodule.finrank_eq_zero] at h
  have hmem : w i ∈ (V a).map (LinearMap.proj i) := ⟨w, hw, rfl⟩
  rw [h, Submodule.mem_bot] at hmem
  exact hwi hmem

theorem projectionRank_singleton_of_bijective {a : α → ℤ} {B : Set α} {i : α} (hi : i ∈ B)
    (hB : Function.Bijective (restrictTo (V a) B)) : projectionRank V a {i} = 1 := by
  classical
  obtain ⟨w, hw⟩ := hB.2 fun j : B => if (j : α) = i then (1 : K) else 0
  have hwi : (w : α → K) i = 1 := by
    have := congr_fun hw ⟨i, hi⟩
    change (w : α → K) i = if (i : α) = i then (1 : K) else 0 at this
    simpa using this
  exact projectionRank_singleton_eq_one w.2 (by rw [hwi]; exact one_ne_zero)

omit [Fintype α] in
theorem indicator_insert {i : α} {J : Finset α} (hi : i ∉ J) :
    Set.indicator (↑(insert i J) : Set α) (1 : α → ℤ) =
      Pi.single i 1 + Set.indicator (↑J : Set α) 1 := by
  funext e
  by_cases he : e = i
  · subst he
    simp [hi]
  · simp [Set.indicator_apply, he]

variable {r : ℕ}

def IsFlock (K : Type) [Field K] (r : ℕ) (V : (α → ℤ) → Submodule K (α → K)) : Prop :=
  (∀ a, finrank K (V a) = r) ∧
    ∀ a i, V a ⊓ LinearMap.ker (LinearMap.proj i) = (V (a + Pi.single i 1)).map (zeroAt K i)

theorem IsFrobeniusFlock.isFlock {p : ℕ} (hV : IsFrobeniusFlock K p r V) : IsFlock K r V :=
  ⟨hV.1, hV.2.1⟩

theorem projectionRank_insert (hV : IsFlock K r V) {i : α} {J : Finset α}
    (hi : i ∉ J) (a : α → ℤ) :
    projectionRank V a (insert i J) =
      projectionRank V a {i} + projectionRank V (a + Pi.single i 1) J := by
  rw [projectionRank_singleton]
  unfold projectionRank
  rw [Finset.coe_insert]
  exact finrank_map_coordinateProjection_insert (by simpa using hi) (hV.2 a i)

theorem projectionRank_union (hV : IsFlock K r V) (J J' : Finset α) :
    ∀ a : α → ℤ, Disjoint J J' → projectionRank V a (J ∪ J') =
      projectionRank V a J + projectionRank V (a + Set.indicator (↑J : Set α) 1) J' := by
  induction J using Finset.induction_on with
  | empty =>
    intro a _
    have h0 : Set.indicator (↑(∅ : Finset α) : Set α) (1 : α → ℤ) = 0 := by
      funext e
      simp
    rw [Finset.empty_union, h0, add_zero, projectionRank_empty, zero_add]
  | insert i J hi ih =>
    intro a hd
    have hiJ' : i ∉ J' := Finset.disjoint_left.1 hd (Finset.mem_insert_self i J)
    have hd' : Disjoint J J' := Finset.disjoint_of_subset_left (Finset.subset_insert i J) hd
    have hiu : i ∉ J ∪ J' := by simp [hi, hiJ']
    rw [Finset.insert_union, projectionRank_insert hV hiu, ih _ hd', projectionRank_insert hV hi,
      indicator_insert hi, ← add_assoc a]
    omega

theorem bijective_restrictTo_add_single_of_mem (hV : IsFlock K r V) {a : α → ℤ}
    {B : Set α} {i : α} (hi : i ∈ B) (hB : Function.Bijective (restrictTo (V a) B)) :
    Function.Bijective (restrictTo (V (a + Pi.single i 1)) B) :=
  bijective_restrictTo_add_single hi (hV.2 a i) hB (by rw [hV.1, hV.1])

def truncation (a : α → ℤ) (t : ℤ) : α → ℤ := fun e => min (a e) t

def superlevelSet (a : α → ℤ) (t : ℤ) : Finset α := Finset.univ.filter fun e => t < a e

theorem truncation_add_one (a : α → ℤ) (t : ℤ) :
    truncation a (t + 1) = truncation a t + Set.indicator (↑(superlevelSet a t) : Set α) 1 := by
  funext e
  simp only [truncation, superlevelSet, Pi.add_apply, Set.indicator_apply, Finset.mem_coe,
    Finset.mem_filter, Finset.mem_univ, true_and, Pi.one_apply]
  split_ifs <;> omega

omit [Fintype α] [DecidableEq α] in
theorem truncation_of_le {a : α → ℤ} {t : ℤ} (h : ∀ e, a e ≤ t) : truncation a t = a :=
  funext fun e => min_eq_left (h e)

omit [Fintype α] in
theorem truncation_add_single_of_le {a : α → ℤ} {i : α} {t : ℤ} (h : t ≤ a i) :
    truncation (a + Pi.single i 1) t = truncation a t := by
  funext e
  by_cases he : e = i
  · subst he
    simp only [truncation, Pi.add_apply, Pi.single_eq_same]
    omega
  · simp only [truncation, Pi.add_apply, Pi.single_eq_of_ne he, add_zero]

omit [Fintype α] in
theorem truncation_add_single_of_lt {a : α → ℤ} {i : α} {t : ℤ} (h : a i < t) :
    truncation (a + Pi.single i 1) t = truncation a t + Pi.single i 1 := by
  funext e
  by_cases he : e = i
  · subst he
    simp only [truncation, Pi.add_apply, Pi.single_eq_same]
    omega
  · simp only [truncation, Pi.add_apply, Pi.single_eq_of_ne he, add_zero]

theorem superlevelSet_add_single_of_ne {a : α → ℤ} {i : α} {t : ℤ} (h : t ≠ a i) :
    superlevelSet (a + Pi.single i 1) t = superlevelSet a t := by
  ext e
  by_cases he : e = i
  · subst he
    simp only [superlevelSet, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
      Pi.single_eq_same]
    omega
  · simp only [superlevelSet, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
      Pi.single_eq_of_ne he, add_zero]

theorem superlevelSet_add_single_self (a : α → ℤ) (i : α) :
    superlevelSet (a + Pi.single i 1) (a i) = insert i (superlevelSet a (a i)) := by
  ext e
  by_cases he : e = i
  · subst he
    simp [superlevelSet]
  · simp [superlevelSet, Pi.single_apply, he]

omit [DecidableEq α] in
theorem notMem_superlevelSet {a : α → ℤ} {i : α} {t : ℤ} (h : a i ≤ t) :
    i ∉ superlevelSet a t := by
  simp [superlevelSet, h]

def layerSum (V : (α → ℤ) → Submodule K (α → K)) (r : ℕ) (a : α → ℤ) (m : ℤ) (L : ℕ) : ℤ :=
  m * r + ∑ k ∈ Finset.range L,
    (projectionRank V (truncation a (m + k)) (superlevelSet a (m + k)) : ℤ)

omit [DecidableEq α] in
theorem layerSum_succ {a : α → ℤ} {m : ℤ} {L : ℕ} (h : ∀ e, a e ≤ m + L) :
    layerSum V r a m (L + 1) = layerSum V r a m L := by
  have hs : superlevelSet a (m + L) = ∅ := by
    ext e
    simp [superlevelSet, not_lt.2 (h e)]
  rw [layerSum, layerSum, Finset.sum_range_succ, hs, projectionRank_empty]
  simp

theorem layerSum_pred (hV : IsFlock K r V) {a : α → ℤ} {m : ℤ} (L : ℕ)
    (h : ∀ e, m ≤ a e) : layerSum V r a (m - 1) (L + 1) = layerSum V r a m L := by
  have hs : superlevelSet a (m - 1) = Finset.univ := by
    ext e
    have := h e
    simp only [superlevelSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hterm : ∀ k : ℕ, m - 1 + ((k + 1 : ℕ) : ℤ) = m + k := fun k => by push_cast; ring
  rw [layerSum, layerSum, Finset.sum_range_succ']
  simp only [hterm, Nat.cast_zero, add_zero, hs, projectionRank_univ, hV.1]
  ring

theorem layerSum_sub (hV : IsFlock K r V) {a : α → ℤ} {m : ℤ} {L : ℕ}
    (h : ∀ e, m ≤ a e) (k : ℕ) : layerSum V r a (m - k) (L + k) = layerSum V r a m L := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h' : ∀ e, m - k ≤ a e := fun e => by have := h e; omega
    rw [show m - ((k + 1 : ℕ) : ℤ) = m - k - 1 by push_cast; ring,
      show L + (k + 1) = (L + k) + 1 by ring, layerSum_pred hV _ h', ih]

omit [DecidableEq α] in
theorem layerSum_add {a : α → ℤ} {m : ℤ} {L : ℕ} (h : ∀ e, a e ≤ m + L) (j : ℕ) :
    layerSum V r a m (L + j) = layerSum V r a m L := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, layerSum_succ (fun e => by have := h e; push_cast; omega), ih]

theorem layerSum_eq_layerSum (hV : IsFlock K r V) {a : α → ℤ} {m m' : ℤ}
    {L L' : ℕ} (h₁ : ∀ e, m ≤ a e) (h₂ : ∀ e, a e ≤ m + L) (hm : m' ≤ m)
    (hL : m + L ≤ m' + L') : layerSum V r a m' L' = layerSum V r a m L := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m' = m - k :=
    ⟨(m - m').toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, L' = L + k + j := ⟨L' - (L + k), by omega⟩
  subst hk hj
  rw [layerSum_add (fun e => by have := h₂ e; push_cast; omega), layerSum_sub hV h₁]

omit [DecidableEq α] in
theorem abs_le_sum_natAbs (a : α → ℤ) (e : α) :
    -((∑ e, (a e).natAbs : ℕ) : ℤ) ≤ a e ∧ a e ≤ ((∑ e, (a e).natAbs : ℕ) : ℤ) := by
  have h₁ : (a e).natAbs ≤ ∑ e, (a e).natAbs :=
    Finset.single_le_sum (f := fun e => (a e).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ e)
  have h₂ : (((a e).natAbs : ℕ) : ℤ) ≤ ((∑ e, (a e).natAbs : ℕ) : ℤ) := by exact_mod_cast h₁
  rw [← Int.abs_eq_natAbs] at h₂
  exact ⟨by have := neg_abs_le (a e); linarith, by have := le_abs_self (a e); linarith⟩

def potential (V : (α → ℤ) → Submodule K (α → K)) (r : ℕ) (a : α → ℤ) : ℤ :=
  layerSum V r a (-((∑ e, (a e).natAbs : ℕ) : ℤ)) (2 * ∑ e, (a e).natAbs)

theorem potential_eq_layerSum (hV : IsFlock K r V) {a : α → ℤ} {m : ℤ} {L : ℕ}
    (h₁ : ∀ e, m ≤ a e) (h₂ : ∀ e, a e ≤ m + L) : potential V r a = layerSum V r a m L := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ e, (a e).natAbs := ⟨_, rfl⟩
  have g₁ : ∀ e, -(N : ℤ) ≤ a e := fun e => by
    have := (abs_le_sum_natAbs a e).1
    rw [← hN] at this
    exact this
  have g₂ : ∀ e, a e ≤ -(N : ℤ) + ((2 * N : ℕ) : ℤ) := fun e => by
    have := (abs_le_sum_natAbs a e).2
    rw [← hN] at this
    push_cast
    linarith
  have e₁ := layerSum_eq_layerSum (V := V) (r := r) hV h₁ h₂ (min_le_left m (-(N : ℤ)))
    (L' := (max (m + L) (-(N : ℤ) + ((2 * N : ℕ) : ℤ)) - min m (-(N : ℤ))).toNat)
    (by rw [Int.toNat_of_nonneg (by omega)]; omega)
  have e₂ := layerSum_eq_layerSum (V := V) (r := r) hV g₁ g₂ (min_le_right m (-(N : ℤ)))
    (L' := (max (m + L) (-(N : ℤ) + ((2 * N : ℕ) : ℤ)) - min m (-(N : ℤ))).toNat)
    (by rw [Int.toNat_of_nonneg (by omega)]; omega)
  rw [potential, ← hN, ← e₁, e₂]

theorem sum_range_eq_add_sub {F F' E : ℕ → ℤ} (h : ∀ y, F' y = F y + (E (y + 1) - E y))
    (L : ℕ) : ∑ y ∈ Finset.range L, F' y = ∑ y ∈ Finset.range L, F y + (E L - E 0) := by
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_add_distrib, Finset.sum_range_sub]

theorem projectionRank_term_self (hV : IsFlock K r V) (a : α → ℤ) (i : α) :
    (projectionRank V (truncation (a + Pi.single i 1) (a i))
        (superlevelSet (a + Pi.single i 1) (a i)) : ℤ) =
      projectionRank V (truncation a (a i)) (superlevelSet a (a i)) +
        projectionRank V (truncation a (a i + 1)) {i} := by
  have hi := notMem_superlevelSet (a := a) (i := i) le_rfl
  rw [truncation_add_single_of_le le_rfl, superlevelSet_add_single_self, Finset.insert_eq,
    Finset.union_comm, projectionRank_union hV _ _ _ (Finset.disjoint_singleton_right.2 hi),
    ← truncation_add_one]
  push_cast
  ring

theorem projectionRank_term_of_lt (hV : IsFlock K r V) {a : α → ℤ} {i : α}
    {t : ℤ} (h : a i < t) :
    (projectionRank V (truncation (a + Pi.single i 1) t) (superlevelSet (a + Pi.single i 1) t) :
        ℤ) =
      projectionRank V (truncation a t) (superlevelSet a t) +
        (projectionRank V (truncation a (t + 1)) {i} - projectionRank V (truncation a t) {i}) := by
  have hi := notMem_superlevelSet (a := a) (i := i) h.le
  have h₁ := projectionRank_insert hV hi (truncation a t)
  have h₂ := projectionRank_union hV (superlevelSet a t) {i} (truncation a t)
    (Finset.disjoint_singleton_right.2 hi)
  rw [Finset.union_comm, ← Finset.insert_eq, ← truncation_add_one] at h₂
  rw [truncation_add_single_of_lt h, superlevelSet_add_single_of_ne h.ne']
  have h₃ : (projectionRank V (truncation a t) (insert i (superlevelSet a t)) : ℤ) =
      projectionRank V (truncation a t) (superlevelSet a t) +
        projectionRank V (truncation a (t + 1)) {i} := by
    rw [h₂]
    push_cast
    ring
  have h₄ : (projectionRank V (truncation a t) (insert i (superlevelSet a t)) : ℤ) =
      projectionRank V (truncation a t) {i} +
        projectionRank V (truncation a t + Pi.single i 1) (superlevelSet a t) := by
    rw [h₁]
    push_cast
    ring
  linarith

theorem potential_add_single (hV : IsFlock K r V) (a : α → ℤ) (i : α) :
    potential V r (a + Pi.single i 1) = potential V r a + projectionRank V a {i} := by
  obtain ⟨m, L, h₁, h₂⟩ : ∃ (m : ℤ) (L : ℕ), (∀ e, m ≤ a e) ∧ ∀ e, a e + 1 ≤ m + L := by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ e, (a e).natAbs := ⟨_, rfl⟩
    refine ⟨-(N : ℤ), 2 * N + 1, fun e => ?_, fun e => ?_⟩
    · have := (abs_le_sum_natAbs a e).1
      rw [← hN] at this
      exact this
    · have := (abs_le_sum_natAbs a e).2
      rw [← hN] at this
      push_cast
      omega
  have hsingle : ∀ e, (Pi.single i (1 : ℤ) : α → ℤ) e = 0 ∨
      (Pi.single i (1 : ℤ) : α → ℤ) e = 1 := fun e => by
    by_cases he : e = i
    · subst he
      simp
    · simp [he]
  have g₁ : ∀ e, m ≤ (a + Pi.single i 1 : α → ℤ) e := fun e => by
    have := h₁ e
    rcases hsingle e with h | h <;> simp only [Pi.add_apply, h] <;> omega
  have g₂ : ∀ e, (a + Pi.single i 1 : α → ℤ) e ≤ m + L := fun e => by
    have := h₂ e
    rcases hsingle e with h | h <;> simp only [Pi.add_apply, h] <;> omega
  have hD : ∀ y : ℕ, (projectionRank V (truncation (a + Pi.single i 1) (m + y))
      (superlevelSet (a + Pi.single i 1) (m + y)) : ℤ) =
        projectionRank V (truncation a (m + y)) (superlevelSet a (m + y)) +
          ((if m + ((y + 1 : ℕ) : ℤ) ≤ a i then (0 : ℤ)
            else (projectionRank V (truncation a (m + ((y + 1 : ℕ) : ℤ))) {i} : ℤ)) -
          (if m + (y : ℤ) ≤ a i then (0 : ℤ)
            else (projectionRank V (truncation a (m + y)) {i} : ℤ))) := by
    intro y
    rcases lt_trichotomy (m + y) (a i) with h | h | h
    · have c₁ : m + ((y + 1 : ℕ) : ℤ) ≤ a i := by push_cast; omega
      simp only [c₁, h.le, ↓reduceIte]
      rw [truncation_add_single_of_le h.le,
        superlevelSet_add_single_of_ne h.ne]
      ring
    · have c₁ : ¬ m + ((y + 1 : ℕ) : ℤ) ≤ a i := by push_cast; omega
      have e₁ : m + ((y + 1 : ℕ) : ℤ) = a i + 1 := by push_cast; omega
      simp only [c₁, h.le, ↓reduceIte]
      rw [e₁, h, projectionRank_term_self hV a i]
      ring
    · have c₁ : ¬ m + ((y + 1 : ℕ) : ℤ) ≤ a i := by push_cast; omega
      have c₀ : ¬ m + (y : ℤ) ≤ a i := by omega
      have e₁ : m + ((y + 1 : ℕ) : ℤ) = m + y + 1 := by push_cast; ring
      simp only [c₁, c₀, ↓reduceIte]
      rw [e₁, projectionRank_term_of_lt hV h]
  have key := sum_range_eq_add_sub
    (F := fun y : ℕ => (projectionRank V (truncation a (m + y)) (superlevelSet a (m + y)) : ℤ))
    (F' := fun y : ℕ => (projectionRank V (truncation (a + Pi.single i 1) (m + y))
      (superlevelSet (a + Pi.single i 1) (m + y)) : ℤ))
    (E := fun y : ℕ => if m + (y : ℤ) ≤ a i then (0 : ℤ)
      else (projectionRank V (truncation a (m + y)) {i} : ℤ)) hD L
  beta_reduce at key
  rw [potential_eq_layerSum hV g₁ g₂,
    potential_eq_layerSum hV h₁ (L := L) (fun e => by have := h₂ e; omega), layerSum, layerSum,
    key]
  have hL' : ¬ m + (L : ℤ) ≤ a i := by have := h₂ i; omega
  have h0 : m + ((0 : ℕ) : ℤ) ≤ a i := by have := h₁ i; simpa using this
  simp only [hL', h0, ↓reduceIte]
  rw [truncation_of_le (fun e => by have := h₂ e; omega)]
  ring

end B0178
