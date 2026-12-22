import B0003.Decoder.Fourier
import B0003.Decoder.Prog
import B0003.Gadget.Shape

namespace B0003

open Statements

theorem mem_allVecs : ∀ (r : ℕ) (c : Fin r → Bool), c ∈ allVecs r
  | 0, c => by simp only [allVecs, List.mem_singleton]; exact Subsingleton.elim _ _
  | r + 1, c => by
    have hc := Fin.cons_self_tail c
    simp only [allVecs, List.mem_flatMap]
    exact ⟨Fin.tail c, mem_allVecs r _, by cases h : c 0 <;> rw [h] at hc <;> simp [hc]⟩

theorem length_allVecs : ∀ r : ℕ, (allVecs r).length = 2 ^ r
  | 0 => rfl
  | r + 1 => by rw [allVecs, length_flatMap_const _ _ 2 fun _ _ => rfl, length_allVecs r, pow_succ]

def syndrome {n : ℕ} (basis : List (Fin n → Bool)) (v : Fin n → Bool) : Fin basis.length → Bool :=
  fun k => dot (basis.get k) v

theorem length_le_card_syndromes {n : ℕ} (basis : List (Fin n → Bool)) :
    ∀ l : List (Fin n → Bool),
      l.length ≤ ((l.map (syndrome basis)).toFinset).card + (colliding basis l).length
  | [] => by simp
  | v :: vs => by
    have ih := length_le_card_syndromes basis vs
    simp only [colliding, pairDiffs, List.filter_append, List.length_append, List.map_cons,
      List.toFinset_cons, List.length_cons] at ih ⊢
    by_cases hm : syndrome basis v ∈ (vs.map (syndrome basis)).toFinset
    · rw [Finset.card_insert_of_mem hm]
      obtain ⟨w, hw, hwv⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      have : 0 < ((vs.map fun w i => v i ^^ w i).filter
          fun d => basis.all fun b => !dot b d).length := List.length_pos_of_mem <| by
        simp only [List.mem_filter, List.mem_map, List.all_eq_true]
        refine ⟨⟨w, hw, rfl⟩, fun b hb => ?_⟩
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hb
        have := congrFun hwv k
        simp only [syndrome] at this
        rw [dot_xor_right, this]; simp
      omega
    · rw [Finset.card_insert_of_notMem hm]; omega

theorem colliding_sublist {n : ℕ} (basis : List (Fin n → Bool)) {l₁ l₂ : List (Fin n → Bool)}
    (h : l₁.Sublist l₂) : (colliding basis l₁).length ≤ (colliding basis l₂).length := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    simp only [colliding, pairDiffs, List.filter_append, List.length_append] at ih ⊢; omega
  | cons_cons a hs ih =>
    simp only [colliding, pairDiffs, List.filter_append, List.length_append] at ih ⊢
    have := ((hs.map (fun w i => a i ^^ w i)).filter
      (fun d => basis.all (fun b => !dot b d))).length_le
    omega

theorem cands_nodup {n : ℕ} (k : Fin n) (keep : List (Fin n → Bool)) (hnd : keep.Nodup)
    (hk : ∀ v ∈ keep, v k = false) :
    (keep.flatMap (fun v => [v, Function.update v k true])).Nodup := by
  have ne {v w : Fin n → Bool} (hv : v k = false) : v ≠ Function.update w k true := fun e => by
    simpa [hv] using congrFun e k
  refine List.nodup_flatMap.2 ⟨fun v hv => by simp [ne (hk v hv)],
    List.Pairwise.imp_of_mem (fun {v w} hv hw hvw a ha hb => ?_) hnd⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with h | h
  · exact hvw h
  · exact ne (hk _ hv) h
  · exact ne (hk _ hw) h.symm
  · refine hvw (funext fun i => ?_)
    by_cases hi : i = k
    · rw [hi, hk _ hv, hk w hw]
    · simpa [hi] using congrFun h i

def prefixOf {n : ℕ} (S : List (Fin n)) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => decide (i ∈ S) && x i

theorem round_spec (n M D L : ℕ) (query : (Fin n → Bool) → (Fin n → Bool) → CNF)
    (compress : (Fin M → Bool) → Fin D → Bool) (k : Fin n) (keep : List (Fin n → Bool))
    (done : List (Fin n)) (O : Oracle) (log : List QueryAnswer)
    (hD : 1 ≤ D) (hk : k ∉ done) (hnd : keep.Nodup)
    (hsupp : ∀ v ∈ keep, ∀ i, v i = true → i ∈ done) (hlen : keep.length ≤ 2 * D ^ 2) :
    (∃ e, ((round n M D L query compress k keep).run O log).2 = log ++ e ∧
        e.length ≤ 256 * D ^ 4 ∧ ∀ ex ∈ e, ex.1 = M ∧ ∃ p q, ex.2.1 = query p q) ∧
      ((round n M D L query compress k keep).run O log).1.Nodup ∧
      (∀ v ∈ ((round n M D L query compress k keep).run O log).1, ∀ i, v i = true → i ∈ k :: done) ∧
      ((round n M D L query compress k keep).run O log).1.length ≤ 2 * D ^ 2 ∧
      ∀ (x : Fin n → Bool) (good : QueryAnswer → Prop)
        (Ttrue : (Fin n → Bool) → (Fin n → Bool) → Fin D → Bool),
        (∀ p q (j : Fin D), ¬(L ≤ j.val ∧ j.val < 2 * L) →
          Ttrue p q j = (dot p x ^^ Ttrue (fun _ => false) q j)) →
        (∀ p q (j : Fin D), (L ≤ j.val ∧ j.val < 2 * L) →
          Ttrue p q j = (dot q x ^^ Ttrue p (fun _ => false) j)) →
        (∀ p q (y : Fin M → Bool), good ⟨M, query p q, y⟩ →
          1 ≤ ∑ j, sgn (compress y j) * sgn (Ttrue p q j)) →
        (∀ ex ∈ ((round n M D L query compress k keep).run O log).2, good ex) →
        prefixOf done x ∈ keep →
        prefixOf (k :: done) x ∈ ((round n M D L query compress k keep).run O log).1 := by
  set cands := keep.flatMap (fun v => [v, Function.update v k true]) with hcands
  set basis := chooseChecks cands (D ^ 2) (pairDiffs cands).length [] with hbasis
  set grid := (allVecs basis.length).flatMap
    (fun c => (allVecs basis.length).map (fun c' => (c, c'))) with hgrid
  set g : (Fin basis.length → Bool) × (Fin basis.length → Bool) → CNF :=
    fun cc => query (comb basis cc.1) (comb basis cc.2)
  have hround : round n M D L query compress k keep =
      (askAll M g grid).bind (fun y => .ret (cands.filter (fun v =>
        decide (((2 ^ basis.length) ^ 2 : ℤ) ≤
          score L (fun cc => compress (y cc)) (fun c => dot (comb basis c) v))))) := rfl
  obtain ⟨e, he, hel, hmem, hall⟩ := run_askAll M g grid O log
  rw [hround, run_bind]
  simp only [Prog.run]
  set Y := ((askAll M g grid).run O log).1
  set S := cands.filter (fun v => decide (((2 ^ basis.length) ^ 2 : ℤ) ≤
    score L (fun cc => compress (Y cc)) (fun c => dot (comb basis c) v))) with hS
  have hkf (v) (hv : v ∈ keep) : v k = false := Bool.eq_false_iff.2 fun h => hk (hsupp v hv k h)
  have hcnd : cands.Nodup := cands_nodup k keep hnd hkf
  have hcsupp : ∀ v ∈ cands, ∀ i, v i = true → i ∈ k :: done := by
    intro v hv i hi
    simp only [cands, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
    obtain ⟨w, hw, rfl | rfl⟩ := hv
    · exact .tail _ (hsupp v hw i hi)
    · by_cases hik : i = k
      · simp [hik]
      · exact .tail _ (hsupp w hw i (by simpa [hik] using hi))
  have hclen : cands.length = 2 * keep.length := by
    rw [hcands, length_flatMap_const _ _ 2 fun _ _ => rfl, mul_comm]
  obtain ⟨hcol, ⟨r, hr, hr2⟩, hbsupp⟩ := chooseChecks_spec cands (D ^ 2)
    (fun d hd => pairDiffs_nonzero hcnd hd) (pairDiffs cands).length [] (by simp [colliding])
  rw [← hbasis] at hcol hr hbsupp
  simp only [List.length_nil, Nat.zero_add] at hr
  simp only [colliding, List.all_nil, List.filter_true] at hr2
  have hbs : ∀ b ∈ basis, ∀ i, b i = true → i ∈ k :: done := fun b hb i hi => by
    obtain ⟨d, hd, hdi⟩ := (hbsupp b hb).resolve_left (by simp) i hi
    obtain ⟨v, hv, hvi⟩ := pairDiffs_supp hd hdi
    exact hcsupp v hv i hvi
  have hpow : 2 ^ basis.length ≤ 16 * D ^ 2 := by
    have hP := pairDiffs_length cands
    have hD2 : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ hD
    rw [hr]
    rcases r with _ | s
    · simp only [pow_zero]; omega
    rcases hr2 with h1 | h1
    · omega
    rw [Nat.add_sub_cancel] at h1
    have hsq : cands.length ^ 2 ≤ 16 * D ^ 2 * D ^ 2 := by
      nlinarith [Nat.pow_le_pow_left (show cands.length ≤ 4 * D ^ 2 by omega) 2]
    have h5 : 2 ^ (s + 1) * (D ^ 2 + 1) ≤ 16 * D ^ 2 * (D ^ 2 + 1) := by rw [pow_succ]; nlinarith
    exact Nat.le_of_mul_le_mul_right h5 (by omega)
  have hgridlen : grid.length = (2 ^ basis.length) ^ 2 := by
    rw [hgrid, length_flatMap_const _ _ (2 ^ basis.length)
      (fun c _ => by rw [List.length_map, length_allVecs]), length_allVecs, sq]
  refine ⟨⟨e, he, ?_, fun ex hex => ?_⟩, hcnd.sublist List.filter_sublist,
    fun v hv => hcsupp v (List.mem_filter.mp hv).1, ?_, ?_⟩
  · rw [hel, hgridlen]
    nlinarith [Nat.pow_le_pow_left hpow 2]
  · obtain ⟨h1, cc, -, h2⟩ := hall ex hex
    exact ⟨h1, comb basis cc.1, comb basis cc.2, h2⟩
  · have h1 := length_le_card_syndromes basis S
    have h2 : (colliding basis S).length ≤ (colliding basis cands).length :=
      colliding_sublist basis List.filter_sublist
    have h3 : ((S.map (syndrome basis)).toFinset).card ≤ D ^ 2 := by
      refine listBound _ _ L (fun cc => compress (Y cc)) _ fun τ hτ => ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hτ)
      have hv2 := (List.mem_filter.mp hv).2
      simp only [decide_eq_true_eq] at hv2
      convert hv2 using 3 with c
      rw [dot_comb, dot_comm]; rfl
    omega
  · intro x good Ttrue hleft hright hgood hlog hpre
    have hcand : prefixOf (k :: done) x ∈ cands := by
      refine List.mem_flatMap.mpr ⟨prefixOf done x, hpre, ?_⟩
      rw [List.mem_cons, List.mem_singleton]
      cases hx : x k
      · left; funext i; by_cases hi : i = k <;> simp [prefixOf, hi, hx, hk]
      · right; funext i; by_cases hi : i = k <;> simp [prefixOf, hi, hx, hk]
    refine List.mem_filter.mpr ⟨hcand, ?_⟩
    simp only [decide_eq_true_eq]
    have hsup (c) : dot (comb basis c) x = dot (comb basis c) (prefixOf (k :: done) x) :=
      dot_congr_support _ _ _ fun i hi => by
        have hin : i ∈ k :: done := by
          by_contra hni
          have e : (fun k => basis.get k i) = fun _ => false :=
            funext fun j => Bool.eq_false_iff.2 fun h => hni (hbs _ (List.get_mem basis j) i h)
          simp only [comb, e, dot_zero_right, Bool.false_eq_true] at hi
        simp [prefixOf, hin]
    apply trueTagSurvives _ _ L (fun cc => compress (Y cc)) _
      (fun c c' => Ttrue (comb basis c) (comb basis c'))
      (fun c' => Ttrue (fun _ => false) (comb basis c'))
      (fun c => Ttrue (comb basis c) (fun _ => false))
    · intro c c' j hj; rw [← hsup c]; exact hleft _ _ j hj
    · intro c c' j hj; rw [← hsup c']; exact hright _ _ j hj
    · intro c c'
      refine hgood _ _ _ (hlog _ ?_)
      rw [he]
      exact List.mem_append_right _ (hmem (c, c') (by simp [hgrid, mem_allVecs]))

end B0003
