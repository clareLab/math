module

public import B0113.TwoBatch

@[expose] public section

namespace B0113

open Finset

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

theorem exists_unqueried_coordinate {f : Word Ω → Bool} {G : Finset Ω} {m : ℕ}
    (hG : G.card < Fintype.card Ω)
    (t : DTree Ω) : ∀ y : Word Ω, (∀ x, (∀ i ∈ G, x i = y i) → t.eval x = f x ∧ t.cost x ≤ m + 1) →
      ∃ i ∉ G, ∀ b, TreeComputable f (insert i G) (Function.update y i b) m := by
  induction t with
  | leaf c =>
    intro y ht
    obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := G) (t := univ)
      (by rwa [card_univ])
    refine ⟨i, hi, fun b => ⟨.leaf c, fun x hx => ?_⟩⟩
    have hxG : ∀ j ∈ G, x j = y j := by
      intro j hj
      rw [hx j (mem_insert_of_mem hj), Function.update_of_ne (fun h' : j = i => hi (h' ▸ hj))]
    exact ⟨(ht x hxG).1, by simp [DTree.cost]⟩
  | query j k ih =>
    intro y ht
    by_cases hj : j ∈ G
    · refine ih (y j) y (fun x hx => ?_)
      obtain ⟨h1, h2⟩ := ht x hx
      simp only [DTree.eval, DTree.cost, hx j hj] at h1 h2
      exact ⟨h1, by omega⟩
    · refine ⟨j, hj, fun b => ⟨k b, fun x hx => ?_⟩⟩
      have hxj : x j = b := by
        rw [hx j (mem_insert_self _ _)]
        simp
      have hxG : ∀ i ∈ G, x i = y i := by
        intro i hi
        rw [hx i (mem_insert_of_mem hi), Function.update_of_ne (fun h' : i = j => hj (h' ▸ hi))]
      obtain ⟨h1, h2⟩ := ht x hxG
      simp only [DTree.eval, DTree.cost, hxj] at h1 h2
      exact ⟨h1, by omega⟩

theorem exists_queried_set {f : Word Ω → Bool} (m n : ℕ) : ∀ (G : Finset Ω) (y : Word Ω),
    G.card + n < Fintype.card Ω → TreeComputable f G y (m + n + 1) →
      ∃ (U : Finset Ω) (v : Ω) (y' : Word Ω), G ⊆ U ∧ U.card = G.card + n + 1 ∧ v ∈ U ∧
        v ∉ G ∧ (∀ i ∈ G, y' i = y i) ∧
          ∀ b, TreeComputable f U (Function.update y' v b) m := by
  induction n with
  | zero =>
    rintro G y hG ⟨t, ht⟩
    obtain ⟨i, hi, hb⟩ := exists_unqueried_coordinate (m := m) (by omega) t y ht
    exact ⟨insert i G, i, y, subset_insert _ _, card_insert_of_notMem hi, mem_insert_self _ _,
      hi, fun _ _ => rfl, hb⟩
  | succ n ih =>
    rintro G y hG ⟨t, ht⟩
    obtain ⟨i, hi, hb⟩ := exists_unqueried_coordinate (m := m + n + 1) (by omega) t y ht
    obtain ⟨U, v, y', hU, hUc, hvU, hv, hy', hres⟩ :=
      ih (insert i G) (Function.update y i false)
        (by rw [card_insert_of_notMem hi]; omega) (hb false)
    refine ⟨U, v, y', (subset_insert _ _).trans hU, by rw [hUc, card_insert_of_notMem hi]; ring,
      hvU, fun h' => hv (mem_insert_of_mem h'), fun j hj => ?_, hres⟩
    rw [hy' j (mem_insert_of_mem hj), Function.update_of_ne (fun h' : j = i => hi (h' ▸ hj))]

theorem distOff_erase_le {U : Finset Ω} {x c : Word Ω} {i : Ω} (hi : x i = c i) :
    distOff (U.erase i) x c ≤ distOff U x c :=
  distOff_le_distOff fun _ hj hne => ⟨fun h' => hj (mem_erase.mpr ⟨fun e => hne (e ▸ hi), h'⟩),
    hne⟩

def cubeWord (G : Finset Ω) (w : G → Bool) : Word Ω :=
  fun j => if hj : j ∈ G then w ⟨j, hj⟩ else false

theorem collision_aux {f : Word Ω → Bool} {h r : ℕ} (hrob : Robust f h r) {G : Finset Ω}
    {u : G → Bool} {U : Finset Ω} {v : Ω} {y : Word Ω} (hU : U.card = h + 1) (hGU : G ⊆ U)
    (hvU : v ∈ U) (hvG : v ∉ G) (hy : ∀ j ∈ G, y j = cubeWord G u j)
    (hres : ∀ b, TreeComputable f U (Function.update y v b) (2 * r)) (i : G)
    {c0 : Word Ω} (hc0 : ∀ x, distOff (U.erase i) x c0 ≤ r → f x = false) (hu : u i = c0 i) :
    False := by
  obtain ⟨c1, hc1⟩ := hrob (U.erase v) (by rw [card_erase_of_mem hvU]; omega) true
  have hiv : (i : Ω) ≠ v := fun e => hvG (e ▸ i.2)
  obtain ⟨t, ht⟩ := hres (c1 v)
  obtain ⟨x, hx, hc⟩ := adversary (P := U) (p := Function.update y v (c1 v)) (c0 := c0)
    (c1 := c1) (f := f) (r := r)
    (fun x hx hd => hc0 x ((distOff_erase_le (by
      rw [hx i (hGU i.2), Function.update_of_ne hiv, hy i i.2]
      simp [cubeWord, hu])).trans hd))
    (fun x hx hd => hc1 x ((distOff_erase_le (by
      rw [hx v hvU]
      simp)).trans hd))
    t (fun x hx => (ht x hx).1)
  have := (ht x hx).2
  omega

theorem collision {f : Word Ω → Bool} {h r : ℕ} (hrob : Robust f h r) {G : Finset Ω}
    {u u' : G → Bool} (hne : u ≠ u') {U : Finset Ω} (hU : U.card = h + 1) (hGU : G ⊆ U)
    {v v' : Ω} {y y' : Word Ω} (hvU : v ∈ U) (hvG : v ∉ G) (hy : ∀ j ∈ G, y j = cubeWord G u j)
    (hres : ∀ b, TreeComputable f U (Function.update y v b) (2 * r))
    (hvU' : v' ∈ U) (hvG' : v' ∉ G) (hy' : ∀ j ∈ G, y' j = cubeWord G u' j)
    (hres' : ∀ b, TreeComputable f U (Function.update y' v' b) (2 * r)) : False := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ u' i := by
    by_contra! hall
    exact hne (funext hall)
  obtain ⟨c0, hc0⟩ := hrob (U.erase i) (by rw [card_erase_of_mem (hGU i.2)]; omega) false
  by_cases hu : u i = c0 i
  · exact collision_aux hrob hU hGU hvU hvG hy hres i hc0 hu
  · have hu' : u' i = c0 i := by
      revert hi hu
      cases u i <;> cases u' i <;> cases c0 i <;> simp
    exact collision_aux hrob hU hGU hvU' hvG' hy' hres' i hc0 hu'

theorem first_batch_packing {k h r : ℕ} {f : Word Ω → Bool} (hrob : Robust f h r)
    (G : Finset Ω) (hGle : G.card ≤ h)
    (hnext : ∀ w : G → Bool, Batched k (h + 2 * r + 1 - G.card) (fun x => f (override G w x))) :
    2 ^ G.card ≤ (Fintype.card Ω - G.card).choose (h - G.card + 1) := by
  have hN := card_le_of_dependsOn (dependsOn_univ f) hrob
  rw [card_univ] at hN
  have hG : ∀ y, TreeComputable f G y (h + 2 * r + 1 - G.card) :=
    treeComputable_of_residuals (fun w y => treeComputable_of_batched (hnext w) y)
  have hdata : ∀ w : G → Bool, ∃ (U : Finset Ω) (v : Ω) (y : Word Ω), G ⊆ U ∧
      U.card = G.card + (h - G.card) + 1 ∧ v ∈ U ∧ v ∉ G ∧ (∀ i ∈ G, y i = cubeWord G w i) ∧
        ∀ b, TreeComputable f U (Function.update y v b) (2 * r) := by
    intro w
    refine exists_queried_set (2 * r) (h - G.card) G (cubeWord G w) (by omega) ?_
    exact (hG _).mono (by omega)
  choose U v y hGU hUc hvU hvG hy hres using hdata
  have hUc' : ∀ w, (U w).card = h + 1 := fun w => by rw [hUc w]; omega
  have hmaps : ∀ w ∈ (univ : Finset (G → Bool)),
      U w \ G ∈ powersetCard (h - G.card + 1) (univ \ G) := by
    intro w _
    rw [mem_powersetCard]
    refine ⟨sdiff_subset_sdiff (subset_univ _) subset_rfl, ?_⟩
    rw [card_sdiff_of_subset (hGU w), hUc' w]
    omega
  have hinj : Set.InjOn (fun w => U w \ G) (univ : Finset (G → Bool)) := by
    intro w _ w' _ hww'
    by_contra hne
    have e : U w = U w' := by
      rw [← union_sdiff_of_subset (hGU w), ← union_sdiff_of_subset (hGU w')]
      exact congrArg (G ∪ ·) hww'
    exact collision hrob hne (hUc' w) (hGU w) (hvU w) (hvG w) (hy w) (hres w)
      (e ▸ hvU w') (hvG w') (hy w') (e ▸ hres w')
  have := card_le_card_of_injOn (fun w => U w \ G) hmaps hinj
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_powersetCard,
    card_univ_sdiff] at this
  exact this

theorem batch_coordinate_lower_bound {L : ℕ} (hsize : Fintype.card Ω ≤ 2 ^ L) (k : ℕ) :
    ∀ (h r : ℕ) (f : Word Ω → Bool), Robust f h r → Batched k (h + 2 * r + 1) f →
      h + 1 ≤ (L + 1) ^ k := by
  induction k with
  | zero =>
    intro h r f hrob hbatched
    obtain ⟨U, hU, hd⟩ := hbatched
    have := card_le_of_dependsOn hd hrob
    simp only [pow_zero]
    omega
  | succ k ih =>
    intro h r f hrob hbatched
    rcases Nat.eq_zero_or_pos h with h0 | hp
    · subst h0
      exact Nat.one_le_pow _ _ (Nat.succ_pos L)
    obtain ⟨G, hG, hres⟩ := hbatched
    have hle : G.card ≤ h := first_batch_le hp hrob G hG hres
    have hpack := first_batch_packing hrob G hle hres
    have hchoose : (Fintype.card Ω - G.card).choose (h - G.card + 1) ≤
        2 ^ (L * (h - G.card + 1)) := by
      calc (Fintype.card Ω - G.card).choose (h - G.card + 1)
          ≤ (Fintype.card Ω - G.card) ^ (h - G.card + 1) := Nat.choose_le_pow _ _
        _ ≤ (2 ^ L) ^ (h - G.card + 1) := Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ (L * (h - G.card + 1)) := by rw [← pow_mul]
    have hkL : G.card ≤ L * (h - G.card + 1) :=
      (Nat.pow_le_pow_iff_right (by norm_num)).mp (hpack.trans hchoose)
    have hres' := hres (fun _ => false)
    rw [show h + 2 * r + 1 - G.card = (h - G.card) + 2 * r + 1 by omega] at hres'
    have hih := ih (h - G.card) r _ (robust_override hrob hle _) hres'
    calc h + 1 = G.card + (h - G.card + 1) := by omega
      _ ≤ L * (h - G.card + 1) + (h - G.card + 1) := by omega
      _ = (L + 1) * (h - G.card + 1) := by ring
      _ ≤ (L + 1) * (L + 1) ^ k := Nat.mul_le_mul_left _ hih
      _ = (L + 1) ^ (k + 1) := by ring

end B0113
