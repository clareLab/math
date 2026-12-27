module

public import B0145.Fano.Model

@[expose] public section

namespace B0145.Fano

open B0017.Statements B0017.Z4Cube Finset

noncomputable section

theorem ordered_in_line : ∀ x y : Label, x ∈ line 6 → y ∈ line 6 → x < y →
    (x = 2 ∧ y = 4) ∨ (x = 2 ∧ y = 5) ∨ (x = 4 ∧ y = 5) := by
  decide +kernel

theorem pairBit_fixed : ∀ a b c : Bool,
    pairBit a b c 2 4 = a ∧ pairBit a b c 2 5 = b ∧ pairBit a b c 4 5 = c := by
  decide

theorem card_V : Nat.card V = 8 := by simp [Nat.card_eq_fintype_card, V]

theorem zero_of_card_one {G : Type} [AddCommGroup G] {S : AddSubgroup G} (h : Nat.card S = 1) :
    ∀ w ∈ S, w = 0 := fun w hw => by
  have := (Nat.card_eq_one_iff_unique.mp h).1
  exact congrArg Subtype.val (Subsingleton.elim (⟨w, hw⟩ : S) ⟨0, S.zero_mem⟩)

variable {E : Type} [AddCommGroup E] {H : Label → AddSubgroup (Ambient E)}

def NormalNotProjected (H : Label → AddSubgroup (Ambient E)) (i j : Label) : Prop :=
  normal (point i j) ∉ projImage (H i ⊓ H j)

open scoped Classical in
theorem card_projImage_two (al : Aligned H) {s : Finset Label} {i j : Label} (hi : i ∈ s)
    (hj : j ∈ s) (ne : i ≠ j) :
    Nat.card ↥(projImage (s.inf H)) =
      if normal (point i j) ∈ projImage (s.inf H) then 2 else 1 := by
  set w := normal (point i j)
  set L := projImage (s.inf H)
  have cases (u : V) (hu : u ∈ L) : u = 0 ∨ u = w :=
    on_both i j ne u (projected al hu hi) (projected al hu hj)
  split
  · next hw =>
    have eq : (L : Set V) = {0, w} := by
      ext u
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨cases u, fun h => by rcases h with rfl | rfl; exact L.zero_mem; exact hw⟩
    change (L : Set V).ncard = 2
    rw [eq]
    exact Set.ncard_pair (normal_ne _).symm
  · next absent =>
    have zero (u : L) : u.val = 0 :=
      (cases _ u.property).resolve_right fun e => absent (e ▸ u.property)
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun x y => Subtype.ext ((zero x).trans (zero y).symm)⟩, inferInstance⟩

theorem mem_projImage_iff (al : Aligned H) {s : Finset Label} {i j : Label} (hi : i ∈ s)
    (hj : j ∈ s) (ne : i ≠ j) :
    normal (point i j) ∈ projImage (s.inf H) ↔
      (∀ k ∈ s, Admissible (retained H) i j k) ∧
        ¬((∀ k ∈ s, k = i ∨ k = j) ∧ NormalNotProjected H i j) := by
  classical
  obtain ⟨li, lj⟩ := on_line i j ne
  have pair_le : s.inf H ≤ H i ⊓ H j := le_inf (inf_le hi) (inf_le hj)
  constructor
  · intro u
    refine ⟨fun k hk => ?_, fun h => h.2 (AddSubgroup.map_mono pair_le u)⟩
    by_cases ki : k = i
    · exact Or.inl ki
    by_cases kj : k = j
    · exact Or.inr (Or.inl kj)
    have on_ : k ∈ line (point i j) := mem_filter.mpr ⟨mem_univ _, projected al u hk⟩
    refine Or.inr (Or.inr ⟨on_, ?_⟩)
    have sub : line (point i j) ⊆ s := by
      rw [third ne (Ne.symm ki) (Ne.symm kj) li lj on_]
      exact insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
    simp only [retained, decide_eq_true_eq]
    exact AddSubgroup.map_mono (Finset.inf_mono sub) u
  · rintro ⟨adm, nv⟩
    by_cases r : retained H (point i j) = true
    · have sub : s ⊆ line (point i j) := fun k hk => by
        rcases adm k hk with rfl | rfl | h
        · exact li
        · exact lj
        · exact h.1
      simp only [retained, decide_eq_true_eq] at r
      exact AddSubgroup.map_mono (Finset.inf_mono sub) r
    · have only : ∀ k ∈ s, k = i ∨ k = j := fun k hk => by
        rcases adm k hk with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h.2 r
      have full : normal (point i j) ∈ projImage (H i ⊓ H j) := by
        by_contra hv
        exact nv ⟨only, hv⟩
      have le : H i ⊓ H j ≤ s.inf H := Finset.le_inf fun k hk => by
        rcases only k hk with rfl | rfl
        · exact inf_le_left
        · exact inf_le_right
      exact AddSubgroup.map_mono le full

variable {K : Type} [Field K] [Fintype K] {v : Label → Triple K} {a b c : Bool}

theorem count (al : Aligned H) (allIn : ∀ i j, i ≠ j → NormalNotProjected H i j → point i j = 6)
    (r6 : retained H 6 = false) (ok : Model (retained H) v)
    (spec : ∀ x y, x ∈ line 6 → y ∈ line 6 → x < y →
      (pairBit a b c x y = true ↔ NormalNotProjected H x y))
    (s : Finset Label) : ∃ n : ℕ, Nat.card ↥(projImage (s.inf H)) = 2 ^ n ∧
      Nat.card ↥(s.inf (lifted a b c v)) = Nat.card K ^ (n + outerBit s) := by
  classical
  rcases Nat.lt_trichotomy s.card 1 with empty | one | many
  · have eq : s = ∅ := card_eq_zero.mp (by omega)
    subst eq
    have e0 : outerBit (∅ : Finset Label) = 1 := ite_eq_left fun x hx => absurd hx (notMem_empty x)
    refine ⟨3, ?_, ?_⟩
    · rw [inf_empty, projImage_top, AddSubgroup.card_top, card_V]
      rfl
    · rw [inf_empty, AddSubgroup.card_top, Nat.card_prod, Nat.card_prod, Nat.card_prod, e0]
      ring
  · obtain ⟨x, rfl⟩ := card_eq_one.mp one
    refine ⟨2, ?_, ?_⟩
    · rw [inf_singleton]
      change Nat.card ↥(projImage (H x) : Set V) = _
      rw [al x, plane_size]
      rfl
    · by_cases hl : x ∈ line 6
      · have e0 : outerBit ({x} : Finset Label) = 0 :=
          ite_eq_right fun h => h x (mem_singleton_self x) hl
        rw [card_inner_single {x} (mem_singleton_self x) hl fun y hy _ => mem_singleton.mp hy,
          inf_singleton, ok.one, e0]
      · have out : ∀ y ∈ ({x} : Finset Label), y ∉ line 6 := fun y hy =>
          (mem_singleton.mp hy) ▸ hl
        have e0 : outerBit ({x} : Finset Label) = 1 := ite_eq_left out
        rw [card_outer {x} out, inf_singleton, ok.one, e0]
        ring
  · obtain ⟨i, hi, j, hj, ij⟩ := one_lt_card.mp many
    by_cases two : ∃ x ∈ s, ∃ y ∈ s, x ∈ line 6 ∧ y ∈ line 6 ∧ x < y
    · obtain ⟨x, hx, y, hy, lx, ly, xy⟩ := two
      have ne : x ≠ y := ne_of_lt xy
      have e0 : outerBit s = 0 := ite_eq_right fun h => h x hx lx
      have p6 := point_in_line x y lx ly ne
      have mem := mem_projImage_iff al hx hy ne
      rw [card_projImage_two al hx hy ne, e0]
      by_cases only : ∀ k ∈ s, k = x ∨ k = y
      · have adm : ∀ k ∈ s, Admissible (retained H) x y k := fun k hk => by
          rcases only k hk with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        rw [card_pair ok r6 s hx hy lx ly ne only]
        by_cases hnp : NormalNotProjected H x y
        · refine ⟨0, ?_, ?_⟩
          · rw [ite_eq_right fun h => (mem.mp h).2 ⟨only, hnp⟩]
            rfl
          · rw [ite_eq_left ((spec x y lx ly xy).mpr hnp)]
            simp
        · refine ⟨1, ?_, ?_⟩
          · rw [ite_eq_left (mem.mpr ⟨adm, fun h => hnp h.2⟩)]
            rfl
          · rw [ite_eq_right fun h => hnp ((spec x y lx ly xy).mp h)]
            simp
      · push Not at only
        obtain ⟨k, hk, kx, ky⟩ := only
        have nadm : ¬ ∀ k ∈ s, Admissible (retained H) x y k := fun h => by
          rcases h k hk with h' | h' | ⟨-, h'⟩
          · exact kx h'
          · exact ky h'
          · rw [p6, r6] at h'
            exact Bool.false_ne_true h'
        have size := ok.size hx hy ne
        rw [ite_eq_right nadm] at size
        refine ⟨0, ?_, ?_⟩
        · rw [ite_eq_right fun h => nadm (mem.mp h).1]
          rfl
        · rw [card_lifted_of_zero s (zero_of_card_one size), e0]
    · have single : ∀ x ∈ s, ∀ y ∈ s, x ∈ line 6 → y ∈ line 6 → x = y :=
        fun x hx y hy lx ly => by
          rcases lt_trichotomy x y with h | h | h
          · exact absurd ⟨x, hx, y, hy, lx, ly, h⟩ two
          · exact h
          · exact absurd ⟨y, hy, x, hx, ly, lx, h⟩ two
      have notBoth : ¬((∀ k ∈ s, k = i ∨ k = j) ∧ NormalNotProjected H i j) := fun h => by
        have p6 := allIn i j ij h.2
        obtain ⟨li, lj⟩ := on_line i j ij
        rw [p6] at li lj
        exact ij (single i hi j hj li lj)
      have mem := mem_projImage_iff al hi hj ij
      rw [card_projImage_two al hi hj ij]
      have size := ok.size hi hj ij
      by_cases adm : ∀ k ∈ s, Admissible (retained H) i j k
      · rw [ite_eq_left adm] at size
        refine ⟨1, by rw [ite_eq_left (mem.mpr ⟨adm, notBoth⟩)]; rfl, ?_⟩
        by_cases out : ∀ x ∈ s, x ∉ line 6
        · rw [card_outer s out, size, show outerBit s = 1 from ite_eq_left out]
          ring
        · push Not at out
          obtain ⟨x, hx, lx⟩ := out
          rw [card_inner_single s hx lx fun y hy ly => single y hy x hx ly lx, size,
            show outerBit s = 0 from ite_eq_right fun h => h x hx lx]
          ring
      · rw [ite_eq_right adm] at size
        refine ⟨0, by rw [ite_eq_right fun h => adm (mem.mp h).1]; rfl, ?_⟩
        rw [card_lifted_of_zero s (zero_of_card_one size), zero_add]

theorem natLogb_mul (p m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    natLogb p (m * n) = natLogb p m + natLogb p n := by
  unfold natLogb
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hm).ne' (Nat.cast_pos.mpr hn).ne', add_div]

theorem logIndex_eq {I G : Type} [AddCommGroup G] (p : ℕ) (F : I → AddSubgroup G)
    (s : Finset I) : logIndex p F s =
      natLogb p (Nat.card ↥((∅ : Finset I).inf F)) - natLogb p (Nat.card ↥(s.inf F)) := by
  rw [inf_empty, AddSubgroup.card_top, logIndex, natLogb, natLogb, sub_div]

theorem logIndex_obstructed [Finite E] (exp : ∀ t : E, t + t = 0) (dc : DigitCondition H)
    {i j k : Label} (ob : Obstruction exp H i j k) (hi : i ∈ line 6) (hj : j ∈ line 6)
    (hk : k ∈ line 6) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (allIn : ∀ i j, i ≠ j → NormalNotProjected H i j → point i j = 6) (r6 : retained H 6 = false)
    (ok : Model (retained H) v)
    (spec : ∀ x y, x ∈ line 6 → y ∈ line 6 → x < y →
      (pairBit a b c x y = true ↔ NormalNotProjected H x y)) :
    logIndex 2 H = logIndex 2 ob.family + logIndex (Nat.card K) (lifted a b c v) := by
  have one_lt : 1 < Nat.card K := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have main : ∀ s : Finset Label, ∃ m : ℝ,
      natLogb 2 (Nat.card ↥(s.inf H)) = natLogb 2 (Nat.card ↥(s.inf ob.family)) + m ∧
        natLogb (Nat.card K) (Nat.card ↥(s.inf (lifted a b c v))) = m := by
    intro s
    obtain ⟨n, hn, hz⟩ := count dc.aligned allIn r6 ok spec s
    refine ⟨((n + outerBit s : ℕ) : ℝ), ?_, ?_⟩
    · rw [ob.card_decomposition dc hi hj hk ij ik jk s, hn, ← pow_add,
        natLogb_mul _ _ _ (by positivity) Nat.card_pos, natLogb_pow 2 _ (by norm_num)]
      ring
    · rw [hz, natLogb_pow _ _ one_lt]
  funext s
  obtain ⟨m0, h0, z0⟩ := main ∅
  obtain ⟨m, h1, z1⟩ := main s
  rw [Pi.add_apply, logIndex_eq 2 H s, logIndex_eq 2 ob.family s,
    logIndex_eq (Nat.card K) (lifted a b c v) s, h0, h1, z0, z1]
  ring

theorem mixed_of_digitCondition [Finite E] (exp : ∀ t : E, t + t = 0) (dc : DigitCondition H) :
    IsMixedRepresentable (logIndex 2 H) := by
  classical
  by_cases full : FullPairs H
  · exact full_mixed exp dc.aligned full
  by_cases outside : ∃ i j, i ≠ j ∧ NormalNotProjected H i j ∧ point i j ≠ 6
  · obtain ⟨i, j, ij, hnp, out⟩ := outside
    exact Or.inl (outside_representable exp dc ij hnp out)
  have allIn : ∀ i j, i ≠ j → NormalNotProjected H i j → point i j = 6 := fun i j ij hnp => by
    by_contra h
    exact outside ⟨i, j, ij, hnp, h⟩
  obtain ⟨i, j, ij, hnp⟩ : ∃ i j, i ≠ j ∧ NormalNotProjected H i j := by
    by_contra h
    apply full
    intro i j ij
    by_contra hv
    exact h ⟨i, j, ij, hv⟩
  rcases representable_or_obstruction exp dc ij hnp with rep | ⟨k, ki, kj, hk, ⟨ob⟩⟩
  · exact Or.inl rep
  have p6 := allIn i j ij hnp
  have hi : i ∈ line 6 := p6 ▸ (on_line i j ij).1
  have hj : j ∈ line 6 := p6 ▸ (on_line i j ij).2
  have hk6 : k ∈ line 6 := p6 ▸ hk
  have r6 : retained H 6 = false := by
    rw [retained]
    apply decide_eq_false
    intro h
    apply hnp
    rw [p6]
    exact AddSubgroup.map_mono (le_inf (Finset.inf_le hi) (Finset.inf_le hj)) h
  have spec : ∀ x y, x ∈ line 6 → y ∈ line 6 → x < y →
      (pairBit (decide (NormalNotProjected H 2 4)) (decide (NormalNotProjected H 2 5))
        (decide (NormalNotProjected H 4 5)) x y = true ↔ NormalNotProjected H x y) := by
    intro x y lx ly xy
    obtain ⟨f24, f25, f45⟩ := pairBit_fixed (decide (NormalNotProjected H 2 4))
      (decide (NormalNotProjected H 2 5)) (decide (NormalNotProjected H 4 5))
    rcases ordered_in_line x y lx ly xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [f24]
      exact decide_eq_true_iff
    · rw [f25]
      exact decide_eq_true_iff
    · rw [f45]
      exact decide_eq_true_iff
  have fam : ∀ t : V × ↥ob.kernel, 2 • t = 0 := fun t => by
    rw [two_nsmul]
    exact Prod.ext (twice t.1) (Subtype.ext (digits_two exp t.2.1))
  rcases models (retained H) with ⟨v, ok⟩ | ⟨v, ok⟩
  · have eq := logIndex_obstructed exp dc ob hi hj hk6 ij (Ne.symm ki) (Ne.symm kj) allIn r6 ok
      spec
    rw [Nat.card_eq_fintype_card, ZMod.card] at eq
    exact Or.inr ⟨_, _, of_exponent _ fam, Or.inl (of_exponent _ (by
      intro x; rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul])), eq⟩
  · have eq := logIndex_obstructed exp dc ob hi hj hk6 ij (Ne.symm ki) (Ne.symm kj) allIn r6 ok
      spec
    rw [Nat.card_eq_fintype_card, ZMod.card] at eq
    exact Or.inr ⟨_, _, of_exponent _ fam, Or.inr (of_exponent _ (by
      intro x; rw [← Nat.cast_smul_eq_nsmul (ZMod 7), ZMod.natCast_self, zero_smul])), eq⟩

end

end B0145.Fano
