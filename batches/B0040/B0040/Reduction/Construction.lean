module

public import B0040.CubeSystem.Solutions
public import B0040.Basic.LinSys
public import B0040.Statements.Reduce

@[expose] public section

namespace B0040

open scoped commutatorElement

variable {p : ℕ} {P : FinPres} {w : Word P.n}

theorem eta_ne_zero [Fact p.Prime] (h3 : 3 ≤ p) : eta p ≠ 0 := by
  intro h
  have h' := eta_val h3
  rw [h, ZMod.val_zero] at h'
  omega

theorem Tri.ao_ne_ab (t : Tri p) : t.ao ≠ t.ab := fun h =>
  t.2.2.2 (congrArg (fun e : Arr p => e.1.2) h).symm

theorem Tri.od_ne_bd (t : Tri p) : t.od ≠ t.bd := fun h =>
  t.2.2.2 (congrArg (fun e : Arr p => e.1.1) h).symm

theorem CubeRow.normal [Fact p.Prime] (h3 : 3 ≤ p) (r : CubeRow p) :
    (r.row.map Prod.fst).Nodup ∧ ∀ x ∈ r.row, x.2 ≠ 0 := by
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have h2 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  cases r with
  | cm e =>
    refine ⟨?_, ?_⟩
    · simp [CubeRow.row, e.2.1]
    · simp [CubeRow.row, h1, h2]
  | rr t =>
    refine ⟨?_, ?_⟩
    · simp [CubeRow.row, Tri.ao_ne_ab t]
    · simp [CubeRow.row, h1, h2]
  | ss t =>
    refine ⟨?_, ?_⟩
    · simp [CubeRow.row, Tri.od_ne_bd t]
    · simp [CubeRow.row, h1, h2]
  | tt t =>
    refine ⟨?_, ?_⟩
    · simp [CubeRow.row]
    · simp [CubeRow.row, h1, h2]
  | bk f i k =>
    refine ⟨?_, ?_⟩
    · rw [CubeRow.row, List.map_append, List.map_map]
      refine List.Nodup.append ?_ (List.nodup_singleton _) ?_
      · exact (nodup_arrList.filter _).map fun e e' h => CubeVar.arr.inj h
      · simp
    · intro x hx
      rw [CubeRow.row, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        have := (List.mem_filter.mp he).2
        simp only [decide_eq_true_eq] at this
        exact this.2
      · rw [List.mem_singleton] at hx
        rw [hx]
        exact h2
  | cb f i =>
    refine ⟨?_, ?_⟩
    · rw [CubeRow.row, List.map_append, List.map_map]
      refine List.Nodup.append ?_ (List.nodup_singleton _) ?_
      · exact (List.nodup_finRange p).map fun k k' h => (CubeVar.bk.inj h).2.2
      · simp
    · intro x hx
      rw [CubeRow.row, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
        exact h1
      · rw [List.mem_singleton] at hx
        rw [hx]
        exact h2
  | fm f =>
    refine ⟨?_, ?_⟩
    · rw [CubeRow.row, List.map_append, List.map_map]
      refine List.Nodup.append ?_ (List.nodup_singleton _) ?_
      · exact (List.nodup_finRange p).map fun i i' h => (CubeVar.cb.inj h).2
      · simp
    · intro x hx
      rw [CubeRow.row, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
        exact h1
      · rw [List.mem_singleton] at hx
        rw [hx]
        exact h2
  | z =>
    refine ⟨?_, ?_⟩
    · simp [CubeRow.row]
    · simp [CubeRow.row, h2, eta_ne_zero h3]

def IsPathArr (e : Arr p) : Prop := e.1.1 = o p e.1.1.card ∧ e.1.2 = o p e.1.2.card

theorem pathArr_isPath (j : Fin p) : IsPathArr (pathArr p j) := by
  refine ⟨?_, ?_⟩
  · show o p j = o p (o p j).card
    rw [card_o j.isLt.le]
  · show o p (j + 1) = o p (o p (j + 1)).card
    rw [card_o (Nat.succ_le_of_lt j.isLt)]

theorem eq_pathArr {e : Arr p} (h : IsPathArr e) (hlt : e.1.1.card < p) :
    e = pathArr p ⟨e.1.1.card, hlt⟩ := by
  refine Subtype.ext (Prod.ext h.1 ?_)
  show e.1.2 = o p (e.1.1.card + 1)
  rw [h.2, e.2]

namespace Inst

theorem θ_path (ι : Inst P w) (j : Fin p) : ι.θ p (.arr (pathArr p j)) = ι.letters p j := by
  have hc : (o p j).card = j := card_o j.isLt.le
  have h := pathArr_isPath (p := p) j
  unfold IsPathArr at h
  simp only [θ]
  rw [ite_eq_left h]
  congr 1
  exact Fin.ext hc

theorem θ_cases (ι : Inst P w) (v : CubeVar p) :
    (∃ j, v = .arr (pathArr p j) ∧ ι.θ p v = ι.letters p j) ∨ ι.θ p v = .copy ι v := by
  cases v with
  | arr e =>
    by_cases hpe : IsPathArr e
    · have hlt : e.1.1.card < p := by
        have := card_le_p e.1.2
        have := e.2
        omega
      refine Or.inl ⟨⟨e.1.1.card, hlt⟩, congrArg CubeVar.arr (eq_pathArr hpe hlt), ?_⟩
      have h := hpe
      unfold IsPathArr at h
      simp only [θ]
      rw [ite_eq_left h]
    · right
      simp only [θ]
      exact ite_eq_right hpe
  | cm e => exact Or.inr rfl
  | rr t => exact Or.inr rfl
  | ss t => exact Or.inr rfl
  | tt t => exact Or.inr rfl
  | bk f i k => exact Or.inr rfl
  | cb f i => exact Or.inr rfl
  | fm f => exact Or.inr rfl
  | z => exact Or.inr rfl

theorem θ_z (ι : Inst P w) : ι.θ p .z = .copy ι .z := rfl

theorem letters_ne_copy (ι : Inst P w) (j : Fin p) (ι' : Inst P w) (v : CubeVar p) :
    ι.letters p j ≠ .copy ι' v := by
  cases ι with
  | chain c =>
    cases c with
    | left l k =>
      simp only [letters, CInst.letters, CInst.side]
      split_ifs <;> simp
    | right d k =>
      simp only [letters, CInst.letters, CInst.side]
      split_ifs <;> simp
  | endpt β =>
    simp only [letters]
    split_ifs <;> simp

theorem letters_injective (ι : Inst P w) : Function.Injective (ι.letters p) := by
  intro t t' h
  have ht := t.isLt
  have ht' := t'.isLt
  apply Fin.ext
  cases ι with
  | chain c =>
    cases c with
    | left l k =>
      simp only [letters, CInst.letters, CInst.side] at h
      by_cases h1 : t.val < p - 1 <;> by_cases h2 : t'.val < p - 1 <;> simp [h1, h2] at h <;>
        omega
    | right d k =>
      simp only [letters, CInst.letters, CInst.side] at h
      by_cases h1 : t.val = 0 <;> by_cases h2 : t'.val = 0 <;> simp [h1, h2] at h <;> omega
  | endpt β =>
    simp only [letters] at h
    by_cases h1 : t.val = 1 <;> by_cases h2 : t'.val = 1
    · omega
    · simp [h1, h2] at h
    · simp [h1, h2] at h
    · by_cases h3 : t.val = 0 <;> by_cases h4 : t'.val = 0 <;> simp [h1, h2, h3, h4] at h <;>
        omega

theorem θ_injective (ι : Inst P w) : Function.Injective (ι.θ p) := by
  intro v v' h
  rcases θ_cases ι v with ⟨j, rfl, hj⟩ | hv <;> rcases θ_cases ι v' with ⟨j', rfl, hj'⟩ | hv'
  · rw [hj, hj'] at h
    rw [letters_injective ι h]
  · rw [hj, hv'] at h
    exact absurd h (letters_ne_copy ι j ι v')
  · rw [hv, hj'] at h
    exact absurd h.symm (letters_ne_copy ι j' ι v)
  · rw [hv, hv'] at h
    exact (GVar.copy.inj h).2

end Inst

theorem CInst.sgn_cases (ι : CInst P w) : ι.sgn = 1 ∨ ι.sgn = -1 := by
  have hs : ι.sign = 1 ∨ ι.sign = -1 := by
    unfold CInst.sign
    split <;> simp
  cases ι with
  | left l k => simpa [CInst.sgn, CInst.side] using hs
  | right d k =>
    simp only [CInst.sgn, CInst.side]
    rcases hs with h | h <;> simp [h]

theorem GRow.normal [Fact p.Prime] (h3 : 3 ≤ p) (r : GRow p P w) :
    (r.row.map Prod.fst).Nodup ∧ ∀ x ∈ r.row, x.2 ≠ 0 := by
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have h2 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  cases r with
  | lc xx =>
    refine ⟨?_, ?_⟩
    · simp [GRow.row, xx.2]
    · simp [GRow.row, h1, h2]
  | rel r =>
    refine ⟨?_, ?_⟩
    · have hne : r.1 ≠ P.nilPref w := fun h => r.2.2 (congrArg Subtype.val h)
      simp [GRow.row, hne]
    · simp [GRow.row, h1, h2]
  | fx ι i =>
    refine ⟨?_, ?_⟩
    · simp [GRow.row]
    · simp [GRow.row, h1, h2]
  | lr c c' =>
    refine ⟨?_, ?_⟩
    · simp [GRow.row]
    · simp [GRow.row, h1, h2]
  | cube ι t =>
    obtain ⟨hn, hz⟩ := CubeRow.normal h3 t
    refine ⟨?_, ?_⟩
    · rw [GRow.row, List.map_map]
      have e : (Prod.fst ∘ fun x : CubeVar p × ZMod p => (ι.θ p x.1, x.2)) = ι.θ p ∘ Prod.fst := rfl
      rw [e, ← List.map_map]
      exact hn.map (Inst.θ_injective ι)
    · intro x hx
      rw [GRow.row] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hz y hy
  | link ι =>
    cases ι with
    | chain c =>
      refine ⟨?_, ?_⟩
      · simp [GRow.row]
      · have hs : ((c.sgn : ℤ) : ZMod p) ≠ 0 := by
          rcases CInst.sgn_cases c with h | h <;> rw [h] <;> simp [h1]
        simp [GRow.row, h1, hs]
    | endpt β =>
      refine ⟨?_, ?_⟩
      · simp [GRow.row]
      · simp [GRow.row, h1, h2]
  | final =>
    refine ⟨?_, ?_⟩
    · simp [GRow.row]
    · simp [GRow.row, h1, h2]

theorem reduce_row [Fact p.Prime] (h3 : 3 ≤ p) (r : GRow p P w) :
    (reduce p P w).row r = r.row :=
  ofRaw_row (GRow.normal h3 r).1 (GRow.normal h3 r).2

theorem reduce_rhs (r : GRow p P w) : (reduce p P w).rhs r = r.rhs := rfl

section Sol

variable {H : Type*} [Group H] {X : GVar p P w → H} {j : H}

theorem sol_comm [Fact p.Prime] (h3 : 3 ≤ p) (h : (reduce p P w).IsSol X j) (r : GRow p P w) :
    ∀ x ∈ r.row, ∀ y ∈ r.row, Commute (X x.1) (X y.1) := by
  intro x hx y hy
  rw [← reduce_row h3 r] at hx hy
  exact h.comm_row r x hx y hy

theorem sol_prod [Fact p.Prime] (h3 : 3 ≤ p) (h : (reduce p P w).IsSol X j) (r : GRow p P w) :
    (r.row.map fun x => X x.1 ^ x.2.val).prod = j ^ r.rhs.val := by
  have e : (((reduce p P w).row r).map fun x => X x.1 ^ x.2.val).prod =
      j ^ ((reduce p P w).rhs r).val := h.prod_row r
  rw [reduce_row h3 r, reduce_rhs] at e
  exact e

theorem sol_cube [Fact p.Prime] (h3 : 3 ≤ p) (h : (reduce p P w).IsSol X j)
    (ι : Inst P w) :
    X (ι.θ p .z) = rnest ((List.finRange p).map fun t => X (ι.letters p t)) ∧
    ∀ (l : List H) (a : H), (List.finRange p).map (fun t => X (ι.letters p t)) = l ++ [a] →
      X (ι.θ p .z) = ⁅rnest l, a⁆ := by
  have hcomm : ∀ r : CubeRow p, ∀ x ∈ r.row, ∀ y ∈ r.row,
      Commute ((X ∘ ι.θ p) x.1) ((X ∘ ι.θ p) y.1) := by
    intro r x hx y hy
    exact sol_comm h3 h (.cube ι r) (ι.θ p x.1, x.2) (List.mem_map_of_mem hx)
      (ι.θ p y.1, y.2) (List.mem_map_of_mem hy)
  have hprod : ∀ r : CubeRow p, (r.row.map fun x => (X ∘ ι.θ p) x.1 ^ x.2.val).prod = 1 := by
    intro r
    have e : (((GRow.cube ι r).row).map fun x => X x.1 ^ x.2.val).prod = j ^ (0 : ZMod p).val :=
      sol_prod h3 h (.cube ι r)
    rw [ZMod.val_zero, pow_zero] at e
    simp only [GRow.row, List.map_map] at e
    exact e
  have hpath : (List.finRange p).map (fun t => (X ∘ ι.θ p) (.arr (pathArr p t))) =
      (List.finRange p).map fun t => X (ι.letters p t) :=
    List.map_congr_left fun t _ => by rw [Function.comp_apply, Inst.θ_path]
  obtain ⟨hA, hB⟩ := z_eq_rnest_path h3 (X ∘ ι.θ p) (fun v => h.pow_X _) hcomm hprod
  rw [hpath] at hA hB
  exact ⟨hA, hB⟩

end Sol

end B0040
