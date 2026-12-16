import B0004.Fiber

namespace B0004

open Finset Statements

section Structure

variable {S : Type}

def comp {G : ℕ} (b : Base S G) : S ⊕ Fin G := Sum.map Prod.fst Prod.fst b

def RingOK {G : ℕ} (ρ : ParityRing (Base S G)) : Prop :=
  ρ.1 ≠ [] ∧ (∀ g ∈ ρ.1, ∀ m, comp (g m) = comp (g 0)) ∧ (∀ g ∈ ρ.1, Function.Injective g) ∧
    (ρ.1.map (fun g => comp (g 0))).Nodup

def SysOK (sys : System S) : Prop :=
  (∀ e ∈ sys.eqs, e.1 ≠ [] ∧ e.1.Nodup) ∧ ∀ γ ∈ sys.gates, (γ.act :: γ.rhs).Nodup

lemma master_inj {G : ℕ} (s : S) : Function.Injective (master (G := G) s) := by
  intro a b h
  simpa [master] using h

lemma gbit_inj {G : ℕ} (g : Fin G) (j : Fin 3) : Function.Injective (gbit (S := S) g j) := by
  intro a b h
  simp only [gbit, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and] at h
  exact Fin.ext (by omega)

lemma gbitW_inj {G : ℕ} (g : Fin G) : Function.Injective (fun j => gbit (S := S) g j 2) := by
  intro a b h
  simp only [gbit, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and] at h
  exact Fin.ext (by simp at h; omega)

lemma rings_ok (sys : System S) (h : SysOK sys) : ∀ ρ ∈ sys.rings, RingOK ρ := by
  rw [rings_forall]
  refine ⟨?_, fun g => ⟨fun j => ?_, ?_⟩⟩
  · intro e he
    obtain ⟨hne, hnd⟩ := h.1 e he
    refine ⟨by simpa using hne, ?_, ?_, ?_⟩
    · intro g hg m
      simp only [List.mem_map] at hg
      obtain ⟨s, _, rfl⟩ := hg
      rfl
    · intro g hg
      simp only [List.mem_map] at hg
      obtain ⟨s, _, rfl⟩ := hg
      exact master_inj s
    · rw [List.map_map]
      exact hnd.map Sum.inl_injective
  · refine ⟨by simp, ?_, ?_, ?_⟩
    · intro g' hg' m
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg'
      rcases hg' with rfl | rfl <;> rfl
    · intro g' hg'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg'
      rcases hg' with rfl | rfl
      · exact gbit_inj g j
      · exact master_inj _
    · simp [comp, gbit, master]
  · have hnd := h.2 _ (List.get_mem sys.gates g)
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro g' hg' m
      simp only [List.mem_cons, List.mem_map] at hg'
      rcases hg' with rfl | rfl | ⟨s, _, rfl⟩ <;> rfl
    · intro g' hg'
      simp only [List.mem_cons, List.mem_map] at hg'
      rcases hg' with rfl | rfl | ⟨s, _, rfl⟩
      · exact gbitW_inj g
      · exact master_inj _
      · exact master_inj _
    · simp only [List.map_cons, List.map_map]
      refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · simp [comp, gbit, master]
      · have : (sys.gates.get g).rhs.map ((fun g' : Fin 3 → Base S sys.gates.length =>
            comp (g' 0)) ∘ master) = (sys.gates.get g).rhs.map Sum.inl := rfl
        rw [this]
        have h2 := hnd.map (Sum.inl_injective (β := Fin sys.gates.length))
        simpa [comp, master] using h2

variable {G : ℕ}

lemma ringOK_len_pos {ρ : ParityRing (Base S G)} (h : RingOK ρ) : 0 < ρ.1.length :=
  List.length_pos_iff.mpr h.1

lemma rings_ne (sys : System S) (hsys : SysOK sys) :
    ∀ r : Fin sys.rings.length, 0 < (sys.rings.get r).1.length :=
  fun r => ringOK_len_pos (rings_ok sys hsys _ (List.get_mem _ r))

lemma phase_ne_next (sys : System S) (hsys : SysOK sys) (r : Fin sys.rings.length)
    (j : Fin (sys.rings.get r).len) :
    (⟨r, j⟩ : Phase sys.rings) ≠ ⟨r, (sys.rings.get r).next j⟩ := by
  intro h
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
  have hj := j.isLt
  have hq := rings_ne sys hsys r
  have hv := congrArg Fin.val h
  simp only [ParityRing.next] at hv
  have hlen : (sys.rings.get r).len = 3 * (sys.rings.get r).1.length := rfl
  by_cases hl : (j : ℕ) + 1 < (sys.rings.get r).len
  · rw [Nat.mod_eq_of_lt hl] at hv
    omega
  · have : (j : ℕ) + 1 = (sys.rings.get r).len := by omega
    rw [this, Nat.mod_self] at hv
    omega

lemma pos_get (ρ : ParityRing (Base S G)) (i : Fin ρ.len) :
    ∃ (i0 : Fin ρ.1.length) (m : Fin 3),
      (i : ℕ) = i0 + ρ.1.length * m ∧ ρ.pos i = ρ.1.get i0 m := by
  have hi : (i : ℕ) < 3 * ρ.1.length := i.isLt
  have hq : 0 < ρ.1.length := by omega
  refine ⟨⟨i % ρ.1.length, Nat.mod_lt _ hq⟩, ⟨i / ρ.1.length, Nat.div_lt_of_lt_mul (by omega)⟩,
    ?_, ?_⟩
  · simp only
    have := Nat.mod_add_div (i : ℕ) ρ.1.length
    omega
  · apply pos_val
    simp only
    have := Nat.mod_add_div (i : ℕ) ρ.1.length
    omega

lemma comp_get {ρ : ParityRing (Base S G)} (h : RingOK ρ) {i0 i1 : Fin ρ.1.length} {m1 m2 : Fin 3}
    (hc : comp (ρ.1.get i0 m1) = comp (ρ.1.get i1 m2)) : i0 = i1 := by
  have e0 := h.2.1 _ (List.get_mem _ i0) m1
  have e1 := h.2.1 _ (List.get_mem _ i1) m2
  rw [e0, e1] at hc
  have hnd := h.2.2.2
  have hl : (ρ.1.map (fun g => comp (g 0))).length = ρ.1.length := List.length_map _
  have key := (List.Nodup.getElem_inj_iff hnd (i := i0.val) (j := i1.val)
    (hi := by rw [hl]; exact i0.isLt) (hj := by rw [hl]; exact i1.isLt)).mp
    (by simpa [List.get_eq_getElem] using hc)
  exact Fin.ext key

lemma pos_inj {ρ : ParityRing (Base S G)} (h : RingOK ρ) {i i' : Fin ρ.len}
    (he : ρ.pos i = ρ.pos i') : i = i' := by
  obtain ⟨i0, m, hi, hp⟩ := pos_get ρ i
  obtain ⟨i1, m', hi', hp'⟩ := pos_get ρ i'
  rw [hp, hp'] at he
  have h01 : i0 = i1 := comp_get h (congrArg comp he)
  subst h01
  have hm : m = m' := h.2.2.1 _ (List.get_mem _ i0) he
  subst hm
  exact Fin.ext (by omega)

lemma cut_exists {q j k : ℕ} (hq : 0 < q) (hjk : j < k) (hk : k < 3 * q) :
    ∃ i0 < q, ∃ m1 < 3, ∃ m2 < 3, (j ≤ i0 + q * m1 ∧ i0 + q * m1 < k) ∧
      ¬(j ≤ i0 + q * m2 ∧ i0 + q * m2 < k) := by
  by_cases h1 : q ≤ j
  · have hm := Nat.mod_lt j hq
    have hd := Nat.mod_add_div j q
    have h3 : j / q < 3 := Nat.div_lt_of_lt_mul (by omega)
    refine ⟨j % q, hm, j / q, h3, 0, by omega, ⟨by omega, by omega⟩, by omega⟩
  · by_cases h2 : k ≤ j + 2 * q
    · exact ⟨j, by omega, 0, by omega, 2, by omega, ⟨by omega, by omega⟩, by omega⟩
    · exact ⟨k - 2 * q, by omega, 1, by omega, 2, by omega, ⟨by omega, by omega⟩, by omega⟩

end Structure

end B0004
