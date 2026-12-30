module

public import B0192.Sylvester.Inverse

public section

namespace B0192

open Matrix

variable {R : Type*} [Ring R]

theorem isSylvesterDomain_of_divisionClosure (S : Set R) (hz : 0 ∈ S) (ho : 1 ∈ S)
    (hn : ∀ a ∈ S, -a ∈ S)
    (hgen : ∀ V : Subring R, S ⊆ V →
      (∀ a ∈ V, ∀ b : R, a * b = 1 → b * a = 1 → b ∈ V) → V = ⊤)
    (h : ∀ {P : Prop}, (P → SplitRankCondition R) →
      ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
        (A : Matrix α β R), (∀ i j, A i j ∈ S) → NullityBound P A) :
    IsSylvesterDomain R := by
  let L : ℕ → Set R := Nat.rec S fun _ U => sumProduct (withInverses U)
  have he (n) : L (n+1) = sumProduct (withInverses (L n)) := rfl
  have hh (n : ℕ) : 0 ∈ L n ∧ 1 ∈ L n ∧ ∀ a ∈ L n, -a ∈ L n := by
    induction n with
    | zero => exact ⟨hz, ho, hn⟩
    | succ n ih =>
      have hz' : 0 ∈ withInverses (L n) := Or.inl ih.1
      have ho' : 1 ∈ withInverses (L n) := Or.inl ih.2.1
      rw [he]
      exact ⟨mem_sumProduct hz' ho' hz', mem_sumProduct hz' ho' ho',
        neg_mem_sumProduct (neg_mem_withInverses ih.2.2)⟩
  have hl (n : ℕ) : withInverses (L n) ⊆ L (n + 1) :=
    mem_sumProduct (Or.inl (hh n).1) (Or.inl (hh n).2.1)
  have hm : Monotone L := monotone_nat_of_le_succ fun n _ h => hl n (Or.inl h)
  let V : Subring R :=
    { carrier := {x | ∃ n, x ∈ L n}
      zero_mem' := ⟨0, hz⟩
      one_mem' := ⟨0, ho⟩
      neg_mem' := by
        rintro a ⟨n, ha⟩
        exact ⟨n, (hh n).2.2 _ ha⟩
      add_mem' := by
        rintro a b ⟨m, ha⟩ ⟨n, hb⟩
        have h1 := (hh (max m n)).2.1
        exact ⟨max m n + 1, a, Or.inl (hm (le_max_left m n) ha), 1, Or.inl h1, b,
          Or.inl (hm (le_max_right m n) hb), 1, Or.inl h1, by simp⟩
      mul_mem' := by
        rintro a b ⟨m, ha⟩ ⟨n, hb⟩
        have h0 := (hh (max m n)).1
        exact ⟨max m n + 1, a, Or.inl (hm (le_max_left m n) ha), b,
          Or.inl (hm (le_max_right m n) hb), 0, Or.inl h0, 0, Or.inl h0, by simp⟩ }
  have hv : V = ⊤ := by
    refine hgen V (fun _ hx => ⟨0, hx⟩) ?_
    rintro a ⟨n, ha⟩ b hab hba
    exact ⟨n+1, hl n (Or.inr ⟨a, ha, hab, hba⟩)⟩
  have hall (x : R) : ∃ n, x ∈ L n := show x ∈ V by rw [hv]; exact Subring.mem_top _
  have hL {P : Prop} (hp : P → SplitRankCondition R) (n : ℕ)
      {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (A : Matrix α β R) (ha : ∀ i j, A i j ∈ L n) : NullityBound P A := by
    induction n generalizing α β with
    | zero => exact h hp A ha
    | succ n ih =>
      rw [he] at ha
      obtain ⟨h0, h1, hneg⟩ := hh n
      obtain ⟨B, C, rfl, hb, hc⟩ := exists_mul_of_sumProduct (Or.inl h0) A ha
      apply NullityBound.of_product hp B C
      apply nullityBound_of_withInverses hp h0 h1 hneg (fun A => ih A)
      rintro (i | i) (j | j)
      · exact Or.inl h0
      · exact hb _ _
      · exact neg_mem_withInverses hneg _ (hc _ _)
      · change (1 : Matrix _ _ R) i j ∈ withInverses (L n)
        rw [Matrix.one_apply]
        split <;> exact Or.inl (by assumption)
  have : Nontrivial R := by
    by_contra! hR
    have h' := (h (P := False) False.elim (0 : Matrix Unit Empty R) (fun _ _ => hz)).1
      0 0 (Matrix.zero_mul _) 0 (Subsingleton.elim _ _)
    rw [Fintype.card_unit, Fintype.card_empty] at h'
    omega
  apply isSylvesterDomain_of_generators Set.univ (Set.mem_univ _) (Set.mem_univ _)
    (fun _ _ => Set.mem_univ _) (eq_top_iff.mpr fun _ _ => Subring.subset_closure (Set.mem_univ _))
  intro P hp α β _ _ _ _ A _
  choose n ha using fun t : α × β => hall (A t.1 t.2)
  exact hL hp (Finset.univ.sup n) A fun i j =>
    hm (Finset.le_sup (f := n) (Finset.mem_univ (i, j))) (ha (i, j))

end B0192
