module

public import B0192.Sylvester.Linearization

@[expose] public section

namespace B0192

open Matrix

variable {R : Type*} [Ring R]

theorem isSylvesterDomain_of_generators [Nontrivial R] (S : Set R) (h₀ : 0 ∈ S) (h₁ : 1 ∈ S)
    (hneg : ∀ a ∈ S, -a ∈ S) (hg : Subring.closure S = ⊤)
    (h : ∀ {P : Prop}, (P → SplitRankCondition R) →
      ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
        (A : Matrix α β R), (∀ i j, A i j ∈ S) → NullityBound P A) :
    IsSylvesterDomain R := by
  let L : ℕ → Set R := Nat.rec S fun _ U => sumProduct U
  have he (n : ℕ) : L (n+1) = sumProduct (L n) := rfl
  have hzo (n : ℕ) : 0 ∈ L n ∧ 1 ∈ L n := by
    induction n with
    | zero => exact ⟨h₀, h₁⟩
    | succ n ih =>
      have hm := mem_sumProduct ih.1 ih.2
      exact ⟨hm ih.1, hm ih.2⟩
  have hn (n : ℕ) : ∀ a ∈ L n, -a ∈ L n := by
    induction n with
    | zero => exact hneg
    | succ n ih => exact neg_mem_sumProduct ih
  have hm : Monotone L := monotone_nat_of_le_succ fun n =>
    mem_sumProduct (hzo n).1 (hzo n).2
  have hall (x : R) : ∃ n, x ∈ L n := by
    have hx : x ∈ Subring.closure S := by rw [hg]; exact Subring.mem_top _
    induction hx using Subring.closure_induction with
    | mem a ha => exact ⟨0, ha⟩
    | zero => exact ⟨0, h₀⟩
    | one => exact ⟨0, h₁⟩
    | neg x _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n, hn n x h⟩
    | add x y _ _ ih jh =>
      obtain ⟨m, hx⟩ := ih
      obtain ⟨n, hy⟩ := jh
      have ho := (hzo (max m n)).2
      exact ⟨max m n + 1, x, hm (le_max_left m n) hx, 1, ho, y,
        hm (le_max_right m n) hy, 1, ho, by simp⟩
    | mul x y _ _ ih jh =>
      obtain ⟨m, hx⟩ := ih
      obtain ⟨n, hy⟩ := jh
      have hz := (hzo (max m n)).1
      exact ⟨max m n + 1, x, hm (le_max_left m n) hx, y, hm (le_max_right m n) hy,
        0, hz, 0, hz, by simp⟩
  have hh {P : Prop} (hp : P → SplitRankCondition R)
      {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (A : Matrix α β R) : NullityBound P A := by
    choose n ha using fun t : α × β => hall (A t.1 t.2)
    apply nullityBound_of_filtration hp L (fun k => (hzo k).1) (fun k => (hzo k).2)
      hn (fun k => (he k).le) (fun A => h hp A) (Finset.univ.sup n)
    exact fun i j => hm (Finset.le_sup (f := n) (Finset.mem_univ (i, j))) (ha (i, j))
  have hs : SplitRankCondition R := by
    classical
    intro α β _ _ _ A
    exact (hh (P := False) False.elim A).1
  refine ⟨inferInstance, fun m n p A B hab => ?_⟩
  simpa using ((hh (P := True) (fun _ => hs) A).2 trivial p B hab).1

end B0192
