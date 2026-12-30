module

public import B0192.LocallyIndicable.OrderedTransversal

public section

namespace B0192

variable {P : Type*} [Group P] {H : Subgroup P} {A S : Finset P} {d : P → ℕ}

theorem StrictlyOrderedTranslates.exists_bounds (h : StrictlyOrderedTranslates H A S d)
    (hs : S.Nonempty) :
    ∃ (l u : P → ℕ) (n : ℕ),
      (∀ a ∈ A, l a < n ∧ (∃ x ∈ S, d (a * x) = l a) ∧ (∃ y ∈ S, d (a * y) = u a) ∧
        ∀ x ∈ S, l a ≤ d (a * x) ∧ d (a * x) ≤ u a) ∧
      ∀ a ∈ A, ∀ b ∈ A, (l a = l b → a = b) ∧ (l a < l b → u a < u b) := by
  classical
  choose x hx hl using fun a : P => Finset.exists_min_image S (fun z => d (a * z)) hs
  choose y hy hu using fun a : P => Finset.exists_max_image S (fun z => d (a * z)) hs
  let l (a : P) := d (a * x a)
  let u (a : P) := d (a * y a)
  have he (a b) (hh : ∀ t ∈ S, d (a * t) < d (b * t)) : l a < l b ∧ u a < u b :=
    ⟨(hl a _ (hx b)).trans_lt (hh _ (hx b)), (hh _ (hy a)).trans_le (hu b _ (hy a))⟩
  refine ⟨l, u, A.sup l + 1, fun a ha => ⟨Nat.lt_succ_of_le (Finset.le_sup ha),
    ⟨x a, hx a, rfl⟩, ⟨y a, hy a, rfl⟩, fun z hz => ⟨hl a z hz, hu a z hz⟩⟩, ?_⟩
  intro a ha b hb
  by_cases hab : a = b
  · subst b
    exact ⟨fun _ => rfl, fun h => (lt_irrefl _ h).elim⟩
  rcases h.2 a ha b hb hab with hh | hh
  · exact ⟨fun h => ((he a b hh).1.ne h).elim, fun _ => (he a b hh).2⟩
  exact ⟨fun h => ((he b a hh).1.ne h.symm).elim, fun h => ((he b a hh).1.not_gt h).elim⟩

theorem StrictlyOrderedTranslates.exists_invariant (h : StrictlyOrderedTranslates H A S d) :
    ∃ f : P → ℕ, (∀ g ∈ H, ∀ z, f (g * z) = f z) ∧ ∀ a ∈ A, ∀ x ∈ S, f (a * x) = d (a * x) := by
  classical
  let M (z : P) := {i : ℕ | ∃ a ∈ A, ∃ x ∈ S, z * (a * x)⁻¹ ∈ H ∧ d (a * x) = i}
  have he (g) (hg : g ∈ H) (z) : M (g * z) = M z := by
    have hc (z : P) : g * z ∈ H ↔ z ∈ H :=
      ⟨fun h => by simpa using H.mul_mem (H.inv_mem hg) h, H.mul_mem hg⟩
    ext i
    simp only [M, Set.mem_ofPred_eq, mul_assoc g, hc]
  let r (s : Set ℕ) := if hs : s.Nonempty then hs.some else 0
  refine ⟨fun z => r (M z), fun g hg z => congrArg r (he g hg z), ?_⟩
  intro a ha x hx
  have hn : (M (a * x)).Nonempty :=
    ⟨_, a, ha, x, hx, by rw [mul_inv_cancel]; exact H.one_mem, rfl⟩
  have hm : r (M (a * x)) ∈ M (a * x) := by
    unfold r
    rw [dite_eq_left hn]
    exact hn.some_mem
  obtain ⟨b, hb, y, hy, hu, ht⟩ := hm
  exact ht.symm.trans ((h.1 a ha b hb x hx y hy).mpr hu).symm

end B0192
