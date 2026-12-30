module

public import B0193.Algebra.QuotientLimit

public section

namespace B0193

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

theorem quotient_restriction_eq (Z : AddSubgroup M) (f : M →+ N) (x y : M) :
    (QuotientAddGroup.mk (f x) : N ⧸ Z.map f) = QuotientAddGroup.mk (f y) ↔
      x - y ∈ f.ker ⊔ Z := by
  rw [QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
  constructor
  · rintro ⟨z, hz, he⟩
    exact AddSubgroup.mem_sup.mpr ⟨x - y - z,
      by rw [AddMonoidHom.mem_ker, map_sub, he, sub_self], z, hz, sub_add_cancel _ _⟩
  · intro h
    obtain ⟨a, ha, b, hb, he⟩ := AddSubgroup.mem_sup.mp h
    exact ⟨b, hb, by rw [← he, map_add, AddMonoidHom.mem_ker.mp ha, zero_add]⟩

theorem quotient_restriction_limit [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M]
    (A : ℕ → Type) [∀ n, AddCommGroup (A n)] (f : ∀ n, M →+ A n)
    (hd : Antitone (fun n => (f n).ker))
    (hc : ∀ n, IsClosed ((f n).ker : Set M))
    (ho : ∀ U : AddSubgroup M, IsOpen (U : Set M) → ∃ n, (f n).ker ≤ U)
    (Z : AddSubgroup M) (hz : IsClosed (Z : Set M)) :
    let B := fun n => A n ⧸ Z.map (f n)
    let q := fun n y => (QuotientAddGroup.mk (f n y) : B n)
    ∀ x : (n : ℕ) → B n, (∀ n, ∃ y, q n y = x n ∧ q (n + 1) y = x (n + 1)) →
      ∃! a : M ⧸ Z, ∃ y : M, QuotientAddGroup.mk y = a ∧ ∀ n, q n y = x n := by
  intro B q x hx
  choose z hz₁ hz₂ using hx
  have he (n : ℕ) (y : M) : q n y = x n ↔ y - z n ∈ (f n).ker ⊔ Z := by
    rw [← hz₁ n]
    exact quotient_restriction_eq Z (f n) y (z n)
  have hs (n : ℕ) : z (n + 1) - z n ∈ (f n).ker ⊔ Z := by
    apply (show (f (n + 1)).ker ⊔ Z ≤ (f n).ker ⊔ Z from
      sup_le_sup_right (hd (Nat.le_succ n)) _)
    exact (quotient_restriction_eq Z (f (n + 1)) _ _).mp
      ((hz₁ (n + 1)).trans (hz₂ n).symm)
  simp only [he]
  exact quotient_limit M (fun n => (f n).ker) hd hc ho Z hz z hs

end B0193
