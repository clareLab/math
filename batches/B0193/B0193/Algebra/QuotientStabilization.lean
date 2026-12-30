module

public import B0193.Algebra.QuotientRestriction

public section

namespace B0193

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

theorem quotient_restriction_equiv (Z : AddSubgroup M) (f : M →+ N)
    (sf : Function.Surjective f) (h : f.ker ≤ Z) :
    ∃ e : (M ⧸ Z) ≃+ (N ⧸ Z.map f), ∀ y, e (QuotientAddGroup.mk y) =
      QuotientAddGroup.mk (f y) := by
  let u := QuotientAddGroup.map Z (Z.map f) f (fun _ hx => ⟨_, hx, rfl⟩)
  have su : Function.Surjective u := by
    intro x
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := sf a
    exact ⟨QuotientAddGroup.mk b, rfl⟩
  have iu : Function.Injective u := by
    intro x y he
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact QuotientAddGroup.eq_iff_sub_mem.mpr
      ((show f.ker ⊔ Z ≤ Z from sup_le h le_rfl) ((quotient_restriction_eq Z f a b).mp he))
  exact ⟨AddEquiv.ofBijective u ⟨iu, su⟩, fun _ => rfl⟩

theorem equal_order_restriction {P : Type} [AddCommGroup P] (Z : AddSubgroup M)
    (f : M →+ N) (g : M →+ P) (sf : Function.Surjective f) (sg : Function.Surjective g)
    (h : g.ker ≤ f.ker) [Finite (P ⧸ Z.map g)]
    (hc : Nat.card (N ⧸ Z.map f) = Nat.card (P ⧸ Z.map g)) :
    f.ker ≤ g.ker ⊔ Z := by
  let u := fun a => (QuotientAddGroup.mk (f a) : N ⧸ Z.map f)
  let v := fun a => (QuotientAddGroup.mk (g a) : P ⧸ Z.map g)
  have sv : Function.Surjective v := QuotientAddGroup.mk_surjective.comp sg
  let t := u ∘ Function.surjInv sv
  have ht (a : M) : t (v a) = u a := by
    apply (quotient_restriction_eq Z f _ _).mpr
    apply (show g.ker ⊔ Z ≤ f.ker ⊔ Z from sup_le_sup_right h Z)
    exact (quotient_restriction_eq Z g _ _).mp (Function.surjInv_eq sv (v a))
  have st : Function.Surjective t := by
    intro z
    obtain ⟨a, rfl⟩ := (show Function.Surjective u from QuotientAddGroup.mk_surjective.comp sf) z
    exact ⟨v a, ht a⟩
  have it := ((Nat.bijective_iff_surjective_and_card t).mpr ⟨st, hc.symm⟩).1
  intro a ha
  have he : v a = v 0 := by
    apply it
    rw [ht, ht]
    unfold u
    rw [AddMonoidHom.mem_ker.mp ha, map_zero]
  simpa only [sub_zero] using (quotient_restriction_eq Z g a 0).mp he

theorem quotient_stabilization [TopologicalSpace M] [IsTopologicalAddGroup M]
    (A : ℕ → Type) [∀ n, AddCommGroup (A n)] (f : ∀ n, M →+ A n)
    (sf : ∀ n, Function.Surjective (f n)) (hd : Antitone (fun n => (f n).ker))
    (ho : ∀ U : AddSubgroup M, IsOpen (U : Set M) → ∃ n, (f n).ker ≤ U)
    (Z : AddSubgroup M) (hz : IsClosed (Z : Set M))
    (hs : ∀ n, (f n).ker ≤ (f (n + 1)).ker ⊔ Z → (f n).ker ≤ Z) :
    let B := fun n => A n ⧸ Z.map (f n)
    let E := fun n => Finite (B n) ∧ Finite (B (n + 1)) ∧ Nat.card (B n) = Nat.card (B (n + 1))
    (Finite (M ⧸ Z) ↔ ∃ n, E n) ∧ ∀ n, E n → ∀ m ≥ n,
      ∃ e : (M ⧸ Z) ≃+ B m, ∀ y, e (QuotientAddGroup.mk y) = QuotientAddGroup.mk (f m y) := by
  intro B E
  have h (n : ℕ) (hn : E n) : (f n).ker ≤ Z := by
    have : Finite (B (n + 1)) := hn.2.1
    exact hs n (equal_order_restriction Z _ _ (sf n) (sf (n + 1)) (hd (Nat.le_succ n)) hn.2.2)
  refine ⟨⟨?_, ?_⟩, fun n hn m hm =>
    quotient_restriction_equiv Z _ (sf m) ((hd hm).trans (h n hn))⟩
  · intro hm
    have : Z.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
    obtain ⟨n, hn⟩ := ho Z (Z.isOpen_of_isClosed_of_finiteIndex hz)
    obtain ⟨a, _⟩ := quotient_restriction_equiv Z _ (sf n) hn
    obtain ⟨b, _⟩ := quotient_restriction_equiv Z _ (sf (n + 1))
      ((hd (Nat.le_succ n)).trans hn)
    exact ⟨n, Finite.of_equiv _ a.toEquiv, Finite.of_equiv _ b.toEquiv,
      Nat.card_congr (a.symm.trans b).toEquiv⟩
  · rintro ⟨n, hn⟩
    have : Finite (B n) := hn.1
    obtain ⟨a, _⟩ := quotient_restriction_equiv Z _ (sf n) (h n hn)
    exact Finite.of_equiv _ a.symm.toEquiv

end B0193
