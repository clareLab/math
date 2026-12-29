module

public import B0190.Groups.PermutationRank
public import B0190.Pictures.Colouring

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_pair_of_subsets (p : Equiv.Perm V) (b : Bool)
    (hp : b = false → p = 1)
    (hm : b = true → 2 * (Finset.univ.filter fun x => p x = x).card ≤ Fintype.card V)
    (m : ℕ) (hn : 6 * m ≤ Fintype.card V) :
    ∃ B : Bool → Finset V, (∀ i, (B i).card = m) ∧
      (∀ x ∈ B false, x ∉ B true) ∧ ∀ x, p x ∈ B b ↔ x ∈ B false := by
  cases b
  · have h : m ≤ (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
    obtain ⟨S, _, hs⟩ := Finset.exists_subset_card_eq h
    have hc : m ≤ Sᶜ.card := by rw [Finset.card_compl, hs]; omega
    obtain ⟨T, ht, he⟩ := Finset.exists_subset_card_eq hc
    exact ⟨fun i => if i then T else S, by rintro (_ | _) <;> assumption,
      fun x hx hx' => Finset.mem_compl.mp (ht hx') hx, by simp [hp rfl]⟩
  · obtain ⟨S, hs, hc⟩ := exists_disjoint_image p
    have h := hm rfl
    obtain ⟨T, ht, he⟩ := Finset.exists_subset_card_eq (show m ≤ S.card by omega)
    refine ⟨fun i => if i then T.image p else T, ?_, ?_, ?_⟩
    · rintro (_ | _) <;> simp [Finset.card_image_of_injective _ p.injective, he]
    · intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
      exact hs _ (ht hy) (ht hx)
    · intro x
      change p x ∈ T.image p ↔ x ∈ T
      simp

theorem exists_block_size {k d n m : ℕ} (hk : k = 6 * d) (hn : 0 < n)
    (hd : k ^ n ∣ m) : ∃ t, 6 * t ≤ m ∧ t * k ^ n = d * m := by
  obtain ⟨l, rfl⟩ := hd
  refine ⟨d * l, ?_, by ring⟩
  rw [← mul_assoc, ← hk]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)

variable {I : Type*}

def fibre (i : I) (S : Finset V) : Set (I × V) := {x | x.1 = i ∧ x.2 ∈ S}

omit [Fintype V] [DecidableEq V] in
theorem fibre_card (i : I) (S : Finset V) : Nat.card (fibre i S) = S.card := by
  let e : fibre i S ≃ S := {
    toFun := fun x => ⟨x.val.2, x.property.2⟩
    invFun := fun x => ⟨(i, x.val), rfl, x.property⟩
    left_inv := fun x => Subtype.ext (Prod.ext x.property.1.symm rfl)
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

omit [Fintype V] [DecidableEq V] in
theorem fibre_disjoint (B : I → Bool → Finset V) (h : ∀ i x, x ∈ B i false → x ∉ B i true)
    (i j : I × Bool) (x : I × V) (hi : x ∈ fibre i.1 (B i.1 i.2))
    (hj : x ∈ fibre j.1 (B j.1 j.2)) : i = j := by
  obtain ⟨s, b⟩ := i
  obtain ⟨t, c⟩ := j
  have he : s = t := hi.1.symm.trans hj.1
  subst t
  cases b <;> cases c
  · rfl
  · exact (h s _ hi.2 hj.2).elim
  · exact (h s _ hj.2 hi.2).elim
  · rfl

end

end B0190.Statements.Diagram
