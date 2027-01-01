module

public import B0198.RamifiedCharacters.Defs

public section

namespace B0198.RamifiedCharacters

variable {G Q : Type} [Group G] [Group Q]

theorem invariant_character [Finite Q] (π : G →* Q) (hp : IsPGroup 2 Q)
    (sur : Function.Surjective π) (c : G → Q → Binary)
    (cross : ∀ g h i, c (g * h) i = c g (π h * i) + c h i) (ne : c ≠ 0) :
    ∃ l : (Q → Binary) →+ Binary, (∃ g, l (c g) ≠ 0) ∧
      ∀ g h, l (c (g * h)) = l (c g) + l (c h) := by
  classical
  let V := Q → Binary
  let A : (V →+ Binary) →+ (G → Binary) :=
    { toFun := fun l g => l (c g)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let W := A.range
  have : Finite (V →+ Binary) :=
    Finite.of_injective (fun f : V →+ Binary => (f : V → Binary)) DFunLike.coe_injective
  have : Finite W := Finite.of_surjective (fun l => (⟨A l, l, rfl⟩ : W)) (by
    rintro ⟨_, l, rfl⟩
    exact ⟨l, rfl⟩)
  let R (q : Q) : V →+ V :=
    { toFun := fun v i => v (q * i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  choose r hr using sur
  have change (g h : G) : c (g * h) = R (π h) (c g) + c h := funext (cross g h)
  let shift (q : Q) (w : W) : W := ⟨fun g => w.val (g * r q) - w.val (r q), by
    obtain ⟨l, hl⟩ := w.property
    refine ⟨l.comp (R q), ?_⟩
    funext g
    rw [← hl]
    change l (R q (c g)) = l (c (g * r q)) - l (c (r q))
    rw [change, hr, map_add, add_sub_cancel_right]⟩
  have formula (q : Q) (l : V →+ Binary) (w : W) (h : A l = w.val) :
      A (l.comp (R q)) = (shift q w).val := by
    funext g
    change l (R q (c g)) = w.val (g * r q) - w.val (r q)
    rw [← h]
    change l (R q (c g)) = l (c (g * r q)) - l (c (r q))
    rw [change, hr, map_add, add_sub_cancel_right]
  let action : MulAction Q W :=
    { smul := shift
      one_smul := by
        intro w
        obtain ⟨l, hl⟩ := w.property
        apply Subtype.ext
        change (shift 1 w).val = w.val
        rw [← formula 1 l w hl, ← hl]
        have e : l.comp (R 1) = l := by
          ext v
          exact congrArg l (funext fun i => by simp [R])
        rw [e]
      mul_smul := by
        intro p q w
        obtain ⟨l, hl⟩ := w.property
        apply Subtype.ext
        change (shift (p * q) w).val = (shift p (shift q w)).val
        rw [← formula (p * q) l w hl, ← formula p _ _ (formula q l w hl)]
        have e : l.comp (R (p * q)) = (l.comp (R q)).comp (R p) := by
          ext v
          exact congrArg l (funext fun i => by simp [R, mul_assoc])
        rw [e] }
  have even : 2 ∣ Nat.card W := by
    have hw : IsAddPGroup 2 W := by
      intro w
      refine ⟨1, ?_⟩
      rw [pow_one, two_smul]
      apply Subtype.ext
      funext g
      exact (by decide : ∀ x : Binary, x + x = 0) (w.val g)
    refine hw.card_eq_or_dvd.resolve_left ?_
    intro h
    have ss := (Nat.card_eq_one_iff_unique.mp h).1
    apply ne
    funext g i
    let l : V →+ Binary := { toFun := fun v => v i, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have e : (⟨A l, l, rfl⟩ : W) = 0 := ss.elim _ _
    exact congrFun (congrArg Subtype.val e) g
  have zero : (0 : W) ∈ MulAction.fixedPoints Q W := by
    intro q
    apply Subtype.ext
    funext g
    exact sub_zero (0 : Binary)
  obtain ⟨w, hw, nw⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point W even zero
  obtain ⟨l, hl⟩ := w.property
  refine ⟨l, ?_, ?_⟩
  · by_contra! h
    exact nw (Subtype.ext (hl ▸ (show (0 : G → Binary) = A l from funext fun g => (h g).symm)))
  intro g h
  have e : l (R (π h) (c g)) = l (c g) := by
    have eq := formula (π h) l w hl
    have fix : shift (π h) w = w := hw (π h)
    rw [fix, ← hl] at eq
    exact congrFun eq g
  rw [change, map_add, e]

end B0198.RamifiedCharacters
