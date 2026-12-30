module

public import B0194.Rank.PermutedBasis

@[expose] public noncomputable section

namespace B0194.FreePermutationExtension

open SemidirectProduct
open scoped Classical

universe u

variable {G : Type u} [Group G] (J : Subgroup G)

abbrev Basis := ℕ × (G ⧸ J)

def perm (g : G) (a : Basis J) : Basis J := (a.1, g • a.2)

def action : G →* MulAut (FreeGroup (Basis J)) where
  toFun g :=
    { toFun := FreeGroup.map (perm J g)
      invFun := FreeGroup.map (perm J g⁻¹)
      left_inv := fun x => by
        have h : perm J g⁻¹ ∘ perm J g = id := by funext a; simp [perm]
        simp [FreeGroup.map.comp, h]
      right_inv := fun x => by
        have h : perm J g ∘ perm J g⁻¹ = id := by funext a; simp [perm]
        simp [FreeGroup.map.comp, h]
      map_mul' := map_mul _ }
  map_one' := by
    apply MulEquiv.ext
    intro x
    change FreeGroup.map (perm J 1) x = x
    have h : perm J 1 = id := by funext a; simp [perm]
    simp [h]
  map_mul' g h := by
    apply MulEquiv.ext
    intro x
    change FreeGroup.map (perm J (g * h)) x =
      FreeGroup.map (perm J g) (FreeGroup.map (perm J h) x)
    have he : perm J g ∘ perm J h = perm J (g * h) := by funext a; simp [perm, mul_smul]
    simp [FreeGroup.map.comp, he]

abbrev Extension := FreeGroup (Basis J) ⋊[action J] G

abbrev sectionHom : G →* Extension J := inr

abbrev projection : Extension J →* G := rightHom

theorem action_of (g : G) (a : Basis J) :
    action J g (FreeGroup.of a) = FreeGroup.of (perm J g a) :=
  rfl

theorem permuted (g : G) (a : Basis J) :
    ∃ b, action J g (FreeGroup.of a) = FreeGroup.of b :=
  ⟨_, action_of J g a⟩

def shift (n : ℕ) (a : Basis J) : Basis J := (a.1 + n, a.2)

def translate (n : ℕ) : Extension J →* Extension J where
  toFun x := ⟨FreeGroup.map (shift J n) x.left, x.right⟩
  map_one' := SemidirectProduct.ext (map_one _) rfl
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ rfl
    change FreeGroup.map (shift J n) (x.left * FreeGroup.map (perm J x.right) y.left) =
      FreeGroup.map (shift J n) x.left *
        FreeGroup.map (perm J x.right) (FreeGroup.map (shift J n) y.left)
    rw [map_mul, FreeGroup.map.comp, FreeGroup.map.comp]
    rfl

theorem translate_injective (n : ℕ) : Function.Injective (translate J n) := by
  intro x y he
  have hi : Function.Injective (shift J n) := by
    intro a b hab
    have hs := congrArg Prod.snd hab
    exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst hab)) hs
  have hr := congrArg SemidirectProduct.right he
  exact SemidirectProduct.ext (FreeGroup.map_injective hi (congrArg SemidirectProduct.left he))
    hr

def truncate (n : ℕ) : FreeGroup (Basis J) →* FreeGroup (Basis J) :=
  FreeGroup.lift fun a => if a.1 < n then FreeGroup.of a else 1

theorem truncate_shift (n : ℕ) (w : FreeGroup (Basis J)) :
    truncate J n (FreeGroup.map (shift J n) w) = 1 := by
  have he : (truncate J n).comp (FreeGroup.map (shift J n)) = 1 := by
    apply FreeGroup.ext_hom
    intro a
    change truncate J n (FreeGroup.map (shift J n) (FreeGroup.of a)) = 1
    rw [FreeGroup.map.of, truncate, FreeGroup.lift_apply_of, ite_eq_right]
    change ¬ a.1 + n < n
    omega
  exact DFunLike.congr_fun he w

theorem truncate_eventually (w : FreeGroup (Basis J)) :
    ∃ n : ℕ, ∀ k ≥ n, truncate J k w = w := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨0, fun k _ => map_one _⟩
  | of a =>
    exact ⟨a.1 + 1, fun k hk => by
      rw [truncate, FreeGroup.lift_apply_of, ite_eq_left (show a.1 < k from hk)]⟩
  | inv_of a ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, fun k hk => by rw [map_inv, hn k hk]⟩
  | mul x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨max m n, fun k hk => ?_⟩
    rw [map_mul, hm k (le_trans (le_max_left _ _) hk), hn k (le_trans (le_max_right _ _) hk)]

def letter (g : G) : FreeGroup (Basis J) := FreeGroup.of (0, (↑g : G ⧸ J))

def conjugate : Extension J →* Extension J :=
  (MulAut.conj (inl (letter J 1) : Extension J)).toMonoidHom.comp (translate J 1)

theorem conjugate_left (x : Extension J) :
    (conjugate J x).left =
      letter J 1 * FreeGroup.map (shift J 1) x.left * (letter J x.right)⁻¹ := by
  have he : action J x.right (letter J 1) = letter J x.right := by
    rw [letter, action_of]
    change FreeGroup.of (0, (↑(x.right * 1) : G ⧸ J)) = _
    rw [mul_one]
    rfl
  rw [conjugate, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← map_inv]
  change letter J 1 * action J 1 (FreeGroup.map (shift J 1) x.left) *
    action J (1 * x.right) ((letter J 1)⁻¹) = _
  rw [map_one, one_mul, map_inv, he]
  rfl

theorem conjugate_right (x : Extension J) : (conjugate J x).right = x.right := by
  rw [conjugate, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← map_inv]
  change 1 * x.right * 1 = _
  simp

theorem letter_eq_one_iff (g : G) : letter J 1 = letter J g ↔ g ∈ J := by
  have he : (↑(1 : G) : G ⧸ J) = ↑g ↔ g ∈ J := by
    rw [QuotientGroup.eq, inv_one, one_mul]
  constructor
  · intro h
    unfold letter at h
    exact he.mp (congrArg Prod.snd (FreeGroup.of_injective h))
  exact fun hg => congrArg (fun t : G ⧸ J => FreeGroup.of (0, t)) (he.mpr hg)

theorem separates (x : Extension J) (hx : x.left ≠ 1 ∨ x.right ∉ J) :
    ∃ ψ : Extension J →* Extension J, Function.Injective ψ ∧
      (∀ g ∈ J, ψ (sectionHom J g) = sectionHom J g) ∧
      (∀ y, (ψ y).right = y.right) ∧ x ∉ ψ.range := by
  by_cases hl : x.left = 1
  · refine ⟨conjugate J, (MulAut.conj (inl (letter J 1) : Extension J)).injective.comp
      (translate_injective J 1), ?_, conjugate_right J, ?_⟩
    · intro g hg
      refine SemidirectProduct.ext ?_ (conjugate_right J _)
      rw [conjugate_left]
      change letter J 1 * FreeGroup.map (shift J 1) 1 * (letter J g)⁻¹ = 1
      rw [map_one, mul_one, (letter_eq_one_iff J g).mpr hg, mul_inv_cancel]
    rintro ⟨y, rfl⟩
    have hn := hx.resolve_left (not_not.mpr hl)
    rw [conjugate_right] at hn
    rw [conjugate_left] at hl
    have he := congrArg (truncate J 1) hl
    have hf (g : G) : truncate J 1 (letter J g) = letter J g := by
      simp [truncate, letter, FreeGroup.lift_apply_of]
    rw [map_mul, map_mul, hf, truncate_shift, mul_one, map_inv, hf, map_one] at he
    exact hn ((letter_eq_one_iff J _).mp (mul_inv_eq_one.mp he))
  obtain ⟨n, hn⟩ := truncate_eventually J x.left
  refine ⟨translate J n, translate_injective J n, fun g _ =>
    SemidirectProduct.ext (map_one _) rfl, fun _ => rfl, ?_⟩
  rintro ⟨y, rfl⟩
  exact hl ((hn n le_rfl).symm.trans (truncate_shift J n y.left))

end B0194.FreePermutationExtension
