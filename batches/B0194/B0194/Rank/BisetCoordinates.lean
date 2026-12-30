module

public import B0194.Rank.BisetMatrix

@[expose] public noncomputable section

namespace B0194.Biset

universe u v

variable {F : Type v} {H : Type u} {W : Type*} [Group F] [Group H] [MulAction H W]
  {n : ℕ} [NeZero n] (s : Fin n → W)

def coordinates (H : Type u) [Group H] [MulAction H W] (s : Fin n → W)
    (x : Fin n × H) : W := x.2⁻¹ • s x.1

omit [NeZero n] in
theorem coordinates_bijective
    (hf : ∀ (x : W) (h : H), h • x = x → h = 1)
    (hd : ∀ i j (h : H), h • s i = s j → i = j)
    (hc : ∀ x : W, ∃ (i : Fin n) (h : H), h • s i = x) :
    Function.Bijective (coordinates H s) := by
  constructor
  · rintro ⟨i, g⟩ ⟨j, h⟩ he
    change g⁻¹ • s i = h⁻¹ • s j at he
    have hh : (h * g⁻¹) • s i = s j := by rw [mul_smul, he, smul_inv_smul]
    obtain rfl := hd i j _ hh
    exact Prod.ext rfl (mul_inv_eq_one.mp (hf _ _ hh)).symm
  · intro x
    obtain ⟨i, h, rfl⟩ := hc x
    exact ⟨(i, h⁻¹), by simp [coordinates]⟩

variable (e : Fin n × H ≃ W) (p : F →* Equiv.Perm W)

def transport : F →* Equiv.Perm (Fin n × H) where
  toFun g := (e.trans (p g)).trans e.symm
  map_one' := by
    apply Equiv.ext
    intro x
    simp
  map_mul' g h := by
    apply Equiv.ext
    intro x
    simp

omit [Group H] [MulAction H W] [NeZero n] in
theorem transport_apply (g : F) (x : Fin n × H) :
    e (transport e p g x) = p g (e x) :=
  e.apply_symm_apply _

def ofEquiv (he : ∀ i h, e (i, h) = h⁻¹ • s i)
    (hp : ∀ (g : F) (h : H) (x : W), p g (h • x) = h • p g x) : Biset.{u} F where
  H := H
  n := n
  action := transport e p
  commute g a h := by
    apply e.injective
    let x := transport e p g (a, 1)
    have hx : x.2⁻¹ • s x.1 = p g (s a) := by
      rw [← he]
      change e x = _
      rw [show e x = _ from transport_apply e p g (a, 1), he, inv_one, one_smul]
    rw [transport_apply, he, hp, he, mul_inv_rev, mul_smul]
    exact congrArg (h⁻¹ • ·) hx.symm

theorem ofEquiv_fixed (he : ∀ i h, e (i, h) = h⁻¹ • s i)
    (hp : ∀ (g : F) (h : H) (x : W), p g (h • x) = h • p g x) (g : F) (i : Fin n) :
    (ofEquiv s e p he hp).point g i = (i, 1) ↔ p g (s i) = s i := by
  change transport e p g (i, 1) = (i, 1) ↔ _
  rw [← e.injective.eq_iff, transport_apply, he, inv_one, one_smul]

end B0194.Biset
