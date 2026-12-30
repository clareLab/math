module

public import B0192.Propositions

public section

namespace B0192.CrossedProduct

universe u

variable {D Q S : Type u} [DivisionRing D] [Group Q] [Ring S] [Nontrivial S]

theorem exists_of_independent_units (p : D →+* S) (v : Q → Sˣ)
    (hc : ∀ a d, ∃ e, (v a : S) * p d = p e * v a)
    (hm : ∀ a b, ∃ e, (v a : S) * v b = p e * v (a * b))
    (hi : Function.Injective fun f : Q →₀ D => f.sum fun a d => p d * v a) :
    ∃ (Y : CrossedProduct D Q) (j : Y.R →+* S), Function.Injective j ∧
      (∀ d, j (Y.coeff d) = p d) ∧ ∀ a, j (Y.unit a) = v a := by
  let l : (Q →₀ D) →+ S := AddMonoidHom.mk' (fun f => f.sum fun a d => p d * v a)
    fun _ _ => Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])
  have ht (a : Q) (d : D) : p d * (v a : S) ∈ l.range :=
    ⟨Finsupp.single a d, by
      change (Finsupp.single a d).sum (fun b e => p e * v b) = _
      rw [Finsupp.sum_single_index (by simp)]⟩
  have hv (a : Q) : (v a : S) ∈ l.range := by simpa using ht a 1
  have hp (d : D) : p d ∈ l.range := by
    obtain ⟨c, h⟩ := hm 1 1
    rw [one_mul, Units.mul_left_inj] at h
    have hc0 : c ≠ 0 := fun h0 => (v 1).ne_zero (by rw [h, h0, map_zero])
    have hh := ht 1 (d * c⁻¹)
    rwa [h, ← map_mul, inv_mul_cancel_right₀ hc0] at hh
  have hmul : ∀ x y, x ∈ l.range → y ∈ l.range → x * y ∈ l.range := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    change f.sum (fun a d => p d * v a) * g.sum (fun a d => p d * v a) ∈ l.range
    rw [Finsupp.sum_mul]
    refine sum_mem fun a _ => ?_
    dsimp only
    rw [Finsupp.mul_sum]
    refine sum_mem fun b _ => ?_
    obtain ⟨e, he⟩ := hc a (g b)
    obtain ⟨d, hd⟩ := hm a b
    dsimp only
    rw [← mul_assoc, mul_assoc (p (f a)), he, ← mul_assoc, mul_assoc _ (v a : S), hd,
      ← mul_assoc, ← map_mul, ← map_mul]
    exact ht _ _
  let R : Subring S :=
    { l.range with
      one_mem' := by simpa using hp 1
      mul_mem' := fun hx hy => hmul _ _ hx hy }
  let q := p.codRestrict R hp
  have hi' (a : Q) : ((v a)⁻¹ : Sˣ).val ∈ R := by
    obtain ⟨c, h⟩ := hm a⁻¹ a
    obtain ⟨d, h'⟩ := hm 1 1
    rw [one_mul, Units.mul_left_inj] at h'
    rw [inv_mul_cancel, h', ← map_mul] at h
    have hn : c * d ≠ 0 := fun hz =>
      (v a⁻¹ * v a).ne_zero (by rw [Units.val_mul, h, hz, map_zero])
    have he : ((v a)⁻¹ : Sˣ).val = p (c * d)⁻¹ * v a⁻¹ :=
      Units.inv_eq_of_mul_eq_one_left (by rw [mul_assoc, h, ← map_mul, inv_mul_cancel₀ hn,
        map_one])
    rw [he]
    exact ht _ _
  let w (a : Q) : Rˣ :=
    ⟨⟨_, hv a⟩, ⟨_, hi' a⟩, Subtype.ext (Units.mul_inv _), Subtype.ext (Units.inv_mul _)⟩
  have he (f : Q →₀ D) : R.subtype (f.sum fun a d => q d * w a) = l f :=
    map_finsuppSum R.subtype f (fun a d => q d * w a)
  have hb : Function.Bijective fun f : Q →₀ D => f.sum fun a d => q d * w a := by
    constructor
    · intro f g h
      exact hi ((he f).symm.trans ((congrArg R.subtype h).trans (he g)))
    · rintro ⟨x, f, hf⟩
      exact ⟨f, Subtype.ext ((he f).trans hf)⟩
  let Y : CrossedProduct D Q :=
    { R := R
      coeff := q
      unit := w
      bijective := hb
      conj := fun a d => (hc a d).imp fun _ h => Subtype.ext h
      mul := fun a b => (hm a b).imp fun _ h => Subtype.ext h }
  exact ⟨Y, R.subtype, Subtype.val_injective, fun _ => rfl, fun _ => rfl⟩

end B0192.CrossedProduct
