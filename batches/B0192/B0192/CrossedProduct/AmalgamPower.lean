module

public import B0192.CrossedProduct.AlphabetPartition
public import B0192.CrossedProduct.AlternatingRelator

@[expose] public section

namespace B0192

open Monoid.Coprod

universe u

variable {ι : Type u}

theorem conjugate_basis_orbit {P : Type u} [Group P] {w : P}
    (s : (P ⧸ Subgroup.normalClosure {w}) → P)
    (e : FreeGroup (P ⧸ Subgroup.normalClosure {w}) ≃* Subgroup.normalClosure {w})
    (hs : ∀ g, QuotientGroup.mk' (Subgroup.normalClosure {w}) (s g) = g)
    (he : ∀ g, (e (FreeGroup.of g)).val = s g * w * (s g)⁻¹) (g : P) :
    ∃ (i : P ⧸ Subgroup.normalClosure {w}) (x : Subgroup.normalClosure {w}),
      g * w * g⁻¹ = (x * e (FreeGroup.of i) * x⁻¹).val := by
  let q := QuotientGroup.mk' (Subgroup.normalClosure {w})
  have hx : g * (s (q g))⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, show q (s (q g)) = q g from hs _, mul_inv_cancel]
  rw [QuotientGroup.ker_mk'] at hx
  refine ⟨q g, ⟨_, hx⟩, ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, he]
  simp [mul_assoc]

theorem isCoherent_amalgam_power (k : Type u) [Field k] (s : Set ι)
    (a : letterSubgroup s) (b : letterSubgroup sᶜ) (ha : a ≠ 1) (hb : b ≠ 1)
    (n : ℕ) (hn : 0 < n) :
    IsCoherent (MonoidAlgebra k
      (FreeGroup ι ⧸ Subgroup.normalClosure {(a.val * b.val⁻¹) ^ n})) := by
  let A := letterSubgroup s
  let B := letterSubgroup sᶜ
  let w := a.val * b.val⁻¹
  let q := QuotientGroup.mk' (Subgroup.normalClosure {w})
  have h := isAmalgam_letterSubgroup s
  have hA := isHereditarilyHughesFreeEmbeddable_of_injective A.subtype A.subtype_injective
    (isHereditarilyHughesFreeEmbeddable_freeGroup _)
  have hB := isHereditarilyHughesFreeEmbeddable_of_injective B.subtype B.subtype_injective
    (isHereditarilyHughesFreeEmbeddable_freeGroup _)
  have hl := (isHereditarilyHughesFreeEmbeddable_freeGroup ι A).1
  have hr := (isHereditarilyHughesFreeEmbeddable_freeGroup ι B).1
  have hh := h.quotient a b
  obtain ⟨hx, hy⟩ := hh.injective hl hr ha hb
  have hg := hh.hereditarily_embeddable hx hy hA hB
  have hw : w ≠ 1 := by
    obtain ⟨p, hp, hp'⟩ := h.lift A (MonoidHom.id _) 1 (by simp)
    intro he
    have hc : p (A.subtype a * (B.subtype b)⁻¹) = 1 := (congrArg p he).trans (map_one _)
    rw [map_mul, map_inv, hp, hp', MonoidHom.one_apply, inv_one, mul_one] at hc
    exact ha hc
  obtain ⟨r, e, hs, he⟩ := h.exists_basis_of_locallyIndicable hl hr ha hb
  let t (i : ℕ) := if i = 0 then (1 : FreeGroup ι) else w
  refine isCoherent_of_alternating_power k s (fun _ => a.val) (fun _ => b.val⁻¹)
    t 1 Nat.one_pos rfl (fun _ _ => a.2) (fun _ _ => B.inv_mem b.2) ?_ w rfl hw e
    (fun g => isConj_iff.mpr ⟨r g, (he g).symm⟩)
    (conjugate_basis_orbit r e hs he) hg ?_ n hn
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact (one_mul a.val).symm ▸ (show t 1 = a.val * b.val⁻¹ from rfl)
  have hne : q a.val ≠ 1 := fun hh => ha (hx (hh.trans (map_one _).symm))
  have hq : q w = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  rintro ⟨i, u⟩ hi ⟨j, v⟩ hj huv
  obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
    (Finset.mem_range.mp (Finset.mem_product.mp hi).1))
  obtain rfl : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
    (Finset.mem_range.mp (Finset.mem_product.mp hj).1))
  change q (syllablePrefix (fun _ => a.val) t (0, u)) =
    q (syllablePrefix (fun _ => a.val) t (0, v)) at huv
  cases u <;> cases v <;> simp [syllablePrefix, t, hq, hne, Ne.symm hne] at huv ⊢

end B0192
