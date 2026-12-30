module

public import B0192.CrossedProduct.HNNPrefix
public import B0192.CrossedProduct.PrimitiveRelator

public section

namespace B0192

universe u

variable {ι : Type u}

theorem isCoherent_conjugacy_power (k : Type u) [Field k] (t : ι)
    (a b : complementarySubgroup t) (ha : a ≠ 1) (hb : b ≠ 1) (n : ℕ) :
    IsCoherent (MonoidAlgebra k (FreeGroup ι ⧸ Subgroup.normalClosure
      {(a.val * FreeGroup.of t * b.val⁻¹ * (FreeGroup.of t)⁻¹) ^ n})) := by
  by_cases hn : n = 0
  · rw [hn, pow_zero]
    exact oneRelatorCoherence_of_one _ _
  let A := complementarySubgroup t
  let s := FreeGroup.of t
  let w := conjugacyRelator A.subtype s a b
  let q := QuotientGroup.mk' (Subgroup.normalClosure {w})
  have h := isHNN_freeGroup t
  have hA := (isHereditarilyHughesFreeEmbeddable_freeGroup ι A).1
  have hh := h.quotient a b
  have hi := hh.injective hA ha hb
  have hg := h.hereditarily_embeddable_quotient
    (isHereditarilyHughesFreeEmbeddable_complementarySubgroup t) ha hb
  obtain ⟨r, e, hs, he⟩ := h.exists_conjugate_basis hA ha hb
  have hw : w ≠ 1 := by
    intro hw
    have hu : e (FreeGroup.of 1) = 1 := by
      apply Subtype.ext
      rw [he]
      change r 1 * w * (r 1)⁻¹ = 1
      rw [hw, mul_one, mul_inv_cancel]
    exact FreeGroup.of_ne_one _ (e.injective (hu.trans (map_one e).symm))
  let x (i : ℕ) := if i = 0 then a.val else b.val⁻¹
  let y (i : ℕ) := if i = 0 then s else s⁻¹
  let p (i : ℕ) := if i = 0 then (1 : FreeGroup ι) else if i = 1 then a.val * s else w
  have hx (i : ℕ) (_ : i < 2) : x i ∈ A := by
    unfold x
    split
    · exact a.2
    exact A.inv_mem b.2
  have hy (i : ℕ) (_ : i < 2) : y i ∈ letterSubgroup ({t}ᶜ : Set ι)ᶜ := by
    rw [compl_compl]
    have ht : s ∈ letterSubgroup {t} := Subgroup.subset_closure ⟨t, rfl, rfl⟩
    unfold y
    split
    · exact ht
    exact inv_mem ht
  have hp (i : ℕ) (hi : i < 2) : p (i + 1) = p i * x i * y i := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact (congrArg (· * s) (one_mul a.val)).symm
    rfl
  change IsCoherent (MonoidAlgebra k (FreeGroup ι ⧸ Subgroup.normalClosure {w ^ n}))
  refine isCoherent_of_alternating_power k {t}ᶜ x y p 2 (by decide) rfl hx hy hp w rfl hw e
    (fun g => isConj_iff.mpr ⟨r g, (he g).symm⟩)
    (conjugate_basis_orbit r e hs he) hg ?_ n (Nat.pos_of_ne_zero hn)
  apply injOn_conjugacy_prefixes hh hi ha
  · exact congrArg q (one_mul a.val)
  · exact map_mul q a.val s
  · change q (a.val * s * b.val⁻¹) = q a.val * q s * (q b.val)⁻¹
    rw [map_mul, map_mul, map_inv]
  exact (QuotientGroup.eq_one_iff w).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))

end B0192
