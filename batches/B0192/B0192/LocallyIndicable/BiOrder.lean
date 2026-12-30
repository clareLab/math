module

public import B0192.LocallyIndicable.BoundedPowers
public import B0192.Propositions
public import Mathlib.GroupTheory.FiniteAbelian.Basic

public section

namespace B0192

universe u

variable {G : Type u} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

namespace BiOrder

theorem commutator_lt_sq (x y : G) {b : G} (hb : 1 < b) (hu : b ∉ boundedPowers G) :
    x * y / (y * x) < b ^ (2 : ℕ) := by
  obtain ⟨m, hm, hm'⟩ := floor hb hu x
  obtain ⟨n, hn, hn'⟩ := floor hb hu y
  rw [div_lt_iff_lt_mul]
  refine (mul_lt_mul_of_lt_of_lt hm' hn').trans_le ?_
  calc
    _ = b ^ (2 : ℕ) * (b ^ n * b ^ m) := by
      rw [← zpow_natCast, ← zpow_add, ← zpow_add, ← zpow_add]
      congr 1
      omega
    _ ≤ _ := mul_le_mul_right (mul_le_mul' hn hm) _

theorem exists_zpow_quotient {c : G} (hc : 1 < c) (hu : c ∉ boundedPowers G)
    (hs : ∀ b : G, 1 < b → b ∉ boundedPowers G → c < b ^ (2 : ℕ)) (x : G) :
    ∃ n : ℤ, (QuotientGroup.mk' (boundedPowers G)) x =
      (QuotientGroup.mk' (boundedPowers G)) c ^ n := by
  let q := QuotientGroup.mk' (boundedPowers G)
  obtain ⟨n, hn, hn'⟩ := floor hc hu x
  let b := x / c ^ n
  by_cases hh : b ∈ boundedPowers G
  · have he : q (x / c ^ n) = 1 := (QuotientGroup.eq_one_iff _).mpr hh
    rw [map_div, map_zpow, div_eq_one] at he
    exact ⟨n, he⟩
  have hb : 1 < b := (one_le_div'.mpr hn).lt_of_ne (by
    intro he
    exact hh (by rw [show b = 1 from he.symm]; exact (boundedPowers G).one_mem))
  have hl : b < c := by
    rw [show b = x / c ^ n from rfl, div_lt_iff_lt_mul, mul_self_zpow]
    exact hn'
  have ht : c / b ∈ boundedPowers G := by
    by_contra ht
    have h₁ := hs b hb hh
    have h₂ := hs (c / b) (one_lt_div'.mpr hl) ht
    rw [pow_two] at h₁ h₂
    have h₃ := div_lt_iff_lt_mul.mpr h₁
    exact h₂.not_ge (by
      have h₄ := mul_le_mul_right h₃.le (c / b)
      rwa [div_mul_cancel] at h₄)
  have he : q (c / (x / c ^ n)) = 1 := (QuotientGroup.eq_one_iff _).mpr ht
  rw [map_div, map_div, map_zpow, div_eq_one] at he
  refine ⟨n + 1, ?_⟩
  change q x = q c ^ (n + 1)
  rw [← mul_self_zpow, ← div_eq_iff_eq_mul]
  exact he.symm

theorem quotient_comm_of_le (x y : G) (h : y * x ≤ x * y) :
    let q := QuotientGroup.mk' (boundedPowers G)
    q x * q y = q y * q x := by
  let q := QuotientGroup.mk' (boundedPowers G)
  let c := x * y / (y * x)
  by_cases hu : c ∈ boundedPowers G
  · have he : q (x * y / (y * x)) = 1 := (QuotientGroup.eq_one_iff _).mpr hu
    rwa [map_div, map_mul, map_mul, div_eq_one] at he
  have hc : 1 < c := (one_le_div'.mpr h).lt_of_ne (by
    intro he
    exact hu (by rw [show c = 1 from he.symm]; exact (boundedPowers G).one_mem))
  have hh (g : G) := exists_zpow_quotient hc hu (fun _ => commutator_lt_sq x y) g
  obtain ⟨m, hm⟩ := hh x
  obtain ⟨n, hn⟩ := hh y
  change q x * q y = q y * q x
  rw [hm, hn]
  exact zpow_mul_comm _ _ _

theorem quotient_comm (a b : G ⧸ boundedPowers G) : a * b = b * a := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  rcases le_total (y * x) (x * y) with h | h
  · exact quotient_comm_of_le x y h
  exact (quotient_comm_of_le y x h).symm

theorem exists_character [IsMulFG G] [Nontrivial G] :
    ∃ χ : G →* Multiplicative ℤ, Function.Surjective χ := by
  let H := G ⧸ boundedPowers G
  let _ : Infinite H := infinite_quotient
  let _ : CommGroup H := { (inferInstance : Group H) with mul_comm := quotient_comm }
  obtain ⟨ι, J, _, _, p, hp, n, ⟨e⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod H
  have hn : ∀ i, NeZero (p i ^ n i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have hJ : Nonempty J := by
    by_contra! h
    have : Finite H := Finite.of_injective e e.injective
    exact not_finite_iff_infinite.mpr (inferInstance : Infinite H) this
  obtain ⟨j⟩ := hJ
  let q := QuotientGroup.mk' (boundedPowers G)
  let f : H →* Multiplicative ℤ := MonoidHom.mk' (fun g => (e g).1 j)
    (fun a b => by rw [map_mul]; rfl)
  have hf : Function.Surjective f := by
    intro z
    refine ⟨e.symm (fun _ => z, 1), ?_⟩
    change (e (e.symm (fun _ => z, 1))).1 j = z
    rw [e.apply_symm_apply]
  exact ⟨f.comp q, hf.comp (QuotientGroup.mk'_surjective _)⟩

end BiOrder

theorem isLocallyIndicable_of_biOrder (G : Type u) [Group G] [LinearOrder G]
    [MulLeftMono G] [MulRightMono G] : IsLocallyIndicable G := by
  intro L hn hf
  let _ := (Subgroup.nontrivial_iff_ne_bot L).mpr hn
  let _ : IsMulFG L := hf
  let _ : MulLeftMono L := ⟨fun a {b c} h => mul_le_mul_right (show b.val ≤ c.val from h) a.val⟩
  let _ : MulRightMono L := ⟨fun a {b c} h => mul_le_mul_left (show b.val ≤ c.val from h) a.val⟩
  exact BiOrder.exists_character


end B0192
