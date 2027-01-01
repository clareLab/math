module

public import B0198.RamifiedCharacters.Defs

public section

namespace B0198.RamifiedCharacters

open Multiplicative

variable {G : Type} [Group G] {n : ℕ}

theorem inertia_product_pow (i j : ℕ) :
    inertiaBasis n ^ i * frobeniusBasis n ^ j = (ofAdd (i : Binary), ofAdd (j : ZMod (2 ^ n))) := by
  apply Prod.ext
  · apply toAdd.injective
    simp [inertiaBasis, frobeniusBasis, nsmul_eq_mul]
  · apply toAdd.injective
    simp [inertiaBasis, frobeniusBasis, nsmul_eq_mul]

theorem inertia_product_surjective (π : G →* InertiaProduct n) {x y : G}
    (hx : π x = inertiaBasis n) (hy : π y = frobeniusBasis n) : Function.Surjective π := by
  rintro ⟨a, b⟩
  refine ⟨x ^ a.toAdd.val * y ^ b.toAdd.val, ?_⟩
  rw [map_mul, map_pow, map_pow, hx, hy, inertia_product_pow,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ofAdd_toAdd, ofAdd_toAdd]

theorem inertia_basis_sq (n : ℕ) : inertiaBasis n ^ 2 = 1 := by
  apply Prod.ext
  · change (ofAdd (1 : Binary)) ^ 2 = 1
    decide
  · change (1 : Multiplicative (ZMod (2 ^ n))) ^ 2 = 1
    exact one_pow _

theorem inertia_product_exponent (hn : 0 < n) (g : InertiaProduct n) :
    g ^ (2 ^ n : ℕ) = 1 := by
  apply Prod.ext
  · apply toAdd.injective
    change (g.1 ^ (2 ^ n : ℕ)).toAdd = 0
    rw [toAdd_pow, nsmul_eq_mul,
      (ZMod.natCast_eq_zero_iff _ 2).mpr (dvd_pow_self _ hn.ne'), zero_mul]
  · apply toAdd.injective
    change (g.2 ^ (2 ^ n : ℕ)).toAdd = 0
    rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem cyclic_exponent_hom {m : ℕ} [NeZero m] (x : G) (hx : x ^ m = 1) :
    ∃ f : Multiplicative (ZMod m) →* G, ∀ i : ℕ, f (ofAdd (i : ZMod m)) = x ^ i := by
  let f (z : Multiplicative (ZMod m)) := x ^ z.toAdd.val
  have eq (i : ℕ) : f (ofAdd (i : ZMod m)) = x ^ i := by
    apply pow_eq_pow_iff_modEq.mpr
    apply Nat.ModEq.of_dvd (orderOf_dvd_iff_pow_eq_one.mpr hx)
    exact (ZMod.natCast_eq_natCast_iff _ _ m).mp (ZMod.natCast_zmod_val _)
  refine ⟨⟨⟨f, ?_⟩, ?_⟩, eq⟩
  · simpa using eq 0
  intro a b
  have e := eq (a.toAdd.val + b.toAdd.val)
  rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ofAdd_add,
    ofAdd_toAdd, ofAdd_toAdd, pow_add] at e
  exact e

theorem inertia_product_hom (x y : G) (hx : x ^ 2 = 1) (hy : y ^ (2 ^ n : ℕ) = 1)
    (comm : Commute x y) :
    ∃ f : InertiaProduct n →* G, f (inertiaBasis n) = x ∧ f (frobeniusBasis n) = y := by
  obtain ⟨a, ha⟩ := cyclic_exponent_hom x hx
  obtain ⟨b, hb⟩ := cyclic_exponent_hom y hy
  have cen (i : Multiplicative Binary) (j : Multiplicative (ZMod (2 ^ n))) :
      Commute (a i) (b j) := by
    have e := (comm.pow_left i.toAdd.val).pow_right j.toAdd.val
    rwa [← ha, ← hb, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ofAdd_toAdd,
      ofAdd_toAdd] at e
  let f : InertiaProduct n →* G :=
    { toFun := fun p => a p.1 * b p.2
      map_one' := by simp
      map_mul' := by
        intro p q
        change a (p.1 * q.1) * b (p.2 * q.2) = _
        simp only [map_mul, mul_assoc]
        rw [← mul_assoc (a q.1), (cen q.1 p.2).eq, mul_assoc] }
  refine ⟨f, ?_, ?_⟩
  · simpa [f, inertiaBasis] using ha 1
  · simpa [f, frobeniusBasis] using hb 1

end B0198.RamifiedCharacters
