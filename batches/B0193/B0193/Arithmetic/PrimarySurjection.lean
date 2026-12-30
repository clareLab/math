module

public import B0193.Arithmetic.ClassNormInvariant
import Mathlib.Data.Nat.Factorization.Basic

public section

namespace B0193

variable {G H : Type} [CommGroup G] [CommGroup H] {p : ℕ} [hp : Fact p.Prime]

theorem exists_primary_power [Finite G] (x : G) :
    ∃ m : ℕ, m.Coprime p ∧ x ^ m ∈ CommGroup.primaryComponent G p := by
  obtain ⟨e, m, hm, he⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := G)).ne' p hp.out.ne_one
  refine ⟨m, (hp.out.coprime_iff_not_dvd.mpr hm).symm, ?_⟩
  apply CommGroup.mem_primaryComponent.mpr
  exact ⟨e, by rw [← pow_mul, mul_comm, ← he, pow_card_eq_one']⟩

theorem primary_surjective_iff [Finite G] [Finite H] (f : G →* H) :
    (∀ y : CommGroup.primaryComponent H p, ∃ x : CommGroup.primaryComponent G p,
      f x.val = y.val) ↔ ∀ y : H, ∃ x : G, ∃ z : H, y = f x * z ^ p := by
  let q := QuotientGroup.mk' f.range
  have hq (y : H) : q y = 1 ↔ ∃ x, f x = y := QuotientGroup.eq_one_iff y
  let u := powMonoidHom (α := H ⧸ f.range) p
  constructor
  · intro hs y
    have hi : Function.Injective u := by
      apply (injective_iff_map_eq_one u).mpr
      intro a ha
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective a
      change q z ^ p = 1 at ha
      obtain ⟨m, hm, hz⟩ := exists_primary_power (p := p) z
      obtain ⟨x, hx⟩ := hs ⟨z ^ m, hz⟩
      have h := (hq (z ^ m)).mpr ⟨x.val, hx⟩
      rw [map_pow] at h
      obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime
        (hm.coprime_dvd_right (orderOf_dvd_of_pow_eq_one ha))
      rwa [h, one_pow, eq_comm] at hk
    obtain ⟨a, ha⟩ := (Finite.surjective_of_injective hi) (q y)
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective a
    change q z ^ p = q y at ha
    obtain ⟨x, hx⟩ := (hq (y / z ^ p)).mp (by rw [map_div, map_pow, ha, div_self'])
    exact ⟨x, z, by rw [hx, div_mul_cancel]⟩
  · intro hs y
    have hu : Function.Surjective u := by
      intro a
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨x, b, hb⟩ := hs z
      refine ⟨q b, ?_⟩
      change q b ^ p = q z
      rw [hb, map_mul, map_pow, (hq _).mpr ⟨x, rfl⟩, one_mul]
    have hi := Finite.injective_iff_surjective.mpr hu
    have hz (n : ℕ) (a : H ⧸ f.range) (h : a ^ p ^ n = 1) : a = 1 := by
      induction n with
      | zero => simpa using h
      | succ n ih =>
        rw [pow_succ, pow_mul] at h
        exact ih (hi (h.trans (map_one u).symm))
    obtain ⟨n, hn⟩ := CommGroup.mem_primaryComponent.mp y.property
    obtain ⟨x, hx⟩ := (hq y.val).mp (hz n _ (by rw [← map_pow, hn, map_one]))
    obtain ⟨m, hm, hm'⟩ := exists_primary_power (p := p) x
    obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime
      ((hm.pow_right n).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hn))
    refine ⟨⟨(x ^ m) ^ k, Subgroup.pow_mem _ hm' k⟩, ?_⟩
    change f ((x ^ m) ^ k) = y.val
    rw [map_pow, map_pow, hx, hk]

end B0193
