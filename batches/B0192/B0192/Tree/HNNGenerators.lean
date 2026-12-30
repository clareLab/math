module

public import B0192.Tree.HNNCoordinates
public import B0192.CrossedProduct.AmalgamGenerators

public section

namespace B0192.IsHNN

universe u

variable {A G P : Type u} [Group A] [Group G] [Group P]
  {i : A →* P} {s : P} (q : P →* G)

theorem mem_conjugate_span (h : IsHNN i s (fun _ _ => False)) {a b : A}
    (he : q (i a) * q s = q s * q (i b))
    (r : G → P) (h1 : r 1 = 1) (hl : ∀ g x, r (g * q (i x)) = r g * i x)
    (hz : ∀ g, ∃ n : ℤ, r (g * q (i a) ^ n * q s) = r (g * q (i a) ^ n) * s)
    (L : Subgroup P) (hm : ∀ g, r g * conjugacyRelator i s a b * (r g)⁻¹ ∈ L) :
    q.ker ≤ L := by
  let D (g : G) := r g * s * (r (g * q s))⁻¹
  have hd (g) : D (g * q (i a)) =
      r g * conjugacyRelator i s a b * (r g)⁻¹ * D g := by
    unfold D conjugacyRelator
    rw [hl, mul_assoc g, he, ← mul_assoc g, hl]
    simp [mul_assoc]
  have hD (g) : D g ∈ L := by
    obtain ⟨n, hn⟩ := hz g
    apply (mem_of_mul_zpow_iff (q (i a)) (fun x => D x ∈ L) _ g n).mp
    · simp [D, hn]
    intro x
    rw [hd]
    exact ⟨fun h => by simpa only [inv_mul_cancel_left] using L.mul_mem (L.inv_mem (hm x)) h,
      L.mul_mem (hm x)⟩
  have hv (p : P) : p * (r (q p))⁻¹ ∈ L := by
    induction p using h.induction with
    | _h1 => simp [h1]
    | _hl p x ih =>
      rw [map_mul, hl, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
      exact ih
    | _ht p ih =>
      rw [map_mul]
      simpa only [D, mul_assoc, inv_mul_cancel_left] using L.mul_mem ih (hD (q p))
    | _hi p ih =>
      rw [map_mul, map_inv]
      simpa only [D, inv_mul_cancel, mul_one, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
        using L.mul_mem ih (L.inv_mem (hD (q p * (q s)⁻¹)))
  intro p hp
  simpa only [MonoidHom.mem_ker.mp hp, h1, inv_one, mul_one] using hv p

end B0192.IsHNN
