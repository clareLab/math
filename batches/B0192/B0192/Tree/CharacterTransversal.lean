module

public import B0192.Tree.TransversalRelators

public section

namespace B0192

universe u

variable {P G : Type u} [Group P] [Group G]

theorem exists_equiv_character (ψ : G →* Multiplicative ℤ) {t : G}
    (ht : ψ t = Multiplicative.ofAdd 1) :
    ∃ e : G ≃ ℤ × ψ.ker, ∀ g, (e g).2.val * t ^ (e g).1 = g := by
  let f (z : ℤ × ψ.ker) := z.2.val * t ^ z.1
  have he (z) : (ψ (f z)).toAdd = z.1 := by
    have hz : ψ z.2.val = 1 := z.2.2
    unfold f
    rw [map_mul, hz, one_mul, map_zpow, ht, ← ofAdd_zsmul,
      smul_eq_mul, mul_one, toAdd_ofAdd]
  have hi : Function.Injective f := by
    intro x y h
    have hx : x.1 = y.1 := (he x).symm.trans ((congrArg (fun z => (ψ z).toAdd) h).trans (he y))
    refine Prod.ext hx (Subtype.ext ?_)
    unfold f at h
    rw [hx] at h
    exact mul_right_cancel h
  have hs : Function.Surjective f := by
    intro g
    let j := (ψ g).toAdd
    have hm : g * (t ^ j)⁻¹ ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, ht, ← ofAdd_zsmul, smul_eq_mul,
        mul_one, show Multiplicative.ofAdd j = ψ g from ofAdd_toAdd _, mul_inv_cancel]
    exact ⟨(j, ⟨_, hm⟩), inv_mul_cancel_right g (t ^ j)⟩
  let e := Equiv.ofBijective f ⟨hi, hs⟩
  exact ⟨e.symm, fun g => e.apply_symm_apply g⟩

theorem exists_equiv_restricted_kernel (p : P →* G)
    (χ : P →* Multiplicative ℤ) (ψ : G →* Multiplicative ℤ)
    (he : ∀ x, ψ (p x) = χ x)
    (q : χ.ker →* ψ.ker) (hq : ∀ x, (q x).val = p x.val)
    (N : Subgroup P) (hn : p.ker = N) :
    ∃ e : q.ker ≃* N, ∀ x, (e x).val = x.val.val := by
  have hm (x : q.ker) : x.val.val ∈ N := by
    rw [← hn, MonoidHom.mem_ker, ← hq]
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp x.2)
  let f := (χ.ker.subtype.comp q.ker.subtype).codRestrict N hm
  have hi : Function.Injective f := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun x : N => x.val) h))
  have hs : Function.Surjective f := by
    intro y
    have hy : p y.val = 1 := by rw [← MonoidHom.mem_ker, hn]; exact y.2
    let x : χ.ker := ⟨y.val, by rw [MonoidHom.mem_ker, ← he, hy, map_one]⟩
    have hx : x ∈ q.ker := by
      apply MonoidHom.mem_ker.mpr
      exact Subtype.ext ((hq x).trans hy)
    exact ⟨⟨x, hx⟩, rfl⟩
  exact ⟨MulEquiv.ofBijective f ⟨hi, hs⟩, fun _ => rfl⟩

end B0192
