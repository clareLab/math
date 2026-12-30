module

public import B0192.Criteria.AbelianGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

public section

namespace B0192

universe u

variable {G Q : Type u} [Group G] [Group Q] [Fintype Q]

theorem exists_transfer_of_abelian_kernel (p : G →* Q) (hp : Function.Surjective p)
    (hc : ∀ a b : p.ker, a * b = b * a) :
    ∃ t : G →* p.ker, ∀ x : p.ker, (∀ g : G, g * x.val = x.val * g) →
      t x.val = x ^ Fintype.card Q := by
  let _ : CommGroup p.ker := { (inferInstance : Group p.ker) with mul_comm := hc }
  choose s hs using hp
  let t (g : G) := ∏ q, sectionCocycle s hs q g
  have hm (g h : G) : t (g * h) = t g * t h := by
    unfold t
    simp only [sectionCocycle_mul, Finset.prod_mul_distrib]
    congr 1
    exact Equiv.prod_comp (Equiv.mulRight (p g)) (fun q => sectionCocycle s hs q h)
  refine ⟨MonoidHom.mk' t hm, fun x hx => ?_⟩
  have he (q : Q) : sectionCocycle s hs q x.val = x := by
    apply Subtype.ext
    change s q * x.val * (s (q * p x.val))⁻¹ = x.val
    rw [show p x.val = 1 from x.2, mul_one, hx, mul_inv_cancel_right]
  change t x.val = _
  simp [t, he]

theorem not_surjective_on_transfer_kernel [Nontrivial Q] [IsCyclic Q]
    (ht : IsTorsionFreeGroup G) (p : G →* Q)
    (hc : ∀ a b : p.ker, a * b = b * a)
    (t : G →* p.ker) (he : ∀ x : p.ker, (∀ g : G, g * x.val = x.val * g) →
      t x.val = x ^ Fintype.card Q) :
    ¬ Function.Surjective (p.comp t.ker.subtype) := by
  intro hs
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := Q)
  obtain ⟨a, ha⟩ := hs q
  change p a.val = q at ha
  let n := Fintype.card Q
  let x : p.ker := ⟨a.val ^ n, by rw [MonoidHom.mem_ker, map_pow, pow_card_eq_one]⟩
  have hz (g : G) : g * x.val = x.val * g := by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hq (p g))
    let b : p.ker := ⟨g * (a.val ^ m)⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, ha, hm, mul_inv_cancel]⟩
    have hg : b.val * a.val ^ m = g := inv_mul_cancel_right _ _
    have hb : Commute b.val x.val := congrArg Subtype.val (hc b x)
    have hax : Commute (a.val ^ m) x.val :=
      ((Commute.refl a.val).zpow_left m).pow_right n
    rw [← hg]
    exact (hb.mul_left hax).eq
  have hx : x ^ n = 1 := by
    rw [← he x hz]
    change t (a.val ^ n) = 1
    rw [map_pow, show t a.val = 1 from a.2, one_pow]
  have hn : 0 < n := Fintype.card_pos
  have hx' : x.val = 1 := ht _ (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n, hn, congrArg Subtype.val hx⟩)
  have ha' := ht a.val (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hx'⟩)
  rw [ha', map_one] at ha
  obtain ⟨y, hy⟩ := exists_ne (1 : Q)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hq y)
  rw [← ha, one_zpow] at hm
  exact hy hm.symm

end B0192
