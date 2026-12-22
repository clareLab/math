module

public import B0051.Sections
public import B0051.Duality
public import B0051.LogIndex
public import B0017.Twist

@[expose] public section

namespace B0051
open B0017.Statements B0017.Z4Cube
open Finset

def pairing (i : Label) (u : V) : ZMod 2 := dot (normal i) u

theorem ortho_iff : ∀ i u, ortho i u ↔ pairing i u = 0 := by decide +kernel

theorem pairing_add : ∀ i u v, pairing i (u + v) = pairing i u + pairing i v := by
  decide +kernel

theorem pairing_off : ∀ i u, ¬ ortho i u → pairing i u = 1 := by decide +kernel

theorem pairing_unique : ∀ u v : V, (∀ i, pairing i u = pairing i v) → u = v := by
  decide +kernel

theorem pairing_exists : ∀ g : Label → ZMod 2, (∀ a, ∑ i ∈ line a, g i = 0) →
    ∃ v : V, ∀ i, g i = pairing i v := by
  decide +kernel

theorem scalar_dichotomy : ∀ c : Label → ZMod 2, (∀ a u, ∑ i ∈ line a, c i * pairing i u = 0) →
    (∀ i, c i = 0) ∨ ∀ i, c i = 1 := by
  decide +kernel

theorem off_plane : ∀ i : Label, ∃ w, ¬ ortho i w := by decide +kernel

def labelOf (u : V) : Label := ⟨(idx u).val - 1, by have := (idx u).isLt; omega⟩

def basisPair (i : Label) : V × V :=
  (vec (![2, 1, 3, 1, 2, 1, 3] i), vec (![4, 4, 4, 2, 5, 6, 5] i))

theorem plane_triples : ∀ i u v, ortho i u → ortho i v → u ≠ 0 → v ≠ 0 → u ≠ v →
    labelOf u ≠ labelOf v ∧ labelOf u ≠ labelOf (u + v) ∧ labelOf v ≠ labelOf (u + v) ∧
      u + v ≠ 0 ∧ univ.filter (fun a => i ∈ line a) = {labelOf u, labelOf v, labelOf (u + v)} ∧
      ortho i (carry u v + carry (basisPair i).1 (basisPair i).2) := by
  decide +kernel

theorem carry_self : ∀ u : V, carry u u = u := by decide +kernel

theorem carry_zero : ∀ u : V, carry 0 u = 0 ∧ carry u 0 = 0 := by decide +kernel

variable {E : Type} [AddCommGroup E] (exp : ∀ t : E, t + t = 0)
  {H : Label → AddSubgroup (W × E)} (al : PlaneImages H)

include exp al in
theorem lift_mem {i : Label} {u : V} (h : ortho i u) : kernelLift E u ∈ kerRestrict H i := by
  have mem : u ∈ projImage (H i) := by
    change u ∈ (projImage (H i) : Set V)
    rw [al i]
    exact h
  exact double_mem exp mem

variable [Finite E]

include exp al in
theorem binary_or_retraction :
    IsRepresentable 2 (logIndex 2 H) ∨ ∃ ρ : (proj (E := E)).ker →+ V,
      (∀ u, ρ (kernelLift E u) = u) ∧ ∀ i, ∀ k ∈ kerRestrict H i, ortho i (ρ k) := by
  let _ : Module (ZMod 2) (proj (E := E)).ker := AddCommGroup.zmodModule (n := 2) fun x => by
    rw [two_smul]
    exact kernel_twice exp x
  let U (i : Label) : Submodule (ZMod 2) (proj (E := E)).ker :=
    AddSubgroup.toZModSubmodule 2 (kerRestrict H i)
  let L : (Label → (proj (E := E)).ker) →ₗ[ZMod 2] (Label → (proj (E := E)).ker) :=
    LinearMap.pi fun i => ∑ a ∈ univ.filter (fun a => i ∈ line a), LinearMap.proj a
  have apply (β : Label → (proj (E := E)).ker) (i : Label) :
      L β i = ∑ a ∈ univ.filter (fun a => i ∈ line a), β a := by
    simp [L]
  let t (i : Label) := kernelLift E (carry (basisPair i).1 (basisPair i).2)
  rcases solvable_or_separated U L t with ⟨β, hβ⟩ | ⟨f, ft, fL, fU⟩
  · left
    let β' (u : V) : (proj (E := E)).ker := if u = 0 then 0 else β (labelOf u)
    have b0 : β' 0 = 0 := by simp [β']
    apply binary_of_section exp al β' b0
    intro i u v hu hv
    by_cases u0 : u = 0
    · subst u0
      simp only [(carry_zero v).1, map_zero, zero_add, b0]
      rw [kernel_twice exp]
      exact zero_mem _
    by_cases v0 : v = 0
    · subst v0
      simp only [(carry_zero u).2, map_zero, zero_add, add_zero, b0]
      rw [kernel_twice exp]
      exact zero_mem _
    by_cases uv : u = v
    · subst uv
      rw [carry_self, twice, b0, add_zero, add_assoc, kernel_twice exp, add_zero]
      exact lift_mem exp al hu
    obtain ⟨d1, d2, d3, uv0, eqS, hplane⟩ := plane_triples i u v hu hv u0 v0 uv
    have hsum : β' u + β' v + β' (u + v) = ∑ a ∈ univ.filter (fun a => i ∈ line a), β a := by
      rw [eqS, sum_insert (by simp [d1, d2]), sum_insert (by simp [d3]), sum_singleton]
      simp only [β', u0, v0, uv0, ite_false]
      rw [add_assoc]
    have ht : t i - L β i ∈ kerRestrict H i := hβ i
    rw [apply] at ht
    have neg : -(∑ a ∈ univ.filter (fun a => i ∈ line a), β a) =
        ∑ a ∈ univ.filter (fun a => i ∈ line a), β a :=
      neg_eq_of_add_eq_zero_right (kernel_twice exp _)
    rw [sub_eq_add_neg, neg] at ht
    have tdef : t i = kernelLift E (carry (basisPair i).1 (basisPair i).2) := rfl
    have key : kernelLift E (carry u v) + β' u + β' v + β' (u + v) =
        kernelLift E (carry u v + carry (basisPair i).1 (basisPair i).2) +
          (t i + ∑ a ∈ univ.filter (fun a => i ∈ line a), β a) := by
      rw [add_assoc, add_assoc, ← add_assoc (β' u), hsum, map_add, ← tdef]
      have e : kernelLift E (carry u v) + t i +
          (t i + ∑ a ∈ univ.filter (fun a => i ∈ line a), β a) =
          kernelLift E (carry u v) + ∑ a ∈ univ.filter (fun a => i ∈ line a), β a +
            (t i + t i) := by
        abel
      rw [e, kernel_twice exp, add_zero]
    rw [key]
    exact add_mem (lift_mem exp al hplane) ht
  · right
    let lam (i : Label) : (proj (E := E)).ker →ₗ[ZMod 2] ZMod 2 :=
      f ∘ₗ LinearMap.single (ZMod 2) (fun _ => (proj (E := E)).ker) i
    have lamU (i : Label) (k : (proj (E := E)).ker) (hk : k ∈ kerRestrict H i) :
        lam i k = 0 := by
      change f (Pi.single i k) = 0
      refine fU _ fun j => ?_
      by_cases h : j = i
      · subst h
        rw [Pi.single_eq_same]
        exact hk
      · rw [Pi.single_eq_of_ne h]
        exact zero_mem _
    have lamLine (a : Label) (k : (proj (E := E)).ker) : ∑ i ∈ line a, lam i k = 0 := by
      have h := fL (Pi.single a k)
      have eq : L (Pi.single a k) = ∑ i ∈ line a, Pi.single i k := by
        funext j
        rw [apply, Finset.sum_apply, sum_pi_single', sum_pi_single]
        simp [mem_filter]
      rw [eq, map_sum] at h
      exact h
    have ft' : ∑ i, lam i (t i) ≠ 0 := by
      have eq : t = ∑ i, Pi.single i (t i) := (Finset.univ_sum_single t).symm
      rw [eq, map_sum] at ft
      exact ft
    choose w hw using off_plane
    let c (i : Label) : ZMod 2 := lam i (kernelLift E (w i))
    have mu (i : Label) (u : V) : lam i (kernelLift E u) = c i * pairing i u := by
      by_cases h : ortho i u
      · rw [lamU i _ (lift_mem exp al h), (ortho_iff i u).mp h, mul_zero]
      · have sum0 := lamU i _ (lift_mem exp al (parallel i (w i) u (hw i) h))
        rw [map_add, map_add] at sum0
        rw [pairing_off i u h, mul_one]
        exact (eq_neg_of_add_eq_zero_right sum0).trans (ZMod.neg_eq_self_mod_two _)
    have lines_c (a : Label) (u : V) : ∑ i ∈ line a, c i * pairing i u = 0 := by
      simp_rw [← mu]
      exact lamLine a _
    rcases scalar_dichotomy c lines_c with zero | one
    · exfalso
      apply ft'
      refine sum_eq_zero fun i _ => ?_
      change lam i (kernelLift E _) = 0
      rw [mu, zero i, zero_mul]
    have ex (k : (proj (E := E)).ker) : ∃ v : V, ∀ i, lam i k = pairing i v :=
      pairing_exists (fun i => lam i k) (fun a => lamLine a k)
    choose ρ hρ using ex
    have add (k k' : (proj (E := E)).ker) : ρ (k + k') = ρ k + ρ k' :=
      pairing_unique _ _ fun i => by rw [pairing_add, ← hρ, ← hρ, ← hρ, map_add]
    refine ⟨AddMonoidHom.mk' ρ add, fun u => ?_, fun i k hk => ?_⟩
    · change ρ (kernelLift E u) = u
      exact pairing_unique _ _ fun i => by rw [← hρ, mu, one i, one_mul]
    · change ortho i (ρ k)
      rw [ortho_iff, ← hρ, lamU i k hk]

include exp al in
theorem kernel_profile_split (ρ : (proj (E := E)).ker →+ V) (sec : ∀ u, ρ (kernelLift E u) = u)
    (inPlane : ∀ i, ∀ k ∈ kerRestrict H i, ortho i (ρ k)) :
    logIndex 2 (kerRestrict H) = fun s => (fanoRank (fun _ => true) s : ℝ) +
      logIndex 2 (fun i => (kerRestrict H i).comap ρ.ker.subtype) s := by
  apply logIndex_add_of_card 3 _ _ _ (fanoRank_le _) (by simp [fanoRank])
  intro s
  let U' (i : Label) := (kerRestrict H i).comap ρ.ker.subtype
  have e : ↥(s.inf (kerRestrict H)) ≃ {v : V // ∀ i ∈ s, ortho i v} × ↥(s.inf U') :=
    { toFun := fun k => (⟨ρ k.val, fun i hi => inPlane i _ ((mem_meet _ _ _).mp k.property i hi)⟩,
        ⟨⟨k.val - kernelLift E (ρ k.val), by rw [AddMonoidHom.mem_ker, map_sub, sec, sub_self]⟩,
          (mem_meet _ _ _).mpr fun i hi => sub_mem ((mem_meet _ _ _).mp k.property i hi)
            (lift_mem exp al (inPlane i _ ((mem_meet _ _ _).mp k.property i hi)))⟩)
      invFun := fun p => ⟨kernelLift E p.1.val + p.2.val.val, (mem_meet _ _ _).mpr fun i hi =>
        add_mem (lift_mem exp al (p.1.property i hi)) ((mem_meet _ _ _).mp p.2.property i hi)⟩
      left_inv := fun k => Subtype.ext (add_sub_cancel _ _)
      right_inv := fun p => by
        have hv : ρ (kernelLift E p.1.val + p.2.val.val) = p.1.val := by
          rw [map_add, sec, AddMonoidHom.mem_ker.mp p.2.val.property, add_zero]
        refine Prod.ext (Subtype.ext hv) (Subtype.ext (Subtype.ext ?_))
        change kernelLift E p.1.val + p.2.val.val -
          kernelLift E (ρ (kernelLift E p.1.val + p.2.val.val)) = p.2.val.val
        rw [hv, add_sub_cancel_left] }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := {v : V // _}),
    plane_meet_card]

end B0051
