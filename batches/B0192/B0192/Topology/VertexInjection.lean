module

public import B0192.Topology.PathCocycle
public import Mathlib.GroupTheory.HNNExtension

public section

namespace B0192.FundamentalInclusion

open Set

universe u v

theorem exists_conjugate_embeddings {A B C D : Type u} [Group A] [Group B] [Group C] [Group D]
    (i : C →* A) (j : C →* B) (k : D →* A) (l : D →* B)
    (hi : Function.Injective i) (hj : Function.Bijective j)
    (hk : Function.Injective k) (hl : Function.Injective l) :
    ∃ (H : Type u) (_ : Group H) (f : A →* H) (g : B →* H) (z : H),
      Function.Injective f ∧ (∀ c, f (i c) = g (j c)) ∧ ∀ d, f (k d) * z = z * g (l d) := by
  let e := MulEquiv.ofBijective j hj
  let m := i.comp e.symm.toMonoidHom
  let n := m.comp l
  have hn : Function.Injective n := (hi.comp e.symm.injective).comp hl
  let φ := (MonoidHom.ofInjective hn).symm.trans (MonoidHom.ofInjective hk)
  let H := HNNExtension A n.range k.range φ
  let f : A →* H := HNNExtension.of
  refine ⟨H, inferInstance, f, f.comp m, HNNExtension.t, HNNExtension.of_injective φ, ?_, ?_⟩
  · intro c
    change f (i c) = f (i (e.symm (e c)))
    rw [e.symm_apply_apply]
  intro d
  have he := HNNExtension.t_mul_of (φ := φ) (MonoidHom.ofInjective hn d)
  have he' : φ (MonoidHom.ofInjective hn d) = MonoidHom.ofInjective hk d := by
    rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rw [he'] at he
  exact he.symm

variable {X : Type u} [TopologicalSpace X] {o b : X} {U V : Set X}
  {r s : ∀ a : X, Path o a} {H : Type v} [Group H]

theorem injective_of_cocycles (hm : IsThreeManifold X) (ho : o ∈ U ∩ V)
    (huv : U ∪ V = univ) (hu : IsOpen U) (hv : IsOpen V)
    (hr : StaysIn r U) (hs : StaysIn s V) (he : r o = Path.refl o)
    (f : FundamentalGroup U ⟨o, ho.1⟩ →* H) (g : FundamentalGroup V ⟨o, ho.2⟩ →* H)
    (hf : Function.Injective f) (c : ↥(U ∩ V) → H)
    (hc : ∀ {x y : ↥(U ∩ V)} (p : Path.Homotopic.Quotient x y),
      (restrictionCocycle ho.1 hr inter_subset_left f).eval p * c x =
        c y * (restrictionCocycle ho.2 hs inter_subset_right g).eval p) :
    Function.Injective (ambient ho.1) := by
  classical
  let d (a : X) := if h : a ∈ U ∩ V then c ⟨a, h⟩ else 1
  let w : PathWeight X H := ⟨fun {x y} p =>
    if h : ∀ a, p a ∈ U then f (localCoord ho.1 hr p h) else
      if k : ∀ a, p a ∈ V then d y * g (localCoord ho.2 hs p k) * (d x)⁻¹ else 1⟩
  have hw : Represents w ho.1 hr f := fun _ _ _ h => dite_eq_left h
  have hw' : Represents (w.change d) ho.2 hs g := by
    intro x y p hp
    change (d y)⁻¹ * w.weight p * d x = g (localCoord ho.2 hs p hp)
    by_cases h : ∀ a, p a ∈ U
    · have hp' (a) : p a ∈ U ∩ V := ⟨h a, hp a⟩
      have hx : x ∈ U ∩ V := p.source ▸ hp' 0
      have hy : y ∈ U ∩ V := p.target ▸ hp' 1
      rw [mul_assoc, inv_mul_eq_iff_eq_mul, hw p h]
      simp only [d, dite_eq_left hx, dite_eq_left hy]
      exact hc (.mk (restrictPath p hp'))
    simp only [w, dite_eq_right h, dite_eq_left hp, mul_assoc, inv_mul_cancel_left,
      inv_mul_cancel, mul_one]
  have hcov := hw.covering hw' hm hu hv huv
  intro a b hab
  have h₁ := hw.monodromy he hcov a 1
  have h₂ := hw.monodromy he hcov b 1
  rw [hab, h₂, mul_one, mul_one] at h₁
  exact hf (congrArg PathWeight.Bundle.value (congrArg Subtype.val h₁.symm))

theorem injective_of_two_components (hm : IsThreeManifold X) (ho : o ∈ U ∩ V) (hb : b ∈ U ∩ V)
    (hc : ∀ a ∈ U ∩ V, JoinedIn (U ∩ V) o a ∨ JoinedIn (U ∩ V) b a)
    (huv : U ∪ V = univ) (hu : IsOpen U) (hv : IsOpen V)
    (pu : IsPathConnected U) (pv : IsPathConnected V)
    (hi : Function.Injective (inclusion ho inter_subset_left))
    (hj : Function.Bijective (inclusion ho inter_subset_right))
    (hk : Function.Injective (inclusion hb inter_subset_left))
    (hl : Function.Injective (inclusion hb inter_subset_right)) :
    Function.Injective (ambient ho.1) := by
  let _ := hm.locallyPathConnected
  have hh (A : Set X) (ha : o ∈ A) (pa : IsPathConnected A) :
      ∃ r : ∀ x : X, Path o x, StaysIn r A ∧ r o = Path.refl o := by
    have pt : IsPathConnected (univ : Set X) := by
      rw [← huv]
      exact pu.union pv ⟨o, ho⟩
    obtain ⟨r, hr, _, he⟩ := exists_paths ha (mem_univ o) (union_univ A)
      pa pt (by simpa using pa)
    exact ⟨r, hr, he⟩
  obtain ⟨r, hr, he⟩ := hh U ho.1 pu
  obtain ⟨s, hs, _⟩ := hh V ho.2 pv
  let a : ↥(U ∩ V) := ⟨o, ho⟩
  let d : ↥(U ∩ V) := ⟨b, hb⟩
  obtain ⟨H, hH, f, g, z, hf, he₁, he₂⟩ := exists_conjugate_embeddings
    (basedInclusion ho.1 hr inter_subset_left a) (basedInclusion ho.2 hs inter_subset_right a)
    (basedInclusion ho.1 hr inter_subset_left d) (basedInclusion ho.2 hs inter_subset_right d)
    (basedInclusion_injective _ _ _ _ hi)
    ⟨basedInclusion_injective _ _ _ _ hj.1, basedInclusion_surjective _ _ _ _ hj.2⟩
    (basedInclusion_injective _ _ _ _ hk) (basedInclusion_injective _ _ _ _ hl)
  let F := restrictionCocycle ho.1 hr (show U ∩ V ⊆ U from inter_subset_left) f
  let G := restrictionCocycle ho.2 hs (show U ∩ V ⊆ V from inter_subset_right) g
  have hc' (x : ↥(U ∩ V)) : Joined a x ∨ Joined d x :=
    (hc _ x.2).imp (fun h => h.joined_subtype) (fun h => h.joined_subtype)
  obtain ⟨c, hc''⟩ := F.exists_change G a d hc' ⟨1, fun l => by
    rw [mul_one, one_mul]
    exact he₁ l⟩ ⟨z, he₂⟩
  exact injective_of_cocycles hm ho huv hu hv hr hs he f g hf c hc''

end B0192.FundamentalInclusion
