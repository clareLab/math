module

public import B0177.Envelope.LinearSystem
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public noncomputable section

namespace B0177

open Filter

universe u

namespace IsVonNeumannRegular

variable {U W : Type u} [Ring U] [Ring W] (hU : IsVonNeumannRegular U)
    (j : U →+* W) (hj : Function.Injective j)

include hU hj

theorem finite_retraction (s : Finset (U × W × W)) :
    ∃ y : W → U, y 1 = 1 ∧ ∀ z ∈ s, y (j z.1 * z.2.1 + z.2.2) = z.1 * y z.2.1 + y z.2.2 := by
  classical
  let v (z : U × W × W) := j z.1 * z.2.1 + z.2.2
  let t := insert (1 : W) (s.biUnion fun z => {z.2.1, z.2.2, v z})
  let a (x : W) (c : U) (l : W) := if l = x then c else 0
  let A : Option (U × W × W) → W → U
    | none => a 1 1
    | some z => a (v z) 1 - a z.2.1 z.1 - a z.2.2 1
  let b : Option (U × W × W) → U
    | none => 1
    | some _ => 0
  let S := insert none (s.image some)
  have ht : (1 : W) ∈ t := Finset.mem_insert_self _ _
  have hm (z) (hz : z ∈ s) : z.2.1 ∈ t ∧ z.2.2 ∈ t ∧ v z ∈ t := by
    refine ⟨?_, ?_, ?_⟩ <;> apply Finset.mem_insert_of_mem <;>
      exact Finset.mem_biUnion.mpr ⟨z, hz, by simp⟩
  have hw (x : W) (c : U) (hx : x ∈ t) : (∑ l ∈ t, j (a x c l) * l) = j c * x := by
    simp [a, apply_ite j, ite_mul, hx]
  have hx (i) (hi : i ∈ S) : (∑ l ∈ t, j (A i l) * id l) = j (b i) := by
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa only [A, b, id_eq, mul_one] using hw 1 1 ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h₁, h₂, h₃⟩ := hm z hz
    simp only [A, b, id_eq, Pi.sub_apply, map_sub, map_zero, sub_mul, Finset.sum_sub_distrib,
      hw _ _ h₃, hw _ _ h₁, hw _ _ h₂, map_one, one_mul]
    unfold v
    abel
  obtain ⟨y, hy⟩ := hU.solve j hj S t A b id hx
  have he (x : W) (c : U) (hx : x ∈ t) : (∑ l ∈ t, a x c l * y l) = c * y x := by
    simp [a, ite_mul, hx]
  refine ⟨y, ?_, fun z hz => ?_⟩
  · have := hy none (Finset.mem_insert_self _ _)
    simpa only [A, b, he _ _ ht, one_mul] using this
  · have h := hy (some z) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hz))
    obtain ⟨h₁, h₂, h₃⟩ := hm z hz
    simp only [A, b, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
      he _ _ h₃, he _ _ h₁, he _ _ h₂, one_mul] at h
    rw [sub_sub, sub_eq_zero] at h
    exact h

theorem exists_retraction :
    ∃ (G : Type u) (_ : Ring G) (f : W →+* G) (g : W →+ G),
      g 1 = 1 ∧ (∀ a x, g (j a * x) = f (j a) * g x) ∧
        ∀ x, g x = f x → ∃ a, j a = x := by
  classical
  choose y hy he using hU.finite_retraction j hj
  let I := Finset (U × W × W)
  let F : Filter I := atTop
  let G := Germ F W
  let f : W →+* G :=
    { toFun := fun x => Germ.ofFun (fun _ : I => x)
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  let g (x : W) : G := Germ.ofFun (fun s : I => j (y s x))
  have hg (a : U) (x z : W) : g (j a * x + z) = f (j a) * g x + g z := by
    refine Germ.coe_eq (l := F) (f := fun s => j (y s (j a * x + z)))
      (g := fun s => j a * j (y s x) + j (y s z)) |>.2 ?_
    filter_upwards [eventually_ge_atTop ({(a, x, z)} : I)] with s hs
    have hh := he s (a, x, z) (hs (Finset.mem_singleton_self _))
    exact (congrArg j hh).trans (by rw [map_add, map_mul])
  have ha (x z : W) : g (x + z) = g x + g z := by simpa using hg 1 x z
  have h0 : g 0 = 0 := by simpa using ha 0 0
  refine ⟨G, inferInstance, f, ⟨⟨g, h0⟩, ha⟩, ?_, ?_, ?_⟩
  · change g 1 = 1
    exact (Germ.coe_eq (l := F) (f := fun s => j (y s 1)) (g := fun _ => 1)).2
      (Eventually.of_forall fun s => by simp [hy])
  · intro a x
    change g (j a * x) = f (j a) * g x
    simpa [h0] using hg a x 0
  · intro x hx
    have ht := (Germ.coe_eq (l := F) (f := fun s => j (y s x)) (g := fun _ => x)).1 hx
    obtain ⟨s, hs⟩ := ht.exists
    exact ⟨y s x, hs⟩

end IsVonNeumannRegular

end B0177
