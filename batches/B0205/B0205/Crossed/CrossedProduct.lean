module

public import B0205.Crossed.Statements
public import Mathlib.Algebra.CharP.Algebra

@[expose] public noncomputable section

namespace B0205

open B0194

variable {E : Type*} {G : Type*} {R : Type*} [DivisionRing E] [Group G] [Ring R]

namespace CrossedProduct

variable (C : CrossedProduct E G R)

theorem sum_coeff (x : R) : ((C.coeff x).sum fun g a => C.ι a * (C.u g : R)) = x :=
  ((C.repr_unique x).exists.choose_spec).symm

theorem coeff_eq_of_sum {x : R} {c : G →₀ E} (h : (c.sum fun g a => C.ι a * (C.u g : R)) = x) :
    C.coeff x = c :=
  (C.repr_unique x).unique (C.sum_coeff x).symm h.symm

theorem coeff_homogeneous (a : E) (g : G) :
    C.coeff (C.ι a * C.u g) = Finsupp.single g a :=
  C.coeff_eq_of_sum (Finsupp.sum_single_index (by simp))

theorem coeff_zero : C.coeff 0 = 0 :=
  C.coeff_eq_of_sum Finsupp.sum_zero_index

theorem coeff_add (x y : R) : C.coeff (x + y) = C.coeff x + C.coeff y := by
  refine C.coeff_eq_of_sum ?_
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul]),
    C.sum_coeff, C.sum_coeff]

def coeffHom : R →+ (G →₀ E) where
  toFun := C.coeff
  map_zero' := C.coeff_zero
  map_add' := C.coeff_add

theorem coeff_neg (x : R) : C.coeff (-x) = -C.coeff x :=
  C.coeffHom.map_neg x

theorem coeff_sub (x y : R) : C.coeff (x - y) = C.coeff x - C.coeff y :=
  C.coeffHom.map_sub x y

theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → R) :
    C.coeff (∑ i ∈ s, f i) = ∑ i ∈ s, C.coeff (f i) :=
  map_sum C.coeffHom f s

theorem ι_injective : Function.Injective C.ι := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h1 := C.coeff_homogeneous a 1
  rw [ha, zero_mul, coeff_zero] at h1
  simpa using congrArg (fun c : G →₀ E => c 1) h1.symm

theorem nontrivial (C : CrossedProduct E G R) : Nontrivial R :=
  C.ι_injective.nontrivial

theorem charP (C : CrossedProduct E G R) (p : ℕ) [CharP E p] : CharP R p :=
  charP_of_injective_ringHom C.ι_injective p

theorem ι_eq (a : E) : C.ι a = C.ι a * C.u 1 := by
  rw [C.u_one, Units.val_one, mul_one]

theorem coeff_ι (a : E) : C.coeff (C.ι a) = Finsupp.single 1 a := by
  rw [C.ι_eq, coeff_homogeneous]

def conj (g : G) (a : E) : E :=
  (C.conj_mem g a).choose

def cocycle (g h : G) : E :=
  (C.cocycle_mem g h).choose

theorem u_mul_ι (g : G) (a : E) : (C.u g : R) * C.ι a = C.ι (C.conj g a) * C.u g := by
  rw [conj, ← (C.conj_mem g a).choose_spec, mul_assoc _ (↑(C.u g)⁻¹ : R), Units.inv_mul,
    mul_one]

theorem u_mul_u (g h : G) : (C.u g : R) * C.u h = C.ι (C.cocycle g h) * C.u (g * h) := by
  rw [cocycle, ← (C.cocycle_mem g h).choose_spec, mul_assoc _ (↑(C.u (g * h))⁻¹ : R),
    Units.inv_mul, mul_one]

theorem homogeneous_mul (a b : E) (g h : G) :
    C.ι a * C.u g * (C.ι b * C.u h) =
      C.ι (a * C.conj g b * C.cocycle g h) * C.u (g * h) := by
  rw [map_mul, map_mul, mul_assoc, ← mul_assoc (C.u g : R), u_mul_ι, mul_assoc, u_mul_u]
  simp only [mul_assoc]

theorem cocycle_ne_zero (g h : G) : C.cocycle g h ≠ 0 := by
  intro h0
  have h1 := C.u_mul_u g h
  rw [h0, map_zero, zero_mul] at h1
  have := C.nontrivial
  exact (C.u g * C.u h).ne_zero h1

theorem conj_ne_zero (g : G) {a : E} (ha : a ≠ 0) : C.conj g a ≠ 0 := by
  intro h0
  have h1 := C.u_mul_ι g a
  rw [h0, map_zero, zero_mul] at h1
  have h2 := congrArg (fun x => (↑(C.u g)⁻¹ : R) * x) h1
  simp only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at h2
  exact ha (C.ι_injective (by rw [h2, map_zero]))

theorem induction_on {P : R → Prop} (x : R) (h0 : P 0) (hh : ∀ g a, P (C.ι a * C.u g))
    (ha : ∀ x y, P x → P y → P (x + y)) : P x := by
  rw [← C.sum_coeff x, Finsupp.sum]
  exact Finset.sum_induction _ P ha h0 fun g _ => hh g _

def IsSupportedIn (H : Subgroup G) (x : R) : Prop :=
  ∀ g ∈ (C.coeff x).support, g ∈ H

theorem induction_on_subgroup {H : Subgroup G} {P : R → Prop} {x : R}
    (hx : C.IsSupportedIn H x) (h0 : P 0) (hh : ∀ g ∈ H, ∀ a, P (C.ι a * C.u g))
    (ha : ∀ x y, P x → P y → P (x + y)) : P x := by
  rw [← C.sum_coeff x, Finsupp.sum]
  exact Finset.sum_induction _ P ha h0 fun g hg => hh g (hx g hg) _

end CrossedProduct

end B0205
