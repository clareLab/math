module

public import B0192.Hughes.Twist
public import B0192.Sylvester.Ultraproduct

@[expose] public section

namespace B0192

open Filter SkewLaurentSeries

noncomputable section

variable {U G D I : Type*} [Group U] [Group G] [DivisionRing D]
  {deg : U →* G} {φ : U →* Dˣ} {H : Subgroup G}

open Classical in
def characterExponent (α : H →* Multiplicative ℤ) (x : G) : ℤ :=
  if h : x ∈ H then Multiplicative.toAdd (α ⟨x, h⟩) else 0

theorem characterExponent_eq (α : H →* Multiplicative ℤ) {x : G} (h : x ∈ H) :
    characterExponent α x = Multiplicative.toAdd (α ⟨x, h⟩) := by
  rw [characterExponent, dite_eq_left h]

variable (l : Ultrafilter I) (χ : I → H →* Multiplicative ℤ)

theorem eventually_ne_characterExponent {x y : G} (hx : x ∈ H) (hy : y ∈ H)
    (h : x * y⁻¹ ∉ (eventualKernel l χ).map H.subtype) :
    ∀ᶠ i in l, characterExponent (χ i) x ≠ characterExponent (χ i) y := by
  rw [Ultrafilter.eventually_not]
  intro he
  refine h ⟨(⟨x, hx⟩ : H) * (⟨y, hy⟩ : H)⁻¹, ?_, rfl⟩
  refine he.mono fun i hi => ?_
  rw [characterExponent_eq _ hx, characterExponent_eq _ hy] at hi
  rw [map_mul, map_inv, mul_inv_eq_one]
  exact Multiplicative.toAdd.injective hi

theorem eq_zero_of_sum_single {ι : Type} (s : Finset ι) (d : ι → D) (n : ι → ℤ)
    (hz : (∑ j ∈ s, single (d j) (n j) : SkewLaurentSeries D 1) = 0)
    (j : ι) (hj : j ∈ s) (h : ∀ k ∈ s, k ≠ j → n j ≠ n k) : d j = 0 := by
  have he := congrArg (fun p : SkewLaurentSeries D 1 => p.coeff (n j)) hz
  change (∑ k ∈ s, single (d k) (n k) : SkewLaurentSeries D 1).coeff (n j) =
    (0 : SkewLaurentSeries D 1).coeff (n j) at he
  rw [coeff_zero, coeff_sum, Finset.sum_eq_single_of_mem j hj (fun k hk hkj => by
    rw [coeff_single, ite_eq_right (h k hk hkj)]), coeff_single, ite_eq_left rfl] at he
  exact he

abbrev CentralLaurentSeries (D : Type*) [DivisionRing D] := SkewLaurentSeries D 1

def laurentTwist (deg : U →* G) (φ : U →* Dˣ) (u : U) (i : I) :
    CentralLaurentSeries D :=
  single (φ u) (characterExponent (χ i) (deg u))

theorem laurentTwist_of_mem (deg : U →* G) (φ : U →* Dˣ) {u : U}
    (hu : deg u ∈ (eventualKernel l χ).map H.subtype) :
    reducedMap l (fun _ => CentralLaurentSeries D) (laurentTwist χ deg φ u) =
      reducedDiagonal (R := CentralLaurentSeries D) (l : Filter I) (C 1 (φ u : D)) := by
  obtain ⟨x, hx, he⟩ := hu
  refine (reducedMap_eq (l : Filter I) (fun _ => CentralLaurentSeries D)
    (y := fun _ => C 1 (φ u : D))).mpr ?_
  change ∀ᶠ i in l, χ i x = 1 at hx
  filter_upwards [hx] with i hi
  unfold laurentTwist
  change (x : G) = deg u at he
  rw [← he, characterExponent_eq _ x.2, hi, toAdd_one, C_apply]

theorem eq_zero_of_laurentTwist {ι : Type} (s : Finset ι) (u : ι → U)
    (hu : ∀ j, deg (u j) ∈ H)
    (hs : ∀ j ∈ s, ∀ k ∈ s, deg (u j * (u k)⁻¹) ∈
      (eventualKernel l χ).map H.subtype → j = k) (c : ι → D)
    (hz : ∑ j ∈ s, reducedDiagonal (R := CentralLaurentSeries D) (l : Filter I) (C 1 (c j)) *
      reducedMap l (fun _ => CentralLaurentSeries D) (laurentTwist χ deg φ (u j)) = 0) :
    ∀ j ∈ s, c j = 0 := by
  let E := fun _ : I => CentralLaurentSeries D
  let b (j : ι) : ∀ i, E i := fun i => C 1 (c j) * laurentTwist χ deg φ (u j) i
  have he : reducedMap l E (∑ j ∈ s, b j) = reducedMap l E 0 := by
    rw [map_sum, map_zero]
    convert hz using 1
    apply Finset.sum_congr rfl
    intro j _
    exact map_mul (reducedMap l E) (fun _ => C 1 (c j)) (laurentTwist χ deg φ (u j))
  intro j hj
  have hd : ∀ᶠ i in l, ∀ k : s, k.val ≠ j →
      characterExponent (χ i) (deg (u j)) ≠ characterExponent (χ i) (deg (u k)) := by
    refine eventually_all.mpr fun k => ?_
    by_cases h : k.val = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    refine (eventually_ne_characterExponent l χ (hu j) (hu k) ?_).mono fun _ hi _ => hi
    intro hg
    exact h (hs j hj k k.2 (by rw [map_mul, map_inv]; exact hg)).symm
  obtain ⟨i, hi, hsep⟩ := (((reducedMap_eq l E).mp he).and hd).exists
  have hzero : (∑ k ∈ s, single (c k * (φ (u k) : D))
      (characterExponent (χ i) (deg (u k))) : CentralLaurentSeries D) = 0 := by
    rw [Finset.sum_apply] at hi
    refine (Finset.sum_congr rfl fun k _ => ?_).trans hi
    unfold b laurentTwist
    rw [C_apply, single_mul_single, zpow_zero, zero_add]
    rfl
  have h := eq_zero_of_sum_single s (fun k => c k * (φ (u k) : D))
    (fun k => characterExponent (χ i) (deg (u k))) hzero j hj
    (fun k hk => hsep ⟨k, hk⟩)
  exact (mul_eq_zero.mp h).resolve_right (Units.ne_zero _)

end

end B0192
