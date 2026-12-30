module

public import B0192.Hughes.CharacterTwist
public import B0192.Sylvester.Partition
public import Mathlib.Tactic.Group

public section

namespace B0192

open SkewLaurentSeries

variable {U G Q D I μ ν : Type*} [Group U] [Group G] [Group Q] [DivisionRing D]
  [Fintype μ] [Fintype ν] {deg : U →* G} {φ : U →* Dˣ} (π : G →* Q)
  {L : Subgroup Q}

theorem single_unit_ne_zero (a : Dˣ) (z : ℤ) :
    (single (a : D) z : CentralLaurentSeries D) ≠ 0 := by
  intro h
  have he := congrArg (fun y : CentralLaurentSeries D => y.coeff z) h
  rw [coeff_single, coeff_zero, ite_eq_left rfl] at he
  exact a.ne_zero he

theorem columnRank_eq_of_homogeneous_entries
    (hd : Function.Surjective deg)
    (hi : ∀ P : Subgroup G, ∀ β : P →* Multiplicative ℤ, Function.Surjective β →
      IsPowerIndependent deg φ β) (χ : L →* Multiplicative ℤ)
    (r : μ → Q) (c : ν → Q) (b : I → L) (S : Finset I) (A : I → Matrix μ ν D)
    (ha : ∀ a ∈ S, ∀ i j, A a i j ≠ 0 →
      ∃ u, A a i j = φ u ∧ π (deg u) * c j = r i * b a) :
    columnRank (Matrix.of fun i j => ∑ a ∈ S, A a i j) =
      columnRank (Matrix.of fun i j =>
        ∑ a ∈ S, (single (A a i j) (χ (b a)).toAdd : CentralLaurentSeries D)) := by
  classical
  let R (x y : Q) := ∃ (s : U) (l : L), π (deg s) * y = x * l
  have hr (x : Q) : R x x := ⟨1, 1, by simp⟩
  apply columnRank_eq_of_partition R hr r c
  · intro x i j hn
    have hz (a) (h : a ∈ S) : A a i j = 0 := by
      by_contra he
      obtain ⟨u, -, hu⟩ := ha a h i j he
      apply hn
      constructor
      · rintro ⟨s, l, hs⟩
        refine ⟨s * u, l * b a, ?_⟩
        rw [map_mul, map_mul, mul_assoc, hu, ← mul_assoc, hs, Subgroup.coe_mul, mul_assoc]
      · rintro ⟨s, l, hs⟩
        refine ⟨s * u⁻¹, l * (b a)⁻¹, ?_⟩
        have h' : r i = π (deg u) * c j * (b a : Q)⁻¹ := by rw [hu, mul_inv_cancel_right]
        rw [map_mul, map_mul, map_inv, map_inv, h', Subgroup.coe_mul, Subgroup.coe_inv]
        rw [mul_assoc, mul_assoc (π (deg u)), inv_mul_cancel_left, ← mul_assoc, hs, mul_assoc]
    exact ⟨Finset.sum_eq_zero hz, Finset.sum_eq_zero fun a h => by rw [hz a h, single_zero_left]⟩
  intro x ι κ _ _ f g hf hg
  choose s l hs using hf
  choose t m ht using hg
  let ρ := (MulAut.conj x⁻¹).toMonoidHom.comp π
  let P := L.comap ρ
  let ψ := χ.comp (ρ.subgroupComap L)
  obtain ⟨k, hk⟩ := exists_characterTwist hd (le_refl P) (hi P) ψ
  let y (i) := (single (φ (s i) : D) (χ (l i)).toAdd : CentralLaurentSeries D)
  let z (j) := (single (φ (t j)⁻¹ : D) (χ (m j)⁻¹).toAdd : CentralLaurentSeries D)
  have he (i j a) (h : a ∈ S) : ∃ w : unitClosure deg φ P,
      w.val = (φ (s i) : D) * A a (f i) (g j) * (φ (t j)⁻¹ : D) ∧
      k w = y i * single (A a (f i) (g j)) (χ (b a)).toAdd * z j := by
    by_cases hz : A a (f i) (g j) = 0
    · exact ⟨0, by simp [hz], by simp [hz, single_zero_left]⟩
    obtain ⟨u, hu, hd'⟩ := ha a h _ _ hz
    let v := s i * u * (t j)⁻¹
    have hv : ρ (deg v) = ((l i * b a * (m j)⁻¹ : L) : Q) := by
      change x⁻¹ * π (deg v) * (x⁻¹)⁻¹ = _
      have h₁ := hs i
      have h₂ := ht j
      have eq : π (deg v) = π (deg (s i)) * (π (deg u) * c (g j)) *
          (π (deg (t j)) * c (g j))⁻¹ := by
        unfold v
        rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv]
        group
      rw [eq, hd', ← mul_assoc (π (deg (s i))), h₁, h₂, Subgroup.coe_mul,
        Subgroup.coe_mul, Subgroup.coe_inv]
      group
    have hp : deg v ∈ P := show ρ (deg v) ∈ L from hv.symm ▸ (l i * b a * (m j)⁻¹).2
    have ha' : ψ ⟨deg v, hp⟩ = χ (l i * b a * (m j)⁻¹) := congrArg χ (Subtype.ext hv)
    refine ⟨⟨φ v, unit_mem_unitClosure _ _ hp⟩, ?_, ?_⟩
    · simp only [v, map_mul, Units.val_mul, hu]
    · rw [hk.2 v hp, twistedUnit, characterExponent_eq _ hp, ha', map_mul χ, map_mul χ,
        toAdd_mul, toAdd_mul, hu]
      unfold y z v
      rw [single_mul_single, single_mul_single, one_zpow, one_zpow, map_mul, map_mul,
        Units.val_mul, Units.val_mul]
      rfl
  have hex (i j) : ∃ w : unitClosure deg φ P,
      w.val = (φ (s i) : D) * (∑ a ∈ S, A a (f i) (g j)) * (φ (t j)⁻¹ : D) ∧
      k w = y i * (∑ a ∈ S, single (A a (f i) (g j)) (χ (b a)).toAdd) * z j := by
    choose w hw hw' using fun a : S => he i j a a.2
    refine ⟨∑ a, w a, ?_, ?_⟩
    · change (unitClosure deg φ P).subtype (∑ a, w a) = _
      rw [map_sum, Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun a _ => hw a
    · rw [map_sum, Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun a _ => hw' a
  choose w hw hw' using hex
  let W := Matrix.of w
  rw [← columnRank_scale _ (fun i => (φ (s i) : D)) (fun j => (φ (t j)⁻¹ : D))
      (fun _ => Units.ne_zero _) (fun _ => Units.ne_zero _),
    ← columnRank_scale _ y z (fun _ => single_unit_ne_zero _ _)
      (fun _ => single_unit_ne_zero _ _)]
  exact (congrArg columnRank (Matrix.ext hw)).symm.trans
    ((columnRank_map (unitClosure deg φ P).subtype W).trans
      ((columnRank_map k W).symm.trans (congrArg columnRank (Matrix.ext hw'))))

end B0192
