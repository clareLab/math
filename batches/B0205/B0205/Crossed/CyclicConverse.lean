module

public import B0205.Crossed.HughesFreeClosure
public import B0194.Rank.CharacterWindow
public import B0194.Rank.PermutationRows

@[expose] public noncomputable section

namespace B0205

open B0194 Matrix
open scoped Classical

variable {E : Type*} {G : Type*} {R : Type*} {D : Type*} [DivisionRing E] [Group G] [Ring R]
  [DivisionRing D]

namespace CrossedProduct

section Character

variable (C : CrossedProduct E G R) (φ : R →+* D) {H : Subgroup G} (χ : H →* Multiplicative ℤ)
  (t : H)

def kernelDivisionRing : Subfield D :=
  Subfield.closure (φ '' {x | ∀ g ∈ (C.coeff x).support, ∃ h : H, χ h = 1 ∧ (h : G) = g})

def characterPower (z : ℤ) : D := φ (C.u t) ^ z

theorem characterPower_independent (hf : IsHughesFreeCP C D φ) (hg : H.FG)
    (hs : Function.Surjective χ) (ht : χ t = Multiplicative.ofAdd 1)
    (S : Finset ℤ) (c : S → C.kernelDivisionRing φ χ)
    (hz : coefficientSum (C.kernelDivisionRing φ χ).subtype
      (fun z : S => C.characterPower φ t z) c = 0) : c = 0 := by
  let d : ℤ → C.kernelDivisionRing φ χ := fun z => if h : z ∈ S then c ⟨z, h⟩ else 0
  have hd (z : S) : d z.val = c z := dite_eq_left z.property
  have he : ∑ z ∈ S, (d z).val * φ (C.u t) ^ z = 0 := by
    refine Eq.trans ?_ hz
    unfold coefficientSum
    symm
    refine Finset.sum_bij (fun z _ => z.val) (fun z _ => z.property)
      (fun _ _ _ _ he => Subtype.ext he) (fun z hz => ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩) ?_
    intro z _
    rw [hd]
    rfl
  have hh := hf.2.2 H hg χ hs t ht S (fun z => (d z).val) (fun z _ => (d z).property) he
  funext z
  apply Subtype.ext
  rw [← hd]
  exact hh z z.property

theorem characterCoefficient_mem (ht : χ t = Multiplicative.ofAdd 1) (x : ℤ) (g : H) (a : E) :
    φ (((C.u t ^ x : Rˣ) : R) * (C.ι a * C.u g) * ((C.u t ^ (-(x + (χ g).toAdd)) : Rˣ) : R)) ∈
      C.kernelDivisionRing φ χ := by
  let y := x + (χ g).toAdd
  obtain ⟨a₁, _, h₁⟩ := C.exists_u_zpow (t : G) x
  obtain ⟨a₂, _, h₂⟩ := C.exists_u_zpow (t : G) (-y)
  let k : H := t ^ x * g * t ^ (-y)
  obtain ⟨b, hb⟩ : ∃ b : E, ((C.u t ^ x : Rˣ) : R) * (C.ι a * C.u g) *
      ((C.u t ^ (-y) : Rˣ) : R) = C.ι b * C.u k :=
    ⟨_, by rw [h₁, h₂, homogeneous_mul, homogeneous_mul]; rfl⟩
  refine Subfield.subset_closure ⟨_, ?_, rfl⟩
  intro c hc
  refine ⟨k, ?_, ?_⟩
  · apply Multiplicative.toAdd.injective
    simp only [k, y, map_mul, map_zpow, ht, toAdd_mul, toAdd_zpow, toAdd_ofAdd, toAdd_one,
      smul_eq_mul, mul_one]
    ring
  · change c ∈ (C.coeff (((C.u t ^ x : Rˣ) : R) * (C.ι a * C.u g) *
      ((C.u t ^ (-y) : Rˣ) : R))).support at hc
    rw [hb, coeff_homogeneous] at hc
    exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hc)).symm

def characterCoefficient (ht : χ t = Multiplicative.ofAdd 1) (x : ℤ) (g : H) (a : E) :
    C.kernelDivisionRing φ χ :=
  ⟨φ (((C.u t ^ x : Rˣ) : R) * (C.ι a * C.u g) * ((C.u t ^ (-(x + (χ g).toAdd)) : Rˣ) : R)),
    C.characterCoefficient_mem φ χ t ht x g a⟩

theorem characterCoefficient_mul (ht : χ t = Multiplicative.ofAdd 1) (x : ℤ) (g : H) (a : E) :
    (C.characterCoefficient φ χ t ht x g a).val * C.characterPower φ t (x + (χ g).toAdd) =
      C.characterPower φ t x * φ (C.ι a * C.u g) := by
  have hv := C.map_u_ne_zero φ t
  change φ (((C.u t ^ x : Rˣ) : R) * (C.ι a * C.u g) *
    ((C.u t ^ (-(x + (χ g).toAdd)) : Rˣ) : R)) * φ (C.u t) ^ (x + (χ g).toAdd) =
      φ (C.u t) ^ x * φ (C.ι a * C.u g)
  rw [map_mul, map_mul, C.map_u_zpow, C.map_u_zpow, mul_assoc, _root_.zpow_neg,
    inv_mul_cancel₀ (zpow_ne_zero _ hv), mul_one]

end Character

section Window

variable (C : CrossedProduct E G R) (φ : R →+* D) {H : Subgroup G} (χ : H →* Multiplicative ℤ)
  (t : H) (ht : χ t = Multiplicative.ofAdd 1) {ι κ α : Type*} (r : α → H) (T : Finset α)
  (A : α → Matrix ι κ E) (S U : Finset ℤ)

def characterWindow : Matrix (ι × S) (κ × U) (C.kernelDivisionRing φ χ) :=
  fun p q => ∑ g ∈ T, if q.2.val = p.2.val + (χ (r g)).toAdd then
    C.characterCoefficient φ χ t ht p.2.val (r g) (A g p.1 q.1) else 0

def characterMatrix : Matrix ι κ D :=
  fun i j => ∑ g ∈ T, φ (C.ι (A g i j) * C.u (r g))

variable (hs : ∀ g ∈ T, ∀ x ∈ S, x + (χ (r g)).toAdd ∈ U)

include hs in
theorem coefficientSum_characterWindow (i : ι) (j : κ) (x : S)
    (p : ℤ → Prop) [DecidablePred p] :
    coefficientSum (C.kernelDivisionRing φ χ).subtype (fun y : U => C.characterPower φ t y)
      (fun y => if p y then C.characterWindow φ χ t ht r T A S U (i, x) (j, y) else 0) =
      C.characterPower φ t x * ∑ g ∈ T,
        if p (x.val + (χ (r g)).toAdd) then φ (C.ι (A g i j) * C.u (r g)) else 0 := by
  unfold coefficientSum characterWindow
  have hsum (z : ℤ) (b : α → C.kernelDivisionRing φ χ) :
      (if p z then ∑ g ∈ T, b g else 0) = ∑ g ∈ T, if p z then b g else 0 := by
    by_cases h : p z <;> simp [h]
  simp only [hsum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  let z : U := ⟨x.val + (χ (r g)).toAdd, hs g hg x.val x.property⟩
  rw [Finset.sum_eq_single z]
  · change (C.kernelDivisionRing φ χ).subtype
      (if p z.val then (if z.val = x.val + (χ (r g)).toAdd then
        C.characterCoefficient φ χ t ht x.val (r g) (A g i j) else 0) else 0) *
        C.characterPower φ t z = _
    rw [ite_eq_left (show z.val = _ from rfl)]
    by_cases h : p (x.val + (χ (r g)).toAdd)
    · rw [ite_eq_left h, ite_eq_left h]
      exact C.characterCoefficient_mul φ χ t ht _ _ _
    · rw [ite_eq_right h, ite_eq_right h, map_zero, zero_mul, mul_zero]
  · intro y _ hy
    have hh : y.val ≠ x.val + (χ (r g)).toAdd := fun h => hy (Subtype.ext h)
    simp [hh]
  · simp

include hs in
theorem coefficientSum_characterMatrix (i : ι) (j : κ) (x : S) :
    coefficientSum (C.kernelDivisionRing φ χ).subtype (fun y : U => C.characterPower φ t y)
      (fun y => C.characterWindow φ χ t ht r T A S U (i, x) (j, y)) =
        C.characterPower φ t x * C.characterMatrix φ r T A i j := by
  simpa only [ite_true, characterMatrix] using
    C.coefficientSum_characterWindow φ χ t ht r T A S U hs i j x (fun _ => True)

include hs in
theorem characterWindow_bounds [Fintype ι] [Fintype κ]
    (hf : IsHughesFreeCP C D φ) (hg : H.FG) (hc : Function.Surjective χ) :
    S.card * rowRank (C.characterMatrix φ r T A) ≤
        rowRank (C.characterWindow φ χ t ht r T A S U) ∧
      rowRank (C.characterWindow φ χ t ht r T A S U) ≤
        U.card * rowRank (C.characterMatrix φ r T A) := by
  simpa only [Fintype.card_coe] using
    coefficient_rank_bounds (C.kernelDivisionRing φ χ).subtype
      (fun x : S => C.characterPower φ t x) (fun y : U => C.characterPower φ t y)
      (C.characterMatrix φ r T A) (C.characterWindow φ χ t ht r T A S U)
      (C.coefficientSum_characterMatrix φ χ t ht r T A S U hs)
      (C.characterPower_independent φ χ t hf hg hc ht S)
      (C.characterPower_independent φ χ t hf hg hc ht U)

end Window

section Cyclic

variable (C : CrossedProduct E G R) (φ : R →+* D) {H : Subgroup G} (χ : H →* Multiplicative ℤ)
  {ι κ α Q : Type*} [Group Q] (r : α → H) (T : Finset α) (A : α → Matrix ι κ E)
  (b : Multiplicative ℤ →* Q)

def cyclicMatrix : Matrix (ι × Q) (κ × Q) D :=
  fun p q => ∑ g ∈ T, if b (χ (r g)) * q.2 = p.2 then
    φ (C.ι (A g p.1 q.1) * C.u (r g)) else 0

def characterCopies (t : H) (ht : χ t = Multiplicative.ofAdd 1) (S U : Finset ℤ) :
    Matrix ((ι × Q) × S) ((κ × Q) × U) (C.kernelDivisionRing φ χ) :=
  permutedCopies (fun x : S => b (Multiplicative.ofAdd x.val))
    (fun y : U => b (Multiplicative.ofAdd y.val)) (C.characterWindow φ χ t ht r T A S U)

theorem coefficientSum_cyclicMatrix (t : H) (ht : χ t = Multiplicative.ofAdd 1)
    (S U : Finset ℤ) (hs : ∀ g ∈ T, ∀ x ∈ S, x + (χ (r g)).toAdd ∈ U)
    (i : ι × Q) (j : κ × Q) (x : S) :
    coefficientSum (C.kernelDivisionRing φ χ).subtype (fun y : U => C.characterPower φ t y)
        (fun y => C.characterCopies φ χ r T A b t ht S U (i, x) (j, y)) =
      C.characterPower φ t x * C.cyclicMatrix φ χ r T A b i j := by
  let p := fun y : ℤ => b (Multiplicative.ofAdd y) * j.2 = b (Multiplicative.ofAdd x.val) * i.2
  refine (C.coefficientSum_characterWindow φ χ t ht r T A S U hs i.1 j.1 x p).trans ?_
  unfold cyclicMatrix
  apply congrArg (_ * ·)
  refine Finset.sum_congr rfl fun g _ => ?_
  have h : p (x.val + (χ (r g)).toAdd) ↔ b (χ (r g)) * j.2 = i.2 := by
    change b (Multiplicative.ofAdd x.val * χ (r g)) * j.2 =
      b (Multiplicative.ofAdd x.val) * i.2 ↔ _
    rw [map_mul, mul_assoc, mul_right_inj]
  simp only [h]

variable [Fintype ι] [Fintype κ] [Fintype Q]

theorem cyclicMatrix_bounds (hf : IsHughesFreeCP C D φ) (hg : H.FG)
    (hc : Function.Surjective χ) (δ : ℝ) (hd : 0 < δ) :
    ∃ s u : ℕ, 0 < s ∧ (u : ℝ) ≤ (1 + δ) * s ∧
      s * rowRank (C.cyclicMatrix φ χ r T A b) ≤ u * (Fintype.card Q *
        rowRank (C.characterMatrix φ r T A)) ∧
      s * (Fintype.card Q * rowRank (C.characterMatrix φ r T A)) ≤
        u * rowRank (C.cyclicMatrix φ χ r T A b) := by
  obtain ⟨t, ht⟩ := hc (Multiplicative.ofAdd 1)
  obtain ⟨S, U, hn, hu, hw⟩ := exists_character_window χ (T.image r) hd
  have hs : ∀ g ∈ T, ∀ x ∈ S, x + (χ (r g)).toAdd ∈ U :=
    fun g h => hw _ (Finset.mem_image_of_mem r h)
  obtain ⟨hl, hr⟩ := C.characterWindow_bounds φ χ t ht r T A S U hs hf hg hc
  have h := coefficient_rank_bounds (C.kernelDivisionRing φ χ).subtype
    (fun x : S => C.characterPower φ t x) (fun y : U => C.characterPower φ t y)
    (C.cyclicMatrix φ χ r T A b) (C.characterCopies φ χ r T A b t ht S U)
    (C.coefficientSum_cyclicMatrix φ χ r T A b t ht S U hs)
    (C.characterPower_independent φ χ t hf hg hc ht S)
    (C.characterPower_independent φ χ t hf hg hc ht U)
  rw [characterCopies, rowRank_permutedCopies, Fintype.card_coe, Fintype.card_coe] at h
  refine ⟨_, _, hn.card_pos, hu, h.1.trans ?_, le_trans ?_ h.2⟩
  · rw [mul_left_comm U.card]
    exact Nat.mul_le_mul_left _ hr
  · rw [mul_left_comm S.card]
    exact Nat.mul_le_mul_left _ hl

theorem rowRank_cyclicMatrix (hf : IsHughesFreeCP C D φ) (hg : H.FG)
    (hc : Function.Surjective χ) :
    rowRank (C.cyclicMatrix φ χ r T A b) =
      Fintype.card Q * rowRank (C.characterMatrix φ r T A) := by
  apply le_antisymm <;> apply le_of_window_comparison <;> intro δ hd <;>
    obtain ⟨s, u, hs, hu, hl, hr⟩ := C.cyclicMatrix_bounds φ χ r T A b hf hg hc δ hd
  · exact ⟨s, u, hs, hu, hl⟩
  · exact ⟨s, u, hs, hu, hr⟩

end Cyclic

theorem sum_finset_eq (C : CrossedProduct E G R) {M : Type*} [AddCommMonoid M]
    {H : Subgroup G} (T : Finset H) {x : R}
    (hT : ∀ g ∈ (C.coeff x).support, ∃ hg : g ∈ H, (⟨g, hg⟩ : H) ∈ T)
    (F : G → E → M) (hF : ∀ g, F g 0 = 0) :
    ∑ g ∈ T, F g (C.coeff x g) = (C.coeff x).sum F := by
  rw [Finsupp.sum_of_support_subset (C.coeff x) (s := T.map (Function.Embedding.subtype _))
    ?_ F (fun g _ => hF g), Finset.sum_map]
  · rfl
  · intro g hg
    obtain ⟨hgH, hgT⟩ := hT g hg
    exact Finset.mem_map.mpr ⟨_, hgT, rfl⟩

theorem IsHughesFreeCP.cyclicInvariant {C : CrossedProduct E G R} {φ : R →+* D}
    (hf : IsHughesFreeCP C D φ) {H : Subgroup G} (χ : H →* Multiplicative ℤ) (hg : H.FG)
    (hc : Function.Surjective χ) : C.CyclicInvariant ((divisionRank D).comap φ) χ := by
  intro N _ m n A hA
  let T : Finset H := Finset.univ.biUnion fun q : Fin m × Fin n =>
    (C.coeff (A q.1 q.2)).support.subtype (· ∈ H)
  have hT : ∀ i j, ∀ g ∈ (C.coeff (A i j)).support, ∃ hg : g ∈ H, (⟨g, hg⟩ : H) ∈ T := by
    intro i j g hg
    exact ⟨hA i j g hg,
      Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, Finset.mem_subtype.mpr hg⟩⟩
  let A' : H → Mat E m n := fun g i j => C.coeff (A i j) g
  let b : Multiplicative ℤ →* Multiplicative (ZMod N) :=
    (Int.castRingHom (ZMod N)).toAddMonoidHom.toMultiplicative
  have h1 : A.map φ = C.characterMatrix φ id T A' := by
    ext i j
    change φ (A i j) = ∑ g ∈ T, φ (C.ι (C.coeff (A i j) g) * C.u g)
    rw [C.sum_finset_eq T (hT i j) (fun g a => φ (C.ι a * C.u g)) (fun g => by simp)]
    conv_lhs => rw [← C.sum_coeff (A i j)]
    exact map_finsuppSum φ _ _
  have h2 : (C.twistFlat (cyclicShift χ N) A).map φ = C.cyclicMatrix φ χ id T A' b := by
    ext ⟨i, c⟩ ⟨j, c'⟩
    simp only [Matrix.map_apply, twistFlat, twistWith, cyclicMatrix, A', id]
    rw [map_finsuppSum, ← C.sum_finset_eq T (hT i j)]
    · refine Finset.sum_congr rfl fun g _ => ?_
      rw [cyclicShift_coe]
      by_cases hcond : c' * Multiplicative.ofAdd (((χ g).toAdd : ℤ) : ZMod N) = c
      · have hcond' : b (χ g) * c' = c := by
          rw [mul_comm]
          exact hcond
        rw [ite_eq_left hcond, ite_eq_left hcond']
      · have hcond' : ¬ b (χ g) * c' = c := by
          rw [mul_comm]
          exact hcond
        rw [ite_eq_right hcond, ite_eq_right hcond', map_zero]
    · intro g
      simp
  change (divisionRank D).rankOf ((C.twistFlat (cyclicShift χ N) A).map φ) =
    N * (divisionRank D).rank (A.map φ)
  rw [h2, h1]
  unfold SylvesterRank.rankOf
  rw [SylvesterRank.rank_eq_rowRank, SylvesterRank.rank_eq_rowRank, rowRank_submatrix_equiv,
    C.rowRank_cyclicMatrix φ χ id T A' b hf hg hc, Fintype.card_multiplicative, ZMod.card,
    Nat.cast_mul]

end CrossedProduct

end B0205
