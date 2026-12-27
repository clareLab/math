module

public import B0163.Abelian.BlockTranslation
public import B0163.Powers.Eigenprojection
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

namespace B0163

open Matrix Module

variable {k : Type*} [Field k] {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

def characterValue (χ : Multiplicative K →* kˣ) (y : K) : k :=
  ((χ (Multiplicative.ofAdd y) : kˣ) : k)

omit [Fintype K] [DecidableEq K] in
theorem characterValue_add (χ : Multiplicative K →* kˣ) (x y : K) :
    characterValue χ (x + y) = characterValue χ x * characterValue χ y := by
  simp [characterValue, ofAdd_add]

omit [Fintype K] [DecidableEq K] in
theorem characterValue_zero (χ : Multiplicative K →* kˣ) : characterValue χ 0 = 1 := by
  simp [characterValue]

omit [Fintype K] [DecidableEq K] in
theorem characterValue_ne_zero (χ : Multiplicative K →* kˣ) (y : K) : characterValue χ y ≠ 0 :=
  Units.ne_zero _

omit [Fintype K] [DecidableEq K] in
theorem characterValue_sub (χ : Multiplicative K →* kˣ) (x y : K) :
    characterValue χ (x - y) = characterValue χ x * (characterValue χ y)⁻¹ := by
  have h := characterValue_add χ (x - y) y
  rw [sub_add_cancel] at h
  rw [h, mul_assoc, mul_inv_cancel₀ (characterValue_ne_zero χ y), mul_one]

omit [Fintype K] [DecidableEq K] in
theorem characterValue_mul_inv (χ ψ : Multiplicative K →* kˣ) (y : K) :
    characterValue (χ * ψ⁻¹) y = characterValue χ y * (characterValue ψ y)⁻¹ := by
  simp [characterValue]

omit [DecidableEq K] in
theorem sum_characterValue_eq_zero {χ : Multiplicative K →* kˣ} (hχ : χ ≠ 1) :
    ∑ y : K, characterValue χ y = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, χ x ≠ 1 := by
    by_contra h
    push Not at h
    exact hχ (MonoidHom.ext h)
  have e : ∑ y : K, characterValue χ (Multiplicative.toAdd x) * characterValue χ y =
      ∑ y : K, characterValue χ y :=
    Fintype.sum_equiv (Equiv.addLeft (Multiplicative.toAdd x)) _ _ fun y => by
      rw [Equiv.coe_addLeft, characterValue_add]
  rw [← Finset.mul_sum] at e
  have hc : characterValue χ (Multiplicative.toAdd x) ≠ 1 := by
    intro h
    apply hx
    ext
    simpa [characterValue] using h
  have h2 : (characterValue χ (Multiplicative.toAdd x) - 1) * ∑ y : K, characterValue χ y = 0 := by
    rw [sub_mul, e, one_mul, sub_self]
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd (sub_eq_zero.1 h) hc
  · exact h

omit [DecidableEq K] in
theorem sum_characterValue (χ : Multiplicative K →* kˣ) [Decidable (χ = 1)] :
    ∑ y : K, characterValue χ y = if χ = 1 then (Fintype.card K : k) else 0 := by
  split_ifs with h
  · subst h
    simp [characterValue]
  · exact sum_characterValue_eq_zero h

omit [DecidableEq K] in
theorem hasEnoughRootsOfUnity_exponent [IsAlgClosed k] (hK : (Fintype.card K : k) ≠ 0) :
    HasEnoughRootsOfUnity k (Monoid.exponent (Multiplicative K)) := by
  obtain ⟨t, ht⟩ := Group.exponent_dvd_nat_card (G := Multiplicative K)
  have : NeZero ((Monoid.exponent (Multiplicative K) : ℕ) : k) := ⟨fun h => hK (by
    have e : Nat.card (Multiplicative K) = Fintype.card K := Nat.card_eq_fintype_card (α := K)
    rw [← e, ht, Nat.cast_mul, h, zero_mul])⟩
  infer_instance

omit [DecidableEq K] in
theorem finite_characters [IsAlgClosed k] (hK : (Fintype.card K : k) ≠ 0) :
    Finite (Multiplicative K →* kˣ) := by
  have := hasEnoughRootsOfUnity_exponent hK
  exact Finite.of_equiv _
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative K) k).some.toEquiv.symm

omit [DecidableEq K] in
theorem card_characters [IsAlgClosed k] (hK : (Fintype.card K : k) ≠ 0)
    [Fintype (Multiplicative K →* kˣ)] :
    Fintype.card (Multiplicative K →* kˣ) = Fintype.card K := by
  have := hasEnoughRootsOfUnity_exponent hK
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative K) k]
  rfl

omit [DecidableEq K] in
theorem sum_characters_eq_zero [IsAlgClosed k] (hK : (Fintype.card K : k) ≠ 0)
    [Fintype (Multiplicative K →* kˣ)] {x : K} (hx : x ≠ 0) :
    ∑ χ : Multiplicative K →* kˣ, characterValue χ x = 0 := by
  have := hasEnoughRootsOfUnity_exponent hK
  obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative K) k
    (a := Multiplicative.ofAdd x) (by simpa using hx)
  have e : ∑ χ : Multiplicative K →* kˣ, characterValue ψ x * characterValue χ x =
      ∑ χ : Multiplicative K →* kˣ, characterValue χ x :=
    Fintype.sum_equiv (Equiv.mulLeft ψ) _ _ fun χ => by
      simp [characterValue]
  rw [← Finset.mul_sum] at e
  have hc : characterValue ψ x ≠ 1 := by
    intro h
    apply hψ
    ext
    simpa [characterValue] using h
  have h2 : (characterValue ψ x - 1) * ∑ χ : Multiplicative K →* kˣ, characterValue χ x = 0 := by
    rw [sub_mul, e, one_mul, sub_self]
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd (sub_eq_zero.1 h) hc
  · exact h

variable (n : Type*) [Fintype n] [DecidableEq n]

def characterEmbedding (χ : Multiplicative K →* kˣ) : Matrix (n × K) n k :=
  Matrix.of fun z i => if z.1 = i then (characterValue χ z.2)⁻¹ else 0

def characterProjection (χ : Multiplicative K →* kˣ) : Matrix n (n × K) k :=
  Matrix.of fun i z => if i = z.1 then (Fintype.card K : k)⁻¹ * characterValue χ z.2 else 0

omit [DecidableEq K] in
theorem characterProjection_mul_characterEmbedding (hK : (Fintype.card K : k) ≠ 0)
    (χ ψ : Multiplicative K →* kˣ) [Decidable (χ = ψ)] :
    characterProjection n χ * characterEmbedding n ψ = if χ = ψ then 1 else 0 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [characterProjection, characterEmbedding, Matrix.of_apply]
  rw [Finset.sum_eq_single i (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
  simp only [ite_true]
  have e : ∀ y : K, (Fintype.card K : k)⁻¹ * characterValue χ y *
      (if i = j then (characterValue ψ y)⁻¹ else 0) =
      if i = j then (Fintype.card K : k)⁻¹ * characterValue (χ * ψ⁻¹) y else 0 := by
    intro y
    split_ifs
    · rw [characterValue_mul_inv, mul_assoc]
    · rw [mul_zero]
  simp only [e]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, ← Finset.mul_sum]
    by_cases hχψ : χ = ψ
    · subst hχψ
      simp [characterValue, inv_mul_cancel₀ hK]
    · rw [sum_characterValue_eq_zero (fun h => hχψ (mul_inv_eq_one.1 h)), mul_zero,
        ite_eq_right hχψ,
        Matrix.zero_apply]
  · simp only [ite_eq_right hij, Finset.sum_const_zero]
    split_ifs <;> simp [Matrix.one_apply_ne hij]

omit [DecidableEq K] in
theorem characterProjection_mul_characterEmbedding_self (hK : (Fintype.card K : k) ≠ 0)
    (χ : Multiplicative K →* kˣ) : characterProjection n χ * characterEmbedding n χ = 1 := by
  classical
  rw [characterProjection_mul_characterEmbedding n hK, ite_eq_left rfl]

theorem sum_characterEmbedding_mul_characterProjection [IsAlgClosed k]
    (hK : (Fintype.card K : k) ≠ 0) [Fintype (Multiplicative K →* kˣ)] :
    ∑ χ : Multiplicative K →* kˣ, characterEmbedding n χ * characterProjection n χ = 1 := by
  ext ⟨i, y⟩ ⟨j, z⟩
  rw [Matrix.sum_apply]
  have e : ∀ χ : Multiplicative K →* kˣ,
      (characterEmbedding n χ * characterProjection n χ) (i, y) (j, z) =
        if i = j then (Fintype.card K : k)⁻¹ * characterValue χ (z - y) else 0 := by
    intro χ
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [characterEmbedding, characterProjection, Matrix.of_apply, ite_true]
      split_ifs
      · rw [characterValue_sub]
        ring
      · rw [mul_zero]
    · intro a _ ha
      simp [characterEmbedding, Ne.symm ha]
    · simp
  simp only [e]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, ← Finset.mul_sum]
    by_cases hyz : y = z
    · subst hyz
      simp [characterValue, card_characters hK, inv_mul_cancel₀ hK]
    · rw [sum_characters_eq_zero hK (sub_ne_zero.2 (Ne.symm hyz)), mul_zero,
        Matrix.one_apply_ne (fun h => hyz (congrArg Prod.snd h))]
  · simp only [ite_eq_right hij, Finset.sum_const_zero]
    rw [Matrix.one_apply_ne (fun h => hij (congrArg Prod.fst h))]

theorem blockTranslation_mul_characterEmbedding (b : K) (G : Matrix n n k)
    (χ : Multiplicative K →* kˣ) :
    blockTranslation b (fun _ => G) * characterEmbedding n χ =
      characterValue χ b • (characterEmbedding n χ * G) := by
  ext ⟨i, y⟩ j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, Matrix.mul_apply]
  simp only [blockTranslation_apply, characterEmbedding, Matrix.of_apply]
  have e : ∀ a : n, ∑ z : K, (if y = z + b then G i a else 0) *
      (if a = j then (characterValue χ z)⁻¹ else 0) =
      (if a = j then G i a * (characterValue χ (y - b))⁻¹ else 0) := by
    intro a
    rw [Finset.sum_eq_single (y - b)]
    · simp
    · intro z _ hz
      rw [ite_eq_right (fun h => hz (by rw [h, add_sub_cancel_right])), zero_mul]
    · simp
  simp only [e]
  rw [Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ _),
    Finset.sum_eq_single i (fun a _ ha => by simp [Ne.symm ha]) (by simp), ite_eq_left rfl,
    characterValue_sub, smul_eq_mul]
  field_simp [characterValue_ne_zero χ b, characterValue_ne_zero χ y]

def characterIdempotent (χ : Multiplicative K →* kˣ) : Matrix (n × K) (n × K) k :=
  characterEmbedding n χ * characterProjection n χ

theorem characterIdempotent_eq_sum (χ : Multiplicative K →* kˣ) :
    characterIdempotent n χ = ∑ x : K, ((Fintype.card K : k)⁻¹ * (characterValue χ x)⁻¹) •
      blockTranslation x (fun _ => (1 : Matrix n n k)) := by
  ext ⟨i, y⟩ ⟨j, z⟩
  rw [characterIdempotent, Matrix.mul_apply, Matrix.sum_apply,
    Finset.sum_eq_single i (fun a _ ha => by simp [characterEmbedding, Ne.symm ha]) (by simp),
    Finset.sum_eq_single (y - z)]
  · have hyz : y = z + (y - z) := by abel
    simp only [characterEmbedding, characterProjection, Matrix.of_apply,
      ite_true, Matrix.smul_apply, blockTranslation_apply, ite_eq_left hyz,
      Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · simp only [ite_eq_left hij, characterValue_sub, mul_one]
      rw [mul_inv, inv_inv]
      ring
    · simp only [ite_eq_right hij, mul_zero]
  · intro x _ hx
    rw [Matrix.smul_apply, blockTranslation_apply,
      ite_eq_right (fun h => hx (by rw [h, add_sub_cancel_left])), smul_zero]
  · simp

theorem characterIdempotent_commute (χ : Multiplicative K →* kˣ) (N : Matrix (n × K) (n × K) k)
    (hN : ∀ x : K, blockTranslation x (fun _ => (1 : Matrix n n k)) * N =
      N * blockTranslation x (fun _ => (1 : Matrix n n k))) :
    N * characterIdempotent n χ = characterIdempotent n χ * N := by
  rw [characterIdempotent_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hN x]

theorem mul_characterEmbedding (hK : (Fintype.card K : k) ≠ 0) (χ : Multiplicative K →* kˣ)
    (N : Matrix (n × K) (n × K) k)
    (hN : ∀ x : K, blockTranslation x (fun _ => (1 : Matrix n n k)) * N =
      N * blockTranslation x (fun _ => (1 : Matrix n n k))) :
    N * characterEmbedding n χ =
      characterEmbedding n χ * (characterProjection n χ * N * characterEmbedding n χ) := by
  have h1 := characterProjection_mul_characterEmbedding_self n hK χ
  calc N * characterEmbedding n χ =
        N * characterIdempotent n χ * characterEmbedding n χ := by
          rw [characterIdempotent, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
    _ = characterIdempotent n χ * N * characterEmbedding n χ := by
          rw [characterIdempotent_commute n χ N hN]
    _ = _ := by rw [characterIdempotent]; simp only [Matrix.mul_assoc]

theorem sum_rank_characterProjection_mul_le (hK : (Fintype.card K : k) ≠ 0)
    [Fintype (Multiplicative K →* kˣ)] (N : Matrix (n × K) (n × K) k)
    (hN : ∀ x : K, blockTranslation x (fun _ => (1 : Matrix n n k)) * N =
      N * blockTranslation x (fun _ => (1 : Matrix n n k))) :
    ∑ χ : Multiplicative K →* kˣ, (characterProjection n χ * N * characterEmbedding n χ).rank ≤
      N.rank := by
  classical
  set e := Fintype.equivFin (Multiplicative K →* kˣ)
  have hle : ∀ χ : Multiplicative K →* kˣ,
      (characterProjection n χ * N * characterEmbedding n χ).rank ≤
      (N * characterIdempotent n χ).rank := by
    intro χ
    have h : characterProjection n χ * N * characterEmbedding n χ =
        characterProjection n χ * (N * characterIdempotent n χ) * characterEmbedding n χ := by
      rw [characterIdempotent]
      simp only [Matrix.mul_assoc, characterProjection_mul_characterEmbedding_self n hK χ,
        Matrix.mul_one]
    rw [h]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hPP : ∀ i l : Fin (Fintype.card (Multiplicative K →* kˣ)),
      characterIdempotent n (e.symm i) * characterIdempotent n (e.symm l) =
        if i = l then characterIdempotent n (e.symm i) else 0 := by
    intro i l
    rw [characterIdempotent, characterIdempotent, Matrix.mul_assoc,
      ← Matrix.mul_assoc (characterProjection n (e.symm i)),
      characterProjection_mul_characterEmbedding n hK]
    by_cases h : i = l
    · subst h
      simp
    · rw [ite_eq_right (fun h' => h (e.symm.injective h')), ite_eq_right h,
        Matrix.zero_mul, Matrix.mul_zero]
  have hsum := sum_rank_mul_le (fun i => characterIdempotent n (e.symm i)) hPP N
    (fun i => characterIdempotent_commute n (e.symm i) N hN)
  have h1 : ∑ χ : Multiplicative K →* kˣ,
      (characterProjection n χ * N * characterEmbedding n χ).rank ≤
        ∑ χ : Multiplicative K →* kˣ, (N * characterIdempotent n χ).rank :=
    Finset.sum_le_sum fun (χ : Multiplicative K →* kˣ) (_ : χ ∈ Finset.univ) => hle χ
  rw [← Equiv.sum_comp e.symm (fun χ => (N * characterIdempotent n χ).rank)] at h1
  exact h1.trans hsum

def characterSubspace (χ : Multiplicative K →* kˣ) : Submodule k (n × K → k) :=
  LinearMap.range (characterEmbedding n χ).mulVecLin

omit [DecidableEq K] in
theorem finrank_characterSubspace (hK : (Fintype.card K : k) ≠ 0) (χ : Multiplicative K →* kˣ) :
    finrank k (characterSubspace n χ) = Fintype.card n := by
  have hinj : Function.Injective (characterEmbedding n χ).mulVecLin := by
    intro v w h
    have h2 := congrArg (characterProjection n χ).mulVecLin h
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      characterProjection_mul_characterEmbedding_self n hK, Matrix.one_mulVec] at h2
    exact h2
  rw [characterSubspace, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]

omit [DecidableEq K] in
theorem characterIdempotent_mulVec_of_mem (hK : (Fintype.card K : k) ≠ 0)
    (χ : Multiplicative K →* kˣ) {v : n × K → k} (hv : v ∈ characterSubspace n χ) :
    characterIdempotent n χ *ᵥ v = v := by
  obtain ⟨w, rfl⟩ := hv
  simp only [Matrix.mulVecLin_apply, characterIdempotent, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    characterProjection_mul_characterEmbedding_self n hK, Matrix.mul_one]

omit [DecidableEq K] in
theorem characterIdempotent_mulVec_of_mem_ne (hK : (Fintype.card K : k) ≠ 0)
    {χ ψ : Multiplicative K →* kˣ} (h : χ ≠ ψ) {v : n × K → k} (hv : v ∈ characterSubspace n ψ) :
    characterIdempotent n χ *ᵥ v = 0 := by
  classical
  obtain ⟨w, rfl⟩ := hv
  simp only [Matrix.mulVecLin_apply, characterIdempotent, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    characterProjection_mul_characterEmbedding n hK, ite_eq_right h, Matrix.mul_zero,
    Matrix.zero_mulVec]

omit [DecidableEq K] in
theorem characterSubspace_inf_iSup_eq_bot (hK : (Fintype.card K : k) ≠ 0)
    {χ : Multiplicative K →* kˣ} {s : Finset (Multiplicative K →* kˣ)} (hχ : χ ∉ s) :
    characterSubspace n χ ⊓ ⨆ ψ ∈ s, characterSubspace n ψ = ⊥ := by
  have hle : ⨆ ψ ∈ s, characterSubspace n ψ ≤ LinearMap.ker (characterIdempotent n χ).mulVecLin :=
    iSup₂_le fun ψ hψ v hv => by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact characterIdempotent_mulVec_of_mem_ne n hK (fun h => hχ (by subst h; exact hψ)) hv
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  have h1 := characterIdempotent_mulVec_of_mem n hK χ hv.1
  have h2 := hle hv.2
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h2
  rw [← h1, h2]

theorem iSup_characterSubspace_eq_top [IsAlgClosed k] (hK : (Fintype.card K : k) ≠ 0)
    [Fintype (Multiplicative K →* kˣ)] :
    ⨆ ψ ∈ (Finset.univ : Finset (Multiplicative K →* kˣ)), characterSubspace n ψ = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have e : v = ∑ χ : Multiplicative K →* kˣ, characterEmbedding n χ *ᵥ
      (characterProjection n χ *ᵥ v) := by
    simp only [Matrix.mulVec_mulVec]
    rw [← Matrix.sum_mulVec, sum_characterEmbedding_mul_characterProjection n hK,
      Matrix.one_mulVec]
  rw [e]
  exact Submodule.sum_mem _ fun χ hχ =>
    (le_iSup₂ (f := fun ψ (_ : ψ ∈ (Finset.univ : Finset (Multiplicative K →* kˣ))) =>
      characterSubspace n ψ) χ hχ) ⟨_, rfl⟩

theorem map_characterSubspace_le (hK : (Fintype.card K : k) ≠ 0) (χ : Multiplicative K →* kˣ)
    (N : Matrix (n × K) (n × K) k)
    (hN : ∀ x : K, blockTranslation x (fun _ => (1 : Matrix n n k)) * N =
      N * blockTranslation x (fun _ => (1 : Matrix n n k))) :
    (characterSubspace n χ).map N.mulVecLin ≤ characterSubspace n χ := by
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  refine ⟨(characterProjection n χ * N * characterEmbedding n χ) *ᵥ w, ?_⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  rw [mul_characterEmbedding n hK χ N hN]

end B0163
