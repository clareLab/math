module

public import B0156.Elementary.ProductUpper

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

variable {n : ℕ}

def setBit (U : Config n) (k : Fin n) (a : Fin 2) : Config n :=
  if a = 1 then insert k U else U.erase k

lemma mem_setBit_self (U : Config n) (k : Fin n) (a : Fin 2) : k ∈ setBit U k a ↔ a = 1 := by
  unfold setBit
  split_ifs with h <;> simp [h]

lemma mem_setBit_of_ne {U : Config n} {k x : Fin n} (a : Fin 2) (h : x ≠ k) :
    x ∈ setBit U k a ↔ x ∈ U := by
  unfold setBit
  split_ifs <;> simp [h]

lemma bit_setBit_self (U : Config n) (k : Fin n) (a : Fin 2) : bit (setBit U k a) k = a := by
  unfold bit
  simp only [mem_setBit_self]
  exact fin_two_ite a

lemma bit_setBit_of_ne {U : Config n} {k x : Fin n} (a : Fin 2) (h : x ≠ k) :
    bit (setBit U k a) x = bit U x := by
  unfold bit
  simp only [mem_setBit_of_ne a h]

lemma sdiff_eq_sdiff_iff {S S' T : Config n} :
    S \ T = S' \ T ↔ ∀ x, x ∉ T → (x ∈ S ↔ x ∈ S') := by
  simp only [Finset.ext_iff, mem_sdiff]
  constructor
  · intro h x hx
    simpa [hx] using h x
  · intro h x
    by_cases hx : x ∈ T
    · simp [hx]
    · simp [hx, h x hx]

lemma setBit_sdiff (U : Config n) (k : Fin n) (a : Fin 2) : setBit U k a \ {k} = U \ {k} := by
  rw [sdiff_eq_sdiff_iff]
  intro x hx
  exact mem_setBit_of_ne a (by simpa using hx)

lemma eq_setBit_iff {U W : Config n} {k : Fin n} {a : Fin 2} :
    W = setBit U k a ↔ W \ {k} = U \ {k} ∧ bit W k = a := by
  constructor
  · rintro rfl
    exact ⟨setBit_sdiff U k a, bit_setBit_self U k a⟩
  · rintro ⟨h1, h2⟩
    ext x
    by_cases hx : x = k
    · subst hx
      rw [mem_setBit_self, ← h2, bit_eq_one_iff]
    · rw [mem_setBit_of_ne a hx]
      exact (sdiff_eq_sdiff_iff.mp h1) x (by simpa using hx)

lemma setBit_injective (U : Config n) (k : Fin n) : Function.Injective (setBit U k) :=
  fun a b h => by rw [← bit_setBit_self U k a, h, bit_setBit_self]

lemma sum_eq_sum_setBit (U : Config n) (k : Fin n) (f : Config n → ℂ)
    (hf : ∀ W, W \ {k} ≠ U \ {k} → f W = 0) : ∑ W, f W = ∑ a : Fin 2, f (setBit U k a) := by
  have h := sum_image (s := (univ : Finset (Fin 2))) (g := setBit U k) (f := f)
    (fun a _ b _ h => setBit_injective U k h)
  rw [← h]
  refine (sum_subset (subset_univ _) fun W _ hW => hf W fun h => hW ?_).symm
  exact mem_image.mpr ⟨bit W k, mem_univ _, (eq_setBit_iff.mpr ⟨h, rfl⟩).symm⟩

lemma siteOperator_mul_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin n) (X : Operator n)
    (U V : Config n) :
    (siteOperator A k * X) U V = ∑ a : Fin 2, A (bit U k) a * X (setBit U k a) V := by
  rw [Matrix.mul_apply, sum_eq_sum_setBit U k _ fun W hW => by
    rw [siteOperator_apply, ite_eq_right fun h => hW h.symm, zero_mul]]
  refine sum_congr rfl fun a _ => ?_
  rw [siteOperator_apply, ite_eq_left (setBit_sdiff U k a).symm, bit_setBit_self]

lemma mul_siteOperator_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin n) (X : Operator n)
    (U V : Config n) :
    (X * siteOperator A k) U V = ∑ a : Fin 2, X U (setBit V k a) * A a (bit V k) := by
  rw [Matrix.mul_apply, sum_eq_sum_setBit V k _ fun W hW => by
    rw [siteOperator_apply, ite_eq_right hW, mul_zero]]
  refine sum_congr rfl fun a _ => ?_
  rw [siteOperator_apply, ite_eq_left (setBit_sdiff V k a), bit_setBit_self]

lemma star_siteOperator (A : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin n) :
    star (siteOperator A k) = siteOperator (star A) k := by
  ext U V
  rw [star_eq_conjTranspose, conjTranspose_apply, siteOperator_apply, siteOperator_apply,
    star_eq_conjTranspose, conjTranspose_apply]
  by_cases h : U \ {k} = V \ {k}
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right fun h' => h h'.symm, ite_eq_right h, star_zero]

lemma siteOperator_mul_siteOperator (A B : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin n) :
    siteOperator A k * siteOperator B k = siteOperator (A * B) k := by
  ext U V
  rw [siteOperator_mul_apply, siteOperator_apply, Matrix.mul_apply]
  by_cases h : U \ {k} = V \ {k}
  · rw [ite_eq_left h]
    refine sum_congr rfl fun a _ => ?_
    rw [siteOperator_apply, ite_eq_left ((setBit_sdiff U k a).trans h), bit_setBit_self]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun a _ => ?_
    rw [siteOperator_apply, ite_eq_right fun h' => h ((setBit_sdiff U k a).symm.trans h'), mul_zero]

lemma siteOperator_one (k : Fin n) : siteOperator (1 : Matrix (Fin 2) (Fin 2) ℂ) k = 1 := by
  ext U V
  rw [siteOperator_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : U = V
  · subst h
    simp
  · rw [ite_eq_right h]
    by_cases h' : U \ {k} = V \ {k}
    · rw [ite_eq_left h', ite_eq_right]
      intro hb
      exact h (eq_setBit_iff.mpr ⟨h', hb⟩ |>.trans (eq_setBit_iff.mpr ⟨rfl, rfl⟩).symm)
    · rw [ite_eq_right h']

lemma siteOperator_eq_localTerm_left (A : Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin n} (hij : i ≠ j) :
    siteOperator A i = localTerm (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j :=
  (localTerm_kronecker_one A hij).symm

lemma siteOperator_eq_localTerm_right (A : Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin n}
    (hij : i ≠ j) :
    siteOperator A j = localTerm ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A) i j :=
  (one_kronecker_localTerm A hij).symm

lemma localTerm_mul_of_ne (X Y : TwoQubitMatrix) {i j : Fin n} (hij : i ≠ j) :
    localTerm X i j * localTerm Y i j = localTerm (X * Y) i j := by
  rw [localTerm_eq_submatrix X hij, localTerm_eq_submatrix Y hij, localTerm_eq_submatrix _ hij,
    submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

lemma star_localTerm (X : TwoQubitMatrix) {i j : Fin n} (hij : i ≠ j) :
    star (localTerm X i j) = localTerm (star X) i j := by
  rw [localTerm_eq_submatrix X hij, localTerm_eq_submatrix _ hij, star_eq_conjTranspose,
    conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one, star_eq_conjTranspose]

lemma setBit_sdiff_eq_iff {U V : Config n} {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j)
    (a : Fin 2) :
    setBit U k a \ {i, j} = V \ {i, j} ↔
      a = bit V k ∧ ∀ x, x ∉ ({i, j} : Finset (Fin n)) → x ≠ k → (x ∈ U ↔ x ∈ V) := by
  have hk : k ∉ ({i, j} : Finset (Fin n)) := by simp [hki, hkj]
  rw [sdiff_eq_sdiff_iff]
  constructor
  · intro h
    refine ⟨(bit_setBit_self U k a).symm.trans ((bit_eq_bit_iff _ _ k).mpr (h k hk)),
      fun x hx hxk => ?_⟩
    have := h x hx
    rwa [mem_setBit_of_ne a hxk] at this
  · rintro ⟨ha, hP⟩ x hx
    by_cases hxk : x = k
    · subst hxk
      rw [mem_setBit_self, ha, bit_eq_one_iff]
    · rw [mem_setBit_of_ne a hxk]
      exact hP x hx hxk

lemma siteOperator_mul_localTerm_comm (A : Matrix (Fin 2) (Fin 2) ℂ) (N : TwoQubitMatrix)
    {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    siteOperator A k * localTerm N i j = localTerm N i j * siteOperator A k := by
  classical
  ext U V
  rw [siteOperator_mul_apply, mul_siteOperator_apply]
  set P : Prop := ∀ x, x ∉ ({i, j} : Finset (Fin n)) → x ≠ k → (x ∈ U ↔ x ∈ V)
  set c := N (bit U i, bit U j) (bit V i, bit V j)
  have hP' : (∀ x, x ∉ ({i, j} : Finset (Fin n)) → x ≠ k → (x ∈ V ↔ x ∈ U)) ↔ P :=
    ⟨fun h x hx hxk => (h x hx hxk).symm, fun h x hx hxk => (h x hx hxk).symm⟩
  have hL : ∀ a : Fin 2, A (bit U k) a * localTerm N i j (setBit U k a) V =
      if a = bit V k then (if P then A (bit U k) (bit V k) * c else 0) else 0 := by
    intro a
    rw [localTerm_apply, bit_setBit_of_ne a (Ne.symm hki), bit_setBit_of_ne a (Ne.symm hkj)]
    by_cases ha : a = bit V k
    · subst ha
      by_cases hP : P
      · rw [ite_eq_left ((setBit_sdiff_eq_iff hki hkj _).mpr ⟨rfl, hP⟩), ite_eq_left rfl,
          ite_eq_left hP]
      · rw [ite_eq_right fun h => hP ((setBit_sdiff_eq_iff hki hkj _).mp h).2, ite_eq_left rfl,
          ite_eq_right hP, mul_zero]
    · rw [ite_eq_right fun h => ha ((setBit_sdiff_eq_iff hki hkj _).mp h).1, ite_eq_right ha,
        mul_zero]
  have hR : ∀ a : Fin 2, localTerm N i j U (setBit V k a) * A a (bit V k) =
      if a = bit U k then (if P then c * A (bit U k) (bit V k) else 0) else 0 := by
    intro a
    rw [localTerm_apply, bit_setBit_of_ne a (Ne.symm hki), bit_setBit_of_ne a (Ne.symm hkj)]
    have e : (U \ {i, j} = setBit V k a \ {i, j}) ↔ (a = bit U k ∧ P) := by
      rw [eq_comm, setBit_sdiff_eq_iff hki hkj, hP']
    by_cases ha : a = bit U k
    · subst ha
      by_cases hP : P
      · rw [ite_eq_left (e.mpr ⟨rfl, hP⟩), ite_eq_left rfl, ite_eq_left hP]
      · rw [ite_eq_right fun h => hP (e.mp h).2, ite_eq_left rfl, ite_eq_right hP, zero_mul]
    · rw [ite_eq_right fun h => ha (e.mp h).1, ite_eq_right ha, zero_mul]
  rw [sum_congr rfl fun a _ => hL a, sum_congr rfl fun a _ => hR a, sum_ite_eq', sum_ite_eq',
    ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)]
  split_ifs
  · ring
  · rfl

lemma siteOperator_conj_left (A : Matrix (Fin 2) (Fin 2) ℂ) (N : TwoQubitMatrix) {i j : Fin n}
    (hij : i ≠ j) :
    siteOperator A i * localTerm N i j * star (siteOperator A i) =
      localTerm ((A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * N *
        star (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) i j := by
  rw [siteOperator_eq_localTerm_left A hij, star_localTerm _ hij, localTerm_mul_of_ne _ _ hij,
    localTerm_mul_of_ne _ _ hij]

lemma siteOperator_conj_right (A : Matrix (Fin 2) (Fin 2) ℂ) (N : TwoQubitMatrix) {i j : Fin n}
    (hij : i ≠ j) :
    siteOperator A j * localTerm N i j * star (siteOperator A j) =
      localTerm (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A) * N *
        star ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A)) i j := by
  rw [siteOperator_eq_localTerm_right A hij, star_localTerm _ hij, localTerm_mul_of_ne _ _ hij,
    localTerm_mul_of_ne _ _ hij]

lemma siteOperator_conj_of_ne {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A * star A = 1)
    (N : TwoQubitMatrix) {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    siteOperator A k * localTerm N i j * star (siteOperator A k) = localTerm N i j := by
  rw [siteOperator_mul_localTerm_comm A N hki hkj, Matrix.mul_assoc, star_siteOperator,
    siteOperator_mul_siteOperator, hA, siteOperator_one, Matrix.mul_one]

lemma mul_conj_mul (P Q N : TwoQubitMatrix) :
    P * (Q * N * star Q) * star P = P * Q * N * star (P * Q) := by
  rw [star_mul]
  simp only [Matrix.mul_assoc]

def siteProduct (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : List (Fin n) → Operator n
  | [] => 1
  | k :: l => siteOperator (A k) k * siteProduct A l

def siteFactor (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (l : List (Fin n)) (k : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if k ∈ l then A k else 1

lemma siteFactor_cons_of_ne (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (l : List (Fin n))
    {k x : Fin n} (h : x ≠ k) : siteFactor A (k :: l) x = siteFactor A l x := by
  simp [siteFactor, h]

lemma siteFactor_cons_self (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (l : List (Fin n))
    (k : Fin n) : siteFactor A (k :: l) k = A k := by
  simp [siteFactor]

lemma siteFactor_of_not_mem (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) {l : List (Fin n)}
    {k : Fin n} (h : k ∉ l) : siteFactor A l k = 1 := by
  simp [siteFactor, h]

theorem siteProduct_conj_localTerm (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hA : ∀ k, A k * star (A k) = 1) (N : TwoQubitMatrix) {i j : Fin n} (hij : i ≠ j)
    (l : List (Fin n)) (hl : l.Nodup) :
    siteProduct A l * localTerm N i j * star (siteProduct A l) =
      localTerm ((siteFactor A l i ⊗ₖ siteFactor A l j) * N *
        star (siteFactor A l i ⊗ₖ siteFactor A l j)) i j := by
  induction l with
  | nil =>
    simp [siteProduct, siteFactor]
  | cons k l ih =>
    rw [List.nodup_cons] at hl
    have e : siteProduct A (k :: l) * localTerm N i j * star (siteProduct A (k :: l)) =
        siteOperator (A k) k * (siteProduct A l * localTerm N i j * star (siteProduct A l)) *
          star (siteOperator (A k) k) := by
      simp only [siteProduct, star_mul, Matrix.mul_assoc]
    rw [e, ih hl.2]
    rcases eq_or_ne k i with rfl | hki
    · rw [siteOperator_conj_left _ _ hij, siteFactor_of_not_mem A hl.1,
        siteFactor_cons_self, siteFactor_cons_of_ne A l (Ne.symm hij), mul_conj_mul,
        ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    · rcases eq_or_ne k j with rfl | hkj
      · rw [siteOperator_conj_right _ _ hij, siteFactor_of_not_mem A hl.1,
          siteFactor_cons_self, siteFactor_cons_of_ne A l hij, mul_conj_mul,
          ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      · rw [siteOperator_conj_of_ne (hA k) _ hki hkj, siteFactor_cons_of_ne A l (Ne.symm hki),
          siteFactor_cons_of_ne A l (Ne.symm hkj)]

end B0156
