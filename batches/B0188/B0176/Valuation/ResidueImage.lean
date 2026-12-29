module

public import B0176.Valuation.IntegralFactorization
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

noncomputable section

namespace B0176

open Matrix

namespace Series

universe u v w z

section Letters

variable {B : Type u} {X : Type w}

def ofRightQuotients [Zero B] (F : X → Series B X) : Series B X :=
  ⟨fun w => match w.reverse with
    | [] => 0
    | x :: w' => (F x).coeff w'.reverse⟩

theorem coeff_ofRightQuotients_nil [Zero B] (F : X → Series B X) :
    (ofRightQuotients F).coeff [] = 0 := rfl

theorem rightQuotient_ofRightQuotients [Zero B] (F : X → Series B X) (x : X) :
    rightQuotient x (ofRightQuotients F) = F x := by
  ext w
  show (match (w ++ [x]).reverse with
    | [] => 0
    | y :: w' => (F y).coeff w'.reverse) = (F x).coeff w
  simp

theorem ext_rightQuotient {f g : Series B X} (h0 : f.coeff [] = g.coeff [])
    (h : ∀ x, rightQuotient x f = rightQuotient x g) : f = g := by
  ext w
  rcases List.eq_nil_or_concat' w with rfl | ⟨L, b, rfl⟩
  · exact h0
  · exact congrArg (fun s => Series.coeff s L) (h b)

end Letters

section Residue

variable {K : Type u} [Field K] {X : Type w} (W : Subring K) {k : Type z} [Field k]
  (ψ : W →+* k)

open scoped Classical in
def residue (x : K) : k := if h : x ∈ W then ψ ⟨x, h⟩ else 0

theorem residue_of_mem {x : K} (hx : x ∈ W) : residue W ψ x = ψ ⟨x, hx⟩ := by
  simp only [residue, hx, dite_true]

theorem residue_zero : residue W ψ 0 = 0 := by
  rw [residue_of_mem W ψ W.zero_mem]
  exact map_zero ψ

theorem residue_one : residue W ψ 1 = 1 := by
  rw [residue_of_mem W ψ W.one_mem]
  exact map_one ψ

theorem residue_add {x y : K} (hx : x ∈ W) (hy : y ∈ W) :
    residue W ψ (x + y) = residue W ψ x + residue W ψ y := by
  rw [residue_of_mem W ψ (W.add_mem hx hy), residue_of_mem W ψ hx, residue_of_mem W ψ hy,
    ← map_add]
  rfl

theorem residue_mul {x y : K} (hx : x ∈ W) (hy : y ∈ W) :
    residue W ψ (x * y) = residue W ψ x * residue W ψ y := by
  rw [residue_of_mem W ψ (W.mul_mem hx hy), residue_of_mem W ψ hx, residue_of_mem W ψ hy,
    ← map_mul]
  rfl

theorem residue_neg {x : K} (hx : x ∈ W) : residue W ψ (-x) = -residue W ψ x := by
  rw [residue_of_mem W ψ (W.neg_mem hx), residue_of_mem W ψ hx, ← map_neg]
  rfl

theorem residue_sum {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ W) :
    residue W ψ (∑ i ∈ s, f i) = ∑ i ∈ s, residue W ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact residue_zero W ψ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      residue_add W ψ (hf a) (W.sum_mem fun i _ => hf i), ih]

def IsIntegralIn (f : Series K X) : Prop := ∀ w, f.coeff w ∈ W

def residueSeries (f : Series K X) : Series k X := ⟨fun w => residue W ψ (f.coeff w)⟩

variable {W}

theorem coeff_residueSeries (f : Series K X) (w : List X) :
    (residueSeries W ψ f).coeff w = residue W ψ (f.coeff w) := rfl

theorem IsIntegralIn.add {f g : Series K X} (hf : IsIntegralIn W f) (hg : IsIntegralIn W g) :
    IsIntegralIn W (f + g) := fun w => W.add_mem (hf w) (hg w)

theorem IsIntegralIn.mul {f g : Series K X} (hf : IsIntegralIn W f) (hg : IsIntegralIn W g) :
    IsIntegralIn W (f * g) := fun w => by
  rw [coeff_mul]
  exact W.sum_mem fun i _ => W.mul_mem (hf _) (hg _)

theorem IsIntegralIn.sum {ι : Type*} (s : Finset ι) {f : ι → Series K X}
    (hf : ∀ i, IsIntegralIn W (f i)) : IsIntegralIn W (∑ i ∈ s, f i) := fun w => by
  rw [coeff_sum]
  exact W.sum_mem fun i _ => hf i w

theorem isIntegralIn_zero : IsIntegralIn W (0 : Series K X) := fun _ => W.zero_mem

theorem IsIntegralIn.rightQuotient {f : Series K X} (hf : IsIntegralIn W f) (x : X) :
    IsIntegralIn W (rightQuotient x f) := fun w => hf (w ++ [x])

theorem isIntegralIn_of_rightQuotient {f : Series K X} (h0 : f.coeff [] ∈ W)
    (h : ∀ x, IsIntegralIn W (Series.rightQuotient x f)) : IsIntegralIn W f := by
  intro w
  rcases List.eq_nil_or_concat' w with rfl | ⟨L, b, rfl⟩
  · exact h0
  · exact h b L

theorem residueSeries_add {f g : Series K X} (hf : IsIntegralIn W f) (hg : IsIntegralIn W g) :
    residueSeries W ψ (f + g) = residueSeries W ψ f + residueSeries W ψ g := by
  ext w
  exact residue_add W ψ (hf w) (hg w)

theorem residueSeries_mul {f g : Series K X} (hf : IsIntegralIn W f) (hg : IsIntegralIn W g) :
    residueSeries W ψ (f * g) = residueSeries W ψ f * residueSeries W ψ g := by
  ext w
  rw [coeff_residueSeries, coeff_mul, coeff_mul,
    residue_sum W ψ _ _ fun i => W.mul_mem (hf _) (hg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [residue_mul W ψ (hf _) (hg _)]
  rfl

theorem residueSeries_sum {ι : Type*} (s : Finset ι) {f : ι → Series K X}
    (hf : ∀ i, IsIntegralIn W (f i)) :
    residueSeries W ψ (∑ i ∈ s, f i) = ∑ i ∈ s, residueSeries W ψ (f i) := by
  ext w
  rw [coeff_residueSeries, coeff_sum, coeff_sum, residue_sum W ψ _ _ fun i => hf i w]
  rfl

theorem residueSeries_zero : residueSeries W ψ (0 : Series K X) = 0 := by
  ext w
  exact residue_zero W ψ

theorem rightQuotient_residueSeries (x : X) (f : Series K X) :
    rightQuotient x (residueSeries W ψ f) = residueSeries W ψ (rightQuotient x f) := rfl

variable {ψ}

theorem exists_integralIn_lift (hψ : Function.Surjective ψ) (g : Series k X) :
    ∃ f : Series K X, IsIntegralIn W f ∧ residueSeries W ψ f = g := by
  choose c hc using fun w => hψ (g.coeff w)
  refine ⟨⟨fun w => (c w : K)⟩, fun w => (c w).2, ?_⟩
  ext w
  rw [coeff_residueSeries, residue_of_mem W ψ (c w).2]
  exact hc w

variable (W ψ)

variable {m r : ℕ} (P : Mat (Series K X) m r)

def preimageAt (n : ℕ) : Set (Fin r → Series K X) :=
  {y | (∀ i, IsIntegralIn W ((P *ᵥ y) i)) ∧ ConstantsVanish n (coeffs y)}

def residueVec (u : Fin m → Series K X) : Fin m → Series k X := fun i => residueSeries W ψ (u i)

def residueImage (n : ℕ) : Set (Fin m → Series k X) :=
  (fun y => residueVec W ψ (P *ᵥ y)) '' preimageAt W P n

def residueTail : Set (Fin m → Series k X) :=
  {h | h ∈ residueImage W ψ P 0 ∧ coeffVec h [] = 0 ∧
    ∀ x, (fun i => rightQuotient x (h i)) ∈ residueImage W ψ P 0}

variable {W ψ P}

theorem mulVec_mul_right (y : Fin r → Series K X) (g : Series K X) :
    (P *ᵥ fun j => y j * g) = fun i => (P *ᵥ y) i * g := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

theorem coeffVec_mulVec_nil {b l : ℕ} {B : Type*} [Ring B] (U : Matrix (Fin b) (Fin l) (Series B X))
    (f : Fin l → Series B X) : coeffVec (U *ᵥ f) [] = coeffMatrix U [] *ᵥ coeffVec f [] := by
  rw [coeffVec_mulVec]
  simp

theorem coeff_mul_nil {B : Type*} [Ring B] (f g : Series B X) :
    (f * g).coeff [] = f.coeff [] * g.coeff [] := by
  rw [coeff_mul]
  simp

theorem zero_mem_preimageAt (n : ℕ) : (0 : Fin r → Series K X) ∈ preimageAt W P n :=
  ⟨fun i => by rw [Matrix.mulVec_zero]; exact isIntegralIn_zero, fun _ _ => rfl⟩

theorem add_mem_preimageAt {n : ℕ} {y z : Fin r → Series K X} (hy : y ∈ preimageAt W P n)
    (hz : z ∈ preimageAt W P n) : y + z ∈ preimageAt W P n := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [Matrix.mulVec_add]
    exact (hy.1 i).add (hz.1 i)
  · show (y i + z i).coeff [] = 0
    rw [coeff_add, show (y i).coeff [] = 0 from hy.2 i hi, show (z i).coeff [] = 0 from hz.2 i hi,
      add_zero]

theorem mul_mem_preimageAt {n : ℕ} {y : Fin r → Series K X} (hy : y ∈ preimageAt W P n)
    {g : Series K X} (hg : IsIntegralIn W g) : (fun j => y j * g) ∈ preimageAt W P n := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [mulVec_mul_right]
    exact (hy.1 i).mul hg
  · show (y i * g).coeff [] = 0
    rw [coeff_mul_nil, show (y i).coeff [] = 0 from hy.2 i hi, zero_mul]

theorem sum_mem_preimageAt {n : ℕ} {ι : Type*} (s : Finset ι) {y : ι → Fin r → Series K X}
    (hy : ∀ t, y t ∈ preimageAt W P n) {g : ι → Series K X} (hg : ∀ t, IsIntegralIn W (g t)) :
    (fun j => ∑ t ∈ s, y t j * g t) ∈ preimageAt W P n ∧
      residueVec W ψ (P *ᵥ fun j => ∑ t ∈ s, y t j * g t) =
        fun i => ∑ t ∈ s, residueVec W ψ (P *ᵥ y t) i * residueSeries W ψ (g t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : (fun j => ∑ t ∈ (∅ : Finset ι), y t j * g t) = 0 := by
      funext j
      simp
    rw [e]
    refine ⟨zero_mem_preimageAt n, ?_⟩
    funext i
    simp only [Matrix.mulVec_zero, Finset.sum_empty, residueVec, Pi.zero_apply]
    exact residueSeries_zero ψ
  | insert a s ha ih =>
    have e : (fun j => ∑ t ∈ insert a s, y t j * g t) =
        (fun j => y a j * g a) + fun j => ∑ t ∈ s, y t j * g t := by
      funext j
      rw [Finset.sum_insert ha]
      rfl
    rw [e]
    have h1 := mul_mem_preimageAt (hy a) (hg a)
    refine ⟨add_mem_preimageAt h1 ih.1, ?_⟩
    funext i
    rw [Finset.sum_insert ha, ← congrFun ih.2 i]
    simp only [residueVec, Matrix.mulVec_add, Pi.add_apply]
    rw [residueSeries_add ψ (h1.1 i) (ih.1.1 i), mulVec_mul_right,
      residueSeries_mul ψ ((hy a).1 i) (hg a)]

theorem add_mem_residueImage {n : ℕ} {h h' : Fin m → Series k X}
    (hh : h ∈ residueImage W ψ P n) (hh' : h' ∈ residueImage W ψ P n) :
    h + h' ∈ residueImage W ψ P n := by
  obtain ⟨y, hy, rfl⟩ := hh
  obtain ⟨y', hy', rfl⟩ := hh'
  refine ⟨y + y', add_mem_preimageAt hy hy', ?_⟩
  funext i
  simp only [residueVec, Matrix.mulVec_add, Pi.add_apply]
  exact residueSeries_add ψ (hy.1 i) (hy'.1 i)

theorem mul_mem_residueImage (hψ : Function.Surjective ψ) {n : ℕ} {h : Fin m → Series k X}
    (hh : h ∈ residueImage W ψ P n) (g : Series k X) :
    (fun i => h i * g) ∈ residueImage W ψ P n := by
  obtain ⟨y, hy, rfl⟩ := hh
  obtain ⟨f, hf, rfl⟩ := exists_integralIn_lift (W := W) hψ g
  refine ⟨fun j => y j * f, mul_mem_preimageAt hy hf, ?_⟩
  funext i
  simp only [residueVec]
  rw [mulVec_mul_right, residueSeries_mul ψ (hy.1 i) hf]

variable (ψ) in
theorem zero_mem_residueImage (n : ℕ) : (0 : Fin m → Series k X) ∈ residueImage W ψ P n := by
  refine ⟨0, zero_mem_preimageAt n, ?_⟩
  funext i
  simp only [residueVec, Matrix.mulVec_zero, Pi.zero_apply]
  exact residueSeries_zero ψ

theorem residueImage_mono {n : ℕ} {h : Fin m → Series k X} (hh : h ∈ residueImage W ψ P n) :
    h ∈ residueImage W ψ P 0 := by
  obtain ⟨y, hy, rfl⟩ := hh
  exact ⟨y, ⟨hy.1, fun _ h => absurd h (Nat.not_lt_zero _)⟩, rfl⟩

theorem sum_mem_residueImage (hψ : Function.Surjective ψ) {n : ℕ} {ι : Type*} (s : Finset ι)
    {h : ι → Fin m → Series k X} (hh : ∀ t, h t ∈ residueImage W ψ P n) (g : ι → Series k X) :
    (fun i => ∑ t ∈ s, h t i * g t) ∈ residueImage W ψ P n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : (fun i => ∑ t ∈ (∅ : Finset ι), h t i * g t) = 0 := by
      funext i
      simp
    rw [e]
    exact zero_mem_residueImage ψ n
  | insert a s ha ih =>
    have e : (fun i => ∑ t ∈ insert a s, h t i * g t) =
        (fun i => h a i * g a) + fun i => ∑ t ∈ s, h t i * g t := by
      funext i
      rw [Finset.sum_insert ha]
      rfl
    rw [e]
    exact add_mem_residueImage (mul_mem_residueImage hψ (hh a) (g a)) ih

theorem rightQuotient_mulVec_of_nil {b l : ℕ} {B : Type*} [Ring B]
    (U : Matrix (Fin b) (Fin l) (Series B X)) {y : Fin l → Series B X} (h0 : coeffVec y [] = 0)
    (x : X) : (fun i => rightQuotient x ((U *ᵥ y) i)) = U *ᵥ fun j => rightQuotient x (y j) := by
  rw [rightQuotient_mulVec]
  have hC : (fun j => C ((y j).coeff []) : Fin l → Series B X) = 0 := by
    funext j
    rw [show (y j).coeff [] = 0 from congrFun h0 j]
    ext w
    simp [coeff_C]
  rw [hC, Matrix.mulVec_zero, add_zero]

theorem residueVec_mem_residueTail {y : Fin r → Series K X} (hy : y ∈ preimageAt W P 0)
    (h0 : coeffVec y [] = 0) : residueVec W ψ (P *ᵥ y) ∈ residueTail W ψ P := by
  refine ⟨⟨y, hy, rfl⟩, ?_, fun x => ?_⟩
  · funext i
    show residue W ψ (((P *ᵥ y) i).coeff []) = 0
    have := congrFun (coeffVec_mulVec_nil P y) i
    rw [show ((P *ᵥ y) i).coeff [] = coeffVec (P *ᵥ y) [] i from rfl, this, h0,
      Matrix.mulVec_zero]
    exact residue_zero W ψ
  · have e := rightQuotient_mulVec_of_nil P h0 x
    refine ⟨fun j => rightQuotient x (y j), ⟨fun i => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      ?_⟩
    · rw [← congrFun e i]
      exact (hy.1 i).rightQuotient x
    · funext i
      simp only [residueVec]
      rw [← congrFun e i, rightQuotient_residueSeries]

theorem add_mem_residueTail {h h' : Fin m → Series k X} (hh : h ∈ residueTail W ψ P)
    (hh' : h' ∈ residueTail W ψ P) : h + h' ∈ residueTail W ψ P := by
  refine ⟨add_mem_residueImage hh.1 hh'.1, ?_, fun x => ?_⟩
  · rw [show coeffVec (h + h') [] = coeffVec h [] + coeffVec h' [] from rfl, hh.2.1, hh'.2.1,
      add_zero]
  · have e : (fun i => rightQuotient x ((h + h') i)) =
        (fun i => rightQuotient x (h i)) + fun i => rightQuotient x (h' i) := by
      funext i
      ext w
      rfl
    rw [e]
    exact add_mem_residueImage (hh.2.2 x) (hh'.2.2 x)

theorem rightQuotient_mul_C {B : Type*} [Ring B] (x : X) (f : Series B X) (c : B) :
    rightQuotient x (f * C c) = rightQuotient x f * C c := by
  ext w
  rw [coeff_rightQuotient, coeff_mul_C, coeff_mul_C, coeff_rightQuotient]

theorem mul_C_mem_residueTail (hψ : Function.Surjective ψ) {h : Fin m → Series k X}
    (hh : h ∈ residueTail W ψ P) (c : k) : (fun i => h i * C c) ∈ residueTail W ψ P := by
  refine ⟨mul_mem_residueImage hψ hh.1 _, ?_, fun x => ?_⟩
  · funext i
    show (h i * C c).coeff [] = 0
    rw [coeff_mul_C, show (h i).coeff [] = 0 from congrFun hh.2.1 i, zero_mul]
  · have e : (fun i => rightQuotient x (h i * C c)) = fun i => rightQuotient x (h i) * C c := by
      funext i
      exact rightQuotient_mul_C x (h i) c
    rw [e]
    exact mul_mem_residueImage hψ (hh.2.2 x) _

variable {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {v : AddValuation K (WithTop Γ)}

theorem exists_relation_residueTail {ι : Type*} [Fintype ι] (hι : r < Fintype.card ι)
    (hVW : ∀ x : K, 0 ≤ v x → x ∈ W) (h : ι → Fin m → Series k X)
    (hh : ∀ t, h t ∈ residueImage W ψ P 0) :
    ∃ c : ι → k, c ≠ 0 ∧ (fun i => ∑ t, h t i * C (c t)) ∈ residueTail W ψ P := by
  choose y hy hyh using hh
  let cst : ι → Fin r → K := fun t => coeffVec (y t) []
  have hnli : ¬ LinearIndependent K cst := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fin_fun] at this
    omega
  obtain ⟨μ, hμ, t₀, ht₀⟩ := Fintype.not_linearIndependent_iff.mp hnli
  have : Nonempty ι := ⟨t₀⟩
  obtain ⟨t₁, hmin⟩ := Finite.exists_min fun t => v (μ t)
  have ht₁ : μ t₁ ≠ 0 := by
    intro h0
    have h1 := hmin t₀
    rw [h0, v.map_zero, top_le_iff, v.top_iff] at h1
    exact ht₀ h1
  let μ' : ι → K := fun t => μ t * (μ t₁)⁻¹
  have hμ'W : ∀ t, μ' t ∈ W := fun t =>
    hVW _ ((mul_inv_mem_integer_iff ht₁).mpr (hmin t))
  let g : ι → Series K X := fun t => C (μ' t)
  have hg : ∀ t, IsIntegralIn W (g t) := by
    intro t w
    simp only [g, coeff_C]
    split_ifs
    · exact hμ'W t
    · exact W.zero_mem
  obtain ⟨hmem, hres⟩ := sum_mem_preimageAt (W := W) (ψ := ψ) (P := P) Finset.univ hy hg
  have h0 : coeffVec (fun j => ∑ t, y t j * g t) [] = 0 := by
    funext j
    show (∑ t, y t j * g t).coeff [] = 0
    rw [coeff_sum]
    have e : ∑ t, (y t j * g t).coeff [] = (μ t₁)⁻¹ * (∑ t, μ t • cst t) j := by
      rw [Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [g, coeff_mul_C, cst, coeffVec, Pi.smul_apply, smul_eq_mul, μ']
      ring
    rw [e, hμ, Pi.zero_apply, mul_zero]
  refine ⟨fun t => residue W ψ (μ' t), fun hc => ?_, ?_⟩
  · have := congrFun hc t₁
    simp only [μ', mul_inv_cancel₀ ht₁, residue_one, Pi.zero_apply] at this
    exact one_ne_zero this
  · have e : (fun i => ∑ t, h t i * C (residue W ψ (μ' t))) =
        residueVec W ψ (P *ᵥ fun j => ∑ t, y t j * g t) := by
      rw [hres]
      funext i
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← hyh t]
      congr 1
      ext w
      simp only [g, coeff_residueSeries, coeff_C]
      split_ifs
      · rfl
      · exact (residue_zero W ψ).symm
    rw [e]
    exact residueVec_mem_residueTail hmem h0

end Residue

end Series

end B0176
