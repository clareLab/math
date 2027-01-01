module

public import B0205.Permutation.MatrixUltraproduct
public import B0205.Permutation.DivisionUltraproduct
public import B0194.Rank.HughesFreeClosure
public import B0194.Rank.CyclicInjectivity

@[expose] public noncomputable section

namespace B0205

open B0194 Filter Topology MonoidAlgebra
open scoped Classical

universe u₁ u₂ u₃

variable {G : Type*} {I : Type u₁} [Group G] (ω : Ultrafilter I) {Ec : I → Type*}
  [∀ i, DivisionRing (Ec i)] {F : I → Type u₃} [∀ i, DivisionRing (F i)] {Q : I → Type u₂}
  [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] [∀ i, Nonempty (Q i)]
  (ψ : ∀ i, MonoidAlgebra (Ec i) G →+* Matrix (Q i) (Q i) (F i))

include ψ in
def coefficientMap : DivisionUltraproduct ω Ec →+* MatrixUltraproduct ω F Q :=
  DivisionUltraproduct.lift ((MatrixUltraproduct.mk ω F Q).comp
    (RingHom.pi fun i => ((ψ i).comp singleOneRingHom).comp (Pi.evalRingHom Ec i)))
    fun x hx => MatrixUltraproduct.mk_eq_zero ω F Q _ (hx.mono fun i hi => by simp [hi])

theorem coefficientMap_coe (x : ∀ i, Ec i) :
    coefficientMap ω ψ (x : DivisionUltraproduct ω Ec) =
      MatrixUltraproduct.mk ω F Q (fun i => ψ i (single 1 (x i))) :=
  DivisionUltraproduct.lift_coe _ _ _

include ψ in
def groupMap : G →* MatrixUltraproduct ω F Q :=
  (MatrixUltraproduct.mk ω F Q).toMonoidHom.comp
    (MonoidHom.pi fun i => (ψ i).toMonoidHom.comp (MonoidAlgebra.of (Ec i) G))

theorem groupMap_apply (g : G) :
    groupMap ω ψ g = MatrixUltraproduct.mk ω F Q (fun i => ψ i (single g 1)) := rfl

theorem coefficientMap_mul_groupMap (x : ∀ i, Ec i) (g : G) :
    coefficientMap ω ψ (x : DivisionUltraproduct ω Ec) * groupMap ω ψ g =
      MatrixUltraproduct.mk ω F Q (fun i => ψ i (single g (x i))) := by
  rw [coefficientMap_coe, groupMap_apply, ← map_mul]
  congr 1
  funext i
  rw [Pi.mul_apply, ← map_mul, single_mul_single, one_mul, mul_one]

theorem groupMap_mul_coefficientMap (x : ∀ i, Ec i) (g : G) :
    groupMap ω ψ g * coefficientMap ω ψ (x : DivisionUltraproduct ω Ec) =
      MatrixUltraproduct.mk ω F Q (fun i => ψ i (single g (x i))) := by
  rw [coefficientMap_coe, groupMap_apply, ← map_mul]
  congr 1
  funext i
  rw [Pi.mul_apply, ← map_mul, single_mul_single, one_mul, mul_one]

variable {E : Type*} [DivisionRing E] (c : E →+* DivisionUltraproduct ω Ec)

include ψ c in
def embedding : MonoidAlgebra E G →+* MatrixUltraproduct ω F Q :=
  liftNCRingHom ((coefficientMap ω ψ).comp c) (groupMap ω ψ) fun a g => by
    obtain ⟨x, hx⟩ := RingCon.mk'_surjective _ (c a)
    rw [RingCon.coe_mk'] at hx
    change coefficientMap ω ψ (c a) * _ = _ * coefficientMap ω ψ (c a)
    rw [← hx, coefficientMap_mul_groupMap, groupMap_mul_coefficientMap]

theorem embedding_single (g : G) (a : E) (r : ∀ i, Ec i)
    (hr : c a = (r : DivisionUltraproduct ω Ec)) :
    embedding ω ψ c (single g a) =
      MatrixUltraproduct.mk ω F Q (fun i => ψ i (single g (r i))) := by
  rw [embedding, liftNCRingHom_single, RingHom.comp_apply, hr, coefficientMap_mul_groupMap]

theorem embedding_sum {ι : Type*} (s : Finset ι) (g : ι → G) (a : ι → E)
    (r : ι → ∀ i, Ec i) (hr : ∀ t, c (a t) = (r t : DivisionUltraproduct ω Ec)) :
    embedding ω ψ c (∑ t ∈ s, single (g t) (a t)) =
      MatrixUltraproduct.mk ω F Q (fun i => ψ i (∑ t ∈ s, single (g t) (r t i))) := by
  have he : (fun i => ψ i (∑ t ∈ s, single (g t) (r t i))) =
      ∑ t ∈ s, fun i => ψ i (single (g t) (r t i)) := by
    funext i
    simp only [map_sum, Finset.sum_apply]
  rw [he, map_sum, map_sum]
  exact Finset.sum_congr rfl fun t _ => embedding_single ω ψ c _ _ _ (hr t)

theorem embedding_sum_ite {ι : Type*} (s : Finset ι) (P : ι → Prop) (g : ι → G) (a : ι → E)
    (r : ι → ∀ i, Ec i) (hr : ∀ t, c (a t) = (r t : DivisionUltraproduct ω Ec)) :
    embedding ω ψ c (∑ t ∈ s, if P t then single (g t) (a t) else 0) =
      MatrixUltraproduct.mk ω F Q
        (fun i => ψ i (∑ t ∈ s, if P t then single (g t) (r t i) else 0)) := by
  have he : (fun i => ψ i (∑ t ∈ s, if P t then single (g t) (r t i) else 0)) =
      ∑ t ∈ s, if P t then (fun i => ψ i (single (g t) (r t i))) else 0 := by
    funext i
    simp only [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  rw [he, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · exact embedding_single ω ψ c _ _ _ (hr t)
  · simp

include c in
def representative (a : E) : ∀ i, Ec i :=
  (RingCon.mk'_surjective (ultraCongruence ω Ec) (c a)).choose

theorem representative_spec (a : E) :
    c a = ((representative ω c a : ∀ i, Ec i) : DivisionUltraproduct ω Ec) := by
  have h := (RingCon.mk'_surjective (ultraCongruence ω Ec) (c a)).choose_spec
  exact h.symm

include ψ in
def liftMatrix {m n : ℕ} (A : ∀ i, Mat (MonoidAlgebra (Ec i) G) m n) :
    Mat (∀ i, Matrix (Q i) (Q i) (F i)) m n :=
  fun j k i => ψ i (A i j k)

theorem tendsto_liftMatrix {m n : ℕ} (A : ∀ i, Mat (MonoidAlgebra (Ec i) G) m n) :
    Tendsto (fun i => (rowRank (representationMatrix (ψ i) (A i)) : ℝ) / Fintype.card (Q i)) ω
      (𝓝 ((MatrixUltraproduct.rank ω F Q).rank ((liftMatrix ψ A).map
        (MatrixUltraproduct.mk ω F Q)))) :=
  MatrixUltraproduct.tendsto_rank ω F Q (liftMatrix ψ A)

section Cyclic

variable {H : Subgroup G} (χ : H →* Multiplicative ℤ) {C : Type*} [Group C]
  (b : Multiplicative ℤ →* C) (T : Finset H) {m n l s : ℕ} (a : H → Mat E m n)
  (e : Fin l ≃ Fin m × C) (f : Fin s ≃ Fin n × C)

theorem embedding_cyclicExpansion :
    (cyclicExpansion χ b T a e f).map (embedding ω ψ c) =
      (liftMatrix ψ fun i => cyclicExpansion χ b T
        (fun g j k => representative ω c (a g j k) i) e f).map (MatrixUltraproduct.mk ω F Q) := by
  refine Matrix.ext fun j k => ?_
  simp only [Matrix.map_apply, cyclicExpansion]
  exact embedding_sum_ite ω ψ c T (fun g => b (χ g) * (f k).2 = (e j).2) (fun g => (g : G))
    (fun g => a g (e j).1 (f k).1) (fun g => representative ω c (a g (e j).1 (f k).1))
    (fun g => representative_spec ω c _)

theorem embedding_subgroupSum :
    (subgroupSum (G := G) T a).map (embedding ω ψ c) =
      (liftMatrix ψ fun i => subgroupSum (G := G) T
        (fun g j k => representative ω c (a g j k) i)).map (MatrixUltraproduct.mk ω F Q) := by
  refine Matrix.ext fun j k => ?_
  simp only [Matrix.map_apply, subgroupSum]
  exact embedding_sum ω ψ c T (fun g => (g : G)) (fun g => a g j k)
    (fun g => representative ω c (a g j k)) (fun g => representative_spec ω c _)

end Cyclic

theorem exists_hughesFree_of_embedding
    (hc : ∀ H : Subgroup G, H ≠ ⊥ → H.FG → ∃ χ : H →* Multiplicative ℤ,
      Function.Surjective χ ∧
        CyclicInvariant ((MatrixUltraproduct.rank ω F Q).comap (embedding ω ψ c)) χ) :
    ∃ (D : Type (max u₁ u₂ u₃)) (_ : DivisionRing D) (φ : MonoidAlgebra E G →+* D),
      IsHughesFree E G D φ ∧ ∀ m n (A : Mat (MonoidAlgebra E G) m n),
        (MatrixUltraproduct.rank ω F Q).rank (A.map (embedding ω ψ c)) = rowRank (A.map φ) := by
  have hz : ∀ n (A : Mat (MatrixUltraproduct ω F Q) n n),
      (MatrixUltraproduct.rank ω F Q).rank A = 0 → A = 0 :=
    fun _ A => (MatrixUltraproduct.faithful ω F Q A).mp
  have hu : ∀ n (A : Mat (MatrixUltraproduct ω F Q) n n),
      (MatrixUltraproduct.rank ω F Q).rank A = n → IsUnit A :=
    fun _ A => (MatrixUltraproduct.isUnit_iff ω F Q A).mpr
  exact exists_hughesFree_of_cyclicInvariant _ _ (injective_of_cyclicInvariant _ _ hz hu hc) hz hu
    hc

def ultraMatrix {m n : ℕ} (A : ∀ i, Mat (MonoidAlgebra (Ec i) G) m n) (T : Finset G) :
    Mat (MonoidAlgebra (DivisionUltraproduct ω Ec) G) m n :=
  fun j k => ∑ g ∈ T, single g (((fun i => (A i j k).coeff g : ∀ i, Ec i)) :
    DivisionUltraproduct ω Ec)

omit [Group G] in
theorem sum_single_of_support_subset {K : Type*} [DivisionRing K] (x : MonoidAlgebra K G)
    {T : Finset G} (hT : x.coeff.support ⊆ T) :
    ∑ g ∈ T, single g (x.coeff g) = x := by
  rw [← Finsupp.sum_of_support_subset x.coeff hT (fun g a => single g a)
    (fun _ _ => single_zero _)]
  exact x.sum_coeff_single

theorem map_ultraMatrix {m n : ℕ} (A : ∀ i, Mat (MonoidAlgebra (Ec i) G) m n) (T : Finset G)
    (hT : ∀ i j k, (A i j k).coeff.support ⊆ T) :
    (ultraMatrix ω A T).map (embedding ω ψ (RingHom.id _)) =
      (liftMatrix ψ A).map (MatrixUltraproduct.mk ω F Q) := by
  refine Matrix.ext fun j k => ?_
  have h := embedding_sum ω ψ (RingHom.id _) T id
    (fun g => ((fun i => (A i j k).coeff g : ∀ i, Ec i) : DivisionUltraproduct ω Ec))
    (fun g i => (A i j k).coeff g) fun _ => rfl
  refine h.trans ?_
  change _ = MatrixUltraproduct.mk ω F Q (fun i => ψ i (A i j k))
  congr 1
  funext i
  exact congrArg (ψ i) (sum_single_of_support_subset _ (hT i j k))

end B0205
