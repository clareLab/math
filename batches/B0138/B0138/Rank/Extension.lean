module

public import B0138.Bias.Jensen
public import B0138.Rank.Partition
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0138

open Finset B0055 B0055.Statements

variable {F K : Type} [Field F] [Field K] [Algebra F K] {n d : ℕ}

noncomputable def extendScalars (T : (Fin d → Fin n → F) →ₘₗ[F] F) :
    (Fin d → Fin n → K) →ₘₗ[K] K :=
  ∑ i : Fin d → Fin n, algebraMap F K (T fun j => Pi.single (i j) 1) •
    (MultilinearMap.mkPiAlgebra K (Fin d) K).compLinearMap fun j => LinearMap.proj (i j)

theorem extendScalars_apply (T : (Fin d → Fin n → F) →ₘₗ[F] F) (x : Fin d → Fin n → K) :
    extendScalars (K := K) T x =
      ∑ i : Fin d → Fin n, algebraMap F K (T fun j => Pi.single (i j) 1) * ∏ j, x j (i j) := by
  simp [extendScalars, MultilinearMap.mkPiAlgebra_apply]

theorem multilinearMap_apply_eq_sum {R : Type} [CommRing R]
    (T : (Fin d → Fin n → R) →ₘₗ[R] R) (x : Fin d → Fin n → R) :
    T x = ∑ i : Fin d → Fin n, T (fun j => Pi.single (i j) 1) * ∏ j, x j (i j) := by
  have hx : x = fun j => ∑ k, x j k • (Pi.single k 1 : Fin n → R) := by
    funext j k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [MultilinearMap.map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
  simp only [RingHom.id_apply]

def extendVector (n : ℕ) : (Fin n → F) →ₗ[F] (Fin n → K) :=
  (Algebra.linearMap F K).compLeft (Fin n)

theorem extendVector_apply (x : Fin n → F) (k : Fin n) :
    extendVector (K := K) n x k = algebraMap F K (x k) :=
  rfl

theorem extendScalars_extendVector (T : (Fin d → Fin n → F) →ₘₗ[F] F) (x : Fin d → Fin n → F) :
    extendScalars (K := K) T (fun j => extendVector n (x j)) = algebraMap F K (T x) := by
  rw [extendScalars_apply, multilinearMap_apply_eq_sum T x, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, map_prod]
  rfl

noncomputable def basisEmbedding {l : ℕ} (b : Module.Basis (Fin l) F K)
    (c : Fin l → Fin n → F) : Fin n → K :=
  fun k => b.equivFun.symm fun a => c a k

theorem basisEmbedding_injective {l : ℕ} (b : Module.Basis (Fin l) F K) :
    Function.Injective (basisEmbedding (n := n) b) := by
  intro c c' h
  funext a k
  have h1 := congrFun h k
  exact congrFun (b.equivFun.symm.injective h1) a

theorem basisEmbedding_eq_sum {l : ℕ} (b : Module.Basis (Fin l) F K) (c : Fin l → Fin n → F) :
    basisEmbedding b c = ∑ a, b a • extendVector n (c a) := by
  funext k
  simp only [basisEmbedding, Module.Basis.equivFun_symm_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, extendVector_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [Algebra.smul_def, mul_comm]

theorem extendScalars_basisEmbedding {l : ℕ} (b : Module.Basis (Fin l) F K)
    (T : (Fin d → Fin n → F) →ₘₗ[F] F) (c : Fin d → Fin l → Fin n → F) :
    extendScalars (K := K) T (fun j => basisEmbedding b (c j)) =
      ∑ r : Fin d → Fin l, (∏ j, b (r j)) * algebraMap F K (T fun j => c j (r j)) := by
  simp only [basisEmbedding_eq_sum]
  rw [MultilinearMap.map_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [MultilinearMap.map_smul_univ, extendScalars_extendVector, smul_eq_mul]
  simp only [RingHom.id_apply]

def tripleEquiv (Y : Type) : (Fin 3 → Y) ≃ Y × Y × Y where
  toFun h := (h 0, h 1, h 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv h := by
    funext j
    fin_cases j <;> rfl
  right_inv p := rfl

theorem snoc_apply_comp {Y Z : Type} (g : Fin 3 → Y → Z) (w : Y → Z) (r : Fin 4 → Y) :
    (fun j => Fin.snoc (α := fun _ => Y → Z) g w j (r j)) =
      Fin.snoc (α := fun _ => Z) (fun i => g i (r i.castSucc)) (w (r (Fin.last 3))) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

theorem pow_le_ratio_extendScalars {l : ℕ} (b : Module.Basis (Fin (l + 1)) F K) [Fintype F]
    [Fintype K] [DecidableEq F] [DecidableEq K] (T : (Fin 4 → Fin n → F) →ₘₗ[F] F) :
    ((#(univ.filter fun h : Fin 3 → Fin n → F => ∀ y, T (Fin.snoc h y) = 0) : ℝ) /
        ((Fintype.card F : ℝ) ^ n) ^ 3) ^ ((l + 1) ^ 3) ≤
      (#(univ.filter fun h : Fin 3 → Fin n → K =>
          ∀ y, extendScalars T (Fin.snoc h y) = 0) : ℝ) /
        (((Fintype.card F : ℝ) ^ n) ^ (l + 1)) ^ 3 := by
  let Φ : (Fin n → F) → (Fin n → F) → (Fin n → F) → Prop := fun x y z =>
    ∀ v, T (Fin.snoc ![x, y, z] v) = 0
  have hJ := card_filter_triple_ratio_le Φ l
  have hW : (Fintype.card (Fin n → F) : ℝ) = (Fintype.card F : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  rw [hW] at hJ
  have e0 : #(univ.filter fun h : Fin 3 → Fin n → F => ∀ y, T (Fin.snoc h y) = 0) =
      #(univ.filter fun p : (Fin n → F) × (Fin n → F) × (Fin n → F) =>
        Φ p.1 p.2.1 p.2.2) := by
    refine card_equiv (tripleEquiv _) fun h => ?_
    have hh : ![h 0, h 1, h 2] = h := (tripleEquiv _).left_inv h
    simp only [mem_filter, mem_univ, true_and]
    show _ ↔ ∀ v, T (Fin.snoc ![h 0, h 1, h 2] v) = 0
    rw [hh]
  rw [e0]
  refine hJ.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  let e := basisEmbedding (n := n) b
  let f : (Fin (l + 1) → Fin n → F) × (Fin (l + 1) → Fin n → F) × (Fin (l + 1) → Fin n → F) →
      Fin 3 → Fin n → K := fun p i => e (![p.1, p.2.1, p.2.2] i)
  have hinj : Set.InjOn f Set.univ := by
    intro p _ p' _ hpp
    have h0 := basisEmbedding_injective b (congrFun hpp 0)
    have h1 := basisEmbedding_injective b (congrFun hpp 1)
    have h2 := basisEmbedding_injective b (congrFun hpp 2)
    exact Prod.ext h0 (Prod.ext h1 h2)
  have hmaps : ∀ p ∈ univ.filter fun p : (Fin (l + 1) → Fin n → F) ×
      (Fin (l + 1) → Fin n → F) × (Fin (l + 1) → Fin n → F) =>
        ∀ a b d, Φ (p.1 a) (p.2.1 b) (p.2.2 d),
      f p ∈ univ.filter fun h : Fin 3 → Fin n → K =>
        ∀ y, extendScalars T (Fin.snoc h y) = 0 := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    intro w
    let wc : Fin (l + 1) → Fin n → F := fun a k => b.equivFun (w k) a
    have hw : e wc = w := funext fun k => b.equivFun.symm_apply_apply (w k)
    let g : Fin 3 → Fin (l + 1) → Fin n → F := ![p.1, p.2.1, p.2.2]
    have hc : Fin.snoc (f p) w = fun j => e (Fin.snoc (α := fun _ => Fin (l + 1) → Fin n → F)
        g wc j) := by
      rw [← hw]
      exact (Fin.comp_snoc e g wc).symm
    rw [hc, extendScalars_basisEmbedding]
    refine sum_eq_zero fun r _ => ?_
    rw [snoc_apply_comp g wc r]
    have hg : (fun i => g i (r i.castSucc)) =
        ![p.1 (r (Fin.castSucc 0)), p.2.1 (r (Fin.castSucc 1)), p.2.2 (r (Fin.castSucc 2))] := by
      funext i
      fin_cases i <;> rfl
    rw [hg, show T _ = 0 from hp _ _ _ _, map_zero, mul_zero]
  have hle := card_le_card_of_injOn f (fun p hp => hmaps p hp) (fun p _ p' _ hpp =>
    hinj (Set.mem_univ p) (Set.mem_univ p') hpp)
  exact_mod_cast hle

theorem partitionRankLE_of_extendScalars {l : ℕ} (b : Module.Basis (Fin l) F K) (hd : 2 ≤ d)
    (T : (Fin d → Fin n → F) →ₘₗ[F] F) {R : ℕ}
    (hR : PartitionRankLE (⇑(extendScalars (K := K) T)) R) : PartitionRankLE (⇑T) (R * l) := by
  obtain ⟨A, a, bb, hA, hT⟩ := hR
  obtain ⟨q0, hq0⟩ : ∃ q, b.repr 1 q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : b.repr (1 : K) = 0 := Finsupp.ext hcon
    exact one_ne_zero (b.repr.injective (h1.trans (map_zero _).symm))
  let π : K →ₗ[F] F := (b.repr 1 q0)⁻¹ • b.coord q0
  have hπ : π 1 = 1 := by
    simp only [π, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hq0
  have hπa : ∀ c : F, π (algebraMap F K c) = c := fun c => by
    rw [Algebra.algebraMap_eq_smul_one (A := K) c, map_smul, hπ, smul_eq_mul, mul_one]
  let ι := extendVector (F := F) (K := K) n
  let fa : Fin R × Fin l → (Fin d → Fin n → F) → F := fun q h =>
    b.coord q.2 (a q.1 fun i => ι (h i))
  let fb : Fin R × Fin l → (Fin d → Fin n → F) → F := fun q h =>
    π (b q.2 * bb q.1 fun i => ι (h i))
  have key : ∀ h, T h = ∑ q, fa q h * fb q h := by
    intro h
    rw [Fintype.sum_prod_type, ← hπa (T h), ← extendScalars_extendVector T h, hT, map_sum]
    refine sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← b.sum_repr (a j fun i => extendVector (F := F) (K := K) n (h i))]
    rw [Finset.sum_mul, map_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
    rfl
  have hPR := partitionRankLE_of_sum_mul hd (fun q => A q.1) fa fb (fun q => hA q.1)
    (fun q => IsMultilinearOn.of_multilinearMap (A q.1)
      ((b.coord q.2).compMultilinearMap (((a q.1).restrictScalars F).compLinearMap
        fun _ => ι)))
    (fun q => IsMultilinearOn.of_multilinearMap (A q.1)ᶜ
      ((π.comp (LinearMap.mulLeft F (b q.2))).compMultilinearMap
        (((bb q.1).restrictScalars F).compLinearMap fun _ => ι)))
    key
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hPR

end B0138
