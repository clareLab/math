module

public import B0194.Analysis.AffiliatedRank
public import B0194.Rank.GroupAlgebraRegularity
public import B0194.Rank.IntegralClosureRank

@[expose] public noncomputable section

namespace B0194.GroupVonNeumannAlgebra

open ContinuousLinearMap

variable {G : Type*} [Group G] {m n : ℕ}

def convolution (a : MonoidAlgebra ℂ G) : Bounded G :=
  ⟨convolveCLM (Matrix.of fun _ _ => a), convolveCLM_commutes _⟩

theorem convolution_apply (a : MonoidAlgebra ℂ G) (x : L2 (Fin 1 × G)) (i : Fin 1) (g : G) :
    ((convolution a).val x : Fin 1 × G → ℂ) (i, g) =
      lmul a (fun h => (x : Fin 1 × G → ℂ) (i, h)) g := by
  change (convolveCLM (Matrix.of fun (_ _ : Fin 1) => a) x : Fin 1 × G → ℂ) (i, g) = _
  rw [convolveCLM_apply, convolve_eq_sum_lmul, Fintype.sum_unique,
    Subsingleton.elim i (default : Fin 1)]
  rfl

def convolutionHom (G : Type*) [Group G] : MonoidAlgebra ℂ G →+* Bounded G where
  toFun := convolution
  map_zero' := by
    refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
    exact convolveCLM_zero x
  map_one' := by
    refine Subtype.ext (ContinuousLinearMap.ext fun x => lp.ext (funext fun p => ?_))
    rw [convolution_apply, MonoidAlgebra.one_def, lmul_single]
    simp
  map_add' a b := by
    refine Subtype.ext (ContinuousLinearMap.ext fun x => lp.ext (funext fun p => ?_))
    change ((convolution (a + b)).val x : Fin 1 × G → ℂ) (p.1, p.2) =
      ((convolution a).val x + (convolution b).val x : L2 (Fin 1 × G)) (p.1, p.2)
    rw [convolution_apply, lp.coeFn_add, Pi.add_apply, convolution_apply, convolution_apply,
      lmul_add_left]
    rfl
  map_mul' a b := by
    refine Subtype.ext (ContinuousLinearMap.ext fun x => lp.ext (funext fun p => ?_))
    change ((convolution (a * b)).val x : Fin 1 × G → ℂ) (p.1, p.2) =
      ((convolution a).val ((convolution b).val x) : Fin 1 × G → ℂ) (p.1, p.2)
    simp only [convolution_apply, lmul_mul]

theorem operator_convolutionHom (A : Mat (MonoidAlgebra ℂ G) m n) :
    operator (A.map (convolutionHom G)) = convolveCLM A := by
  refine ContinuousLinearMap.ext fun x => component_ext fun i => lp.ext (funext fun p => ?_)
  rw [component_operator, lp.coeFn_sum, Finset.sum_apply]
  change ∑ j, ((convolution (A i j)).val (component j x) : Fin 1 × G → ℂ) (p.1, p.2) =
    (convolveCLM A x : Fin m × G → ℂ) (i, p.2)
  rw [convolveCLM_apply, convolve_eq_sum_lmul]
  exact Finset.sum_congr rfl fun j _ => convolution_apply _ _ _ _

def groupAlgebra (G : Type*) [Group G] : MonoidAlgebra ℂ G →+* Unbounded G :=
  inclusion.comp (convolutionHom G)

theorem affiliatedRank_groupAlgebra (A : Mat (MonoidAlgebra ℂ G) m n) :
    (affiliatedRank G).rank (A.map (groupAlgebra G)) = vnRank A := by
  change (affiliatedRank G).rank ((A.map (convolutionHom G)).map inclusion) = _
  rw [affiliatedRank_map, boundedRank, operator_convolutionHom, vnRank_eq_vnDim_range]

theorem groupAlgebra_injective : Function.Injective (groupAlgebra G) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  let A : Mat (MonoidAlgebra ℂ G) 1 1 := Matrix.of fun _ _ => x
  have he : A.map (groupAlgebra G) = 0 := Matrix.ext fun _ _ => hx
  have hr := affiliatedRank_groupAlgebra A
  rw [he, SylvesterRank.rank_zero] at hr
  exact congrArg (fun M => M 0 0) (eq_zero_of_vnRank_eq_zero A hr.symm)

theorem integralRanks_iff_divisionClosure (G : Type*) [Group G] :
    IntegralRanks G ↔ ∀ x : divisionClosure (groupAlgebra G).range, x ≠ 0 → IsUnit x := by
  let ρ := affiliatedRank G
  have hz (x : Unbounded G) (hx : ρ.scalarRank x = 0) : x = 0 :=
    congrArg (fun M => M 0 0)
      (affiliatedRank_faithful (Matrix.of fun (_ _ : Fin 1) => x) hx)
  have hu (x : Unbounded G) (hx : ρ.scalarRank x = 1) : IsUnit x :=
    isUnit_of_scalar_matrix _ ((isUnit_iff_rank _).mpr (by rwa [Nat.cast_one]))
  rw [← ρ.integral_iff_isUnit (groupAlgebra G).range hz hu]
  constructor
  · intro hi a b A ha
    choose B hb using ha
    have he : A = (Matrix.of B).map (groupAlgebra G) := Matrix.ext fun i j => (hb i j).symm
    rw [he]
    change ∃ z : ℤ, (affiliatedRank G).rank _ = z
    rw [affiliatedRank_groupAlgebra]
    exact hi _ _ _
  intro hi a b A
  rw [← affiliatedRank_groupAlgebra]
  exact hi _ _ _ fun i j => ⟨A i j, rfl⟩

end B0194.GroupVonNeumannAlgebra
