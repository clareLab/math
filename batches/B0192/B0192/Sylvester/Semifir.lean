module

public import B0192.Sylvester.Universal
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

noncomputable section

namespace B0192

open Matrix

universe u

variable {R : Type*} [Ring R]

def vecMulLinear {m n : ℕ} (C : Matrix (Fin m) (Fin n) R) : (Fin m → R) →ₗ[R] (Fin n → R) where
  toFun u := u ᵥ* C
  map_add' u v := add_vecMul C u v
  map_smul' r u := by
    funext k
    simp [vecMul, dotProduct, Finset.mul_sum, mul_assoc]

namespace IsSemifir

variable (hR : IsSemifir R)
include hR

theorem free_of_fg : ∀ (p : ℕ) (M : Submodule R (Fin p → R)), M.FG → Module.Free R M
  | 0, M, _ => by
    have : Subsingleton M := inferInstance
    exact Module.Free.of_basis (Module.Basis.empty (ι := Empty) M)
  | p + 1, M, hM => by
    classical
    have : Module.Finite R M := Module.Finite.iff_fg.2 hM
    let π : M →ₗ[R] R := (LinearMap.proj (Fin.last p)).comp M.subtype
    let J : Ideal R := LinearMap.range π
    have hJ : J.FG := Module.Finite.iff_fg.1 (Module.Finite.range π)
    have : Module.Free R J := hR.2 J hJ
    let π' : M →ₗ[R] J := π.rangeRestrict
    have hsurj : Function.Surjective π' := LinearMap.surjective_rangeRestrict π
    obtain ⟨s, hs⟩ := Module.projective_lifting_property π' LinearMap.id hsurj
    have hs' : ∀ y, π' (s y) = y := fun y => by
      simpa using congrArg (fun g : J →ₗ[R] J => g y) hs
    let P : Submodule R M := LinearMap.range s
    let f : M →ₗ[R] P := (s ∘ₗ π').codRestrict P (fun x => LinearMap.mem_range_self s (π' x))
    have hf : ∀ x : P, f x = x := by
      rintro ⟨_, y, rfl⟩
      apply Subtype.ext
      simp [f, hs']
    have hc : IsCompl P (LinearMap.ker f) := LinearMap.isCompl_of_proj hf
    have hsinj : Function.Injective s := fun a b h => by
      have := congrArg π' h
      rwa [hs', hs'] at this
    have : Module.Free R P := Module.Free.of_equiv (LinearEquiv.ofInjective s hsinj)
    have : Module.Finite R (LinearMap.ker f) :=
      Module.Finite.of_surjective (Submodule.projectionOnto (LinearMap.ker f) P hc.symm)
        fun x => ⟨x, Submodule.projectionOnto_apply_left hc.symm x⟩
    have hlast : ∀ x : LinearMap.ker f, ((x : M) : Fin (p + 1) → R) (Fin.last p) = 0 := by
      rintro ⟨x, hx⟩
      have h1 : s (π' x) = 0 := by
        have := congrArg Subtype.val (LinearMap.mem_ker.1 hx)
        simpa [f] using this
      have h2 : π' x = 0 := by rw [← hs' (π' x), h1, map_zero]
      have h3 : π x = 0 := by simpa [π'] using congrArg Subtype.val h2
      simpa [π] using h3
    let g : LinearMap.ker f →ₗ[R] (Fin p → R) :=
      (LinearMap.funLeft R R Fin.castSucc).comp (M.subtype.comp (LinearMap.ker f).subtype)
    have hginj : Function.Injective g := by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [hlast x, hlast y]
      · exact congrFun hxy i
    have hN : (LinearMap.range g).FG := Module.Finite.iff_fg.1 (Module.Finite.range g)
    have : Module.Free R (LinearMap.range g) := free_of_fg p (LinearMap.range g) hN
    have : Module.Free R (LinearMap.ker f) :=
      Module.Free.of_equiv (LinearEquiv.ofInjective g hginj).symm
    exact Module.Free.of_equiv (Submodule.prodEquivOfIsCompl P (LinearMap.ker f) hc)

theorem isSylvesterDomain : IsSylvesterDomain R := by
  have := hR.1
  refine ⟨inferInstance, fun m n p A B hAB => ?_⟩
  classical
  let N : Submodule R (Fin p → R) := Submodule.span R (Set.range fun i => B i)
  have hN : N.FG := Submodule.fg_span (Set.finite_range _)
  have : Module.Free R N := hR.free_of_fg p N hN
  have : Module.Finite R N := Module.Finite.iff_fg.2 hN
  set s := Fintype.card (Module.Free.ChooseBasisIndex R N)
  let b : Module.Basis (Fin s) R N := (Module.Free.chooseBasis R N).reindex (Fintype.equivFin _)
  have hBmem : ∀ i, B i ∈ N := fun i => Submodule.subset_span ⟨i, rfl⟩
  let C₀ : Fin n → Fin s → R := fun i k => b.repr ⟨B i, hBmem i⟩ k
  let C : Matrix (Fin n) (Fin s) R := of C₀
  let Wv : Fin s → Fin p → R := fun k => (b k : Fin p → R)
  let W : Matrix (Fin s) (Fin p) R := of Wv
  have hli : LinearIndependent R Wv := b.linearIndependent.map' N.subtype (N.ker_subtype)
  rw [Fintype.linearIndependent_iff] at hli
  have e1 : ∀ i, B i = ∑ l, C₀ i l • Wv l := fun i => by
    have h := congrArg Subtype.val (b.sum_repr ⟨B i, hBmem i⟩)
    rw [Submodule.coe_sum] at h
    simp only [Submodule.coe_smul] at h
    exact h.symm
  have hBCW : B = C * W := by
    ext i j
    rw [Matrix.mul_apply]
    have h := congrFun (e1 i) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h
  have hD : ∀ k, ∃ c : Fin n → R, ∑ i, c i • B i = Wv k := fun k =>
    (Submodule.mem_span_range_iff_exists_fun R).1 (b k).2
  choose D hD using hD
  let D' : Matrix (Fin s) (Fin n) R := of fun k i => D k i
  have hrow : ∀ k, Wv k = ∑ l', (∑ i, D k i * C₀ i l') • Wv l' := fun k => by
    rw [← hD k]
    simp only [e1, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Finset.sum_smul]
  have hDC' : ∀ k l, ∑ i, D k i * C₀ i l = if k = l then 1 else 0 := by
    intro k l
    have h1 : ∑ l', ((∑ i, D k i * C₀ i l') - (if k = l' then 1 else 0)) • Wv l' = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← hrow k, sub_self]
    exact sub_eq_zero.1 (hli _ h1 l)
  have hDC : D' * C = 1 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hDC' k l
  have h0 : A * C * W = 0 := by rw [Matrix.mul_assoc, ← hBCW, hAB]
  have hAC : A * C = 0 := by
    ext i k
    have h1 : ∑ l, (A * C) i l • Wv l = 0 := by
      funext j
      have hj := congrFun (congrFun h0 i) j
      rw [Matrix.mul_apply] at hj
      simp only [Matrix.zero_apply] at hj
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hj
    simpa using hli _ h1 k
  let φ := vecMulLinear C
  let ψ := vecMulLinear D'
  have hφψ : ∀ v, φ (ψ v) = v := fun v => by
    show v ᵥ* D' ᵥ* C = v
    rw [Matrix.vecMul_vecMul, hDC, Matrix.vecMul_one]
  let K := LinearMap.ker φ
  have hK : ∀ u, u - ψ (φ u) ∈ K := fun u => by
    rw [LinearMap.mem_ker, map_sub, hφψ, sub_self]
  let e : (Fin n → R) ≃ₗ[R] (Fin s → R) × K :=
    { toFun := fun u => (φ u, ⟨u - ψ (φ u), hK u⟩)
      invFun := fun x => ψ x.1 + x.2
      map_add' := fun u v => Prod.ext (map_add φ u v) (Subtype.ext (by
        simp only [map_add, Prod.snd_add, Submodule.coe_add]
        abel))
      map_smul' := fun r u => Prod.ext (map_smul φ r u) (Subtype.ext (by
        simp [map_smul, smul_sub]))
      left_inv := fun u => by simp
      right_inv := fun x => by
        obtain ⟨v, k, hk⟩ := x
        rw [LinearMap.mem_ker] at hk
        ext
        · simp [hφψ, hk]
        · simp [hφψ, hk] }
  have hKfg : K.FG := by
    have : Module.Finite R K := Module.Finite.of_surjective
      ((LinearMap.snd R (Fin s → R) K).comp e.toLinearMap)
      (fun k => ⟨e.symm (0, k), by simp⟩)
    exact Module.Finite.iff_fg.1 inferInstance
  have : Module.Free R K := hR.free_of_fg n K hKfg
  have : Module.Finite R K := Module.Finite.iff_fg.2 hKfg
  set t := Fintype.card (Module.Free.ChooseBasisIndex R K)
  let c : Module.Basis (Fin t) R K := (Module.Free.chooseBasis R K).reindex (Fintype.equivFin _)
  have hn : n = s + t := by
    refine eq_of_fin_equiv R (e.trans ((LinearEquiv.refl R (Fin s → R)).prodCongr c.equivFun
      |>.trans ((LinearEquiv.sumArrowLequivProdArrow (Fin s) (Fin t) R R).symm.trans
        (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm))))
  have hAmem : ∀ i, A i ∈ K := fun i => by
    rw [LinearMap.mem_ker]
    funext k
    have := congrFun (congrFun hAC i) k
    simpa [φ, vecMulLinear, vecMul, dotProduct, Matrix.mul_apply] using this
  let A' : Matrix (Fin m) (Fin t) R := of fun i l => c.repr ⟨A i, hAmem i⟩ l
  let E : Matrix (Fin t) (Fin n) R := of fun l => (c l : Fin n → R)
  have hAE : A = A' * E := by
    ext i j
    rw [Matrix.mul_apply]
    have h := congrArg (fun x : K => (x : Fin n → R) j) (c.sum_repr ⟨A i, hAmem i⟩).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    exact h
  have h1 := innerRank_le_of_eq_mul A' E hAE
  have h2 := innerRank_le_of_eq_mul C W hBCW
  simp only [Fintype.card_fin] at h1 h2
  omega

end IsSemifir

theorem semifirUniversal : SemifirUniversal.{u} := fun R _ hR =>
  ⟨hR.isSylvesterDomain, sylvesterUniversal R hR.isSylvesterDomain⟩

end B0192
