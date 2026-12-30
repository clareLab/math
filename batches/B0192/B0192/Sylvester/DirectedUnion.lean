module

public import B0192.Propositions
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.Directed

@[expose] public section

noncomputable section

namespace B0192

open Matrix

universe u

variable {R : Type u} [Ring R]

def IsFreeRightModuleOver (S : Subring R) : Prop :=
  ∃ (κ : Type u) (c : κ → R), Function.Bijective fun s : κ →₀ S => s.sum fun α a => c α * (a : R)

theorem linearMap_apply_eq_vecMul {n m : ℕ} (f : (Fin n → R) →ₗ[R] (Fin m → R))
    (v : Fin n → R) : f v = v ᵥ* Matrix.of fun k l => f (Pi.single k 1) l := by
  classical
  have hs : ∀ k : Fin n, (fun j => if k = j then (1 : R) else 0) = Pi.single k 1 := fun k => by
    funext j
    simp [Pi.single_apply, eq_comm]
  conv_lhs => rw [pi_eq_sum_univ v]
  simp only [hs]
  funext l
  simp [vecMul, dotProduct]

section Directed

variable {ι : Type*} [Nonempty ι] (S : ι → Subring R) (hdir : Directed (· ≤ ·) S)
  (hcov : ∀ x : R, ∃ i, x ∈ S i)
include hdir hcov

theorem exists_mem_of_finite {κ : Type*} [Finite κ] (x : κ → R) : ∃ i, ∀ k, x k ∈ S i := by
  classical
  have := Fintype.ofFinite κ
  choose idx hidx using hcov
  obtain ⟨z, hz⟩ := hdir.finset_le (Finset.univ.image fun k => idx (x k))
  exact ⟨z, fun k => hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)) (hidx (x k))⟩

theorem invariantBasisNumber_of_directed (hibn : ∀ i, InvariantBasisNumber (S i)) :
    InvariantBasisNumber R := by
  refine ⟨fun {n m} e => ?_⟩
  classical
  let M : Matrix (Fin n) (Fin m) R := Matrix.of fun k l => e (Pi.single k 1) l
  let N : Matrix (Fin m) (Fin n) R := Matrix.of fun l k => e.symm (Pi.single l 1) k
  have hMN : M * N = 1 := by
    ext k k'
    have h := congrFun (linearMap_apply_eq_vecMul e.symm.toLinearMap (e (Pi.single k 1))) k'
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at h
    have h1 : (1 : Matrix (Fin n) (Fin n) R) k k' = (Pi.single k 1 : Fin n → R) k' := by
      rw [Matrix.one_apply, Pi.single_apply]
      exact if_congr eq_comm rfl rfl
    rw [h1, h]
    rfl
  have hNM : N * M = 1 := by
    ext l l'
    have h := congrFun (linearMap_apply_eq_vecMul e.toLinearMap (e.symm (Pi.single l 1))) l'
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h
    have h1 : (1 : Matrix (Fin m) (Fin m) R) l l' = (Pi.single l 1 : Fin m → R) l' := by
      rw [Matrix.one_apply, Pi.single_apply]
      exact if_congr eq_comm rfl rfl
    rw [h1, h]
    rfl
  obtain ⟨i, hi⟩ := exists_mem_of_finite S hdir hcov
    (Sum.elim (fun p : Fin n × Fin m => M p.1 p.2) (fun p : Fin m × Fin n => N p.1 p.2))
  let M' : Matrix (Fin n) (Fin m) (S i) := Matrix.of fun k l => ⟨M k l, hi (.inl (k, l))⟩
  let N' : Matrix (Fin m) (Fin n) (S i) := Matrix.of fun l k => ⟨N l k, hi (.inr (l, k))⟩
  have hMN' : M' * N' = 1 := by
    ext k k'
    have := congrFun (congrFun hMN k) k'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    split_ifs at this ⊢ <;> push_cast <;> simpa [M', N'] using this
  have hNM' : N' * M' = 1 := by
    ext l l'
    have := congrFun (congrFun hNM l) l'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    split_ifs at this ⊢ <;> push_cast <;> simpa [M', N'] using this
  let e' : (Fin n → S i) ≃ₗ[S i] (Fin m → S i) :=
    { toFun := fun v => v ᵥ* M'
      invFun := fun w => w ᵥ* N'
      map_add' := fun v w => Matrix.add_vecMul M' v w
      map_smul' := fun c v => by
        funext l
        simp [vecMul, dotProduct, Finset.mul_sum, mul_assoc]
      left_inv := fun v => by
        simp only [Matrix.vecMul_vecMul, hMN', Matrix.vecMul_one]
      right_inv := fun w => by
        simp only [Matrix.vecMul_vecMul, hNM', Matrix.vecMul_one] }
  exact (hibn i).eq_of_fin_equiv e'

theorem free_of_directed (hsemi : ∀ i, IsSemifir (S i)) (hfree : ∀ i, IsFreeRightModuleOver (S i))
    (I : Ideal R) (hI : I.FG) : Module.Free R I := by
  classical
  obtain ⟨T, hT⟩ := hI
  obtain ⟨i, hi⟩ := exists_mem_of_finite S hdir hcov fun x : T => (x : R)
  let J : Ideal (S i) := Ideal.span (Set.range fun x : T => (⟨x, hi x⟩ : S i))
  have hJ : J.FG := Submodule.fg_span (Set.finite_range _)
  have : Module.Free (S i) J := (hsemi i).2 J hJ
  have : Module.Finite (S i) J := Module.Finite.iff_fg.2 hJ
  let b := Module.Free.chooseBasis (S i) J
  let κ := Module.Free.ChooseBasisIndex (S i) J
  have : InvariantBasisNumber (S i) := (hsemi i).1
  have : Nontrivial (S i) := inferInstance
  have : Finite κ := Module.Finite.finite_basis b
  have : Fintype κ := Fintype.ofFinite κ
  have hJI : ∀ y : J, ((y : S i) : R) ∈ I := by
    have hle : J ≤ I.comap (S i).subtype := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨x, rfl⟩
      show (x : R) ∈ I
      rw [← hT]
      exact Submodule.subset_span x.2
    exact fun y => hle y.2
  let v : κ → I := fun k => ⟨((b k : S i) : R), hJI (b k)⟩
  have hP : ∀ x : I, ∃ g : κ → R, ∑ k, g k * ((b k : S i) : R) = x := by
    have hle : I ≤ Submodule.span R (Set.range fun k => ((b k : S i) : R)) := by
      rw [← hT]
      refine Submodule.span_le.2 ?_
      intro y hy
      let z : J := ⟨⟨y, hi ⟨y, hy⟩⟩, Ideal.subset_span ⟨⟨y, hy⟩, rfl⟩⟩
      have hrepr := b.sum_repr z
      have hy' : y = ∑ k, ((b.repr z k : S i) : R) * ((b k : S i) : R) := by
        have := congrArg (fun z : J => ((z : S i) : R)) hrepr
        push_cast [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] at this
        exact this.symm
      rw [SetLike.mem_coe, hy']
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    intro x
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hle x.2)
    exact ⟨g, by simpa [smul_eq_mul] using hg⟩
  obtain ⟨γ, c, hc⟩ := hfree i
  let φ : (γ →₀ S i) →+ R :=
    Finsupp.liftAddHom fun α => (AddMonoidHom.mulLeft (c α)).comp (S i).subtype.toAddMonoidHom
  have hφ : ∀ s, φ s = s.sum fun α a => c α * (a : R) := fun s => Finsupp.liftAddHom_apply _ s
  have hc' : Function.Bijective φ := by
    have : (φ : (γ →₀ S i) → R) = fun s => s.sum fun α a => c α * (a : R) := funext hφ
    rw [this]
    exact hc
  have φ_mul : ∀ (s : γ →₀ S i) (β : S i),
      φ (Finsupp.mapRange (· * β) (zero_mul β) s) = φ s * (β : R) := fun s β => by
    rw [hφ, hφ, Finsupp.sum_mapRange_index (fun _ => by simp)]
    simp [Finsupp.sum, Finset.sum_mul, mul_assoc]
  have hli : LinearIndependent R v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let s : κ → γ →₀ S i := fun k => (Equiv.ofBijective φ hc').symm (g k)
    have hs : ∀ k, φ (s k) = g k := fun k => (Equiv.ofBijective φ hc').apply_symm_apply (g k)
    let t : γ →₀ S i := ∑ k, Finsupp.mapRange (· * (b k : S i)) (zero_mul _) (s k)
    have ht : t = 0 := by
      apply hc'.1
      rw [map_zero, map_sum]
      simp only [φ_mul, hs]
      have := congrArg (fun z : I => (z : R)) hg
      simpa [v, smul_eq_mul] using this
    have hcoef : ∀ α k, s k α = 0 := by
      intro α
      have h0 : ∑ k, s k α • b k = 0 := by
        apply Subtype.ext
        have := congrArg (fun u : γ →₀ S i => u α) ht
        simpa [t, smul_eq_mul] using this
      exact (Fintype.linearIndependent_iff.1 b.linearIndependent) (fun k => s k α) h0
    intro k
    rw [← hs k]
    have : s k = 0 := Finsupp.ext fun α => hcoef α k
    rw [this, map_zero]
  have hsp : ⊤ ≤ Submodule.span R (Set.range v) := by
    intro x _
    obtain ⟨g, hg⟩ := hP x
    have hx : x = ∑ k, g k • v k := by
      apply Subtype.ext
      simpa [v, smul_eq_mul] using hg.symm
    rw [hx]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  exact Module.Free.of_basis (Module.Basis.mk hli hsp)

theorem isSemifir_of_directed (hsemi : ∀ i, IsSemifir (S i))
    (hfree : ∀ i, IsFreeRightModuleOver (S i)) : IsSemifir R :=
  ⟨invariantBasisNumber_of_directed S hdir hcov fun i => (hsemi i).1,
    free_of_directed S hdir hcov hsemi hfree⟩

end Directed

end B0192
