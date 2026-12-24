module

public import B0096.Construction.Homology
public import B0096.Construction.Twisting
public import B0096.Homology.Copies

@[expose] public section

namespace B0096

noncomputable section

open Finsupp PrecubicalSet Pointwise

variable {r : ℕ} {V : Type} [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
  {L : AbstractSimplicialComplex V}

local notation "𝒴" => salvettiComplex (subdivisionGraph L) (subdivisionGraph_adj_iff L)

instance chainMulAction [hL : Fact (IsInvariant (FreeGroup (Fin r)) L)] (n : ℕ) :
    MulAction (FreeGroup (Fin r)) (chainSet L n) :=
  chainAction hL.out n

instance orderedMulAction [hL : Fact (IsInvariant (FreeGroup (Fin r)) L)] (n : ℕ) :
    MulAction (FreeGroup (Fin r)) (orderedSet L n) :=
  orderedAction hL.out n

instance faceMulAction [hL : Fact (IsInvariant (FreeGroup (Fin r)) L)] :
    MulAction (FreeGroup (Fin r)) L.faces :=
  faceAction hL.out

variable (hL : IsInvariant (FreeGroup (Fin r)) L) {Γ' : Subgroup (FreeGroup (Fin r))}
  (Λ : Subgroup (SemidirectGroup hL Γ'))

def chainSubgroup : Subgroup (FreeGroup (Fin r)) :=
  (Λ.comap SemidirectProduct.inr).map Γ'.subtype

def pairCube {n : ℕ} (a : RightAngledArtinGroup (subdivisionGraph L)) (σ : chainSet L n) :
    (𝒴).cube (n + 1) :=
  ⟨(a, σ.1), σ.2⟩

variable [hLf : Fact (IsInvariant (FreeGroup (Fin r)) L)]

theorem smul_pairCube {n : ℕ} (g : SemidirectGroup hL Γ')
    (a : RightAngledArtinGroup (subdivisionGraph L)) (σ : chainSet L n) :
    g • pairCube a σ =
      pairCube (g.left * artinAction L hL g.right a) ((g.right : FreeGroup (Fin r)) • σ) :=
  rfl

variable [Λ.Normal]

omit hLf in
theorem conj_inr_mem (a : RightAngledArtinGroup (subdivisionGraph L)) {γ : Γ'}
    (hγ : (SemidirectProduct.inr γ : SemidirectGroup hL Γ') ∈ Λ) :
    (⟨a * (artinAction L hL γ a)⁻¹, γ⟩ : SemidirectGroup hL Γ') ∈ Λ := by
  have := (inferInstance : Λ.Normal).conj_mem _ hγ (SemidirectProduct.inl a)
  convert this using 1
  refine SemidirectProduct.ext ?_ ?_ <;> simp

theorem mk_pairCube_smul {n : ℕ} (a : RightAngledArtinGroup (subdivisionGraph L))
    {γ : FreeGroup (Fin r)} (hγ : γ ∈ chainSubgroup hL Λ) (σ : chainSet L n) :
    (Quotient.mk _ (pairCube a (γ • σ)) : MulAction.orbitRel.Quotient Λ ((𝒴).cube (n + 1))) =
      Quotient.mk _ (pairCube a σ) := by
  obtain ⟨γ', hγ', rfl⟩ := Subgroup.mem_map.1 hγ
  refine Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2
    ⟨⟨_, conj_inr_mem hL Λ a hγ'⟩, ?_⟩))
  change (⟨a * (artinAction L hL γ' a)⁻¹, γ'⟩ : SemidirectGroup hL Γ') • pairCube a σ = _
  rw [smul_pairCube]
  change pairCube (a * (artinAction L hL γ' a)⁻¹ * artinAction L hL γ' a)
    ((γ' : FreeGroup (Fin r)) • σ) = _
  rw [inv_mul_cancel_right]
  rfl

omit hLf in
theorem eq_of_smul_vertexCube {a : RightAngledArtinGroup (subdivisionGraph L)}
    {g : SemidirectGroup hL Γ'} (h : g.left * artinAction L hL g.right a = a)
    (hg : g ∈ Λ) : (SemidirectProduct.inr g.right : SemidirectGroup hL Γ') ∈ Λ := by
  have e : (SemidirectProduct.inr g.right : SemidirectGroup hL Γ') =
      (SemidirectProduct.inl a)⁻¹ * g * SemidirectProduct.inl a := by
    refine SemidirectProduct.ext ?_ ?_
    · simp [SemidirectProduct.inv_left, SemidirectProduct.inv_right, mul_assoc, h]
    · simp [SemidirectProduct.inv_right]
  rw [e]
  simpa using (inferInstance : Λ.Normal).conj_mem _ hg (SemidirectProduct.inl a)⁻¹

variable (n : ℕ)

def inducedMap :
    MulAction.orbitRel.Quotient Λ ((𝒴).cube 0) ×
      MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L n) →
    MulAction.orbitRel.Quotient Λ ((𝒴).cube (n + 1)) :=
  fun p => Quotient.mk _ (pairCube p.1.out.1.1 p.2.out)

theorem inducedMap_bijective : Function.Bijective (inducedMap hL Λ n) := by
  constructor
  · rintro ⟨o, c⟩ ⟨o', c'⟩ h
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h))
    have hg1 : (g : SemidirectGroup hL Γ').left * artinAction L hL (g : SemidirectGroup hL Γ').right
        o'.out.1.1 = o.out.1.1 := congrArg (fun y : (𝒴).cube (n + 1) => y.1.1) hg
    have hg2 : ((g : SemidirectGroup hL Γ').right : FreeGroup (Fin r)) • c'.out = c.out :=
      Subtype.ext (congrArg (fun y : (𝒴).cube (n + 1) => y.1.2) hg)
    have ho : o = o' := by
      rw [← Quotient.out_eq o, ← Quotient.out_eq o']
      refine Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨g, ?_⟩))
      rw [← vertexCube_eq _ _ o.out, ← vertexCube_eq _ _ o'.out]
      exact Subtype.ext (Prod.ext hg1 (funext fun i => i.elim0))
    subst ho
    have hr := eq_of_smul_vertexCube hL Λ hg1 g.2
    refine Prod.ext rfl ?_
    rw [← Quotient.out_eq c, ← Quotient.out_eq c']
    exact Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2
      ⟨⟨_, Subgroup.mem_map.2 ⟨_, hr, rfl⟩⟩, hg2⟩))
  · intro y
    induction y using Quotient.inductionOn with
    | h x =>
    let o : MulAction.orbitRel.Quotient Λ ((𝒴).cube 0) :=
      Quotient.mk _ (vertexCube (subdivisionGraph L) (subdivisionGraph_adj_iff L) x.1.1)
    obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1
      (Quotient.mk_out (s := MulAction.orbitRel Λ ((𝒴).cube 0))
        (vertexCube (subdivisionGraph L) (subdivisionGraph_adj_iff L) x.1.1)))
    let σ : chainSet L n := ⟨x.1.2, x.2⟩
    let c : MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L n) :=
      Quotient.mk _ (((h : SemidirectGroup hL Γ').right : FreeGroup (Fin r)) • σ)
    obtain ⟨l, hl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1
      (Quotient.mk_out (s := MulAction.orbitRel (chainSubgroup hL Λ) (chainSet L n))
        (((h : SemidirectGroup hL Γ').right : FreeGroup (Fin r)) • σ)))
    refine ⟨(o, c), ?_⟩
    change Quotient.mk _ (pairCube o.out.1.1 c.out) = Quotient.mk _ x
    have ha : o.out.1.1 = (h : SemidirectGroup hL Γ').left *
        artinAction L hL (h : SemidirectGroup hL Γ').right x.1.1 :=
      (congrArg (fun y : (𝒴).cube 0 => y.1.1) hh).symm
    rw [← hl, ha]
    change Quotient.mk _ (pairCube _ ((l : FreeGroup (Fin r)) • _)) = _
    rw [mk_pairCube_smul hL Λ _ l.2, ← smul_pairCube]
    exact Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨h, rfl⟩))

def inducedEquiv :
    MulAction.orbitRel.Quotient Λ ((𝒴).cube 0) ×
      MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L n) ≃
    MulAction.orbitRel.Quotient Λ ((𝒴).cube (n + 1)) :=
  Equiv.ofBijective _ (inducedMap_bijective hL Λ n)

theorem inducedEquiv_face (o : MulAction.orbitRel.Quotient Λ ((𝒴).cube 0))
    (c : chainSet L (n + 1)) (i : Fin (n + 2)) :
    (Quotient.mk _ ((𝒴).face i false (pairCube o.out.1.1 c)) :
      MulAction.orbitRel.Quotient Λ ((𝒴).cube (n + 1))) =
      inducedEquiv hL Λ n (o, Quotient.mk _ (simplexFace (isFaceClosed_chainSet L) i c)) := by
  change _ = Quotient.mk _ (pairCube o.out.1.1 (Quotient.mk (MulAction.orbitRel _ _)
    (simplexFace (isFaceClosed_chainSet L) i c)).out)
  obtain ⟨l, hl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1
    (Quotient.mk_out (s := MulAction.orbitRel (chainSubgroup hL Λ) (chainSet L n))
      (simplexFace (isFaceClosed_chainSet L) i c)))
  rw [← hl]
  change _ = Quotient.mk _ (pairCube _ ((l : FreeGroup (Fin r)) • _))
  rw [mk_pairCube_smul hL Λ _ l.2]
  congr 1
  exact Subtype.ext (Prod.ext (mul_one _) rfl)

variable (k : Type) [Field k]

instance finite_succ_orbits [Finite (MulAction.orbitRel.Quotient Λ ((𝒴).cube 0))]
    [Finite (MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L n))] :
    Finite (MulAction.orbitRel.Quotient Λ ((𝒴).cube (n + 1))) :=
  Finite.of_equiv _ (inducedEquiv hL Λ n)

def inducedLinearEquiv [Finite (MulAction.orbitRel.Quotient Λ ((𝒴).cube 0))]
    [Finite (MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L n))] :
    (MulAction.orbitRel.Quotient Λ ((𝒴).cube (n + 1)) →₀ k) ≃ₗ[k]
      (MulAction.orbitRel.Quotient Λ ((𝒴).cube 0) →
        (MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L n) →₀ k)) where
  toFun v o := Finsupp.equivFunOnFinite.symm fun c => v (inducedEquiv hL Λ n (o, c))
  invFun w := Finsupp.equivFunOnFinite.symm fun y =>
    w ((inducedEquiv hL Λ n).symm y).1 ((inducedEquiv hL Λ n).symm y).2
  map_add' v w := by
    funext o
    ext c
    simp
  map_smul' a v := by
    funext o
    ext c
    simp
  left_inv v := by
    ext y
    simp
  right_inv w := by
    funext o
    ext c
    simp

open Classical in
theorem inducedLinearEquiv_single [Finite (MulAction.orbitRel.Quotient Λ ((𝒴).cube 0))]
    [Finite (MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L n))]
    (o : MulAction.orbitRel.Quotient Λ ((𝒴).cube 0))
    (c : MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L n)) :
    inducedLinearEquiv hL Λ n k (single (inducedEquiv hL Λ n (o, c)) 1) =
      Pi.single o (single c (1 : k)) := by
  funext o'
  ext c'
  change single (inducedEquiv hL Λ n (o, c)) (1 : k) (inducedEquiv hL Λ n (o', c')) = _
  rw [Finsupp.single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((inducedEquiv hL Λ n).injective h)
    simp
  · by_cases ho : o' = o
    · subst ho
      have hc : c' ≠ c := fun hc => h (by rw [hc])
      simp [Ne.symm hc]
    · simp [ho]

end

end B0096
