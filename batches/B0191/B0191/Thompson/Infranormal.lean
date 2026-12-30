module

public import B0191.Thompson.ElementaryGroup

@[expose] public section

namespace B0191

open Statements GroupApproximation
open B0062.Statements (EL)

noncomputable section

variable (K : Type) [CommRing K]

def conjugationHom (v : thompsonV)
    (h0 : ∀ y, (v : Equiv.Perm (ℕ → Bool)) (prefixAppend [false] y) 0 = false) :
    thompsonHalf →* thompsonHalf where
  toFun u := ⟨v * u * v⁻¹, conj_mem_thompsonHalf v.2 h0 u.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u w := by
    apply Subtype.ext
    show (v : Equiv.Perm (ℕ → Bool)) * ((u : Equiv.Perm (ℕ → Bool)) * w) *
        (v : Equiv.Perm (ℕ → Bool))⁻¹ = (v : Equiv.Perm (ℕ → Bool)) * u *
        (v : Equiv.Perm (ℕ → Bool))⁻¹ * ((v : Equiv.Perm (ℕ → Bool)) * w *
        (v : Equiv.Perm (ℕ → Bool))⁻¹)
    group

theorem conj_mem_half (v : thompsonV)
    (h0 : ∀ y, (v : Equiv.Perm (ℕ → Bool)) (prefixAppend [false] y) 0 = false)
    {h : EL 3 (MonoidAlgebra K thompsonV)} (hh : h ∈ halfElementarySubgroup K) :
    scalarElement K v * h * (scalarElement K v)⁻¹ ∈ halfElementarySubgroup K := by
  induction hh using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, j, r, hij, ⟨a, rfl⟩, hg⟩ := hg
    refine mem_half_of_eq K i j hij
      (MonoidAlgebra.mapDomainRingHom K (conjugationHom v h0) a) ?_
    rw [conj_elementary K v i j hij _ hg]
    congr 2
    exact conj_halfRingHom K v (conjugationHom v h0) (fun m => rfl) a
  | one =>
    rw [mul_one, mul_inv_cancel]
    exact Subgroup.one_mem _
  | mul x y _ _ hx hy =>
    have : scalarElement K v * (x * y) * (scalarElement K v)⁻¹ =
        (scalarElement K v * x * (scalarElement K v)⁻¹) *
          (scalarElement K v * y * (scalarElement K v)⁻¹) := by group
    rw [this]
    exact Subgroup.mul_mem _ hx hy
  | inv x _ hx =>
    have : scalarElement K v * x⁻¹ * (scalarElement K v)⁻¹ =
        (scalarElement K v * x * (scalarElement K v)⁻¹)⁻¹ := by group
    rw [this]
    exact Subgroup.inv_mem _ hx

theorem halfInclusion_of (u : thompsonHalf) :
    MonoidAlgebra.mapDomainRingHom K halfInclusion (MonoidAlgebra.of K thompsonHalf u) =
      MonoidAlgebra.of K thompsonV (halfInclusion u) := by
  simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.mapDomain_single]

theorem isInfranormal_half :
    IsInfranormal (halfElementarySubgroup K) := by
  set N := Subgroup.closure {t : EL 3 (MonoidAlgebra K thompsonV) |
    ∀ h ∈ halfElementarySubgroup K, t * h * t⁻¹ ∈ halfElementarySubgroup K}
  have hHN : halfElementarySubgroup K ≤ N := fun h hh => Subgroup.subset_closure
    fun h' hh' => Subgroup.mul_mem _ (Subgroup.mul_mem _ hh hh') (Subgroup.inv_mem _ hh)
  have hgood : ∀ v : thompsonV,
      (∀ y, (v : Equiv.Perm (ℕ → Bool)) (prefixAppend [false] y) 0 = false) →
      scalarElement K v ∈ N := fun v h0 =>
    Subgroup.subset_closure fun h hh => conj_mem_half K v h0 hh
  have hsc : ∀ v, scalarElement K v ∈ N := by
    have hQ : thompsonV ≤ (N.comap (scalarElement K)).map thompsonV.subtype := by
      apply thompsonV_le_of
      · intro g hg
        refine ⟨⟨_, prefixEmbedding_mem _ hg⟩, hgood _ fun y => ?_, rfl⟩
        show prefixEmbedding [false] g (prefixAppend [false] y) 0 = false
        rw [prefixEmbedding_prefixAppend, prefixAppend_zero]
      · intro g hg
        refine ⟨⟨_, prefixEmbedding_mem _ hg⟩, hgood _ fun y => ?_, rfl⟩
        show prefixEmbedding [true] g (prefixAppend [false] y) 0 = false
        have hn : ¬ InCylinder [true] (prefixAppend [false] y) := by
          rw [inCylinder_single_iff, prefixAppend_zero]
          decide
        rw [prefixEmbedding_of_not g hn, prefixAppend_zero]
      · have hRV : rotation ∈ thompsonV := by rw [thompsonV_eq_closure]; exact rotation_mem
        have h := hgood ⟨rotation, hRV⟩⁻¹ fun y => by
          show rotation⁻¹ (prefixAppend [false] y) 0 = false
          rw [replacesPrefix_rotation_00.inv y, prefixAppend_zero]
        refine ⟨⟨rotation, hRV⟩, ?_, rfl⟩
        show scalarElement K ⟨rotation, hRV⟩ ∈ N
        rw [map_inv] at h
        simpa using Subgroup.inv_mem _ h
    intro v
    obtain ⟨w, hw, hwv⟩ := hQ v.2
    rw [show w = v from Subtype.ext hwv] at hw
    exact hw
  set N' := N.map (EL 3 (MonoidAlgebra K thompsonV)).subtype
  have hmemN' : ∀ g : EL 3 (MonoidAlgebra K thompsonV), g ∈ N → (g : GL (Fin 3) _) ∈ N' :=
    fun g hg => ⟨g, hg, rfl⟩
  have hunit : ∀ (i j : Fin 3) (h : i ≠ j),
      elementaryUnit i j h (1 : MonoidAlgebra K thompsonV) ∈ N' := by
    intro i j h
    refine hmemN' ⟨_, elementaryUnit_mem_EL K i j h 1⟩ (hHN (mem_half_of_eq K i j h 1 ?_))
    rw [map_one]
    rfl
  set S := B0062.elementaryCoefficients 3 (by norm_num) N' hunit
  have hconjS : ∀ v : thompsonV, ∀ u : thompsonHalf,
      MonoidAlgebra.of K thompsonV (v * halfInclusion u * v⁻¹) ∈ S := by
    intro v u
    show ∀ (i j : Fin 3) (h : i ≠ j), elementaryUnit i j h
      (MonoidAlgebra.of K thompsonV (v * halfInclusion u * v⁻¹)) ∈ N'
    intro i j h
    have hE : (⟨elementaryUnit i j h (MonoidAlgebra.of K thompsonV (halfInclusion u)),
        elementaryUnit_mem_EL K i j h _⟩ : EL 3 (MonoidAlgebra K thompsonV)) ∈ N :=
      hHN (mem_half_of_eq K i j h (MonoidAlgebra.of K thompsonHalf u)
        (by rw [halfInclusion_of]; rfl))
    have hc := Subgroup.mul_mem _ (Subgroup.mul_mem _ (hsc v) hE) (Subgroup.inv_mem _ (hsc v))
    have hm := hmemN' _ hc
    have heq := conj_elementary K v i j h (MonoidAlgebra.of K thompsonV (halfInclusion u))
      (g := ⟨_, elementaryUnit_mem_EL K i j h _⟩) rfl
    have heq' : ((scalarElement K v * ⟨_, elementaryUnit_mem_EL K i j h
        (MonoidAlgebra.of K thompsonV (halfInclusion u))⟩ * (scalarElement K v)⁻¹ :
        EL 3 (MonoidAlgebra K thompsonV)) : GL (Fin 3) _) =
        elementaryUnit i j h (MonoidAlgebra.of K thompsonV (v * halfInclusion u * v⁻¹)) := by
      apply Units.ext
      rw [heq, ← map_mul, ← map_mul]
      rfl
    rw [heq'] at hm
    exact hm
  have hWV : Subgroup.closure {σ | ∃ v ∈ thompsonV, ∃ u ∈ thompsonHalf, σ = v * u * v⁻¹} ≤
      thompsonV := (Subgroup.closure_le _).2 fun σ ⟨v, hv, u, hu, hσ⟩ => hσ ▸
    Subgroup.mul_mem _ (Subgroup.mul_mem _ hv (Subgroup.mem_inf.1 hu).1) (Subgroup.inv_mem _ hv)
  have hVS : ∀ g : thompsonV, MonoidAlgebra.of K thompsonV g ∈ S := by
    have key : ∀ σ (hσ : σ ∈ Subgroup.closure {σ | ∃ v ∈ thompsonV, ∃ u ∈ thompsonHalf,
        σ = v * u * v⁻¹}), ∀ hV : σ ∈ thompsonV, MonoidAlgebra.of K thompsonV ⟨σ, hV⟩ ∈ S := by
      intro σ hσ
      induction hσ using Subgroup.closure_induction'' with
      | mem x hx =>
        obtain ⟨v, hv, u, hu, rfl⟩ := hx
        intro _
        exact hconjS ⟨v, hv⟩ ⟨u, hu⟩
      | inv_mem x hx =>
        obtain ⟨v, hv, u, hu, rfl⟩ := hx
        intro hV
        have he : (⟨(v * u * v⁻¹)⁻¹, hV⟩ : thompsonV) =
            ⟨v, hv⟩ * halfInclusion (⟨u, hu⟩⁻¹) * ⟨v, hv⟩⁻¹ := by
          apply Subtype.ext
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, halfInclusion, Subgroup.coe_inclusion]
          group
        rw [he]
        exact hconjS ⟨v, hv⟩ ⟨u, hu⟩⁻¹
      | one =>
        intro _
        have : MonoidAlgebra.of K thompsonV 1 ∈ S := by
          rw [map_one]
          exact S.one_mem
        exact this
      | mul x y hx hy ihx ihy =>
        intro hxy
        rw [show (⟨x * y, hxy⟩ : thompsonV) = ⟨x, hWV hx⟩ * ⟨y, hWV hy⟩ from rfl, map_mul]
        exact S.mul_mem (ihx (hWV hx)) (ihy (hWV hy))
    intro g
    exact key g (thompsonV_le_normalClosure g.2) g.2
  have hS : ∀ r, r ∈ S := by
    intro r
    induction r using MonoidAlgebra.induction_on with
    | of g => exact hVS g
    | add x y hx hy => exact S.add_mem hx hy
    | smul c x hx =>
      have hc : algebraMap K (MonoidAlgebra K thompsonV) c ∈ S := by
        intro i j h
        refine hmemN' ⟨_, elementaryUnit_mem_EL K i j h _⟩ (hHN
          (mem_half_of_eq K i j h (MonoidAlgebra.single 1 c) ?_))
        rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, map_one]
        rfl
      rw [Algebra.smul_def]
      exact S.mul_mem hc hx
  have hN' : EL 3 (MonoidAlgebra K thompsonV) ≤ N' := by
    rw [B0062.EL_eq_elementaryGroup, elementaryGroup, Subgroup.closure_le]
    rintro _ ⟨i, j, h, a, rfl⟩
    exact (show ∀ (i j : Fin 3) (h : i ≠ j), elementaryUnit i j h a ∈ N' from hS a) i j h
  unfold IsInfranormal
  rw [eq_top_iff]
  intro t _
  obtain ⟨t', ht', htt'⟩ := hN' t.2
  rw [show t' = t from Subtype.ext htt'] at ht'
  exact ht'

end

end B0191
