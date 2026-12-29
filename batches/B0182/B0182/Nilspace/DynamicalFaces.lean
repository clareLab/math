module

public import B0182.Nilspace.DynamicalCubes

@[expose] public section

namespace B0182

open B0058

variable {Γ Z : Type*} {n : ℕ}

def joinFaces (q : ((Fin n → Fin 2) → Z) × ((Fin n → Fin 2) → Z))
    (v : Fin (n + 1) → Fin 2) : Z :=
  if v (Fin.last n) = 1 then q.2 (Fin.init v) else q.1 (Fin.init v)

theorem continuous_joinFaces [TopologicalSpace Z] : Continuous (joinFaces (Z := Z) (n := n)) := by
  refine continuous_pi fun v => ?_
  by_cases hv : v (Fin.last n) = 1
  · simp only [joinFaces, hv, ite_true]
    exact (continuous_apply _).comp continuous_snd
  · simp only [joinFaces, hv, ite_false]
    exact (continuous_apply _).comp continuous_fst

variable [AddCommGroup Γ] [AddAction Γ Z]

theorem joinFaces_parallelepiped (z : Z) (a : Γ) (h : Fin (n + 1) → Γ) :
    let c := fun v => parallelepiped a (Fin.init h) v +ᵥ z
    joinFaces (c, h (Fin.last n) +ᵥ c) = fun v => parallelepiped a h v +ᵥ z := by
  funext v
  simp only [joinFaces, Pi.vadd_apply, parallelepiped, Fin.sum_univ_castSucc, Fin.init]
  generalize v (Fin.last n) = b
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simp
  · simp only [ite_true, Fin.val_one, Int.natCast_one, one_zsmul]
    rw [← add_vadd, add_comm (h (Fin.last n)), add_assoc]

variable [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]

theorem dynamicalCubes_succ (hc : ∀ γ : Γ, Continuous fun z : Z => γ +ᵥ z) (n : ℕ) :
    dynamicalCubes (Z := Z) Γ (n + 1) =
      joinFaces '' closure {q : ((Fin n → Fin 2) → Z) × ((Fin n → Fin 2) → Z) |
        q.1 ∈ dynamicalCubes Γ n ∧ ∃ γ : Γ, γ +ᵥ q.1 = q.2} := by
  refine Set.Subset.antisymm
    (closure_minimal ?_ (isClosed_closure.isCompact.image continuous_joinFaces).isClosed) ?_
  · rintro _ ⟨z, a, h, rfl⟩
    let c := fun v => parallelepiped a (Fin.init h) v +ᵥ z
    exact ⟨(c, h (Fin.last n) +ᵥ c), subset_closure
      ⟨subset_closure ⟨z, a, Fin.init h, rfl⟩, h (Fin.last n), rfl⟩,
      joinFaces_parallelepiped z a h⟩
  · apply Set.image_subset_iff.mpr
    refine closure_minimal ?_ (isClosed_closure.preimage continuous_joinFaces)
    rintro ⟨c, d⟩ ⟨hc', γ, hγ⟩
    change γ +ᵥ c = d at hγ
    subst d
    have ht : Continuous fun b : (Fin n → Fin 2) → Z => (b, γ +ᵥ b) :=
      continuous_id.prodMk (continuous_pi fun i => (hc γ).comp (continuous_apply i))
    refine closure_minimal ?_ ((isClosed_closure.preimage continuous_joinFaces).preimage ht) hc'
    rintro _ ⟨z, a, h, rfl⟩
    refine subset_closure ⟨z, a, Fin.snoc h γ, ?_⟩
    simpa only [Fin.init_snoc, Fin.snoc_last] using
      joinFaces_parallelepiped z a (Fin.snoc h γ : Fin (n + 1) → Γ)

end B0182
