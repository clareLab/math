module

public import B0182.Nilspace.DynamicalCompletion
public import B0182.Nilspace.DynamicalHomogeneity

@[expose] public section

namespace B0182

open B0058

variable {Γ Z : Type*} [AddCommGroup Γ] [AddAction Γ Z] [TopologicalSpace Z]
  (H : AddSubgroup Γ) (z : Z) (hc : ∀ γ : Γ, Continuous fun x : Z => γ +ᵥ x)

def orbitClosure (H : AddSubgroup Γ) (z : Z) : Set Z :=
  closure (Set.range fun h : H => h.val +ᵥ z)

theorem mem_orbitClosure : z ∈ orbitClosure H z :=
  subset_closure ⟨0, zero_vadd Γ z⟩

instance [CompactSpace Z] : CompactSpace (orbitClosure H z) :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact

include hc

theorem mapsTo_orbitClosure (γ : H) :
    Set.MapsTo (γ.val +ᵥ ·) (orbitClosure H z) (orbitClosure H z) := by
  apply Set.MapsTo.closure _ (hc γ.val)
  rintro _ ⟨h, rfl⟩
  exact ⟨γ + h, add_vadd γ.val h.val z⟩

@[instance_reducible]
def orbitClosureAction (hc : ∀ γ : Γ, Continuous fun x : Z => γ +ᵥ x) :
    AddAction H (orbitClosure H z) where
  vadd γ x := ⟨γ.val +ᵥ x.val, mapsTo_orbitClosure H z hc γ x.property⟩
  zero_vadd x := Subtype.ext (zero_vadd Γ x.val)
  add_vadd a b x := Subtype.ext (add_vadd a.val b.val x.val)

theorem denseRange_orbitClosure :
    let _ := orbitClosureAction H z hc
    DenseRange fun h : H => h +ᵥ (⟨z, mem_orbitClosure H z⟩ : orbitClosure H z) := by
  intro act x
  rw [closure_subtype, ← Set.range_comp]
  exact x.property

theorem continuous_vadd_orbitClosure :
    let _ := orbitClosureAction H z hc
    ∀ γ : H, Continuous fun x : orbitClosure H z => γ +ᵥ x := by
  intro act γ
  exact ((hc γ.val).comp continuous_subtype_val).subtype_mk _

theorem orbitClosure_cube_mem {n : ℕ} :
    let _ := orbitClosureAction H z hc
    ∀ c ∈ dynamicalCubes (Z := orbitClosure H z) H n,
      (fun v => (c v).val) ∈ dynamicalCubes Γ n := by
  intro act c h
  have hm : Continuous fun c : (Fin n → Fin 2) → orbitClosure H z => fun v => (c v).val :=
    continuous_pi fun v => continuous_subtype_val.comp (continuous_apply v)
  refine closure_minimal ?_ ((isClosed_closure (s := orbitParallelepipeds Γ n)).preimage hm) h
  rintro _ ⟨x, a, g, rfl⟩
  refine subset_closure ⟨x.val, a.val, fun i => (g i).val, funext fun v => ?_⟩
  change ((parallelepiped a g v).val +ᵥ x.val) = _
  rw [← show H.subtype (parallelepiped a g v) = (parallelepiped a g v).val from rfl,
    parallelepiped_map]
  rfl

omit hc in
theorem mem_dynamicalCubes_one_of_denseRange {G Y : Type*} [AddCommGroup G]
    [AddAction G Y] [TopologicalSpace Y] {y : Y} (hd : DenseRange fun γ : G => γ +ᵥ y)
    (c : (Fin 1 → Fin 2) → Y) : c ∈ dynamicalCubes G 1 := by
  let F : Y × Y → (Fin 1 → Fin 2) → Y := fun q v => if v 0 = 1 then q.2 else q.1
  have hF : Continuous F := by
    refine continuous_pi fun v => ?_
    by_cases h : v 0 = 1
    · simpa [F, h] using (continuous_snd : Continuous (Prod.snd : Y × Y → Y))
    · simpa [F, h] using (continuous_fst : Continuous (Prod.fst : Y × Y → Y))
  have hs : Set.range (Prod.map (fun γ : G => γ +ᵥ y) (fun γ : G => γ +ᵥ y)) ⊆
      F ⁻¹' dynamicalCubes G 1 := by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    refine subset_closure ⟨y, a, fun _ => b - a, funext fun v => ?_⟩
    simp only [F, B0058.parallelepiped, Fin.sum_univ_one, Prod.map_fst, Prod.map_snd]
    generalize v 0 = t
    fin_cases t <;> simp
  have h := closure_minimal hs (isClosed_closure.preimage hF) ((hd.prodMap hd) (c 0, c 1))
  have e : F (c 0, c 1) = c := by
    funext v
    have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
    conv => rhs; rw [hv]
    simp only [F]
    generalize v 0 = b
    fin_cases b <;> rfl
  exact e ▸ (show F (c 0, c 1) ∈ dynamicalCubes G 1 from h)

end B0182
