module

public import B0192.Descent.Sylvester

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  {U : DivRep (X.treeRing T i)}

theorem exists_matrix_representation_of_map (N : Subgroup G) [N.Normal]
    [Fintype (G ⧸ N)] [DecidableEq (G ⧸ N)] {s : G ⧸ N → G}
    (hs : ∀ a, (s a : G ⧸ N) = a) {D : Type u} [DivisionRing D] (p : X.R →+* D) :
    ∃ (f : X.R →+* Matrix (G ⧸ N) (G ⧸ N) D)
      (e : D →+* Matrix (G ⧸ N) (G ⧸ N) D),
      (∀ x : X.sub N, e (p x) = f x.val) ∧
        ∀ c : G ⧸ N → D, ∑ a, e (c a) * f (X.unit (s a)) = 0 → ∀ a, c a = 0 := by
  let B : DivRep (X.sub N) := ⟨D, p.comp (X.sub N).subtype⟩
  let u := fun a => Units.map p.toMonoidHom (X.unit (s a))
  let θ : G ⧸ N → D →+* D := fun a =>
    { toFun := fun x => (u a : D) * x * ((u a)⁻¹ : Dˣ)
      map_zero' := by simp
      map_one' := by simp
      map_add' := fun x y => by simp only [mul_add, add_mul]
      map_mul' := fun x y => by simp [mul_assoc] }
  refine X.exists_matrix_representation_of_conjugation (B := B) hs θ ?_
  intro a x
  change p (X.unit (s a)) * p x * p ((X.unit (s a))⁻¹ : X.Rˣ) =
    p (X.conjugation N (s a) x)
  rw [X.conjugation_apply, map_mul, map_mul]

theorem independentCosets_of_isUniversal (hi : ∀ v, X.IsLinnell _ (i v))
    (hR : IsSylvesterDomain (X.treeRing T i)) (hU : U.IsUniversal)
    (N : Subgroup G) [N.Normal] [N.FiniteIndex] :
    X.IndependentCosets (X.treeRep T i U) N := by
  classical
  let _ := Fintype.ofFinite (G ⧸ N)
  let s := fun a : G ⧸ N => a.out
  have hs : ∀ a, (s a : G ⧸ N) = a := QuotientGroup.out_eq'
  let p := U.map.comp (X.treeRingOf T i)
  obtain ⟨f, e, he, hind⟩ := X.exists_matrix_representation_of_map N hs p
  have hh (v : T.V) : ∃ q : (i v).D →+* Matrix (G ⧸ N) (G ⧸ N) U.D,
      ∀ x : X.sub (stabilizer G v), q ((i v).map x) = f x.val := by
    let V := stabilizer G v
    let M := N ⊓ V
    have hf : Finite (V ⧸ M.subgroupOf V) := by
      unfold M
      rw [Subgroup.inf_subgroupOf_right]
      infer_instance
    let q := e.comp (U.map.comp (X.vertexMap T i v))
    apply X.exists_extension_of_isLinnell (show M ≤ V from inf_le_right) (hi v) f
      (q.comp (X.coefficientField (i v) M).subtype)
    intro x
    let y := Subring.inclusion (X.sub_mono (show M ≤ V from inf_le_right)) x
    change e (U.map (X.vertexMap T i v ((i v).map y))) = _
    rw [X.vertexMap_apply]
    exact he (Subring.inclusion (X.sub_mono (show M ≤ N from inf_le_left)) x)
  choose q hq using hh
  obtain ⟨g, hg, -⟩ := X.existsUnique_treeRingHom f q hq fun v => (hi v).2.1
  let D := X.treeRep T i U
  let F := X.coefficientField D N
  let r : G ⧸ N → (⊤ : Subgroup G) := fun a => ⟨s a, Subgroup.mem_top _⟩
  apply X.independentCosets_of_transversal (r := r)
  · intro x
    refine ⟨↑(x : G), ?_⟩
    have h := QuotientGroup.eq_iff_div_mem.1 (hs ↑(x : G)).symm
    rw [div_eq_mul_inv] at h
    exact h
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  let ι := (X.treeRingOf T i).comp (X.sub N).subtype
  let j : F →+* U.D := F.subtype
  have hz := sum_eq_zero_of_universal hU hR
    (X.isEpic_coefficientRep D (show N ≤ ⊤ from le_top)) ι g (e.comp j) j
    (fun x => (he x).trans (hg x).symm) (fun _ => rfl) c
    (fun k => X.treeRingOf T i (X.unit (s k))) hc
  apply Subtype.ext
  simp only [hg] at hz
  exact hind (fun k => j (c k)) hz a

end B0192.CrossedProduct
