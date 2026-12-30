module

public import B0192.GraphRing.CyclicRelator

public section

namespace B0192.TreeAction

open MulAction

universe u

variable {P G : Type u} [Group P] [Group G] {I : Type*}

theorem relators_of_vertices (T U : TreeAction P) (r : I → P) (v : I → U.V)
    (hr : ∀ i, r i • v i = v i) (ho : ∀ i j (a : P), a • v i = v j → i = j)
    (he : ∀ i y, U.graph.Adj (v i) y → ∀ g ∈ U.vertexKernel r v (v i), g • y = y → g = 1)
    (q : P →* G) (hq : Function.Surjective q)
    (hn : q.ker = Subgroup.normalClosure (Set.range r))
    (hv : ∀ i, (T.compHom (stabilizer P (v i)).subtype).RelatorConclusion ⟨r i, hr i⟩) :
    T.RelativeImage q ∧
      ∃ (s : I × G → P) (e : FreeGroup (I × G) ≃* q.ker),
        (∀ j, q (s j) = j.2) ∧
        ∀ j, (e (FreeGroup.of j)).val = s j * r j.1 * (s j)⁻¹ := by
  obtain ⟨ha, _, _, _, _, _, hs⟩ := U.exists_vertex_quotient r v q hq hn hr he
  refine ⟨relativeImage_of_vertices T U r v hr ho he q hq hn (fun i => (hv i).1), ?_⟩
  apply U.exists_normalClosure_basis q r v hq hn hr ho ha
  intro i
  let B := stabilizer P (v i)
  let w : B := ⟨_, hr i⟩
  have hk : (q.comp B.subtype).ker = Subgroup.normalClosure {w} := by
    rw [(hs (v i)).2, U.vertexKernel_eq r v hr ho]
    ext b
    exact ⟨fun ⟨z, hz, heq⟩ => (show z = b from Subtype.ext heq) ▸ hz,
      fun h => ⟨b, h, rfl⟩⟩
  have hB : B.subtype.range = B := by
    ext x
    exact ⟨fun ⟨a, h⟩ => h ▸ a.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  exact Classical.choice ((hv i).2.vertexRelation U q (v i) B.subtype
    B.subtype_injective hB hk)

theorem relatorConclusion_of_vertex (T U : TreeAction P) (w : P) (v : U.V) (hw : w • v = v)
    (he : ∀ y, U.graph.Adj v y → ∀ g : stabilizer P v,
      g ∈ Subgroup.normalClosure {(⟨w, hw⟩ : stabilizer P v)} → g.val • y = y → g = 1)
    (hv : (T.compHom (stabilizer P v).subtype).RelatorConclusion ⟨w, hw⟩) :
    T.RelatorConclusion w := by
  let r := fun _ : Unit => w
  let z := fun _ : Unit => v
  let q := QuotientGroup.mk' (Subgroup.normalClosure {w})
  have hn : q.ker = Subgroup.normalClosure (Set.range r) := by
    rw [QuotientGroup.ker_mk', Set.range_const]
  have ho : ∀ i j (a : P), a • z i = z j → i = j := fun _ _ _ _ => Subsingleton.elim _ _
  have hu (i) (y) (hy : U.graph.Adj (z i) y) (g) (hg : g ∈ U.vertexKernel r z (z i))
      (hgy : g • y = y) : g = 1 := by
    rw [U.vertexKernel_eq r z (fun _ => hw) ho i] at hg
    obtain ⟨a, ha, rfl⟩ := hg
    exact congrArg Subtype.val (he y hy a ha hgy)
  obtain ⟨h, s, e, hs, hb⟩ := relators_of_vertices T U r z (fun _ => hw) ho hu q
    QuotientGroup.mk_surjective hn (fun _ => hv)
  refine ⟨h, (hasCohenLyndonBasis_iff w).mpr ?_⟩
  let d := (Equiv.punitProd (P ⧸ Subgroup.normalClosure {w})).symm
  refine ⟨fun g => s ((), g), (FreeGroup.freeGroupCongr d).trans e, fun g => hs ((), g),
    fun g => ?_⟩
  change (e (FreeGroup.map d (FreeGroup.of g))).val = _
  rw [FreeGroup.map.of]
  exact hb ((), g)

end B0192.TreeAction
