module

public import B0192.GraphRing.RelativeFamily
public import B0192.Tree.VertexQuotient

@[expose] public section

namespace B0192.TreeAction

open MulAction

universe u

variable {P A G D H K : Type u} [Group P] [Group A] [Group G] [Group D] [Group H]
  [DivisionRing K] (T : TreeAction P)

def RelativeImage (q : P →* G) : Prop :=
  ∀ (H K : Type u) [Group H] [DivisionRing K] (p : H →* G) (X : CrossedProduct K H),
    IsLocallyIndicable H → (∀ v : T.V, X.HasHughesFree (((stabilizer P v).map q).comap p)) →
      X.HasHughesFree ⊤

theorem relativeImage_id : T.RelativeImage (MonoidHom.id P) := by
  intro H K _ _ p X hh hx
  apply X.hasHughesFree_of_tree p T hh
  intro x
  apply X.hasHughesFree_of_le _ (hx x)
  exact Subgroup.comap_mono (fun g hg => ⟨g, hg, rfl⟩)

variable {T}

theorem RelativeImage.restrict {d : A →* D} {f : A →* P} {q : P →* G}
    (h : (T.compHom f).RelativeImage d) (hd : Function.Surjective d)
    (a : P) (hk : (q.comp f).ker = d.ker) (p : H →* G) (X : CrossedProduct K H)
    (hh : IsLocallyIndicable H)
    (hx : ∀ x : T.V, X.HasHughesFree (((stabilizer P x).map q).comap p)) :
    X.HasHughesFree ((conjugateHom (q a) (q.comp f)).range.comap p) := by
  let t := conjugateHom (q a) (q.comp f)
  let N := t.range.comap p
  have he : t.ker = d.ker := by
    rw [← hk]
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    change MulAut.conj (q a) (q (f x)) = 1 ↔ q (f x) = 1
    rw [← map_one (MulAut.conj (q a)), (MulAut.conj (q a)).injective.eq_iff, map_one]
  let e := (QuotientGroup.quotientKerEquivOfSurjective d hd).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq he.symm).trans (QuotientGroup.quotientKerEquivRange t))
  have ed (b : A) : (e (d b)).val = t b := by
    let u := QuotientGroup.quotientKerEquivOfSurjective d hd
    change (e (u (QuotientGroup.mk b))).val = _
    change (((QuotientGroup.quotientMulEquivOfEq he.symm).trans
      (QuotientGroup.quotientKerEquivRange t)) (u.symm (u (QuotientGroup.mk b)))).val = _
    rw [u.symm_apply_apply]
    rfl
  let s := (p.comp N.subtype).codRestrict t.range (fun n => n.2)
  let b := e.symm.toMonoidHom.comp s
  apply X.hasHughesFree_of_restrict N
  apply h N K b (X.restrict N) (isLocallyIndicable_of_injective N.subtype N.subtype_injective hh)
  intro x
  let M := ((stabilizer A x).map d).comap b
  let v : T.V := x
  have hm : M.map N.subtype ≤ ((stabilizer P (a • v)).map q).comap p := by
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨c, hc, hcn⟩ := show b n ∈ (stabilizer A x).map d from hn
    refine ⟨a * f c * a⁻¹, ?_, ?_⟩
    · change (a * f c * a⁻¹) • (a • v) = a • v
      rw [mul_smul, inv_smul_smul, mul_smul, show f c • v = v from hc]
    have hu : t c = p n := (ed c).symm.trans
      ((congrArg (fun z => (e z).val) hcn).trans (congrArg Subtype.val (e.apply_symm_apply (s n))))
    rw [map_mul, map_mul, map_inv]
    exact hu
  obtain ⟨j, hj⟩ := X.hasHughesFree_of_le hm (hx _)
  exact ⟨_, X.isHughesFree_restrictSub N M hj⟩

theorem relativeImage_of_vertices {I : Type*} (T U : TreeAction P) (r : I → P) (v : I → U.V)
    (hr : ∀ i, r i • v i = v i) (ho : ∀ i j (a : P), a • v i = v j → i = j)
    (he : ∀ i y, U.graph.Adj (v i) y → ∀ g ∈ U.vertexKernel r v (v i), g • y = y → g = 1)
    (q : P →* G) (hq : Function.Surjective q)
    (hn : q.ker = Subgroup.normalClosure (Set.range r))
    (hv : ∀ i, (T.compHom (stabilizer P (v i)).subtype).RelativeImage
      (QuotientGroup.mk' (Subgroup.normalClosure {(⟨r i, hr i⟩ : stabilizer P (v i))}))) :
    T.RelativeImage q := by
  obtain ⟨_, W, π, hπ, _, _, hs⟩ := U.exists_vertex_quotient r v q hq hn hr he
  intro H K _ _ p X hh hx
  apply X.hasHughesFree_of_tree p W hh
  intro y
  obtain ⟨x, rfl⟩ := hπ y
  rw [(hs x).1]
  by_cases hm : ∃ i, ∃ a : P, a • v i = x
  · obtain ⟨i, a, rfl⟩ := hm
    let B := stabilizer P (v i)
    let w : B := ⟨_, hr i⟩
    have hk : (q.comp B.subtype).ker = Subgroup.normalClosure {w} := by
      rw [(hs (v i)).2, U.vertexKernel_eq r v hr ho]
      ext b
      exact ⟨fun ⟨z, hz, heq⟩ => (show z = b from Subtype.ext heq) ▸ hz,
        fun h => ⟨b, h, rfl⟩⟩
    apply X.hasHughesFree_of_le _
      ((hv i).restrict (q := q) QuotientGroup.mk_surjective a
        (hk.trans (QuotientGroup.ker_mk' _).symm) p X hh hx)
    apply Subgroup.comap_mono
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨⟨b, hb⟩, ?_⟩
    change q a * q b * (q a)⁻¹ = q (a * b * a⁻¹)
    rw [map_mul, map_mul, map_inv]
  let B := stabilizer P x
  have hbot : U.vertexKernel r v x ≤ ⊥ := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, a, ha, _⟩
    exact (hm ⟨i, a, ha⟩).elim
  have hk : (q.comp B.subtype).ker = (MonoidHom.id B).ker := by
    rw [(hs x).2]
    ext b
    change b.val ∈ U.vertexKernel r v x ↔ b = 1
    exact ⟨fun h => Subtype.ext (Subgroup.mem_bot.mp (hbot h)), fun h => h ▸ Subgroup.one_mem _⟩
  apply X.hasHughesFree_of_le _
    ((T.compHom B.subtype).relativeImage_id.restrict (q := q) Function.surjective_id 1 hk
      p X hh hx)
  apply Subgroup.comap_mono
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨⟨b, hb⟩, ?_⟩
  change q 1 * q b * (q 1)⁻¹ = q b
  simp

end B0192.TreeAction
