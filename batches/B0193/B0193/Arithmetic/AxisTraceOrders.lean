module

public import B0193.Arithmetic.AxisRestriction
public import B0193.Arithmetic.TraceBaseChange
public import B0193.Arithmetic.ProcyclicTraceOrders
public import B0193.Arithmetic.AbelianConjugation

public section

namespace B0193

private theorem trace_orders_congr {p : ℕ} {Y Z : Type} {A B : ℕ → Type}
    (e : Y ≃ Z) (f : ∀ i, A i ≃ B i) (h : traceOrders p Y A) :
    traceOrders p Z B := by
  have he : Finite Y ↔ Finite Z :=
    ⟨fun _ => Finite.of_surjective e e.surjective,
      fun _ => Finite.of_surjective e.symm e.symm.surjective⟩
  have hi : Infinite Y ↔ Infinite Z := by
    rw [← not_finite_iff_infinite, ← not_finite_iff_infinite, he]
  have hf (i : ℕ) : Finite (A i) ↔ Finite (B i) :=
    ⟨fun _ => Finite.of_surjective (f i) (f i).surjective,
      fun _ => Finite.of_surjective (f i).symm (f i).symm.surjective⟩
  have hc (i : ℕ) := Nat.card_congr (f i)
  simpa only [traceOrders, he, hi, hf, hc, Nat.card_congr e] using h

private theorem axis_inertia {p : ℕ} [Fact p.Prime] {D K Ω : Type} [CommGroup D]
    [Field K] [Field Ω] [Algebra K Ω] (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D)
    (n : ℕ) (E : IntermediateField K Ω)
    (π : (Ω ≃ₐ[E] Ω) →* Multiplicative (PadicInt p))
    (hi : ∀ P : Ideal (integralClosure ℤ Ω), (P.inertia (Ω ≃ₐ[E] Ω)).map π =
      ((P.inertia (Ω ≃ₐ[K] Ω)).map q).comap (axisHom p D n))
    (hw : ∃ w ∈ finiteInertia K Ω, q w ≠ 1)
    (hI : ∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal →
      (P.inertia (Ω ≃ₐ[K] Ω)).map q ≠ ⊥ → (axisHom p D n).range ≤ (P.inertia (Ω ≃ₐ[K] Ω)).map q) :
    (∃ w ∈ finiteInertia E Ω, π w ≠ 1) ∧
      ∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal →
        (P.inertia (Ω ≃ₐ[E] Ω)).map π ≠ ⊥ → (P.inertia (Ω ≃ₐ[E] Ω)).map π = ⊤ := by
  have full (P : Ideal (integralClosure ℤ Ω)) (hm : P.IsMaximal)
      (hn : (P.inertia (Ω ≃ₐ[K] Ω)).map q ≠ ⊥) : (P.inertia (Ω ≃ₐ[E] Ω)).map π = ⊤ := by
    rw [hi]
    exact top_unique fun x _ => hI P hm hn ⟨x, rfl⟩
  constructor
  · obtain ⟨w, ⟨P, hm, hw⟩, hn⟩ := hw
    have hu := inertia_image_ne_bot q (I := P.inertia (Ω ≃ₐ[K] Ω)) (Ideal.mem_inertia.mpr hw) hn
    let x : Multiplicative (PadicInt p) := .ofAdd 1
    have hx : x ∈ (P.inertia (Ω ≃ₐ[E] Ω)).map π := by
      rw [full P hm hu]
      exact Subgroup.mem_top x
    obtain ⟨y, hy, ey⟩ := hx
    refine ⟨y, ⟨P, hm, Ideal.mem_inertia.mp hy⟩, ?_⟩
    rw [ey]
    exact fun h => one_ne_zero (α := PadicInt p) (congrArg Multiplicative.toAdd h)
  · intro P hm hn
    apply full P hm
    intro hz
    apply hn
    rw [hi, hz]
    apply bot_unique
    intro x hx
    have hx1 : axisHom p D n x = 1 := hx
    exact axis_injective p D n (hx1.trans (map_one (axisHom p D n)).symm)

theorem axis_trace_orders : Statements.AxisTraceOrders := by
  intro p hp K Ω _ _ _ _ _ D _ _ _ _ q cq sq n G hw hI τ r β
  let E := IntermediateField.fixedField (axisSubgroup q n)
  let f := E.fixingSubgroup.subtype.comp E.fixingSubgroupEquiv.symm.toMonoidHom
  obtain ⟨he, hfin, _⟩ := axis_fixed_field p K Ω D q cq n
  let : NumberField E := NumberField.of_module_finite K E
  let : IsAlgClosure E Ω :=
    ⟨IsAlgClosure.isAlgClosed K, ⟨fun x =>
      IsAlgebraic.tower_top E (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic K x)⟩⟩
  obtain ⟨π, ⟨cπ, sπ, eπ, hk, hl, hi⟩, _⟩ := axis_restriction p K Ω D q cq sq n
  obtain ⟨hw', hI'⟩ := axis_inertia q n E π hi hw hI
  have hq : q.ker ≤ E.fixingSubgroup := by
    rw [he]
    intro x hx
    exact ⟨1, (map_one _).trans (MonoidHom.mem_ker.mp hx).symm⟩
  obtain ⟨α, ⟨ha, hπ⟩, _⟩ := abelian_conjugation K Ω E _ _ q hq π
    (fun g h hg => axis_injective p D n ((eπ g).trans (hg.trans (eπ h).symm))) τ
  have hc (g) : f (α g) = β (f g) := by
    ext x
    obtain ⟨y, rfl⟩ := τ.surjective x
    change α g (τ y) = τ (g (τ.symm (τ y)))
    rw [τ.symm_apply_apply, ha]
  have hs := procyclic_trace_orders p E Ω π cπ sπ hw' hI' τ.toRingEquiv α.toMonoidHom ha hπ r
  have hb (H : Subgroup G) (hh : H ≤ E.fixingSubgroup) :=
    trace_base_change p r K Ω E H hh α.toMonoidHom β hc
  have hu (j : ℕ) : axisSubgroup q (n + j) ≤ E.fixingSubgroup := by
    rw [he]
    rintro g ⟨x, hx⟩
    refine ⟨.ofAdd ((p : PadicInt p) ^ j * x.toAdd), ?_⟩
    rw [← hx]
    simp [axisHom, pow_add, mul_assoc]
  refine trace_orders_congr ?_ ?_ hs
  · rw [hk]
    exact (hb _ hq).some.toEquiv
  · intro j
    rw [hl]
    exact (hb _ (hu j)).some.toEquiv

end B0193
