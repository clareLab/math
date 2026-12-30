module

public import B0193.Arithmetic.InertiaRepresentatives
public import B0193.Arithmetic.OrdinaryLayerRelations
public import B0193.Arithmetic.UnramifiedSurjection

public section

namespace B0193

theorem geometric_sum_blocks {R : Type} [Semiring R] (c : R) (k l : ℕ) :
    ∑ i ∈ Finset.range (k * l), c ^ i =
      (∑ i ∈ Finset.range l, c ^ (k * i)) * ∑ i ∈ Finset.range k, c ^ i := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, add_mul, Finset.mul_sum]
    simp only [pow_add, Finset.mul_sum]

theorem ordinary_norm_recurrence : Statements.OrdinaryNormRecurrence := by
  intro p hp K Ω _ _ _ _ _ π cπ sπ G hw hI Y j
  obtain ⟨ι, fi, ni, P, _, hP, hc⟩ := inertia_representatives p K Ω π cπ hw hI
  let I := fun i => (P i).inertia G
  let o := Classical.choice ni
  have lift (i : ι) (a : Multiplicative (PadicInt p)) : ∃ t ∈ I i, π t = a := by
    change a ∈ (I i).map π
    rw [show (I i).map π = ⊤ from (hP i).2]
    exact Subgroup.mem_top _
  have cover (w : G) (hin : w ∈ finiteInertia K Ω) (h : π w ≠ 1) :
      ∃ t : G, ∃ i, t * w * t⁻¹ ∈ I i := by
    obtain ⟨Q, hQ, hq⟩ := hin
    have hu := inertia_image_ne_bot π (I := Q.inertia G) (Ideal.mem_inertia.mpr hq) h
    obtain ⟨i, t, _, he⟩ := hc Q hQ hu
    refine ⟨t, i, ?_⟩
    unfold I
    rw [he]
    exact ⟨w, Ideal.mem_inertia.mpr hq, rfl⟩
  choose g hgi hg using fun i => lift i (.ofAdd 1)
  obtain ⟨μ, hμ, c, cc, act, ker⟩ := ordinary_layer_relations p K Ω ι π cπ sπ P o
    (fun i => (hP i).1) (fun i => (hP i).2) cover g hgi hg
  let : Module (PadicInt p) Y := μ
  let y := fun i => j ⟨g i * (g o)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hg, hg, mul_inv_cancel]⟩
  let N := fun k => ∑ i ∈ Finset.range k, c ^ i
  let J := fun k => (relations c y).map (N k)
  refine ⟨μ, hμ, c, cc, ⟨g o, hg o, act⟩, J, ?_⟩
  intro k hk L
  constructor
  · have h : π.ker ≤ L := by
      intro x hx
      exact ⟨0, by rw [show π x = 1 from hx, toAdd_one, mul_zero]⟩
    have hs (z : L) : ∃ x : π.ker, ∃ t : L, t.val ∈ ordinaryRelations K Ω ∧
        z = Subgroup.inclusion h x * t := by
      obtain ⟨t, ht, he⟩ := lift o (π z.val)
      have hl : t ∈ L := by
        obtain ⟨a, ha⟩ := z.property
        exact ⟨a, by rw [he, ha]⟩
      have hx : z.val * t⁻¹ ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
      let : (P o).IsMaximal := (hP o).1
      refine ⟨⟨_, hx⟩, ⟨t, hl⟩, Or.inl ((absolute_inertia K Ω (P o)).2.2.2 ht), ?_⟩
      exact Subtype.ext (inv_mul_cancel_right z.val t).symm
    obtain ⟨f, ⟨cf, hf, sf, _⟩, _⟩ := unramified_surjection p K Ω π.ker L h hs
    refine ⟨h, f.toAdditive, cf, sf, fun x => congrArg Additive.ofMul (hf x), ?_⟩
    apply SetLike.ext
    intro z
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective z.toMul
    have hz : z = j x := congrArg Additive.ofMul hx.symm
    rw [hz]
    change f (QuotientGroup.mk x) = 1 ↔ j x ∈ J k
    rw [hf, QuotientGroup.eq_one_iff, ← show x.val ∈
        (unramifiedKernel K Ω p L).map L.subtype ↔ j x ∈ J k from ker k hk x]
    exact ⟨fun hx => ⟨_, hx, rfl⟩, fun ⟨u, hu, he⟩ =>
      (show u = Subgroup.inclusion h x from Subtype.ext he) ▸ hu⟩
  · intro l _
    have he : N (k * l) = (∑ i ∈ Finset.range l, c ^ (k * i)).comp (N k) :=
      geometric_sum_blocks c k l
    unfold J
    rw [he, Submodule.map_comp]

end B0193
