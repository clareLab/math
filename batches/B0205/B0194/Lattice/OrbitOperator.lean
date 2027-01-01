module

public import B0194.Lattice.OrbitInduction

@[expose] public noncomputable section

namespace B0194.OrbitCoordinates

variable {G V V' ι ρ : Type*} [Group G] [MulAction G V] [MulAction G V']
  {label : ι → V} {row : ρ → V'} (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)
  (M : L2 (ι × G) →L[ℂ] L2 (ρ × G))

def restriction (b : R.A) : L2 (ρ × G) →L[ℂ] L2 (R.J b × R.H b) :=
  l2Restrict _ (orbitEmbedding_injective R.r R.e R.t b)

theorem restriction_translate (b : R.A) (k : R.H b) (x : L2 (ρ × G)) :
    R.restriction b (rightTranslate (k : G) x) = rightTranslate k (R.restriction b x) := by
  refine lp.ext (funext fun p => ?_)
  change (x : ρ × G → ℂ) (R.e ⟨b, p.1⟩, R.t b p.1 * (p.2 : G) * (k : G)) =
    (x : ρ × G → ℂ) (R.e ⟨b, p.1⟩, R.t b p.1 * ((p.2 : G) * (k : G)))
  rw [mul_assoc]

def block (a : C.A) (b : R.A) (u : G) :
    L2 (C.J a × R.H b) →L[ℂ] L2 (R.J b × R.H b) :=
  (R.restriction b).comp (M.comp (C.blockExtension a u (R.H b)))

theorem block_commutes (hM : CommutesWithRightTranslations M)
    (a : C.A) (b : R.A) (u : G) :
    CommutesWithRightTranslations (C.block R M a b u) := by
  intro k y
  simp only [block, ContinuousLinearMap.comp_apply, blockExtension_translate]
  rw [hM, restriction_translate]

def MapsTo (W : C.Family) (Y : R.Family) : Prop :=
  ∀ a b u (hu : ∀ h : C.H a, u⁻¹ * (h : G) * u ∈ R.H b),
    ∀ x ∈ (induced (C.inclusion_injective a u hu) (W a)).1, C.block R M a b u x ∈ (Y b).1

theorem mapsTo_of_assemble {W : C.Family} {Y : R.Family}
    (h : ∀ x ∈ (C.assemble W).1, M x ∈ (R.assemble Y).1) : C.MapsTo R M W Y := by
  intro a b u hu x hx
  have he := (R.mem_assemble Y _).mp (h _ (C.blockExtension_mem a u hu W hx)) b 1
  rw [orbitRestriction_one] at he
  exact he

theorem mem_range_blockEmbedding (a : C.A) (u : G) (K : Subgroup G)
    (hu : ∀ h : C.H a, u⁻¹ * (h : G) * u ∈ K) {q : ι × G}
    (hq : q.2⁻¹ • label q.1 = u⁻¹ • C.r a) : q ∈ Set.range (C.blockEmbedding a u K) := by
  obtain ⟨j, g⟩ := q
  obtain ⟨⟨a', i⟩, rfl⟩ := C.e.surjective j
  change g⁻¹ • label (C.e ⟨a', i⟩) = u⁻¹ • C.r a at hq
  rw [← C.transport] at hq
  have he : (u * g⁻¹ * C.t a' i) • C.r a' = C.r a := by
    rw [mul_smul, mul_smul, hq, smul_inv_smul]
  have ha := C.disjoint _ _ _ he
  subst a'
  let h : C.H a := ⟨_, he⟩
  refine ⟨(i, ⟨_, hu h⁻¹⟩), Prod.ext rfl ?_⟩
  change C.t a i * u * (u⁻¹ * (u * g⁻¹ * C.t a i)⁻¹ * u) = g
  group

variable (label row) in
def RespectsStabilizers : Prop :=
  ∀ p (x : L2 (ι × G)), (∀ q : ι × G,
    MulAction.stabilizer G (q.2⁻¹ • label q.1) ≤ MulAction.stabilizer G (p.2⁻¹ • row p.1) →
    (x : _ → ℂ) q = 0) → (M x : ρ × G → ℂ) p = 0

theorem assemble_restriction (hs : RespectsStabilizers label row M)
    {W : C.Family} {Y : R.Family} (h : C.MapsTo R M W Y) (b : R.A)
    (x : L2 (ι × G)) (hx : x ∈ (C.assemble W).1) : R.restriction b (M x) ∈ (Y b).1 := by
  let f := fun q : ι × G => q.2⁻¹ • label q.1
  have hsum := ((R.restriction b).comp M).hasSum (hasSum_l2Select_fibre f x)
  refine hsum.mem (Y b).2.1 fun v => ?_
  let z := l2Select (f ⁻¹' {v}) x
  change R.restriction b (M z) ∈ (Y b).1
  by_cases hv : ∃ q, f q = v ∧ MulAction.stabilizer G v ≤ R.H b
  · obtain ⟨⟨i, g⟩, he, hle⟩ := hv
    obtain ⟨⟨a, j⟩, rfl⟩ := C.e.surjective i
    let u := (C.t a j)⁻¹ * g
    have hu : u⁻¹ • C.r a = v := by
      unfold u
      rw [mul_inv_rev, inv_inv, mul_smul, C.transport]
      exact he
    have hi (k : C.H a) : u⁻¹ * (k : G) * u ∈ R.H b := by
      apply hle
      change (u⁻¹ * (k : G) * u) • v = v
      rw [← hu, mul_smul, smul_inv_smul, mul_smul, show (k : G) • C.r a = C.r a from k.2]
    have hz : z ∈ (C.assemble W).1 := C.select_mem W v x hx
    have e : C.blockExtension a u (R.H b) (C.blockRestriction a u (R.H b) z) = z := by
      rw [blockExtension, blockRestriction, l2Extend_l2Restrict]
      apply l2Select_eq_self
      intro q hq
      unfold z
      rw [l2Select_apply, Set.indicator_of_notMem]
      exact fun heq => hq (C.mem_range_blockEmbedding a u _ hi
        ((show f q = v from heq).trans hu.symm))
    rw [← e]
    exact h a b u hi _ (C.blockRestriction_mem a u hi W hz)
  · suffices R.restriction b (M z) = 0 by rw [this]; exact (Y b).1.zero_mem
    refine lp.ext (funext fun p => ?_)
    apply hs (orbitEmbedding R.r R.e R.t b p)
    intro q hq
    have hr := orbitEmbedding_smul R.r R.e R.t row R.transport b p 1
    rw [mul_one, inv_one, one_smul] at hr
    rw [hr] at hq
    change (l2Select (f ⁻¹' {v}) x : ι × G → ℂ) q = 0
    rw [l2Select_apply, Set.indicator_of_notMem]
    intro he
    exact hv ⟨q, he, (show f q = v from he) ▸ (show MulAction.stabilizer G (f q) ≤ R.H b from hq)⟩

theorem assemble_mapsTo (hM : CommutesWithRightTranslations M)
    (hs : RespectsStabilizers label row M) {W : C.Family} {Y : R.Family}
    (h : C.MapsTo R M W Y) : ∀ x ∈ (C.assemble W).1, M x ∈ (R.assemble Y).1 := by
  intro x hx
  rw [mem_assemble]
  intro b g
  change R.restriction b (rightTranslate g (M x)) ∈ (Y b).1
  rw [← hM]
  exact C.assemble_restriction R M hs h b _ ((C.assemble W).2.2 g x hx)

end B0194.OrbitCoordinates
