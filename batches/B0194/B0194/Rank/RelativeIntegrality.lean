module

public import B0194.Rank.IndicableRank
public import B0194.Groups.QuotientClass

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra

variable {G Q E U : Type*} [Group G] [Group Q] [DivisionRing E] [Ring U]
  {K : Subgroup G} {φ : MonoidAlgebra E G →+* U} {S : Set G} {a : Weight} {x : U}

theorem RationalExpression.mem_subgroupDivisionClosure {g : G} {k : Bool}
    (h : RationalExpression φ k g S a x) (hs : S ⊆ K) (hg : g ∈ K) :
    x ∈ subgroupDivisionClosure φ K := by
  induction h with
  | monomial t =>
    refine le_divisionClosure _ ⟨single (⟨t.1, hg⟩ : K) t.2.val, ?_⟩
    simp [homogeneousUnit]
  | inverse _ hxy hyx _ ih ij =>
    exact (subgroupDivisionClosure φ K).mul_mem
      (inv_mem_divisionClosure _ (ih (fun _ ht => hs (.inl ht)) K.one_mem) hxy hyx)
      (ij (fun _ ht => hs (.inr ht)) hg)
  | term _ ih => exact ih (fun _ ht => hs (Set.mem_insert_of_mem _ ht)) hg
  | add _ ey ih ij =>
    exact (subgroupDivisionClosure φ K).add_mem (ih (fun _ ht => hs (.inl ht)) hg)
      (ij (fun _ ht => hs (.inr ht)) (hs (.inr (ey.head_mem rfl))))

theorem LocallyIndicable.exists_relative_character (hl : LocallyIndicable Q) (f : G →* Q)
    (H : Subgroup G) (hg : H.FG) (hn : ¬ H ≤ f.ker) :
    ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧
      ∀ t : H, f t = 1 → χ t = 1 := by
  have he : H.map f ≠ ⊥ := fun h => hn fun g ht =>
    h.le (show f g ∈ H.map f from ⟨g, ht, rfl⟩)
  obtain ⟨χ, hp⟩ := hl _ he (Subgroup.FG.map_hom hg f)
  refine ⟨χ.comp (f.subgroupMap H), hp.comp (f.subgroupMap_surjective H), fun t ht => ?_⟩
  exact (congrArg χ (show f.subgroupMap H t = 1 from Subtype.ext ht)).trans (map_one χ)

variable (p : SylvesterRank U)
  (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
  (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
  {r : SylvesterRank (MonoidAlgebra E G)}
  (hr : ∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = p.rank (A.map φ))
  (hk : ∀ m n (A : Mat (MonoidAlgebra E K) m n),
    ∃ z : ℤ, r.rank (A.map (mapDomain K.subtype)) = z)
  (hc : ∀ H : Subgroup G, ¬ H ≤ K → H.FG →
    ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ CyclicInvariant r χ)

include hz hu hr hk in
theorem isUnit_of_subgroupDivisionClosure (hx : x ∈ subgroupDivisionClosure φ K) (hn : x ≠ 0) :
    IsUnit x := by
  let ψ := φ.comp (mapDomainRingHom E K.subtype)
  have hi (m n) (A : Mat U m n) (ha : ∀ i j, A i j ∈ ψ.range) :
      ∃ z : ℤ, p.rank A = z := by
    choose B hb using fun i j => show ∃ z, ψ z = A i j from ha i j
    rw [show A = (Matrix.of B).map ψ from Matrix.ext fun i j => (hb i j).symm]
    obtain ⟨z, he⟩ := hk m n (Matrix.of B)
    rw [hr] at he
    exact ⟨z, he⟩
  exact p.isUnit_of_integral
    (fun y hy => congrArg (fun M => M 0 0) (hz 1 (Matrix.of fun _ _ => y) hy))
    (fun y hy => isUnit_of_scalar_matrix _ (hu 1 _ (by rwa [Nat.cast_one]))) hn
    (p.integral_divisionClosure ψ.range hi 1 1 (Matrix.of fun _ _ => x) fun _ _ => hx)

include hz hu hr hk hc in
theorem RationalExpression.isUnit_of_relative_character (h : RationalExpression φ true 1 S a x)
    (hi : ∀ b y, Weight.degree b < Weight.degree a → RationalSum φ b y → y ≠ 0 → IsUnit y)
    (hn : x ≠ 0) : IsUnit x := by
  classical
  let H := Subgroup.closure S
  by_cases he : H ≤ K
  · exact isUnit_of_subgroupDivisionClosure p hz hu hr hk
      (h.mem_subgroupDivisionClosure (fun _ ht => he (Subgroup.subset_closure ht)) K.one_mem) hn
  obtain ⟨χ, hp, hw⟩ := hc H he ((Subgroup.fg_iff _).mpr ⟨S, rfl, h.finite⟩)
  let f := fun t : G => if ht : t ∈ H then (χ ⟨t, ht⟩).toAdd else 0
  have hf (t : H) : f t = (χ t).toAdd := by simp [f, t.property]
  obtain ⟨X, lx, hx⟩ := h.expansion p hz hu hr hw f hf hi Subgroup.subset_closure H.one_mem le_rfl
  by_contra hnu
  obtain ⟨d, hd, hu', _⟩ := lx.exists_nonunit_coefficient p hz hu hr hw hn hnu
  rcases hx d with hl | ⟨hd', _, hs⟩
  · have hh : LowerSum φ a (X d) := hl
    obtain ⟨b, hb, hz' | hh⟩ := hh
    · exact hd hz'.1
    exact hu' (hi b _ (Weight.degree_lt hb) hh hd)
  have hf1 : f 1 = 0 := by simpa using hf 1
  have hl : H ≤ χ.ker.map H.subtype := by
    unfold H
    rw [Subgroup.closure_le]
    intro t ht
    let u : H := ⟨t, Subgroup.subset_closure ht⟩
    exact ⟨u, Multiplicative.toAdd.injective
      ((hf u).symm.trans (hs (hd'.symm.trans hf1) t ht)), rfl⟩
  obtain ⟨t, ht⟩ := hp (Multiplicative.ofAdd 1)
  obtain ⟨u, hu', he'⟩ := hl t.property
  have hh : χ t = 1 := (show u = t from Subtype.ext he') ▸ (show χ u = 1 from hu')
  rw [ht] at hh
  exact one_ne_zero (show (1 : ℤ) = 0 from congrArg Multiplicative.toAdd hh)

include hz hu hr hk hc in
theorem RationalSum.isUnit_relative (h : RationalSum φ a x) (hn : x ≠ 0) : IsUnit x := by
  suffices ∀ o : Ordinal.{0}, ∀ b y, Weight.degree b = o → RationalSum φ b y →
      y ≠ 0 → IsUnit y from this _ a x rfl h hn
  intro o
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    rintro b y rfl ⟨g, S, he⟩ hy
    obtain ⟨T, ht⟩ := he.normalize
    have hv : IsUnit (homogeneousUnit φ (g⁻¹, 1)) := Group.isUnit _ |>.map _
    have hw := ht.isUnit_of_relative_character p hz hu hr hk hc
      (fun c z hc' => ih _ hc' c z rfl) (fun he => hy (hv.mul_left_eq_zero.mp he))
    have hj : IsUnit (homogeneousUnit φ (g, 1)) := Group.isUnit _ |>.map _
    have hm := hw.mul hj
    rwa [mul_assoc, ← map_mul, show (g⁻¹, (1 : Eˣ)) * (g, 1) = 1 by ext <;> simp,
      map_one, mul_one] at hm

include hk hc in
theorem integral_of_relative_cyclicInvariant (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n) :
    ∃ z : ℤ, r.rank A = z := by
  obtain ⟨V, _, ψ, q, he, hf, hv⟩ := r.exists_realization
  rw [← he]
  refine (q.integral_iff_isUnit ψ.range
    (fun y hy => congrArg (fun M => M 0 0) (hf 1 1 (Matrix.of fun _ _ => y) hy))
    (fun y hy => isUnit_of_scalar_matrix _ (hv 1 _ (by rwa [Nat.cast_one])))).mpr
      ?_ m n _ fun i j => ⟨A i j, rfl⟩
  intro y hy
  have hn : y.val ≠ 0 := fun h => hy (Subtype.ext h)
  obtain ⟨_, h⟩ := exists_rationalSum_of_mem_divisionClosure ψ y.property hn
  have hi := h.isUnit_relative q (fun i => hf i i) hv
    (r := r) (fun i j B => (he i j B).symm) hk hc hn
  obtain ⟨z, hz', hz''⟩ := isUnit_iff_exists.mp hi
  exact isUnit_iff_exists.mpr ⟨⟨z, inv_mem_divisionClosure _ y.property hz' hz''⟩,
    Subtype.ext hz', Subtype.ext hz''⟩

theorem LocallyIndicable.integralRanks_of_kernel (hl : LocallyIndicable Q) (f : G →* Q)
    (hi : IntegralRanks f.ker) : IntegralRanks G := by
  intro m n A
  refine integral_of_relative_cyclicInvariant (K := f.ker) (r := vnRankSylvester G) ?_ ?_ m n A
  · intro a b B
    change ∃ z : ℤ, vnRank (B.map (mapDomain f.ker.subtype)) = z
    rw [vnRank_map_injective _ f.ker.subtype_injective]
    exact hi _ _ B
  intro H hn hg
  obtain ⟨χ, hp, _⟩ := hl.exists_relative_character f H hg hn
  exact ⟨χ, hp, cyclicInvariant_vnRank H χ⟩

theorem integralRanks_of_indicable_quotient [K.Normal] (hl : LocallyIndicable (G ⧸ K))
    (hi : IntegralRanks K) : IntegralRanks G := by
  apply hl.integralRanks_of_kernel (QuotientGroup.mk' K)
  rwa [QuotientGroup.ker_mk']

end B0194
