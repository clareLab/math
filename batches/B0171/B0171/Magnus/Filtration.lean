module

public import B0171.Magnus.Submonoid
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

namespace B0171

open B0096

noncomputable section

open LargeMonoidAlgebra

section Leading

variable {X : Type*} [LinearOrder X]

def IsLeadingPositive (c : X → ℤ) : Prop :=
  ∃ m, 0 < c m ∧ ∀ m' < m, c m' = 0

theorem IsLeadingPositive.ne_zero {c : X → ℤ} (h : IsLeadingPositive c) : c ≠ 0 := by
  obtain ⟨m, hm, -⟩ := h
  intro h0
  rw [h0] at hm
  exact lt_irrefl 0 hm

theorem IsLeadingPositive.add {c c' : X → ℤ} (h : IsLeadingPositive c)
    (h' : IsLeadingPositive c') : IsLeadingPositive (c + c') := by
  obtain ⟨m, hm, hlt⟩ := h
  obtain ⟨m', hm', hlt'⟩ := h'
  rcases lt_trichotomy m m' with hmm | rfl | hmm
  · refine ⟨m, ?_, fun k hk => ?_⟩
    · rw [Pi.add_apply, hlt' m hmm, add_zero]
      exact hm
    · rw [Pi.add_apply, hlt k hk, hlt' k (hk.trans hmm), add_zero]
  · refine ⟨m, ?_, fun k hk => ?_⟩
    · rw [Pi.add_apply]
      exact add_pos hm hm'
    · rw [Pi.add_apply, hlt k hk, hlt' k hk, add_zero]
  · refine ⟨m', ?_, fun k hk => ?_⟩
    · rw [Pi.add_apply, hlt m' hmm, zero_add]
      exact hm'
    · rw [Pi.add_apply, hlt k (hk.trans hmm), hlt' k hk, add_zero]

theorem isLeadingPositive_or_neg {c : X → ℤ} (hfin : (Function.support c).Finite) (hc : c ≠ 0) :
    IsLeadingPositive c ∨ IsLeadingPositive (-c) := by
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨m, hm⟩ : ∃ m, c m ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (funext h)
    exact ⟨m, hfin.mem_toFinset.2 hm⟩
  have hm : c (hfin.toFinset.min' hne) ≠ 0 := hfin.mem_toFinset.1 (Finset.min'_mem _ hne)
  have hlt : ∀ k < hfin.toFinset.min' hne, c k = 0 := fun k hk => by
    by_contra h
    exact absurd (Finset.min'_le _ k (hfin.mem_toFinset.2 h)) (not_le.2 hk)
  rcases lt_or_gt_of_ne hm with h | h
  · refine Or.inr ⟨hfin.toFinset.min' hne, ?_, fun k hk => ?_⟩
    · rw [Pi.neg_apply]
      omega
    · rw [Pi.neg_apply, hlt k hk, neg_zero]
  · exact Or.inl ⟨_, h, hlt⟩

end Leading

theorem exists_surjective_of_ne_one {K : Type*} [Group K] (θ : K →* Multiplicative ℤ)
    (h : θ ≠ 1) : ∃ α : K →* Multiplicative ℤ, Function.Surjective α := by
  let H : AddSubgroup ℤ :=
    { carrier := Set.range fun k => Multiplicative.toAdd (θ k)
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a * b, by simp⟩
      zero_mem' := ⟨1, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, rfl⟩
        exact ⟨a⁻¹, by simp⟩ }
  obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic H).exists_generator
  have hdvd : ∀ k, (g : ℤ) ∣ Multiplicative.toAdd (θ k) := fun k => by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ⟨_, k, rfl⟩)
    have hn' := congrArg Subtype.val hn
    simp only [AddSubgroup.coe_zsmul, smul_eq_mul] at hn'
    exact ⟨n, by rw [← hn', mul_comm]⟩
  have hg0 : (g : ℤ) ≠ 0 := by
    intro h0
    apply h
    refine MonoidHom.ext fun k => ?_
    have := hdvd k
    rw [h0, zero_dvd_iff, toAdd_eq_zero] at this
    exact this
  obtain ⟨k₀, hk₀⟩ := g.2
  replace hk₀ : Multiplicative.toAdd (θ k₀) = g := hk₀
  refine ⟨{ toFun := fun k => Multiplicative.ofAdd (Multiplicative.toAdd (θ k) / g)
            map_one' := by simp
            map_mul' := fun k l => by
              rw [map_mul, toAdd_mul, Int.add_ediv_of_dvd_left (hdvd k), ofAdd_add] }, ?_⟩
  intro z
  refine ⟨k₀ ^ Multiplicative.toAdd z, ?_⟩
  change Multiplicative.ofAdd (Multiplicative.toAdd (θ (k₀ ^ Multiplicative.toAdd z)) / g) = z
  rw [map_zpow, toAdd_zpow, hk₀, smul_eq_mul, Int.mul_ediv_cancel _ hg0]
  rfl

variable {W : Type*} [DecidableEq W] {Gr : SimpleGraph W}

variable (Gr) in
def IsLocallyFinite (f : MagnusSeries Gr) : Prop :=
  ∀ d, {m | letterDegree Gr m = d ∧ f.coeff m ≠ 0}.Finite

theorem IsLocallyFinite.add {f g : MagnusSeries Gr} (hf : IsLocallyFinite Gr f)
    (hg : IsLocallyFinite Gr g) : IsLocallyFinite Gr (f + g) := fun d =>
  ((hf d).union (hg d)).subset fun m ⟨hm, hne⟩ => by
    rw [coeff_add] at hne
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at h
    exact hne (by rw [h.1 hm, h.2 hm, add_zero])

theorem IsLocallyFinite.neg {f : MagnusSeries Gr} (hf : IsLocallyFinite Gr f) :
    IsLocallyFinite Gr (-f) := fun d =>
  (hf d).subset fun m ⟨hm, hne⟩ => ⟨hm, fun h => hne (by rw [coeff_neg, h, neg_zero])⟩

theorem IsLocallyFinite.sub {f g : MagnusSeries Gr} (hf : IsLocallyFinite Gr f)
    (hg : IsLocallyFinite Gr g) : IsLocallyFinite Gr (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem isLocallyFinite_single (a : projectionSubmonoid Gr) (r : ℤ) :
    IsLocallyFinite Gr (single a r) := fun _ =>
  (Set.finite_singleton a).subset fun m ⟨_, hne⟩ => by
    classical
    by_contra h
    rw [Set.mem_singleton_iff] at h
    exact hne (by rw [coeff_single, ite_eq_right h])

theorem isLocallyFinite_one : IsLocallyFinite Gr 1 := fun _ =>
  (Set.finite_singleton (1 : projectionSubmonoid Gr)).subset fun m ⟨_, hne⟩ => by
    classical
    by_contra h
    rw [Set.mem_singleton_iff] at h
    exact hne (by rw [coeff_one, ite_eq_right h])

theorem IsLocallyFinite.mul {f g : MagnusSeries Gr} (hf : IsLocallyFinite Gr f)
    (hg : IsLocallyFinite Gr g) : IsLocallyFinite Gr (f * g) := by
  intro d
  refine (Set.Finite.biUnion (Finset.range (d + 1)).finite_toSet
    fun i _ => (hf i).image2 (· * ·) (hg (d - i))).subset ?_
  rintro m ⟨hm, hne⟩
  rw [coeff_mul] at hne
  obtain ⟨q, hq, hq0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hq' := mem_factorisations.1 hq
  have hd := letterDegree_mul Gr q.1 q.2
  rw [hq', hm] at hd
  refine Set.mem_iUnion₂.2 ⟨letterDegree Gr q.1, ?_, q.1, ⟨rfl, left_ne_zero_of_mul hq0⟩, q.2,
    ⟨by omega, right_ne_zero_of_mul hq0⟩, hq'⟩
  rw [Finset.mem_coe, Finset.mem_range]
  omega

theorem IsLocallyFinite.pow {f : MagnusSeries Gr} (hf : IsLocallyFinite Gr f) (n : ℕ) :
    IsLocallyFinite Gr (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isLocallyFinite_one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem IsLocallyFinite.geometricInverse {x : MagnusSeries Gr} (hx : IsLocallyFinite Gr x) :
    IsLocallyFinite Gr (geometricInverse (letterDegree Gr) x) := by
  intro d
  refine (Set.Finite.biUnion (Finset.range (d + 1)).finite_toSet
    fun k _ => hx.neg.pow k d).subset ?_
  rintro m ⟨hm, hne⟩
  rw [LargeMonoidAlgebra.geometricInverse, coeff_ofCoeff] at hne
  obtain ⟨k, hk, hk0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine Set.mem_iUnion₂.2 ⟨k, ?_, hm, hk0⟩
  rw [Finset.mem_range] at hk
  rw [Finset.mem_coe, Finset.mem_range]
  omega

variable (Gr) in
def magnusSubgroup : Subgroup (MagnusSeries Gr)ˣ where
  carrier := {u | IsLocallyFinite Gr (u : MagnusSeries Gr) ∧
    IsLocallyFinite Gr (↑u⁻¹ : MagnusSeries Gr) ∧
    HasOrderAtLeast (letterDegree Gr) ((u : MagnusSeries Gr) - 1) 1 ∧
    HasOrderAtLeast (letterDegree Gr) ((↑u⁻¹ : MagnusSeries Gr) - 1) 1}
  one_mem' := by
    refine ⟨isLocallyFinite_one, ?_, ?_, ?_⟩
    · rw [inv_one]
      exact isLocallyFinite_one
    · rw [Units.val_one, sub_self]
      exact fun _ _ => rfl
    · rw [inv_one, Units.val_one, sub_self]
      exact fun _ _ => rfl
  mul_mem' := by
    rintro u v ⟨hu1, hu2, hu3, hu4⟩ ⟨hv1, hv2, hv3, hv4⟩
    have key : ∀ a b : MagnusSeries Gr, a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) :=
      fun a b => by noncomm_ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Units.val_mul]
      exact hu1.mul hv1
    · rw [mul_inv_rev, Units.val_mul]
      exact hv2.mul hu2
    · rw [Units.val_mul, key]
      exact (hu3.add hv3).add ((hu3.mul (letterDegree_mul Gr) hv3).mono (by norm_num))
    · rw [mul_inv_rev, Units.val_mul, key]
      exact (hv4.add hu4).add ((hv4.mul (letterDegree_mul Gr) hu4).mono (by norm_num))
  inv_mem' := by
    rintro u ⟨h1, h2, h3, h4⟩
    exact ⟨h2, by rw [inv_inv]; exact h1, h4, by rw [inv_inv]; exact h3⟩

theorem magnusHom_mem (a : RightAngledArtinGroup Gr) : magnusHom Gr a ∈ magnusSubgroup Gr := by
  have key : a ∈ (magnusSubgroup Gr).comap (magnusHom Gr) := by
    refine PresentedGroup.generated_by _ _ (fun w => ?_) a
    rw [Subgroup.mem_comap, magnusHom_of]
    have hx := hasOrderAtLeast_single_letterGenerator Gr w
    have hl := isLocallyFinite_single (Gr := Gr) (letterGenerator Gr w) 1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [val_magnusSeriesUnit]
      exact isLocallyFinite_one.add hl
    · exact hl.geometricInverse
    · rw [val_magnusSeriesUnit, add_sub_cancel_left]
      exact hx
    · exact hasOrderAtLeast_geometricInverse_sub_one (letterDegree_mul Gr) hx
  exact Subgroup.mem_comap.1 key

variable (Gr) in
def component (f : MagnusSeries Gr) (d : ℕ) (m : projectionSubmonoid Gr) : ℤ :=
  if letterDegree Gr m = d then f.coeff m else 0

theorem component_add (f g : MagnusSeries Gr) (d : ℕ) :
    component Gr (f + g) d = component Gr f d + component Gr g d := by
  funext m
  simp only [component, Pi.add_apply, coeff_add]
  split_ifs <;> simp

theorem component_neg (f : MagnusSeries Gr) (d : ℕ) :
    component Gr (-f) d = -component Gr f d := by
  funext m
  simp only [component, Pi.neg_apply, coeff_neg]
  split_ifs <;> simp

theorem component_zero (d : ℕ) : component Gr 0 d = 0 := by
  funext m
  simp [component]

theorem component_eq_zero_of_hasOrderAtLeast {f : MagnusSeries Gr} {d e : ℕ}
    (hf : HasOrderAtLeast (letterDegree Gr) f d) (h : e < d) : component Gr f e = 0 := by
  funext m
  simp only [component, Pi.zero_apply]
  split_ifs with hm
  · exact hf m (hm ▸ h)
  · rfl

theorem IsLocallyFinite.finite_support_component {f : MagnusSeries Gr}
    (hf : IsLocallyFinite Gr f) (d : ℕ) : (Function.support (component Gr f d)).Finite :=
  (hf d).subset fun m hm => by
    simp only [Function.mem_support, component] at hm
    split_ifs at hm with h
    · exact ⟨h, hm⟩
    · exact absurd rfl hm

theorem exists_lowest {f : MagnusSeries Gr} (hf : f ≠ 0) :
    ∃ d, HasOrderAtLeast (letterDegree Gr) f d ∧ component Gr f d ≠ 0 := by
  classical
  have hex : ∃ d, component Gr f d ≠ 0 := by
    obtain ⟨m, hm⟩ : ∃ m, f.coeff m ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (LargeMonoidAlgebra.ext h)
    refine ⟨letterDegree Gr m, fun h => hm ?_⟩
    have := congrFun h m
    simpa [component] using this
  refine ⟨Nat.find hex, fun m hm => ?_, Nat.find_spec hex⟩
  have h := Nat.find_min hex hm
  push Not at h
  have := congrFun h m
  simpa [component] using this

theorem lowest_add {z r : MagnusSeries Gr} {d : ℕ} (hz : HasOrderAtLeast (letterDegree Gr) z d)
    (hr : HasOrderAtLeast (letterDegree Gr) r (d + 1)) :
    HasOrderAtLeast (letterDegree Gr) (z + r) d ∧ component Gr (z + r) d = component Gr z d :=
  ⟨hz.add (hr.mono (Nat.le_succ d)), by
    rw [component_add, component_eq_zero_of_hasOrderAtLeast hr (Nat.lt_succ_self d), add_zero]⟩

theorem one_le_of_component_ne_zero {f : MagnusSeries Gr} {d : ℕ}
    (hf : HasOrderAtLeast (letterDegree Gr) f 1) (h : component Gr f d ≠ 0) : 1 ≤ d := by
  by_contra hd
  exact h (component_eq_zero_of_hasOrderAtLeast hf (by omega))

theorem val_magnusHom_sub_one_ne_zero {a : RightAngledArtinGroup Gr} (ha : a ≠ 1) :
    (magnusHom Gr a : MagnusSeries Gr) - 1 ≠ 0 := by
  intro h
  apply ha
  apply magnusHom_injective Gr
  rw [map_one]
  exact Units.ext (sub_eq_zero.1 h)

theorem val_mul_sub_one (a b : MagnusSeries Gr) :
    a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) := by
  noncomm_ring

theorem exists_surjective_int (K : Subgroup (RightAngledArtinGroup Gr)) (hK : K ≠ ⊥) :
    ∃ α : K →* Multiplicative ℤ, Function.Surjective α := by
  classical
  have hex : ∃ d, ∃ k ∈ K, k ≠ 1 ∧
      HasOrderAtLeast (letterDegree Gr) ((magnusHom Gr k : MagnusSeries Gr) - 1) d ∧
      component Gr ((magnusHom Gr k : MagnusSeries Gr) - 1) d ≠ 0 := by
    obtain ⟨k, hk1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hK
    have hk1' : (k : RightAngledArtinGroup Gr) ≠ 1 := fun h => hk1 (Subtype.ext h)
    obtain ⟨d, hd⟩ := exists_lowest (val_magnusHom_sub_one_ne_zero hk1')
    exact ⟨d, k, k.2, hk1', hd⟩
  obtain ⟨k₀, hk₀K, -, -, hk₀c⟩ := Nat.find_spec hex
  obtain ⟨m₀, hm₀⟩ : ∃ m,
      component Gr ((magnusHom Gr k₀ : MagnusSeries Gr) - 1) (Nat.find hex) m ≠ 0 := by
    by_contra h
    push Not at h
    exact hk₀c (funext h)
  have hord : ∀ k ∈ K, HasOrderAtLeast (letterDegree Gr)
      ((magnusHom Gr k : MagnusSeries Gr) - 1) (Nat.find hex) := by
    intro k hk
    by_cases hk1 : k = 1
    · subst hk1
      rw [map_one, Units.val_one, sub_self]
      exact fun _ _ => rfl
    · obtain ⟨e, he, hec⟩ := exists_lowest (val_magnusHom_sub_one_ne_zero hk1)
      exact he.mono (Nat.find_min' hex ⟨k, hk, hk1, he, hec⟩)
  have hd1 : 1 ≤ Nat.find hex := one_le_of_component_ne_zero (magnusHom_mem k₀).2.2.1 hk₀c
  let θ : K →* Multiplicative ℤ :=
    { toFun := fun k => Multiplicative.ofAdd
        (component Gr ((magnusHom Gr k : MagnusSeries Gr) - 1) (Nat.find hex) m₀)
      map_one' := by
        simp only [OneMemClass.coe_one, map_one, Units.val_one, sub_self, component_zero,
          Pi.zero_apply, ofAdd_zero]
      map_mul' := fun k l => by
        rw [← ofAdd_add]
        congr 1
        have hxy := ((hord k k.2).mul (letterDegree_mul Gr) (hord l l.2)).mono
          (show Nat.find hex + 1 ≤ Nat.find hex + Nat.find hex by omega)
        rw [Subgroup.coe_mul, map_mul, Units.val_mul, val_mul_sub_one,
          (lowest_add ((hord k k.2).add (hord l l.2)) hxy).2, component_add, Pi.add_apply] }
  refine exists_surjective_of_ne_one θ fun h => hm₀ ?_
  have := DFunLike.congr_fun h ⟨k₀, hk₀K⟩
  simpa [θ] using this

end

end B0171
