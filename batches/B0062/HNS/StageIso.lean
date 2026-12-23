module

public import HNS.Stage

/-!
# Transport between matched cores of a stage

For an actor `j` of a stage and two typical cores `K`, `D` that the actor matches
(all but an `η` fraction of `K` goes into `D` and back), the cluster groups of
`K` and `D` are isomorphic by an isomorphism that carries the mark of `g` to the
mark of `β j g`.

* `Twists`: a permutation that twists the action by a map of the group at the
  good points; the actor and its inverse do.
* `linkOf`: the link between two cores along a permutation.
* `link_numerics`: the numeric side conditions of `exists_iso_of_links`.
* `Stage.exists_iso`: the isomorphism.
-/

@[expose] public section

namespace HNS

open Finset

variable {G : Type} [Group G]

/-- The base tolerance of a core. -/
noncomputable def T0 {W : Type*} (τ₀ : ℝ) (K : Finset W) : ℕ := ⌈τ₀ * K.card⌉₊

theorem T0_bounds {W : Type*} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (K : Finset W)
    (hM : 1 ≤ τ₀ * K.card) :
    τ₀ * K.card ≤ (T0 τ₀ K : ℝ) ∧ (T0 τ₀ K : ℝ) ≤ 2 * (τ₀ * K.card) ∧ 0 < T0 τ₀ K := by
  have h0 : (0 : ℝ) ≤ τ₀ * K.card := by positivity
  have h1 : τ₀ * K.card ≤ (T0 τ₀ K : ℝ) := Nat.le_ceil _
  have h2 : (T0 τ₀ K : ℝ) < τ₀ * K.card + 1 := Nat.ceil_lt_add_one h0
  refine ⟨h1, by linarith, ?_⟩
  have h3 : (0 : ℝ) < (T0 τ₀ K : ℝ) := by linarith
  exact_mod_cast h3

/-- The numeric side conditions of the transport between two matched cores of
sizes `a` and `d`. -/
theorem link_numerics {h τ₀ ξ : ℝ} {k L s : ℕ} (hh : 0 < h) (hτ₀ : 0 < τ₀) (hξ0 : 0 ≤ ξ)
    (hk : 2 ≤ k) (h2k : s * (24 + 16 * L) ≤ 2 ^ k) (h40 : 40 * (2 : ℝ) ^ k * τ₀ ≤ h)
    (hξτ : ξ ≤ τ₀) (hξ90 : 90 * ξ ≤ 1)
    {a d e e' T T' : ℕ} (ha0 : 0 < a)
    (hT2 : (T : ℝ) ≤ 2 * (τ₀ * a)) (hT1' : τ₀ * d ≤ T')
    (he : (e : ℝ) ≤ ξ * a) (he' : (e' : ℝ) ≤ ξ * d)
    (had : a ≤ d + e) (hda : d ≤ a + e') :
    4 * T ≤ 2 ^ k * T ∧
    2 * (s * (e' + 4 * e + 2 * (L * T))) ≤ 2 ^ k * T' ∧
    5 * ((2 : ℝ) ^ k * (T : ℝ)) < 4 * h * a ∧
    5 * (h * (3 * (e : ℝ) + 3 * e') + (2 : ℝ) ^ k * (T : ℝ)) ≤ h * d := by
  have hA : (0 : ℝ) < a := by exact_mod_cast ha0
  have hD0 : (0 : ℝ) ≤ d := by positivity
  have hP : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hadR : (a : ℝ) ≤ d + e := by exact_mod_cast had
  have hdaR : (d : ℝ) ≤ a + e' := by exact_mod_cast hda
  have hξA : ξ * (a : ℝ) ≤ a / 90 := by
    have := mul_le_mul_of_nonneg_right hξ90 hA.le
    linarith
  have hξD : ξ * (d : ℝ) ≤ d / 90 := by
    have := mul_le_mul_of_nonneg_right hξ90 hD0
    linarith
  have hA2 : (a : ℝ) ≤ 2 * d := by linarith
  have hD2 : (d : ℝ) ≤ 2 * a := by linarith
  have z1 : (2 : ℝ) ^ k * (T : ℝ) ≤ (2 : ℝ) ^ k * (2 * (τ₀ * a)) :=
    mul_le_mul_of_nonneg_left hT2 hP.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact Nat.mul_le_mul_right T h4
  · have h2kR : (s : ℝ) * (24 + 16 * (L : ℝ)) ≤ (2 : ℝ) ^ k := by exact_mod_cast h2k
    have hsR : (0 : ℝ) ≤ s := by positivity
    have hLR : (0 : ℝ) ≤ L := by positivity
    have x0 : ξ * (a : ℝ) ≤ τ₀ * a := mul_le_mul_of_nonneg_right hξτ hA.le
    have x1 : (e' : ℝ) ≤ 2 * (τ₀ * a) := by
      have : ξ * (d : ℝ) ≤ ξ * (2 * a) := mul_le_mul_of_nonneg_left hD2 hξ0
      linarith
    have x2 : (e : ℝ) ≤ τ₀ * a := by linarith
    have x3 : (L : ℝ) * (T : ℝ) ≤ (L : ℝ) * (2 * (τ₀ * a)) :=
      mul_le_mul_of_nonneg_left hT2 hLR
    have hX : (e' : ℝ) + 4 * e + 2 * ((L : ℝ) * T) ≤ (6 + 4 * (L : ℝ)) * (τ₀ * a) := by
      linarith
    have y1 : (s : ℝ) * ((e' : ℝ) + 4 * e + 2 * ((L : ℝ) * T)) ≤
        (s : ℝ) * ((6 + 4 * (L : ℝ)) * (τ₀ * a)) := mul_le_mul_of_nonneg_left hX hsR
    have y2 : (s : ℝ) * (24 + 16 * (L : ℝ)) * (τ₀ * a / 2) ≤ (2 : ℝ) ^ k * (τ₀ * a / 2) :=
      mul_le_mul_of_nonneg_right h2kR (by positivity)
    have y3 : (2 : ℝ) ^ k * (τ₀ * a / 2) ≤ (2 : ℝ) ^ k * (τ₀ * d) := by
      apply mul_le_mul_of_nonneg_left _ hP.le
      have : τ₀ * (a : ℝ) ≤ τ₀ * (2 * d) := mul_le_mul_of_nonneg_left hA2 hτ₀.le
      linarith
    have y4 : (2 : ℝ) ^ k * (τ₀ * d) ≤ (2 : ℝ) ^ k * (T' : ℝ) :=
      mul_le_mul_of_nonneg_left hT1' hP.le
    have hfin : (2 : ℝ) * ((s : ℝ) * ((e' : ℝ) + 4 * e + 2 * ((L : ℝ) * T))) ≤
        (2 : ℝ) ^ k * (T' : ℝ) := by linarith
    exact_mod_cast hfin
  · have z2 : 40 * (2 : ℝ) ^ k * τ₀ * a ≤ h * a := mul_le_mul_of_nonneg_right h40 hA.le
    have z3 : 0 < h * (a : ℝ) := mul_pos hh hA
    linarith
  · have w1 : h * (e : ℝ) ≤ h * (ξ * a) := mul_le_mul_of_nonneg_left he hh.le
    have w2 : h * (e' : ℝ) ≤ h * (ξ * d) := mul_le_mul_of_nonneg_left he' hh.le
    have w3 : h * (ξ * (a : ℝ)) ≤ h * (ξ * (2 * d)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA2 hξ0) hh.le
    have w4 : h * (ξ * (d : ℝ)) ≤ h * (d / 90) := mul_le_mul_of_nonneg_left hξD hh.le
    have z2 : (2 : ℝ) ^ k * (τ₀ * (a : ℝ)) ≤ (2 : ℝ) ^ k * (τ₀ * (2 * d)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA2 hτ₀.le) hP.le
    have z3 : 40 * (2 : ℝ) ^ k * τ₀ * d ≤ h * d := mul_le_mul_of_nonneg_right h40 hD0
    linarith

namespace Stage

variable {S : Finset G} {J : Type} {β : J → G ≃* G} {R : ℕ} {h : ℝ} (St : Stage S β R h)

/-- A permutation that twists the action by `b` at the good points. -/
def Twists (w : G → List ↥S) (σ : Equiv.Perm (Fin St.N)) (b : G → G) : Prop :=
  ∀ x, x ∉ St.Bad → σ x ∉ St.Bad → ∀ g : G, (w g).length ≤ R → (w (b g)).length ≤ R →
    σ (St.act g x) = St.act (b g) (σ x)

theorem twists_τ (w : G → List ↥S) (hw : ∀ g, wordValue (w g) = g) (j : J) :
    St.Twists w (St.τ j) (β j) := by
  intro x hx _ g hg _
  have h1 := St.bad_twist j x hx (w g) hg
  rw [hw] at h1
  exact h1

theorem twists_τsymm (w : G → List ↥S) (hw : ∀ g, wordValue (w g) = g) (j : J) :
    St.Twists w (St.τ j).symm (β j).symm := by
  intro y _ hx g _ hg'
  have h1 := St.bad_twist j ((St.τ j).symm y) hx (w ((β j).symm g)) hg'
  rw [hw, MulEquiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
  rw [← h1, Equiv.symm_apply_apply]

/-- A twisting permutation keeps the core colouring stable along the generators. -/
theorem stable_of_twists (w : G → List ↥S) (hw : ∀ g, wordValue (w g) = g)
    (hwS : ∀ s : ↥S, w (s : G) = [s]) (hR : 1 ≤ R)
    (σ : Equiv.Perm (Fin St.N)) (b : G → G) (hT : St.Twists w σ b)
    (hb : ∀ s : ↥S, (w (b s)).length ≤ R)
    (hσbad : ∀ x, x ∉ St.Bad₂ → σ x ∉ St.Bad) :
    ∀ K ∈ St.cores, ∀ x : ↥K, (x : Fin St.N) ∉ St.Bad₂ → ∀ s : ↥S,
      St.coreOf (σ ((St.cm K).ρ s x)) = St.coreOf (σ x) := by
  intro K hK x hx s
  have hxb := St.not_mem_bad hx
  have hy := hσbad x hx
  obtain ⟨D, hD, hyD⟩ := St.bad_out (σ x) hy
  have h1 : (((St.cm K).ρ s x : ↥K) : Fin St.N) = St.act (s : G) x :=
    Stage.Follows.gen St (St.follows_cm hK) hR x hxb s
  have hlen : (w (s : G)).length ≤ R := by
    rw [hwS]
    simpa using hR
  have h2 : σ (St.act (s : G) x) = St.act (b s) (σ x) := hT x hxb hy (s : G) hlen (hb s)
  have h3 : St.act (b s) (σ x) ∈ D := by
    have := St.act_mem hD hyD hy (w (b s)) (hb s)
    rw [hw] at this
    exact this
  rw [h1, h2, St.coreOf_eq hD h3, St.coreOf_eq hD hyD]

/-- Forward partners along an actor. -/
theorem exists_partner_fwd (hh : 0 < h) (w : G → List ↥S) (hw : ∀ g, wordValue (w g) = g)
    (hwS : ∀ s : ↥S, w (s : G) = [s]) (hR : 1 ≤ R) (j : J)
    (hβ : ∀ s : ↥S, (w (β j s)).length ≤ R)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθh : (S.card : ℝ) * θ + θ * h < h)
    {K : Finset (Fin St.N)} (hK : K ∈ St.typs θ) :
    ∃ D ∈ St.cores,
      ((K.filter fun x ↦ St.τ j x ∉ D).card : ℝ) ≤ (S.card : ℝ) * θ / h * K.card :=
  St.exists_partner hh (St.τ j)
    (St.stable_of_twists w hw hwS hR (St.τ j) (β j) (St.twists_τ w hw j) hβ
      (fun _ hx ↦ St.τ_not_mem_bad hx j))
    (fun _ hx ↦ St.τ_not_mem_bad hx j) hθ0 hθh hK

/-- Backward partners along an actor. -/
theorem exists_partner_bwd (hh : 0 < h) (w : G → List ↥S) (hw : ∀ g, wordValue (w g) = g)
    (hwS : ∀ s : ↥S, w (s : G) = [s]) (hR : 1 ≤ R) (j : J)
    (hβ : ∀ s : ↥S, (w ((β j).symm s)).length ≤ R)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθh : (S.card : ℝ) * θ + θ * h < h)
    {K : Finset (Fin St.N)} (hK : K ∈ St.typs θ) :
    ∃ D ∈ St.cores,
      ((K.filter fun x ↦ (St.τ j).symm x ∉ D).card : ℝ) ≤ (S.card : ℝ) * θ / h * K.card :=
  St.exists_partner hh (St.τ j).symm
    (St.stable_of_twists w hw hwS hR (St.τ j).symm (β j).symm (St.twists_τsymm w hw j) hβ
      (fun _ hx ↦ St.τsymm_not_mem_bad hx j))
    (fun _ hx ↦ St.τsymm_not_mem_bad hx j) hθ0 hθh hK

open Classical in
/-- The link between two cores along a permutation: the map is the permutation
where it lands in the target core, and the exceptional set consists of the points
that leave the target or meet the bad set. -/
noncomputable def linkOf (σ : Equiv.Perm (Fin St.N)) (K D : Finset (Fin St.N)) (d₀ : ↥D) :
    Link ↥K ↥D where
  θ := fun x ↦ if hx : σ x ∈ D then ⟨σ x, hx⟩ else d₀
  E := univ.filter fun x : ↥K ↦ σ x ∉ D ∨ (x : Fin St.N) ∈ St.Bad ∨ σ x ∈ St.Bad
  inj := by
    intro x hx y hy hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hx hy
    beta_reduce at hEq
    rw [dite_eq_left hx.1, dite_eq_left hy.1] at hEq
    exact Subtype.ext (σ.injective (congrArg Subtype.val hEq))

theorem not_mem_linkOf_E {σ : Equiv.Perm (Fin St.N)} {K D : Finset (Fin St.N)} {d₀ : ↥D}
    {x : ↥K} :
    x ∉ (St.linkOf σ K D d₀).E ↔ σ x ∈ D ∧ (x : Fin St.N) ∉ St.Bad ∧ σ x ∉ St.Bad := by
  classical
  unfold linkOf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not]

theorem linkOf_θ {σ : Equiv.Perm (Fin St.N)} {K D : Finset (Fin St.N)} {d₀ : ↥D} {x : ↥K}
    (hx : σ x ∈ D) : (St.linkOf σ K D d₀).θ x = ⟨σ x, hx⟩ := by
  change (if hx : σ x ∈ D then (⟨σ x, hx⟩ : ↥D) else d₀) = _
  rw [dite_eq_left hx]

/-- The links along a permutation and along its inverse are mutually inverse. -/
theorem linkOf_back {σ σ' : Equiv.Perm (Fin St.N)} (hσ : ∀ x, σ' (σ x) = x)
    (K D : Finset (Fin St.N)) (d₀ : ↥D) (k₀ : ↥K) :
    ∀ x, x ∉ (St.linkOf σ K D d₀).E →
      (St.linkOf σ K D d₀).θ x ∉ (St.linkOf σ' D K k₀).E ∧
        (St.linkOf σ' D K k₀).θ ((St.linkOf σ K D d₀).θ x) = x := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := St.not_mem_linkOf_E.mp hx
  rw [St.linkOf_θ h1]
  have hback : σ' ((⟨σ x, h1⟩ : ↥D) : Fin St.N) = x := hσ x
  have hmem : σ' ((⟨σ x, h1⟩ : ↥D) : Fin St.N) ∈ K := by
    rw [hback]
    exact x.2
  refine ⟨St.not_mem_linkOf_E.mpr ⟨hmem, h3, by rw [hback]; exact h2⟩, ?_⟩
  rw [St.linkOf_θ hmem]
  exact Subtype.ext hback

theorem card_linkOf_E_le (σ : Equiv.Perm (Fin St.N)) (K D : Finset (Fin St.N)) (d₀ : ↥D) :
    (St.linkOf σ K D d₀).E.card ≤ (K.filter fun x ↦ σ x ∉ D).card +
      (K.filter fun x ↦ x ∈ St.Bad ∨ σ x ∈ St.Bad).card := by
  classical
  have h1 : (St.linkOf σ K D d₀).E ⊆ (univ.filter fun x : ↥K ↦ σ x ∉ D) ∪
      (univ.filter fun x : ↥K ↦ (x : Fin St.N) ∈ St.Bad ∨ σ x ∈ St.Bad) := by
    intro x hx
    by_contra hnot
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      not_not] at hnot
    exact (St.not_mem_linkOf_E.mpr ⟨hnot.1, hnot.2.1, hnot.2.2⟩) hx
  have h2 := Finset.card_le_card h1
  have h3 := Finset.card_union_le (univ.filter fun x : ↥K ↦ σ x ∉ D)
    (univ.filter fun x : ↥K ↦ (x : Fin St.N) ∈ St.Bad ∨ σ x ∈ St.Bad)
  rw [card_filter_coe K (fun y ↦ σ y ∉ D),
    card_filter_coe K (fun y ↦ y ∈ St.Bad ∨ σ y ∈ St.Bad)] at h3
  omega

/-- The exceptional set of the link out of a typical core is small. -/
theorem card_linkOf_E_le_real {σ : Equiv.Perm (Fin St.N)}
    (hσbad : ∀ x, x ∉ St.Bad₂ → σ x ∉ St.Bad) {θ η : ℝ}
    {K : Finset (Fin St.N)} (hK : K ∈ St.typs θ) (D : Finset (Fin St.N)) (d₀ : ↥D)
    (hKD : ((K.filter fun x ↦ σ x ∉ D).card : ℝ) ≤ η * K.card) :
    ((St.linkOf σ K D d₀).E.card : ℝ) ≤ (η + θ) * K.card := by
  classical
  obtain ⟨_, hbad⟩ := St.mem_typs.mp hK
  have h1 : ((St.linkOf σ K D d₀).E.card : ℝ) ≤ ((K.filter fun x ↦ σ x ∉ D).card : ℝ) +
      ((K.filter fun x ↦ x ∈ St.Bad ∨ σ x ∈ St.Bad).card : ℝ) := by
    exact_mod_cast St.card_linkOf_E_le σ K D d₀
  have hsub : (K.filter fun x ↦ x ∈ St.Bad ∨ σ x ∈ St.Bad) ⊆ K ∩ St.Bad₂ := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_inter]
    refine ⟨hx.1, ?_⟩
    by_contra hnot
    rcases hx.2 with hb | hb
    · exact St.not_mem_bad hnot hb
    · exact hσbad x hnot hb
  have h2 : ((K.filter fun x ↦ x ∈ St.Bad ∨ σ x ∈ St.Bad).card : ℝ) ≤
      ((K ∩ St.Bad₂).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  linarith

/-- **The link intertwines word evaluations.** -/
theorem linkOf_intertwine (w : G → List ↥S) (hw : ∀ g, wordValue (w g) = g)
    {σ : Equiv.Perm (Fin St.N)} {b : G → G} (hT : St.Twists w σ b)
    {K D : Finset (Fin St.N)} (d₀ : ↥D)
    {ρK : ↥S → Equiv.Perm ↥K} (hFK : St.Follows K ρK)
    {ρD : ↥S → Equiv.Perm ↥D} (hFD : St.Follows D ρD)
    (g : G) (hg : (w g).length ≤ R) (hbg : (w (b g)).length ≤ R) :
    ∀ x, x ∉ (St.linkOf σ K D d₀).E →
      (St.linkOf σ K D d₀).θ (evalWord ρK (w g) x) =
        evalWord ρD (w (b g)) ((St.linkOf σ K D d₀).θ x) := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := St.not_mem_linkOf_E.mp hx
  have e1 : ((evalWord ρK (w g) x : ↥K) : Fin St.N) = St.act g x := by
    have := hFK x h2 (w g) hg
    rw [hw] at this
    exact this
  have e2 : σ (St.act g x) = St.act (b g) (σ x) := hT x h2 h3 g hg hbg
  have e3 : ((evalWord ρD (w (b g)) ⟨σ x, h1⟩ : ↥D) : Fin St.N) = St.act (b g) (σ x) := by
    have := hFD ⟨σ x, h1⟩ h3 (w (b g)) hbg
    rw [hw] at this
    exact this
  have hmem : σ ((evalWord ρK (w g) x : ↥K) : Fin St.N) ∈ D := by
    rw [e1, e2, ← e3]
    exact (evalWord ρD (w (b g)) ⟨σ x, h1⟩).2
  rw [St.linkOf_θ hmem, St.linkOf_θ h1]
  apply Subtype.ext
  change σ ((evalWord ρK (w g) x : ↥K) : Fin St.N) = _
  rw [e1, e2, e3]

/-- The link intertwines the word of a preimage of a generator with that
generator. -/
theorem linkOf_gen (w : G → List ↥S) (hw : ∀ g, wordValue (w g) = g)
    (hwS : ∀ s : ↥S, w (s : G) = [s]) (hR : 1 ≤ R)
    {σ : Equiv.Perm (Fin St.N)} {b : G → G} (hT : St.Twists w σ b)
    {K D : Finset (Fin St.N)} (d₀ : ↥D)
    {ρK : ↥S → Equiv.Perm ↥K} (hFK : St.Follows K ρK)
    {ρD : ↥S → Equiv.Perm ↥D} (hFD : St.Follows D ρD)
    (s : ↥S) (g : G) (hbg : b g = (s : G)) (hg : (w g).length ≤ R) :
    ∀ x, x ∉ (St.linkOf σ K D d₀).E →
      (St.linkOf σ K D d₀).θ (evalWord ρK (w g) x) = ρD s ((St.linkOf σ K D d₀).θ x) := by
  intro x hx
  have hlen : (w (b g)).length ≤ R := by
    rw [hbg, hwS]
    simpa using hR
  have h1 := St.linkOf_intertwine w hw hT d₀ hFK hFD g hg hlen x hx
  rw [hbg, hwS, evalWord_cons, evalWord_nil, mul_one] at h1
  exact h1

end Stage

end HNS
