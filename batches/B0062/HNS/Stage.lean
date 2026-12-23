module

public import HNS.ClusterMarks
public import HNS.Dominant
public import HNS.Matching

/-!
# One stage of a sofic approximation, cut into cores

A `Stage` records, for one model of a sofic approximation of `G`:

* the action `act` on `Fin N`, a family of pairwise disjoint `cores`, and for
  every core a local model `cm K` (completed generators, an exceptional set off
  which short words act as in the group) that expands at rate `h`;
* the actors: permutations `τ j` of `Fin N` twisting the action by the
  automorphisms `β j`;
* a set `Bad` off which everything above holds pointwise.

This file derives, for a typical core (one that meets the enlarged bad set
`Bad₂` in at most a `θ` fraction), a lower bound on its size, the bound on its
exceptional set, and for every actor a partner core that receives all but a
small fraction of it.
-/

@[expose] public section

namespace HNS

open Finset

/-- The number of points of a finite set with a property, counted in the subtype. -/
theorem card_filter_coe {W : Type*} [DecidableEq W] (K : Finset W) (P : W → Prop)
    [DecidablePred P] :
    (univ.filter fun x : ↥K ↦ P (x : W)).card = (K.filter P).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    rw [Finset.mem_filter] at hx
    exact Finset.mem_filter.mpr ⟨x.2, hx.2⟩
  · intro hy
    rw [Finset.mem_filter] at hy
    exact Finset.mem_map.mpr
      ⟨⟨y, hy.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩, rfl⟩

variable {G : Type} [Group G]

/-- A local model of the action on a core: completed generators and an
exceptional set off which words of length at most `R` act as in the group. -/
structure CoreModel (S : Finset G) {W : Type} [DecidableEq W] (act : G → Equiv.Perm W)
    (R : ℕ) (K : Finset W) where
  /-- the completed generators -/
  ρ : ↥S → Equiv.Perm ↥K
  /-- the exceptional set -/
  B : Finset ↥K
  hρ : ∀ (s : ↥S) (x : ↥K), act (s : G) x ∈ K → (ρ s x : W) = act (s : G) x
  eval : ∀ x : ↥K, x ∉ B → ∀ u : List ↥S, u.length ≤ R →
    ((evalWord ρ u x : ↥K) : W) = act (wordValue u) x
  loc : LocalRel ρ B R

/-- Every core has a local model whose exceptional set is controlled by the bad
points of the core. -/
theorem exists_coreModel {S : Finset G} {W : Type} [DecidableEq W] (act : G → Equiv.Perm W)
    (hone : act 1 = 1) (K : Finset W) (Bad : Finset W) (R : ℕ)
    (hleak : ∀ x ∈ K, x ∉ Bad → ∀ s : ↥S, act (s : G) x ∈ K)
    (hmul : ∀ x, x ∉ Bad → ∀ (s : ↥S) (u : List ↥S), u.length < R →
      act ((s : G) * wordValue u) x = act (s : G) (act (wordValue u) x))
    (hfix : ∀ x, x ∉ Bad → ∀ u : List ↥S, u.length ≤ R → wordValue u ≠ 1 →
      act (wordValue u) x ≠ x) :
    ∃ cm : CoreModel S act R K, cm.B.card ≤ (1 + S.card) ^ R * (K ∩ Bad).card := by
  obtain ⟨ρ, hρ⟩ := exists_completed_family (fun s : ↥S ↦ act (s : G)) K
  obtain ⟨B, hB, heval, hloc⟩ := exists_localRel act hone ρ hρ Bad R hleak hmul hfix
  exact ⟨⟨ρ, B, hρ, heval, hloc⟩, hB⟩

/-- One stage of a sofic approximation of `G`, cut into cores, with actors. -/
structure Stage (S : Finset G) {J : Type} (β : J → G ≃* G) (R : ℕ) (h : ℝ) where
  /-- the size of the model -/
  N : ℕ
  /-- the action -/
  act : G → Equiv.Perm (Fin N)
  act_one : act 1 = 1
  /-- the cores -/
  cores : Finset (Finset (Fin N))
  disj : ∀ K ∈ cores, ∀ D ∈ cores, K ≠ D → Disjoint K D
  nonempty : ∀ K ∈ cores, K.Nonempty
  /-- the local models -/
  cm : ∀ K : Finset (Fin N), CoreModel S act R K
  expand : ∀ K ∈ cores, ∀ A : Finset ↥K,
    h * min (A.card : ℝ) ((Fintype.card ↥K : ℝ) - A.card) ≤ (bdry (cm K).ρ A : ℝ)
  /-- the actors -/
  τ : J → Equiv.Perm (Fin N)
  /-- the bad set -/
  Bad : Finset (Fin N)
  bad_out : ∀ x, x ∉ Bad → ∃ K ∈ cores, x ∈ K
  bad_leak : ∀ K ∈ cores, ∀ x ∈ K, x ∉ Bad → ∀ s : ↥S, act (s : G) x ∈ K
  bad_loc : ∀ K ∈ cores, ∀ x : ↥K, (x : Fin N) ∉ Bad → x ∉ (cm K).B
  bad_twist : ∀ j x, x ∉ Bad → ∀ u : List ↥S, u.length ≤ R →
    τ j (act (wordValue u) x) = act (β j (wordValue u)) (τ j x)
  bad_inj : ∀ x, x ∉ Bad → ∀ u u' : List ↥S, u.length ≤ R → u'.length ≤ R →
    wordValue u ≠ wordValue u' → act (wordValue u) x ≠ act (wordValue u') x

namespace Stage

variable {S : Finset G} {J : Type} {β : J → G ≃* G} {R : ℕ} {h : ℝ} (St : Stage S β R h)

open Classical in
/-- The bad set together with its images and preimages under the actors. -/
noncomputable def Bad₂ : Finset (Fin St.N) :=
  St.Bad ∪ univ.filter fun x ↦ ∃ j, St.τ j x ∈ St.Bad ∨ (St.τ j).symm x ∈ St.Bad

theorem not_mem_bad {x : Fin St.N} (hx : x ∉ St.Bad₂) : x ∉ St.Bad :=
  fun hmem ↦ hx (Finset.mem_union_left _ hmem)

theorem τ_not_mem_bad {x : Fin St.N} (hx : x ∉ St.Bad₂) (j : J) : St.τ j x ∉ St.Bad := by
  classical
  intro hmem
  apply hx
  unfold Bad₂
  apply Finset.mem_union_right
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, j, Or.inl hmem⟩

theorem τsymm_not_mem_bad {x : Fin St.N} (hx : x ∉ St.Bad₂) (j : J) :
    (St.τ j).symm x ∉ St.Bad := by
  classical
  intro hmem
  apply hx
  unfold Bad₂
  apply Finset.mem_union_right
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, j, Or.inr hmem⟩

open Classical in
/-- The core containing a point, or `∅`. -/
noncomputable def coreOf (y : Fin St.N) : Finset (Fin St.N) :=
  if hy : ∃ K ∈ St.cores, y ∈ K then hy.choose else ∅

theorem coreOf_eq {y : Fin St.N} {D : Finset (Fin St.N)} (hD : D ∈ St.cores) (hy : y ∈ D) :
    St.coreOf y = D := by
  have hex : ∃ K ∈ St.cores, y ∈ K := ⟨D, hD, hy⟩
  unfold coreOf
  rw [dite_eq_left hex]
  obtain ⟨hK, hyK⟩ := hex.choose_spec
  by_contra hne
  exact (Finset.disjoint_left.mp (St.disj _ hK D hD hne) hyK) hy

theorem mem_of_coreOf_eq {y : Fin St.N} {D : Finset (Fin St.N)} (hD : D ∈ St.cores)
    (hEq : St.coreOf y = D) : y ∈ D := by
  by_cases hex : ∃ K ∈ St.cores, y ∈ K
  · obtain ⟨K, hK, hyK⟩ := hex
    rw [St.coreOf_eq hK hyK] at hEq
    rw [← hEq]
    exact hyK
  · exfalso
    unfold coreOf at hEq
    rw [dite_eq_right hex] at hEq
    obtain ⟨z, hz⟩ := St.nonempty D hD
    rw [← hEq] at hz
    simp at hz

/-- A system of permutations of a core that follows the action at the good points. -/
def Follows (K : Finset (Fin St.N)) (ρ : ↥S → Equiv.Perm ↥K) : Prop :=
  ∀ x : ↥K, (x : Fin St.N) ∉ St.Bad → ∀ u : List ↥S, u.length ≤ R →
    ((evalWord ρ u x : ↥K) : Fin St.N) = St.act (wordValue u) x

theorem follows_cm {K : Finset (Fin St.N)} (hK : K ∈ St.cores) : St.Follows K (St.cm K).ρ :=
  fun x hx u hu ↦ (St.cm K).eval x (St.bad_loc K hK x hx) u hu

theorem Follows.gen {K : Finset (Fin St.N)} {ρ : ↥S → Equiv.Perm ↥K} (hF : St.Follows K ρ)
    (hR : 1 ≤ R) (x : ↥K) (hx : (x : Fin St.N) ∉ St.Bad) (s : ↥S) :
    ((ρ s x : ↥K) : Fin St.N) = St.act (s : G) x := by
  have h1 := hF x hx [s] (by simpa using hR)
  rw [evalWord_cons, evalWord_nil, mul_one, wordValue_cons, wordValue_nil, mul_one] at h1
  exact h1

/-- At a good point of a core, short words stay in the core. -/
theorem act_mem {K : Finset (Fin St.N)} (hK : K ∈ St.cores) {x : Fin St.N} (hxK : x ∈ K)
    (hx : x ∉ St.Bad) (u : List ↥S) (hu : u.length ≤ R) : St.act (wordValue u) x ∈ K := by
  have h1 : St.act (wordValue u) x =
      ((evalWord (St.cm K).ρ u ⟨x, hxK⟩ : ↥K) : Fin St.N) :=
    (St.follows_cm hK ⟨x, hxK⟩ hx u hu).symm
  rw [h1]
  exact (evalWord (St.cm K).ρ u ⟨x, hxK⟩).2

theorem ρ_one (hone : (1 : G) ∈ S) (K : Finset (Fin St.N)) : (St.cm K).ρ ⟨1, hone⟩ = 1 := by
  apply Equiv.ext
  intro x
  apply Subtype.ext
  have hmem : St.act ((⟨1, hone⟩ : ↥S) : G) x ∈ K := by
    change St.act 1 x ∈ K
    rw [St.act_one]
    exact x.2
  rw [(St.cm K).hρ ⟨1, hone⟩ x hmem]
  change St.act 1 x = x
  rw [St.act_one]
  rfl

open Classical in
/-- The typical cores: those that meet the enlarged bad set in at most a `θ`
fraction. -/
noncomputable def typs (θ : ℝ) : Finset (Finset (Fin St.N)) :=
  St.cores.filter fun K ↦ ((K ∩ St.Bad₂).card : ℝ) ≤ θ * K.card

theorem mem_typs {θ : ℝ} {K : Finset (Fin St.N)} :
    K ∈ St.typs θ ↔ K ∈ St.cores ∧ ((K ∩ St.Bad₂).card : ℝ) ≤ θ * K.card := by
  unfold typs
  rw [Finset.mem_filter]

theorem typs_subset (θ : ℝ) : St.typs θ ⊆ St.cores :=
  fun _ hK ↦ (St.mem_typs.mp hK).1

theorem card_pos_of_mem {K : Finset (Fin St.N)} (hK : K ∈ St.cores) : (0 : ℝ) < K.card := by
  exact_mod_cast Finset.card_pos.mpr (St.nonempty K hK)

/-- A typical core has a point off the enlarged bad set. -/
theorem exists_good {θ : ℝ} (hθ : θ < 1) {K : Finset (Fin St.N)} (hK : K ∈ St.typs θ) :
    ∃ x ∈ K, x ∉ St.Bad₂ := by
  obtain ⟨hKc, hbad⟩ := St.mem_typs.mp hK
  by_contra hno
  push Not at hno
  have hsub : K ⊆ K ∩ St.Bad₂ := fun x hx ↦ Finset.mem_inter.mpr ⟨hx, hno x hx⟩
  have hle : (K.card : ℝ) ≤ (K ∩ St.Bad₂).card := by
    exact_mod_cast Finset.card_le_card hsub
  have hpos := St.card_pos_of_mem hKc
  have := mul_lt_mul_of_pos_right hθ hpos
  linarith

/-- A typical core has at least as many points as there are short words with
distinct values. -/
theorem card_ge {θ : ℝ} (hθ : θ < 1) {K : Finset (Fin St.N)} (hK : K ∈ St.typs θ)
    (F : Finset (List ↥S)) (hF : ∀ u ∈ F, u.length ≤ R)
    (hinj : ∀ u ∈ F, ∀ u' ∈ F, u ≠ u' → wordValue u ≠ wordValue u') :
    F.card ≤ K.card := by
  obtain ⟨x, hxK, hx⟩ := St.exists_good hθ hK
  have hKc := (St.mem_typs.mp hK).1
  have hxb := St.not_mem_bad hx
  apply Finset.card_le_card_of_injOn (fun u ↦ St.act (wordValue u) x)
  · intro u hu
    exact Finset.mem_coe.mpr (St.act_mem hKc hxK hxb u (hF u (Finset.mem_coe.mp hu)))
  · intro u hu u' hu' hEq
    by_contra hne
    exact St.bad_inj x hxb u u' (hF u (Finset.mem_coe.mp hu)) (hF u' (Finset.mem_coe.mp hu'))
      (hinj u (Finset.mem_coe.mp hu) u' (Finset.mem_coe.mp hu') hne) hEq

/-- The exceptional set of a core lies in the bad set. -/
theorem card_B_le {K : Finset (Fin St.N)} (hK : K ∈ St.cores) :
    (St.cm K).B.card ≤ (K ∩ St.Bad₂).card := by
  apply Finset.card_le_card_of_injOn (fun x : ↥K ↦ (x : Fin St.N))
  · intro x hx
    have hx' : x ∈ (St.cm K).B := Finset.mem_coe.mp hx
    apply Finset.mem_coe.mpr
    rw [Finset.mem_inter]
    refine ⟨x.2, ?_⟩
    by_contra hnot
    exact St.bad_loc K hK x (St.not_mem_bad hnot) hx'
  · exact Subtype.val_injective.injOn

theorem card_B_le_real {θ : ℝ} {K : Finset (Fin St.N)} (hK : K ∈ St.typs θ) :
    ((St.cm K).B.card : ℝ) ≤ θ * K.card := by
  obtain ⟨hKc, hbad⟩ := St.mem_typs.mp hK
  have h1 : ((St.cm K).B.card : ℝ) ≤ (K ∩ St.Bad₂).card := by
    exact_mod_cast St.card_B_le hKc
  linarith

/-- **Partner cores.**  Let `σ` be a permutation whose core colouring is stable
along the generators at the good points of every core.  Then every typical core
is sent by `σ`, up to a small fraction, into one core. -/
theorem exists_partner (hh : 0 < h) (σ : Equiv.Perm (Fin St.N))
    (hstable : ∀ K ∈ St.cores, ∀ x : ↥K, (x : Fin St.N) ∉ St.Bad₂ → ∀ s : ↥S,
      St.coreOf (σ ((St.cm K).ρ s x)) = St.coreOf (σ x))
    (hσbad : ∀ x, x ∉ St.Bad₂ → σ x ∉ St.Bad)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθh : (S.card : ℝ) * θ + θ * h < h)
    {K : Finset (Fin St.N)} (hK : K ∈ St.typs θ) :
    ∃ D ∈ St.cores, ((K.filter fun x ↦ σ x ∉ D).card : ℝ) ≤ (S.card : ℝ) * θ / h * K.card := by
  classical
  obtain ⟨hKc, hbad⟩ := St.mem_typs.mp hK
  have hpos := St.card_pos_of_mem hKc
  have hcardK : (Fintype.card ↥K : ℝ) = K.card := by rw [Fintype.card_coe]
  -- the colouring
  obtain ⟨col, hcol⟩ : ∃ col : ↥K → Finset (Fin St.N), col = fun x : ↥K ↦ St.coreOf (σ x) :=
    ⟨_, rfl⟩
  -- colour-changing pairs sit over the bad set
  have hbadcard : (univ.filter fun x : ↥K ↦ (x : Fin St.N) ∈ St.Bad₂).card =
      (K ∩ St.Bad₂).card := by
    rw [card_filter_coe K (fun y ↦ y ∈ St.Bad₂), Finset.filter_mem_eq_inter]
  have hchange : ∀ s : ↥S, (univ.filter fun x : ↥K ↦ col ((St.cm K).ρ s x) ≠ col x).card ≤
      (K ∩ St.Bad₂).card := by
    intro s
    rw [← hbadcard]
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hgood
    apply hx.2
    rw [hcol]
    exact hstable K hKc x hgood s
  have hCh : (∑ s : ↥S, (univ.filter fun x : ↥K ↦ col ((St.cm K).ρ s x) ≠ col x).card) ≤
      S.card * (K ∩ St.Bad₂).card := by
    calc (∑ s : ↥S, (univ.filter fun x : ↥K ↦ col ((St.cm K).ρ s x) ≠ col x).card)
        ≤ ∑ _s : ↥S, (K ∩ St.Bad₂).card := Finset.sum_le_sum (fun s _ ↦ hchange s)
      _ = S.card * (K ∩ St.Bad₂).card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  have hChR : ((∑ s : ↥S, (univ.filter fun x : ↥K ↦
      col ((St.cm K).ρ s x) ≠ col x).card : ℕ) : ℝ) ≤ (S.card : ℝ) * (θ * K.card) := by
    have h1 : ((∑ s : ↥S, (univ.filter fun x : ↥K ↦
        col ((St.cm K).ρ s x) ≠ col x).card : ℕ) : ℝ) ≤
        (S.card : ℝ) * ((K ∩ St.Bad₂).card : ℝ) := by exact_mod_cast hCh
    have h2 : (S.card : ℝ) * ((K ∩ St.Bad₂).card : ℝ) ≤ (S.card : ℝ) * (θ * K.card) :=
      mul_le_mul_of_nonneg_left hbad (by positivity)
    linarith
  have hθK : θ * h * (K.card : ℝ) ≥ 0 := by positivity
  have hstrict : ((S.card : ℝ) * θ + θ * h) * K.card < h * K.card :=
    mul_lt_mul_of_pos_right hθh hpos
  obtain ⟨c₀, hc₀⟩ := exists_dominant_colour (St.cm K).ρ (St.expand K hKc) col
    (by rw [hcardK]; nlinarith)
  -- a good point of the dominant colour
  have hc₀R : h * ((univ.filter fun x : ↥K ↦ col x ≠ c₀).card : ℝ) ≤
      (S.card : ℝ) * (θ * K.card) := le_trans hc₀ hChR
  have hexists : ∃ x : ↥K, col x = c₀ ∧ (x : Fin St.N) ∉ St.Bad₂ := by
    by_contra hno
    push Not at hno
    have hcover : (univ : Finset ↥K) ⊆ (univ.filter fun x : ↥K ↦ col x ≠ c₀) ∪
        (univ.filter fun x : ↥K ↦ (x : Fin St.N) ∈ St.Bad₂) := by
      intro x _
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hx : col x = c₀
      · exact Or.inr ⟨Finset.mem_univ _, hno x hx⟩
      · exact Or.inl ⟨Finset.mem_univ _, hx⟩
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (univ.filter fun x : ↥K ↦ col x ≠ c₀)
      (univ.filter fun x : ↥K ↦ (x : Fin St.N) ∈ St.Bad₂)
    rw [hbadcard] at h2
    rw [Finset.card_univ, Fintype.card_coe] at h1
    have h3 : (K.card : ℝ) ≤ ((univ.filter fun x : ↥K ↦ col x ≠ c₀).card : ℝ) +
        ((K ∩ St.Bad₂).card : ℝ) := by exact_mod_cast le_trans h1 h2
    have h4 : h * (K.card : ℝ) ≤ h * ((univ.filter fun x : ↥K ↦ col x ≠ c₀).card : ℝ) +
        h * ((K ∩ St.Bad₂).card : ℝ) := by
      have := mul_le_mul_of_nonneg_left h3 hh.le
      linarith
    have h5 : h * ((K ∩ St.Bad₂).card : ℝ) ≤ h * (θ * K.card) :=
      mul_le_mul_of_nonneg_left hbad hh.le
    nlinarith
  obtain ⟨x₀, hx₀c, hx₀g⟩ := hexists
  obtain ⟨D, hD, hxD⟩ := St.bad_out (σ x₀) (hσbad x₀ hx₀g)
  have hc₀D : c₀ = D := by
    rw [← hx₀c, hcol]
    exact St.coreOf_eq hD hxD
  refine ⟨D, hD, ?_⟩
  have hsub : (univ.filter fun x : ↥K ↦ σ x ∉ D) ⊆ univ.filter fun x : ↥K ↦ col x ≠ c₀ := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hEq
    apply hx.2
    apply St.mem_of_coreOf_eq hD
    rw [← hc₀D, ← hEq, hcol]
  have h1 : ((K.filter fun x ↦ σ x ∉ D).card : ℝ) ≤
      ((univ.filter fun x : ↥K ↦ col x ≠ c₀).card : ℝ) := by
    rw [← card_filter_coe K (fun y ↦ σ y ∉ D)]
    exact_mod_cast Finset.card_le_card hsub
  rw [div_mul_eq_mul_div, le_div_iff₀ hh]
  have h2 := mul_le_mul_of_nonneg_left h1 hh.le
  nlinarith

end Stage

end HNS
