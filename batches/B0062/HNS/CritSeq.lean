module

public import HNS.CritStage
public import HNS.Negl
public import HNS.Words

/-!
# A good stage along a sofic approximation

Let `A` be a sofic approximation of `P`, `Γ` a subgroup, and suppose the
restriction of `A` to `Γ` has been cut into cores (`exists_kun_cores`).  Given
actors `t i ∈ P` twisting `Γ` by automorphisms `β i`, `exists_good_stage`
produces, for every radius `R` and every `θ > 0`, a stage whose enlarged bad set
has density at most `θ / 1296`.
-/

@[expose] public section

namespace HNS

open Filter Topology Finset

/-- An injective code of the actors. -/
def Actor.code : Actor → Fin 3 ⊕ Fin 3 ⊕ Bool
  | .s1 m => Sum.inl m
  | .s2 m => Sum.inr (Sum.inl m)
  | .d => Sum.inr (Sum.inr true)
  | .x => Sum.inr (Sum.inr false)

theorem Actor.code_injective : Function.Injective Actor.code := by
  intro i i' h
  cases i <;> cases i' <;> simp_all [Actor.code]

instance : Finite Actor := Finite.of_injective Actor.code Actor.code_injective

noncomputable instance : Fintype Actor := Fintype.ofFinite Actor

theorem Negl.of_le_tendsto {W : ℕ → Type} [∀ n, Fintype (W n)] {B : ∀ n, Finset (W n)}
    (f : ℕ → ℝ) (h : ∀ n, ((B n).card : ℝ) ≤ f n)
    (hf : Tendsto (fun n ↦ f n / Fintype.card (W n)) atTop (𝓝 0)) : Negl B := by
  unfold Negl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf (fun n ↦ ?_)
    (fun n ↦ ?_)
  · change (0 : ℝ) ≤ ((B n).card : ℝ) / Fintype.card (W n)
    positivity
  · exact div_le_div_of_nonneg_right (h n) (Nat.cast_nonneg _)

section Cores

variable {N : ℕ}

/-- The non-empty cores of a partition. -/
def coresOf (Q : Finpartition (univ : Finset (Fin N)))
    (K : Finset (Fin N) → Finset (Fin N)) : Finset (Finset (Fin N)) :=
  (Q.parts.image K).filter fun D ↦ D.Nonempty

theorem mem_coresOf {Q : Finpartition (univ : Finset (Fin N))}
    {K : Finset (Fin N) → Finset (Fin N)} {D : Finset (Fin N)} :
    D ∈ coresOf Q K ↔ (∃ C ∈ Q.parts, K C = D) ∧ D.Nonempty := by
  unfold coresOf
  rw [Finset.mem_filter, Finset.mem_image]

theorem coresOf_disj (Q : Finpartition (univ : Finset (Fin N)))
    (K : Finset (Fin N) → Finset (Fin N)) (hsub : ∀ C ∈ Q.parts, K C ⊆ C) :
    ∀ D ∈ coresOf Q K, ∀ D' ∈ coresOf Q K, D ≠ D' → Disjoint D D' := by
  intro D hD D' hD' hne
  obtain ⟨⟨C, hC, rfl⟩, _⟩ := mem_coresOf.mp hD
  obtain ⟨⟨C', hC', rfl⟩, _⟩ := mem_coresOf.mp hD'
  have hCC : C ≠ C' := fun h ↦ hne (by rw [h])
  exact Disjoint.mono (hsub C hC) (hsub C' hC')
    (Q.disjoint (Finset.mem_coe.mpr hC) (Finset.mem_coe.mpr hC') hCC)

theorem card_leakSet_le {G : Type} [Group G] {S : Finset G} (act : G → Equiv.Perm (Fin N))
    (Q : Finpartition (univ : Finset (Fin N))) (K : Finset (Fin N) → Finset (Fin N)) :
    (leakSet act S (coresOf Q K)).card ≤
      ∑ C ∈ Q.parts, bdry (fun s : ↥S ↦ act (s : G)) (K C) := by
  classical
  have hsubset : leakSet act S (coresOf Q K) ⊆ Q.parts.biUnion (fun C ↦
      (univ : Finset ↥S).biUnion (fun s ↦ (K C).filter (fun x ↦ act (s : G) x ∉ K C))) := by
    intro x hx
    unfold leakSet at hx
    obtain ⟨D, hD, hxD⟩ := Finset.mem_biUnion.mp hx
    rw [Finset.mem_filter] at hxD
    obtain ⟨hxD1, s, hs⟩ := hxD
    obtain ⟨⟨C, hC, rfl⟩, _⟩ := mem_coresOf.mp hD
    exact Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_biUnion.mpr
      ⟨s, Finset.mem_univ s, Finset.mem_filter.mpr ⟨hxD1, hs⟩⟩⟩
  refine le_trans (Finset.card_le_card hsubset)
    (le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun C _ ↦ ?_)))
  exact Finset.card_biUnion_le

theorem card_outSet_le (Q : Finpartition (univ : Finset (Fin N)))
    (K : Finset (Fin N) → Finset (Fin N)) (hsub : ∀ C ∈ Q.parts, K C ⊆ C) :
    ((outSet (coresOf Q K)).card : ℝ) ≤ ∑ C ∈ Q.parts, ((C.card : ℝ) - (K C).card) := by
  classical
  have hsubset : outSet (coresOf Q K) ⊆ Q.parts.biUnion (fun C ↦ C \ K C) := by
    intro x hx
    unfold outSet at hx
    rw [Finset.mem_sdiff] at hx
    obtain ⟨C, hC, hxC⟩ := Q.exists_mem (Finset.mem_univ x)
    refine Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_sdiff.mpr ⟨hxC, ?_⟩⟩
    intro hxK
    apply hx.2
    exact Finset.mem_biUnion.mpr ⟨K C, mem_coresOf.mpr ⟨⟨C, hC, rfl⟩, ⟨x, hxK⟩⟩, hxK⟩
  have h1 : (outSet (coresOf Q K)).card ≤ ∑ C ∈ Q.parts, (C \ K C).card :=
    le_trans (Finset.card_le_card hsubset) Finset.card_biUnion_le
  have h2 : ∑ C ∈ Q.parts, ((C \ K C).card : ℝ) =
      ∑ C ∈ Q.parts, ((C.card : ℝ) - (K C).card) := by
    apply Finset.sum_congr rfl
    intro C hC
    rw [Finset.card_sdiff_of_subset (hsub C hC),
      Nat.cast_sub (Finset.card_le_card (hsub C hC))]
  rw [← h2]
  exact_mod_cast h1

end Cores

theorem small_arith {θ ε' N x1 x2 x3 c₀ bad : ℝ} (hc : 0 ≤ c₀) (hN : 0 ≤ N) (hε0 : 0 ≤ ε')
    (hε : 1296 * 3 * (c₀ + 1) * ε' = θ) (h1 : x1 ≤ ε' * N) (h2 : x2 ≤ ε' * N)
    (h3 : x3 ≤ ε' * N) (hb : bad ≤ c₀ * (x1 + x2 + x3)) : 1296 * bad ≤ θ * N := by
  have e1 : c₀ * (x1 + x2 + x3) ≤ c₀ * (3 * (ε' * N)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc
  have e2 : 0 ≤ ε' * N := mul_nonneg hε0 hN
  have e3 : θ * N = 1296 * 3 * (c₀ + 1) * (ε' * N) := by
    rw [← hε]
    ring
  nlinarith

section Restr

variable {P : Type} [Group P] (A : SoficGroups.SoficApproximation P) (Γ : Subgroup P)

/-- The restriction of a sofic approximation to a subgroup. -/
noncomputable def restr : SoficGroups.SoficApproximation ↥Γ :=
  SoficGroups.pullbackSoficApproximation Γ.subtype (fun _ _ h ↦ Subtype.ext h) A

/-- The model of an element of `P`, on the points of the restricted model. -/
def actP (n : ℕ) (p : P) : Equiv.Perm (Fin ((restr A Γ).model n).size) :=
  (A.model n).action p

/-- Multiplicativity failures, on the points of the restricted model. -/
def mF (n : ℕ) (p q : P) : Finset (Fin ((restr A Γ).model n).size) := multFail A n p q

/-- Fixed points, on the points of the restricted model. -/
def fS (n : ℕ) (p : P) : Finset (Fin ((restr A Γ).model n).size) := fixSet A n p

theorem actP_mul {n : ℕ} {p q : P} {x : Fin ((restr A Γ).model n).size}
    (hx : x ∉ mF A Γ n p q) :
    actP A Γ n (p * q) x = actP A Γ n p (actP A Γ n q x) :=
  not_mem_multFail A hx

theorem actP_twist {n : ℕ} {t g g' : P} (hgt : g' * t = t * g)
    {x : Fin ((restr A Γ).model n).size} (h1 : x ∉ mF A Γ n t g) (h2 : x ∉ mF A Γ n g' t) :
    actP A Γ n t (actP A Γ n g x) = actP A Γ n g' (actP A Γ n t x) :=
  act_twist A hgt h1 h2

theorem actP_ne {n : ℕ} {g g' : P} (hne : g ≠ g') {x : Fin ((restr A Γ).model n).size}
    (h1 : x ∉ mF A Γ n g⁻¹ g) (h2 : x ∉ mF A Γ n g⁻¹ g')
    (h3 : x ∉ fS A Γ n (g⁻¹ * g')) : actP A Γ n g x ≠ actP A Γ n g' x :=
  act_ne A hne h1 h2 h3

theorem negl_mF (p q : P) : Negl (fun n ↦ mF A Γ n p q) := negl_multFail A p q

theorem negl_fS {p : P} (hp : p ≠ 1) : Negl (fun n ↦ fS A Γ n p) := negl_fixSet A hp

/-- A finite set of elements of `P` containing the values of the short words,
their inverses and quotients, the actors, and the twisted values. -/
theorem exists_elts (t : Actor → P) (β : Actor → ↥Γ ≃* ↥Γ) {S : Finset ↥Γ}
    (Ls : Finset (List ↥S)) :
    ∃ E : Finset P, (∀ u ∈ Ls, ((wordValue u : ↥Γ) : P) ∈ E) ∧ (∀ i, t i ∈ E) ∧
      (∀ i, ∀ u ∈ Ls, ((β i (wordValue u) : ↥Γ) : P) ∈ E) ∧
      (∀ u ∈ Ls, ((wordValue u : ↥Γ) : P)⁻¹ ∈ E) ∧
      (∀ u ∈ Ls, ∀ u' ∈ Ls, ((wordValue u : ↥Γ) : P)⁻¹ * ((wordValue u' : ↥Γ) : P) ∈ E) := by
  classical
  refine ⟨Ls.image (fun u ↦ ((wordValue u : ↥Γ) : P)) ∪ (univ : Finset Actor).image t ∪
      ((univ : Finset Actor) ×ˢ Ls).image (fun p ↦ ((β p.1 (wordValue p.2) : ↥Γ) : P)) ∪
      Ls.image (fun u ↦ ((wordValue u : ↥Γ) : P)⁻¹) ∪
      (Ls ×ˢ Ls).image (fun p ↦ ((wordValue p.1 : ↥Γ) : P)⁻¹ * ((wordValue p.2 : ↥Γ) : P)),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩))))
  · intro i
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))))
  · intro i u hu
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i, u), Finset.mem_product.mpr ⟨Finset.mem_univ i, hu⟩, rfl⟩)))
  · intro u hu
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
  · intro u hu u' hu'
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(u, u'), Finset.mem_product.mpr ⟨hu, hu'⟩, rfl⟩)

/-- **A good stage.** -/
theorem exists_good_stage (S : Finset ↥Γ) (t : Actor → P) (β : Actor → ↥Γ ≃* ↥Γ)
    (hβt : ∀ i (g : ↥Γ), ((β i g : ↥Γ) : P) * t i = t i * (g : P))
    {γ : ℝ} (hγ : 0 < γ)
    (Q : (n : ℕ) → Finpartition (univ : Finset (Fin ((restr A Γ).model n).size)))
    (K : (n : ℕ) → Finset (Fin ((restr A Γ).model n).size) →
      Finset (Fin ((restr A Γ).model n).size))
    (hsub : ∀ n, ∀ C ∈ (Q n).parts, K n C ⊆ C)
    (hclean : ∀ n, ∀ C ∈ (Q n).parts, ∀ U : Finset (Fin ((restr A Γ).model n).size),
      U ⊆ K n C → 2 * U.card ≤ (K n C).card →
        γ * U.card ≤ 4 * (outEdges (fun i : ↥S ↦ ((restr A Γ).model n).action (i : ↥Γ)) U
          (K n C) : ℝ))
    (hloss : Tendsto (fun n ↦ (∑ C ∈ (Q n).parts, ((C.card : ℝ) - (K n C).card)) /
      ((restr A Γ).model n).size) atTop (𝓝 0))
    (hbd : Tendsto (fun n ↦ (∑ C ∈ (Q n).parts,
      (bdry (fun i : ↥S ↦ ((restr A Γ).model n).action (i : ↥Γ)) (K n C) : ℝ)) /
        ((restr A Γ).model n).size) atTop (𝓝 0))
    (R : ℕ) (hR : 1 ≤ R) {θ : ℝ} (hθ : 0 < θ) :
    ∃ St : Stage S β R (γ / 4), 0 < St.N ∧ 1296 * (St.Bad₂.card : ℝ) ≤ θ * St.N := by
  classical
  obtain ⟨Ls, hLs⟩ := exists_finset_lists S R
  obtain ⟨E, hE1, hE2, hE3, hE4, hE5⟩ := exists_elts Γ t β Ls
  -- the basic bad set
  obtain ⟨Bas, hBasdef⟩ : ∃ Bas : ∀ n, Finset (Fin ((restr A Γ).model n).size),
      Bas = fun n ↦ (E ×ˢ E).biUnion (fun p ↦ mF A Γ n p.1 p.2) ∪
        (E.filter (fun p ↦ p ≠ 1)).biUnion (fun p ↦ fS A Γ n p) := ⟨_, rfl⟩
  have hBasN : Negl Bas := by
    rw [hBasdef]
    exact (Negl.biUnion (E ×ˢ E) (fun p n ↦ mF A Γ n p.1 p.2)
      (fun p _ ↦ negl_mF A Γ p.1 p.2)).union
      (Negl.biUnion (E.filter (fun p ↦ p ≠ 1)) (fun p n ↦ fS A Γ n p)
        (fun p hp ↦ negl_fS A Γ (Finset.mem_filter.mp hp).2))
  have hBm : ∀ n x, x ∉ Bas n → ∀ p ∈ E, ∀ q ∈ E, x ∉ mF A Γ n p q := by
    intro n x hx p hp q hq hmem
    apply hx
    rw [hBasdef]
    exact Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, hmem⟩)
  have hBf : ∀ n x, x ∉ Bas n → ∀ p ∈ E, p ≠ 1 → x ∉ fS A Γ n p := by
    intro n x hx p hp hp1 hmem
    apply hx
    rw [hBasdef]
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hp1⟩, hmem⟩)
  -- leak and out
  have hLeakN : Negl (fun n ↦ leakSet (fun g : ↥Γ ↦ ((restr A Γ).model n).action g) S
      (coresOf (Q n) (K n))) := by
    refine Negl.of_le_tendsto (fun n ↦ ∑ C ∈ (Q n).parts,
      (bdry (fun i : ↥S ↦ ((restr A Γ).model n).action (i : ↥Γ)) (K n C) : ℝ))
      (fun n ↦ ?_) (by simpa using hbd)
    exact_mod_cast card_leakSet_le (fun g : ↥Γ ↦ ((restr A Γ).model n).action g) (Q n) (K n)
  have hOutN : Negl (fun n ↦ outSet (coresOf (Q n) (K n))) :=
    Negl.of_le_tendsto (fun n ↦ ∑ C ∈ (Q n).parts, ((C.card : ℝ) - (K n C).card))
      (fun n ↦ card_outSet_le (Q n) (K n) (hsub n)) (by simpa using hloss)
  -- the stage index
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ,
      c₀ = (1 + 2 * Fintype.card Actor) * (2 + (1 + S.card) ^ R) := ⟨_, rfl⟩
  obtain ⟨ε', hε'def⟩ : ∃ ε' : ℝ, ε' = θ / (1296 * 3 * ((c₀ : ℝ) + 1)) := ⟨_, rfl⟩
  have hε'pos : 0 < ε' := by
    rw [hε'def]
    positivity
  have hε'eq : 1296 * 3 * ((c₀ : ℝ) + 1) * ε' = θ := by
    rw [hε'def]
    field_simp
  obtain ⟨n₁, hn₁⟩ := hBasN.exists_le hε'pos
  obtain ⟨n₂, hn₂⟩ := hLeakN.exists_le hε'pos
  obtain ⟨n₃, hn₃⟩ := hOutN.exists_le hε'pos
  obtain ⟨n, hn⟩ : ∃ n, n₁ ≤ n ∧ n₂ ≤ n ∧ n₃ ≤ n :=
    ⟨max n₁ (max n₂ n₃), le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have b1 := hn₁ n hn.1
  have b2 := hn₂ n hn.2.1
  have b3 := hn₃ n hn.2.2
  rw [Fintype.card_fin] at b1 b2 b3
  -- the pointwise properties off the basic bad set
  have hmul : ∀ x, x ∉ Bas n → ∀ (s : ↥S) (u : List ↥S), u.length < R →
      ((restr A Γ).model n).action ((s : ↥Γ) * wordValue u) x =
        ((restr A Γ).model n).action (s : ↥Γ) (((restr A Γ).model n).action (wordValue u) x) := by
    intro x hx s u hu
    have hs : ((s : ↥Γ) : P) ∈ E := by
      have h1 := hE1 [s] ((hLs [s]).mpr (by simpa using hR))
      simpa using h1
    have hu' : ((wordValue u : ↥Γ) : P) ∈ E := hE1 u ((hLs u).mpr hu.le)
    exact actP_mul A Γ (hBm n x hx _ hs _ hu')
  have htw : ∀ (i : Actor) x, x ∉ Bas n → ∀ u : List ↥S, u.length ≤ R →
      actP A Γ n (t i) (((restr A Γ).model n).action (wordValue u) x) =
        ((restr A Γ).model n).action (β i (wordValue u)) (actP A Γ n (t i) x) := by
    intro i x hx u hu
    have hg : ((wordValue u : ↥Γ) : P) ∈ E := hE1 u ((hLs u).mpr hu)
    exact actP_twist A Γ (hβt i (wordValue u)) (hBm n x hx _ (hE2 i) _ hg)
      (hBm n x hx _ (hE3 i u ((hLs u).mpr hu)) _ (hE2 i))
  have hinj : ∀ x, x ∉ Bas n → ∀ u u' : List ↥S, u.length ≤ R → u'.length ≤ R →
      wordValue u ≠ wordValue u' →
        ((restr A Γ).model n).action (wordValue u) x ≠
          ((restr A Γ).model n).action (wordValue u') x := by
    intro x hx u u' hu hu' hv
    have hg := hE1 u ((hLs u).mpr hu)
    have hg' := hE1 u' ((hLs u').mpr hu')
    have hgi := hE4 u ((hLs u).mpr hu)
    have hprod := hE5 u ((hLs u).mpr hu) u' ((hLs u').mpr hu')
    have hne : ((wordValue u : ↥Γ) : P) ≠ ((wordValue u' : ↥Γ) : P) :=
      fun hEq ↦ hv (Subtype.ext hEq)
    have hne1 : ((wordValue u : ↥Γ) : P)⁻¹ * ((wordValue u' : ↥Γ) : P) ≠ 1 :=
      fun hEq ↦ hne (inv_mul_eq_one.mp hEq)
    exact actP_ne A Γ hne (hBm n x hx _ hgi _ hg) (hBm n x hx _ hgi _ hg')
      (hBf n x hx _ hprod hne1)
  obtain ⟨St, hStN, hStBad⟩ := exists_stage (S := S) β R hγ ((restr A Γ).model n).size
    (fun g : ↥Γ ↦ ((restr A Γ).model n).action g) ((restr A Γ).model n).map_one
    (coresOf (Q n) (K n)) (coresOf_disj (Q n) (K n) (hsub n))
    (fun D hD ↦ (mem_coresOf.mp hD).2)
    (by
      intro D hD U hU h2
      obtain ⟨⟨C, hC, rfl⟩, _⟩ := mem_coresOf.mp hD
      exact hclean n C hC U hU h2)
    (fun i ↦ actP A Γ n (t i)) (Bas n) hmul htw hinj
  refine ⟨St, ?_, ?_⟩
  · rw [hStN]
    exact ((restr A Γ).model n).size_pos
  · have hv : 0 < 2 + (1 + S.card) ^ R := by omega
    have e1 : (2 + (1 + S.card) ^ R) * ((Bas n).card +
        (leakSet (fun g : ↥Γ ↦ ((restr A Γ).model n).action g) S
          (coresOf (Q n) (K n))).card) + (outSet (coresOf (Q n) (K n))).card ≤
        (2 + (1 + S.card) ^ R) * ((Bas n).card +
          (leakSet (fun g : ↥Γ ↦ ((restr A Γ).model n).action g) S
            (coresOf (Q n) (K n))).card + (outSet (coresOf (Q n) (K n))).card) := by
      rw [Nat.mul_add (2 + (1 + S.card) ^ R) _ (outSet (coresOf (Q n) (K n))).card]
      have := Nat.le_mul_of_pos_left (outSet (coresOf (Q n) (K n))).card hv
      omega
    have e2 : St.Bad₂.card ≤ c₀ * ((Bas n).card +
        (leakSet (fun g : ↥Γ ↦ ((restr A Γ).model n).action g) S
          (coresOf (Q n) (K n))).card + (outSet (coresOf (Q n) (K n))).card) := by
      rw [hc₀, Nat.mul_assoc]
      exact le_trans hStBad (Nat.mul_le_mul_left _ e1)
    have e3 : (St.Bad₂.card : ℝ) ≤ (c₀ : ℝ) * (((Bas n).card : ℝ) +
        ((leakSet (fun g : ↥Γ ↦ ((restr A Γ).model n).action g) S
          (coresOf (Q n) (K n))).card : ℝ) + ((outSet (coresOf (Q n) (K n))).card : ℝ)) := by
      exact_mod_cast e2
    have hNeq : (St.N : ℝ) = (((restr A Γ).model n).size : ℝ) := by rw [hStN]
    rw [hNeq]
    exact small_arith (Nat.cast_nonneg _) (Nat.cast_nonneg _) hε'pos.le hε'eq b1 b2 b3 e3

end Restr

end HNS
