module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0127.Groups

open scoped Classical in
def FolnerCondition (G : Type*) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ A : Finset G, A.Nonempty ∧
    ∀ g ∈ F, ((A.filter fun a => g * a ∉ A).card : ℝ) ≤ ε * A.card

namespace FolnerCondition

variable {G : Type*} [Group G]

theorem exists_finset [DecidableEq G] (h : FolnerCondition G) (F : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Finset G, A.Nonempty ∧
      ∀ g ∈ F, ((A.filter fun a => g * a ∉ A).card : ℝ) ≤ ε * A.card := by
  obtain ⟨A, hA, hF⟩ := h F ε hε
  exact ⟨A, hA, fun g hg => by convert hF g hg⟩

theorem intro [DecidableEq G] (h : ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ A : Finset G, A.Nonempty ∧
      ∀ g ∈ F, ((A.filter fun a => g * a ∉ A).card : ℝ) ≤ ε * A.card) : FolnerCondition G := by
  intro F ε hε
  obtain ⟨A, hA, hF⟩ := h F ε hε
  exact ⟨A, hA, fun g hg => by convert hF g hg⟩

theorem of_normal (N : Subgroup G) [N.Normal] (hN : FolnerCondition N)
    (hQ : FolnerCondition (G ⧸ N)) : FolnerCondition G := by
  classical
  refine intro fun F ε hε => ?_
  let π : G → G ⧸ N := fun g => (g : G ⧸ N)
  let s : G ⧸ N → G := fun q => q.out
  have hs : ∀ q, π (s q) = q := fun q => QuotientGroup.out_eq' q
  obtain ⟨B, hB0, hB⟩ := hQ.exists_finset (F.image π) (ε := ε / 2) (by positivity)
  have hmem : ∀ f b, (s (π f * b))⁻¹ * (f * s b) ∈ N := fun f b => by
    rw [← QuotientGroup.eq]
    change π (s (π f * b)) = π (f * s b)
    rw [hs]
    change π f * b = π f * π (s b)
    rw [hs]
  let n : G → G ⧸ N → N := fun f b => ⟨(s (π f * b))⁻¹ * (f * s b), hmem f b⟩
  have hn : ∀ f b, s (π f * b) * (n f b : G) = f * s b := fun f b => by
    simp only [n, mul_inv_cancel_left]
  obtain ⟨C, hC0, hC⟩ := hN.exists_finset ((F ×ˢ B).image fun p => n p.1 p.2) (ε := ε / 2)
    (by positivity)
  let φ : (G ⧸ N) × N → G := fun p => s p.1 * (p.2 : G)
  have hφ : Function.Injective φ := by
    rintro ⟨b, c⟩ ⟨b', c'⟩ h
    have hb : b = b' := by
      have := congrArg π h
      simp only [φ] at this
      rw [← hs b, ← hs b']
      simpa [π, QuotientGroup.mk_mul_of_mem _ c.2, QuotientGroup.mk_mul_of_mem _ c'.2] using this
    subst hb
    simp only [φ, mul_right_inj] at h
    exact Prod.ext rfl (Subtype.ext h)
  refine ⟨(B ×ˢ C).image φ, (hB0.product hC0).image φ, fun f hf => ?_⟩
  rw [Finset.card_image_of_injective _ hφ, Finset.card_product]
  have hsub : ((B ×ˢ C).image φ).filter (fun a => f * a ∉ (B ×ˢ C).image φ) ⊆
      (((B.filter fun b => π f * b ∉ B) ×ˢ C) ∪
        (B ×ˢ C).filter fun p => n f p.1 * p.2 ∉ C).image φ := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_image] at ha
    obtain ⟨⟨⟨b, c⟩, hbc, rfl⟩, hout⟩ := ha
    rw [Finset.mem_product] at hbc
    refine Finset.mem_image.mpr ⟨(b, c), ?_, rfl⟩
    rw [Finset.mem_union]
    by_cases h1 : π f * b ∈ B
    · by_cases h2 : n f b * c ∈ C
      · exact absurd (Finset.mem_image.mpr ⟨(π f * b, n f b * c),
          Finset.mem_product.mpr ⟨h1, h2⟩, by
            simp only [φ, Subgroup.coe_mul, ← mul_assoc, hn]⟩) hout
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hbc, h2⟩)
    · exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hbc.1, h1⟩, hbc.2⟩)
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hunion := (Finset.card_union_le ((B.filter fun b => π f * b ∉ B) ×ˢ C)
    ((B ×ˢ C).filter fun p => n f p.1 * p.2 ∉ C))
  have hfib : ((B ×ˢ C).filter fun p => n f p.1 * p.2 ∉ C).card =
      ∑ b ∈ B, (C.filter fun c => n f b * c ∉ C).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun b _ => (Finset.card_filter _ _).symm
  have h1 : (((B.filter fun b => π f * b ∉ B) ×ˢ C).card : ℝ) ≤ ε / 2 * B.card * C.card := by
    rw [Finset.card_product, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (hB _ (Finset.mem_image_of_mem π hf)) (Nat.cast_nonneg _)
  have h2 : ((((B ×ˢ C).filter fun p => n f p.1 * p.2 ∉ C).card : ℕ) : ℝ) ≤
      ε / 2 * B.card * C.card := by
    rw [hfib, Nat.cast_sum]
    calc ∑ b ∈ B, ((C.filter fun c => n f b * c ∉ C).card : ℝ)
        ≤ ∑ _b ∈ B, ε / 2 * C.card := Finset.sum_le_sum fun b hb =>
          hC _ (Finset.mem_image.mpr ⟨(f, b), Finset.mem_product.mpr ⟨hf, hb⟩, rfl⟩)
      _ = ε / 2 * B.card * C.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have := (Nat.cast_le (α := ℝ)).mpr (hcard.trans hunion)
  rw [Nat.cast_add] at this
  rw [Nat.cast_mul]
  linarith

theorem of_subgroups (h : ∀ F : Finset G, ∃ H : Subgroup G, (F : Set G) ⊆ H ∧ FolnerCondition H) :
    FolnerCondition G := by
  classical
  refine intro fun F ε hε => ?_
  obtain ⟨H, hFH, hH⟩ := h F
  obtain ⟨A, hA0, hA⟩ := hH.exists_finset (F.subtype (· ∈ H)) hε
  let e : H ↪ G := Function.Embedding.subtype _
  refine ⟨A.map e, hA0.map, fun g hg => ?_⟩
  have hgH : g ∈ H := hFH hg
  have key := hA ⟨g, hgH⟩ (Finset.mem_subtype.mpr hg)
  have hsub : ((A.map e).filter fun x => g * x ∉ A.map e) ⊆
      (A.filter fun a => ⟨g, hgH⟩ * a ∉ A).map e := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_map] at hx
    obtain ⟨⟨a, ha, rfl⟩, hout⟩ := hx
    exact Finset.mem_map_of_mem e
      (Finset.mem_filter.mpr ⟨ha, fun h' => hout (Finset.mem_map_of_mem e h')⟩)
  rw [Finset.card_map]
  calc (((A.map e).filter fun x => g * x ∉ A.map e).card : ℝ)
      ≤ ((A.filter fun a => ⟨g, hgH⟩ * a ∉ A).map e).card := by
        exact_mod_cast Finset.card_le_card hsub
    _ = (A.filter fun a => ⟨g, hgH⟩ * a ∉ A).card := by rw [Finset.card_map]
    _ ≤ ε * A.card := key

theorem of_subsingleton (h : ∀ a b : G, a = b) : FolnerCondition G := by
  classical
  refine intro fun F ε hε => ⟨{1}, Finset.singleton_nonempty 1, fun g _ => ?_⟩
  rw [Finset.filter_false_of_mem fun a _ => not_not.mpr (by
    rw [h (g * a) 1]; exact Finset.mem_singleton_self 1), Finset.card_empty, Nat.cast_zero]
  positivity

theorem zpowers (g : G) : FolnerCondition (Subgroup.zpowers g) := by
  classical
  refine intro fun F ε hε => ?_
  by_cases hg : IsOfFinOrder g
  · let A : Finset (Subgroup.zpowers g) := (Finset.range (orderOf g)).image fun k =>
      ⟨g ^ k, Subgroup.npow_mem_zpowers g k⟩
    have hall : ∀ x : Subgroup.zpowers g, x ∈ A := by
      rintro ⟨y, hy⟩
      rw [hg.mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at hy
      obtain ⟨k, hk, rfl⟩ := hy
      exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
    refine ⟨A, ⟨_, hall 1⟩, fun x _ => ?_⟩
    rw [Finset.filter_false_of_mem fun a _ => not_not.mpr (hall _), Finset.card_empty,
      Nat.cast_zero]
    positivity
  · have hinj : Function.Injective fun n : ℕ => g ^ n := injective_pow_iff_not_isOfFinOrder.mpr hg
    choose k hk using fun x : Subgroup.zpowers g => Subgroup.mem_zpowers_iff.mp x.2
    let K : ℕ := F.sup fun x => (k x).natAbs
    let n : ℕ := ⌈(2 * K : ℝ) / ε⌉₊ + 1
    let A : Finset (Subgroup.zpowers g) := (Finset.range n).image fun i =>
      ⟨g ^ i, Subgroup.npow_mem_zpowers g i⟩
    have hAc : A.card = n := by
      have hi : Function.Injective fun i : ℕ =>
          (⟨g ^ i, Subgroup.npow_mem_zpowers g i⟩ : Subgroup.zpowers g) :=
        fun i j h => hinj (congrArg Subtype.val h)
      exact (Finset.card_image_of_injective _ hi).trans (Finset.card_range n)
    refine ⟨A, ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_pos _))⟩,
      fun x hx => ?_⟩
    have hkK : (k x).natAbs ≤ K := Finset.le_sup (f := fun x => (k x).natAbs) hx
    have hsub : A.filter (fun a => x * a ∉ A) ⊆
        ((Finset.range n).filter fun i : ℕ => ¬ (0 ≤ (i : ℤ) + k x ∧ (i : ℤ) + k x < n)).image
          fun i => ⟨g ^ i, Subgroup.npow_mem_zpowers g i⟩ := by
      intro a ha
      rw [Finset.mem_filter, Finset.mem_image] at ha
      obtain ⟨⟨i, hi, rfl⟩, hout⟩ := ha
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, fun hin => hout ?_⟩, rfl⟩
      have h1 : (((i : ℤ) + k x).toNat : ℤ) = (i : ℤ) + k x := Int.toNat_of_nonneg hin.1
      refine Finset.mem_image.mpr ⟨((i : ℤ) + k x).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      apply Subtype.ext
      show g ^ ((i : ℤ) + k x).toNat = (x : G) * g ^ i
      calc g ^ ((i : ℤ) + k x).toNat = g ^ ((((i : ℤ) + k x).toNat : ℕ) : ℤ) :=
            (zpow_natCast _ _).symm
        _ = g ^ (k x) * g ^ (i : ℤ) := by rw [h1, add_comm, zpow_add]
        _ = (x : G) * g ^ i := by rw [hk x, zpow_natCast]
    have hfil : ((Finset.range n).filter fun i : ℕ => ¬ (0 ≤ (i : ℤ) + k x ∧ (i : ℤ) + k x < n)) ⊆
        Finset.range (k x).natAbs ∪ Finset.Ico (n - (k x).natAbs) n := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      have h1 : ((k x).natAbs : ℤ) = |k x| := Int.natCast_natAbs _
      have h2 := le_abs_self (k x)
      have h3 := neg_abs_le (k x)
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hcount : ((A.filter fun a => x * a ∉ A).card : ℝ) ≤ 2 * K := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
        ((Finset.card_le_card hfil).trans (Finset.card_union_le _ _)))
      rw [Finset.card_range, Nat.card_Ico] at h1
      have h2 : (A.filter fun a => x * a ∉ A).card ≤ 2 * K := by omega
      exact_mod_cast h2
    have hn : (2 * K : ℝ) / ε ≤ n := (Nat.le_ceil _).trans (by simp [n])
    rw [div_le_iff₀ hε] at hn
    rw [hAc]
    linarith

end FolnerCondition

universe u

namespace FolnerCondition

theorem closure_of_comm : ∀ (k : ℕ) (H : Type u) [Group H], (∀ a b : H, a * b = b * a) →
    ∀ F : Finset H, F.card ≤ k → FolnerCondition (Subgroup.closure (F : Set H)) := by
  intro k
  induction k with
  | zero =>
    intro H _ _ F hF
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hF), Finset.coe_empty, Subgroup.closure_empty]
    exact of_subsingleton fun a b =>
      Subtype.ext ((Subgroup.mem_bot.mp a.2).trans (Subgroup.mem_bot.mp b.2).symm)
  | succ k ih =>
    intro H _ hc F hF
    classical
    rcases F.eq_empty_or_nonempty with hF0 | ⟨f, hf⟩
    · exact ih H hc F (by rw [hF0, Finset.card_empty]; exact Nat.zero_le _)
    have hcK : ∀ a b : Subgroup.closure (F : Set H), a * b = b * a :=
      fun a b => Subtype.ext (hc a b)
    let x : Subgroup.closure (F : Set H) := ⟨f, Subgroup.subset_closure hf⟩
    let N : Subgroup (Subgroup.closure (F : Set H)) := Subgroup.zpowers x
    have hN : N.Normal := ⟨fun n hn g => by rwa [hcK g n, mul_inv_cancel_right]⟩
    have hcQ : ∀ a b : Subgroup.closure (F : Set H) ⧸ N, a * b = b * a := by
      intro a b
      induction a using QuotientGroup.induction_on
      induction b using QuotientGroup.induction_on
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hcK]
    let F' : Finset (Subgroup.closure (F : Set H) ⧸ N) := ((F.erase f).attach).image fun y =>
      ((⟨y.1, Subgroup.subset_closure (Finset.mem_of_mem_erase y.2)⟩ :
        Subgroup.closure (F : Set H)) : Subgroup.closure (F : Set H) ⧸ N)
    have hF' : F'.card ≤ k := Finset.card_image_le.trans (by
      rw [Finset.card_attach, Finset.card_erase_of_mem hf]; omega)
    have hQ := ih _ hcQ F' hF'
    have hS : Subgroup.closure (((↑) : Subgroup.closure (F : Set H) → H) ⁻¹' (F : Set H)) ≤
        (Subgroup.closure (F' : Set _)).comap (QuotientGroup.mk' N) := by
      rw [Subgroup.closure_le]
      intro z hz
      rw [Set.mem_preimage, Finset.mem_coe] at hz
      rw [SetLike.mem_coe, Subgroup.mem_comap, QuotientGroup.mk'_apply]
      by_cases hzf : (z : H) = f
      · have hzx : z = x := Subtype.ext hzf
        rw [hzx, (QuotientGroup.eq_one_iff x).mpr (Subgroup.mem_zpowers x)]
        exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (Finset.mem_image.mpr
          ⟨⟨z, Finset.mem_erase.mpr ⟨hzf, hz⟩⟩, Finset.mem_attach _ _, rfl⟩)
    have hS' := Subgroup.closure_closure_coe_preimage.symm.le.trans hS
    have htop : ∀ q : Subgroup.closure (F : Set H) ⧸ N, q ∈ Subgroup.closure (F' : Set _) := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H z => exact hS' (Subgroup.mem_top z)
    exact of_normal N (zpowers x) (of_subgroups fun _ => ⟨_, fun q _ => htop q, hQ⟩)

theorem of_comm {G : Type u} [Group G] (h : ∀ a b : G, a * b = b * a) : FolnerCondition G :=
  of_subgroups fun F =>
    ⟨Subgroup.closure (F : Set G), Subgroup.subset_closure, closure_of_comm F.card G h F le_rfl⟩

theorem of_derivedSeries_eq_bot : ∀ (n : ℕ) (G : Type u) [Group G],
    Subgroup.derivedSeries G n = ⊥ → FolnerCondition G := by
  intro n
  induction n with
  | zero =>
    intro G _ h
    rw [Subgroup.derivedSeries_zero] at h
    refine of_subsingleton fun a b => ?_
    have ha : a ∈ (⊥ : Subgroup G) := h ▸ Subgroup.mem_top a
    have hb : b ∈ (⊥ : Subgroup G) := h ▸ Subgroup.mem_top b
    rw [Subgroup.mem_bot] at ha hb
    rw [ha, hb]
  | succ n ih =>
    intro G _ h
    have hD : (Subgroup.derivedSeries G n).Normal := Subgroup.derivedSeries_normal G n
    have hc : ⁅Subgroup.derivedSeries G n, Subgroup.derivedSeries G n⁆ = ⊥ := by
      rw [← Subgroup.derivedSeries_succ]
      exact h
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at hc
    have hcD : ∀ a b : Subgroup.derivedSeries G n, a * b = b * a := fun a b =>
      Subtype.ext (Subgroup.mem_centralizer_iff.mp (hc b.2) a a.2)
    have hQ : Subgroup.derivedSeries (G ⧸ Subgroup.derivedSeries G n) n = ⊥ := by
      rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective _) n]
      exact (Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' _).ge
    exact of_normal _ (of_comm hcD) (ih _ hQ)

theorem of_isSolvable {G : Type u} [Group G] [Group.IsSolvable G] : FolnerCondition G := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  exact of_derivedSeries_eq_bot n G hn

end FolnerCondition

end B0127.Groups
