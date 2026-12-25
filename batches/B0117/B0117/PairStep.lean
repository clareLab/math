module

public import B0117.ProperStep
public import B0117.Statements.Main

@[expose] public section

namespace B0117

open B0055

open Finset Function B0055.Labelling Statements B0055.Statements

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

theorem _root_.B0055.IsMultilinearOn.comp_linearMap {B : Finset (Fin d)} {f : (Fin d → V) → K}
    (hf : IsMultilinearOn B f) (P : V →ₗ[K] V) :
    IsMultilinearOn B (fun h => f (fun i => P (h i))) where
  eq_of_eqOn h h' hh := hf.eq_of_eqOn _ _ fun i hi => by rw [hh i hi]
  map_add h i hi x y := by
    have e : ∀ z, (fun j => P (update h i z j)) = update (fun j => P (h j)) i (P z) :=
      fun z => funext fun j => apply_update (fun _ => ⇑P) h i z j
    rw [e, e, e, LinearMap.map_add, hf.map_add _ i hi]
  map_smul h i hi c x := by
    have e : ∀ z, (fun j => P (update h i z j)) = update (fun j => P (h j)) i (P z) :=
      fun z => funext fun j => apply_update (fun _ => ⇑P) h i z j
    rw [e, e, LinearMap.map_smul, hf.map_smul _ i hi]

def _root_.B0055.Term.compLinear (P : V →ₗ[K] V) (t : Term K V d) : Term K V d :=
  ⟨t.P, fun B h => t.f B (fun i => P (h i)), t.c⟩

theorem _root_.B0055.Term.IsValid.compLinear {J : Finset (Fin d)} {t : Term K V d}
    (ht : t.IsValid J)
    (P : V →ₗ[K] V) : (t.compLinear P).IsValid J :=
  ⟨ht.part, fun B hB => (ht.form B hB).comp_linearMap P⟩

theorem _root_.B0055.DecompOn.comp_linearMap {u : (Fin d → V) → K} {N : ℕ}
    (hu : DecompOn Set.univ univ u N) (P : V →ₗ[K] V) :
    DecompOn Set.univ univ (fun h => u (fun i => P (h i))) N := by
  obtain ⟨ι, _, t, hc, ht, hu⟩ := hu
  exact ⟨ι, inferInstance, fun a => (t a).compLinear P, hc,
    fun a => ⟨(ht a).1.compLinear P, (ht a).2⟩, fun h _ => hu _ fun _ => Set.mem_univ _⟩

theorem exists_projection_of_duals {ι : Type} [Fintype ι] (ℓ : ι → Module.Dual K V) :
    ∃ (q : ℕ) (P : V →ₗ[K] V) (c : Fin q → Module.Dual K V) (y : Fin q → V),
      q ≤ Fintype.card ι ∧ (∀ x, x = P x + ∑ l, c l x • y l) ∧ ∀ i x, ℓ i (P x) = 0 := by
  let Φ : V →ₗ[K] (ι → K) := LinearMap.pi ℓ
  obtain ⟨q, y, ψ, hq, hrep⟩ := exists_span_reps (fun v => Φ v)
    (⇑(Pi.basisFun K ι)) (fun v => by
      rw [(Pi.basisFun K ι).span_eq]
      exact Submodule.mem_top)
  let c : Fin q → Module.Dual K V := fun l => (ψ l).comp Φ
  let P : V →ₗ[K] V := LinearMap.id - ∑ l, (c l).smulRight (y l)
  have hP : ∀ x, x = P x + ∑ l, c l x • y l := by
    intro x
    simp [P]
  have hΦP : ∀ x, Φ (P x) = 0 := by
    intro x
    have e : Φ x = Φ (P x) + ∑ l, c l x • Φ (y l) := by
      conv_lhs => rw [hP x]
      simp only [map_add, map_sum, map_smul]
    have e2 : Φ x = ∑ l, ψ l (Φ x) • Φ (y l) := hrep x
    simp only [c, LinearMap.comp_apply] at e
    exact add_eq_right.mp (e.symm.trans e2)
  refine ⟨q, P, c, y, hq, hP, fun i x => ?_⟩
  have := congrFun (hΦP x) i
  simpa [Φ] using this

omit [Field K] [AddCommGroup V] [Module K V] in
theorem perm_eq_one_of_pair {S : Finset (Fin d)} {a b : Fin d} (hS2 : ∀ x ∈ S, x = a ∨ x = b)
    {u : Equiv.Perm (Fin d)} (huS : ∀ x, x ∉ S → u x = x) (hua : u a = a) : u = 1 := by
  refine Equiv.ext fun x => ?_
  rw [Equiv.Perm.one_apply]
  by_cases hx : x ∈ S
  · have hux : u x ∈ S := perm_mem_of_fix huS hx
    rcases hS2 x hx with h1 | h1
    · rw [h1, hua]
    · rcases hS2 _ hux with h2 | h2
      · have : x = a := u.injective (h2.trans hua.symm)
        rw [this, hua]
      · rw [h2, h1]
  · exact huS x hx

omit [Field K] [AddCommGroup V] [Module K V] in
theorem card_inter_le_one_of_pair {S B : Finset (Fin d)} {a b : Fin d}
    (hS2 : ∀ x ∈ S, x = a ∨ x = b) (hB : ¬S ⊆ B) : (B ∩ S).card ≤ 1 := by
  by_contra hc
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < (B ∩ S).card by omega)
  rw [mem_inter] at hx hy
  have hab : a ∈ B ∧ b ∈ B := by
    rcases hS2 x hx.2 with h1 | h1 <;> rcases hS2 y hy.2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hxy
    · exact ⟨h1 ▸ hx.1, h2 ▸ hy.1⟩
    · exact ⟨h2 ▸ hy.1, h1 ▸ hx.1⟩
    · exact absurd (h1.trans h2.symm) hxy
  refine hB fun z hz => ?_
  rcases hS2 z hz with h | h
  · exact h ▸ hab.1
  · exact h ▸ hab.2

theorem exists_pair_top_step {S : Finset (Fin d)} (hS : IsUpperSet (S : Set (Fin d)))
    {a b : Fin d} (haS : a ∈ S) (hbS : b ∈ S) (hS2 : ∀ x ∈ S, x = a ∨ x = b)
    {T : (Fin d → V) → K} (hT : ∀ h, T h + T (h ∘ Equiv.swap a b) = 0) (w : ℕ)
    {ι : Type} [Fintype ι] (t : ι → Term K V d) (ht : IsExpansion Set.univ T (w + 1) t)
    (hno : ∀ k, ∀ B ∈ (t k).P, ¬S ⊆ B) :
    ∃ (Λ : Type) (_ : Fintype Λ) (g : Λ → Form K V) (π : Λ → ℕ) (A E : Labelling Λ d → K)
      (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
      Fintype.card Λ ≤ (d + 1) * (d + 1) * (Fintype.card ι * 2 ^ d) ∧
      Fintype.card κ ≤ Fintype.card ι + Fintype.card ι * 2 ^ d *
        (1 * 2 ^ (2 ^ d) * (3 * Fintype.card ι + 1) ^ d * (3 * Fintype.card ι)) ∧
      (∀ x, IsMultilinearOn univ (g x).2 ∧
        IsSymmetricOn (univ.filter fun j : Fin (g x).1 => π x ≤ j.val) (g x).2) ∧
      (∀ L, (¬IsPartition univ L.supp ∨ L.supp.card < 2) → A L = 0) ∧
      (∀ L, E L ≠ 0 → {a} ∈ L.supp) ∧
      (∀ k J, J ∈ (t' k).P → ¬S ⊆ J) ∧
      IsExpansion Set.univ (fun h => T h - (∑ L, A L * labelEvalSdiff S g π L h -
        ∑ L, A L * labelEvalSdiff S g π L (h ∘ Equiv.swap a b)) -
          ∑ L, E L * labelEvalSdiff S g π L h) w t' := by
  let ε : Unit → Fin 3 → K := fun _ => ![1, 1, 0]
  let σ : Unit → Fin 3 → Equiv.Perm (Fin d) := fun _ => ![1, Equiv.swap a b, 1]
  have hσS : ∀ r k, ∀ x, x ∉ S → σ r k x = x := by
    intro r k x hx
    fin_cases k
    · rfl
    · exact fix_swap haS hbS x hx
    · rfl
  have hrel : ∀ r h, ∑ k, ε r k * T (h ∘ (σ r k).symm) = 0 := by
    intro r h
    rw [Fin.sum_univ_three]
    show (1 : K) * T h + 1 * T (h ∘ ⇑(Equiv.swap a b)) + 0 * T h = 0
    linear_combination hT h
  have hf : ∀ k, ∀ B ∈ (t k).P, IsSymmetricOn (B ∩ S) ((t k).f B) := fun k B hB σ' hσ' h => by
    rw [perm_eq_one_of_card_le_one (card_inter_le_one_of_pair hS2 (hno k B hB)) hσ']
    rfl
  obtain ⟨Λ, _, g, π, C, κ, _, t', hΛ, hκ, hg, hrelC, hzero, hone, hSzero, hnot, hexp⟩ :=
    exists_partial_top_coefficients hS w ε σ hσS hrel t ht hf hno
  rw [Fintype.card_unit] at hκ
  have hC3 : ∀ L, C L + C (L.permLabel (Equiv.swap a b)) = 0 := by
    intro L
    have := hrelC () L
    rw [Fin.sum_univ_three] at this
    change (1 : K) * C (L.permLabel 1) + 1 * C (L.permLabel (Equiv.swap a b)) +
      0 * C (L.permLabel 1) = 0 at this
    rw [permLabel_one] at this
    linear_combination this
  let n : Labelling Λ d → ℕ := fun L => (Fintype.equivFin (Labelling Λ d) L : ℕ)
  have hn : Injective n := fun L L' h => (Fintype.equivFin _).injective (Fin.ext h)
  let A : Labelling Λ d → K := fun L =>
    if n L < n (L.permLabel (Equiv.swap a b)) then C L else 0
  let E : Labelling Λ d → K := fun L => if L.permLabel (Equiv.swap a b) = L then C L else 0
  have hpt : ∀ L, C L = A L - A (L.permLabel (Equiv.swap a b)) + E L := by
    intro L
    have hττ := permLabel_swap_swap L a b
    by_cases hL : L.permLabel (Equiv.swap a b) = L
    · have hA : A L = 0 := ite_eq_right (by rw [hL]; exact lt_irrefl _)
      have hA' : A (L.permLabel (Equiv.swap a b)) = 0 := by rw [hL]; exact hA
      rw [hA, hA', show E L = C L from ite_eq_left hL]
      ring
    · have hE : E L = 0 := ite_eq_right hL
      rcases lt_trichotomy (n L) (n (L.permLabel (Equiv.swap a b))) with h | h | h
      · have hA : A L = C L := ite_eq_left h
        have hA' : A (L.permLabel (Equiv.swap a b)) = 0 :=
          ite_eq_right (by rw [hττ]; exact lt_asymm h)
        rw [hA, hA', hE]
        ring
      · exact absurd (hn h).symm hL
      · have hA : A L = 0 := ite_eq_right (lt_asymm h)
        have hA' : A (L.permLabel (Equiv.swap a b)) = C (L.permLabel (Equiv.swap a b)) :=
          ite_eq_left (by rw [hττ]; exact h)
        rw [hA, hA', hE]
        linear_combination hC3 L
  have hEsupp : ∀ L, E L ≠ 0 → {a} ∈ L.supp := by
    intro L hL
    have hfix : L.permLabel (Equiv.swap a b) = L := by
      by_contra h
      exact hL (ite_eq_right h)
    have hCL : C L ≠ 0 := fun h0 => hL (by rw [show E L = C L from ite_eq_left hfix, h0])
    have hpart : IsPartition univ L.supp := by
      by_contra hp
      exact hCL (hzero L (Or.inl hp))
    obtain ⟨B, hB, haB⟩ := (hpart.mem_iff a).1 (mem_univ a)
    have hBτ := mem_supp_map_of_permLabel_eq hfix hB
    have hnoB : ¬S ⊆ B := fun h => hCL (hSzero L ⟨B, hB, h⟩)
    have hbB : b ∉ B := fun hb => hnoB fun z hz => by
      rcases hS2 z hz with h | h
      · exact h ▸ haB
      · exact h ▸ hb
    have hBeq : B = {a} := by
      refine eq_singleton_iff_unique_mem.2 ⟨haB, fun x hx => ?_⟩
      by_cases hxS : x ∈ S
      · rcases hS2 x hxS with h | h
        · exact h
        · exact absurd (h ▸ hx) hbB
      · exfalso
        have hxa : x ≠ a := fun h => hxS (h ▸ haS)
        have hxb : x ≠ b := fun h => hxS (h ▸ hbS)
        have hxτ : x ∈ B.map (Equiv.swap a b).toEmbedding := by
          rw [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hxa hxb]
          exact hx
        have hbτ : b ∈ B.map (Equiv.swap a b).toEmbedding := by
          rw [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right]
          exact haB
        have := hpart.eq_of_mem hB hBτ hx hxτ
        exact hbB (this ▸ hbτ)
    rw [← hBeq]
    exact hB
  refine ⟨Λ, inferInstance, g, π, A, E, κ, inferInstance, t', hΛ, hκ, hg,
    fun L hL => ?_, hEsupp, hnot, ⟨hexp.1, fun h hh => ?_⟩⟩
  · have hC0 : C L = 0 := by
      rcases hL with hL | hL
      · exact hzero L (Or.inl hL)
      · exact hone L hL
    simp only [A, hC0, ite_self]
  · beta_reduce
    rw [sum_labelEvalSdiff_comp_swap hS (fun x => (hg x).2) A haS hbS h, ← hexp.2 h hh]
    simp only [hpt, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring


theorem polyBounded_pair_step (d : ℕ) :
    PolyBounded (fun x => x + x * 2 ^ d * (1 * 2 ^ (2 ^ d) * (3 * x + 1) ^ d * (3 * x))) := by
  have hx := PolyBounded.id
  exact hx.add ((hx.mul (PolyBounded.const (2 ^ d))).mul (((PolyBounded.const
    (1 * 2 ^ (2 ^ d))).mul ((((PolyBounded.const 3).mul hx).add
      (PolyBounded.const 1)).pow d)).mul ((PolyBounded.const 3).mul hx)))

theorem pair_cocycle_reduction {S : Finset (Fin d)} (hS : IsUpperSet (S : Set (Fin d)))
    {a b : Fin d} (haS : a ∈ S) (hbS : b ∈ S) (hS2 : ∀ x ∈ S, x = a ∨ x = b) :
    ∀ j : ℕ, ∃ C : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
      (T : (Fin d → V) → K), IsMultilinearOn univ T →
      (∀ h, T h + T (h ∘ Equiv.swap a b) = 0) → ∀ {ι : Type} [Fintype ι]
      (t : ι → Term K V d), IsExpansion Set.univ T j t → (∀ k J, J ∈ (t k).P → ¬S ⊆ J) →
      ∃ (B : (Fin d → V) → K) (q : ℕ) (P : V →ₗ[K] V) (c : Fin q → Module.Dual K V)
        (y : Fin q → V), IsMultilinearOn univ B ∧
        DecompOn Set.univ univ B (polyBound C (Fintype.card ι)) ∧
        q ≤ polyBound C (Fintype.card ι) ∧ (∀ x, x = P x + ∑ l, c l x • y l) ∧
        ∀ h, T (fun i => P (h i)) = B h - B (h ∘ Equiv.swap a b) := by
  intro j
  induction j with
  | zero =>
    refine ⟨1, fun K V _ _ _ T _ _ ι _ t ht _ => ⟨fun _ => 0, 0, LinearMap.id, Fin.elim0,
      Fin.elim0, IsMultilinearOn.zero, DecompOn.zero.mono (Nat.zero_le _), Nat.zero_le _,
      fun x => by simp, fun h => ?_⟩⟩
    have hempty : IsEmpty ι := ⟨fun k => by
      have h1 := (ht.1 k).2.2
      have h2 := (ht.1 k).2.1
      obtain ⟨B, hB⟩ : (t k).P.Nonempty := card_pos.1 (by omega)
      have : 1 ≤ weight (t k).P := by
        unfold weight
        exact le_trans (Nat.one_le_pow _ _ (by omega))
          (Finset.single_le_sum (f := fun B : Finset (Fin d) =>
            (d + 1) ^ B.card) (fun _ _ => Nat.zero_le _) hB)
      omega⟩
    rw [ht.2 _ fun _ => Set.mem_univ _, Finset.univ_eq_empty, Finset.sum_empty]
    simp
  | succ j ih =>
    obtain ⟨C₂, h₂⟩ := ih
    obtain ⟨Cg1, hg1⟩ := polyBounded_pair_step d
    obtain ⟨Cg2, hg2⟩ := polyBounded_partial_reduction_step d
    set D₃ := C₂ * (1 + Cg1) ^ C₂ + Cg1 * C₂
    refine ⟨Cg2 + D₃, fun K V _ _ _ T hTm hT ι _ t ht hno => ?_⟩
    obtain ⟨Λ, _, g, π, A, E, κ, _, t', hΛ, hκ, hg, hA0, hEs, hno', ht'⟩ :=
      exists_pair_top_step hS haS hbS hS2 hT j t ht hno
    have hℓ : ∀ x : Λ, ∃ ℓ : Module.Dual K V, ∀ h : Fin d → V,
        blockEvalSdiff S (π x) (g x).2 {a} h = ℓ (h a) := fun x =>
      (blockEvalSdiff_isMultilinearOn S (π x) (hg x).1 {a}).exists_dual_of_singleton
    choose ℓ hℓ using hℓ
    obtain ⟨q₁, P₁, c₁, y₁, hq₁, hP₁, hℓP⟩ := exists_projection_of_duals ℓ
    let BA : (Fin d → V) → K := fun h => ∑ L, A L * labelEvalSdiff S g π L h
    have hBAm : IsMultilinearOn univ BA :=
      sum_labelEvalSdiff_isMultilinearOn S π (fun x => (hg x).1) A
        fun L hL => hA0 L (Or.inl hL)
    have hE0 : ∀ h : Fin d → V,
        ∑ L, E L * labelEvalSdiff S g π L (fun i => P₁ (h i)) = 0 := by
      intro h
      refine Finset.sum_eq_zero fun L _ => ?_
      by_cases hL : E L = 0
      · rw [hL, zero_mul]
      have haL := hEs L hL
      rw [labelEvalSdiff_eq]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero haL ?_)
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_supp.1 haL)
      simp only [hx, Option.elim]
      rw [hℓ x, hℓP]
    let T₂ : (Fin d → V) → K := fun h => T (fun i => P₁ (h i)) -
      (BA (fun i => P₁ (h i)) - BA ((fun i => P₁ (h i)) ∘ Equiv.swap a b))
    have hT₂m : IsMultilinearOn univ T₂ := by
      have h1 := hBAm.comp_perm (Equiv.swap a b)
      rw [map_univ_perm] at h1
      exact (hTm.comp_linearMap P₁).sub ((hBAm.comp_linearMap P₁).sub (h1.comp_linearMap P₁))
    have hT₂ : ∀ h, T₂ h + T₂ (h ∘ Equiv.swap a b) = 0 := by
      intro h
      have e1 := hT (fun i => P₁ (h i))
      have e2 : ((fun i => P₁ (h i)) ∘ Equiv.swap a b) ∘ Equiv.swap a b =
          fun i => P₁ (h i) := by
        funext i
        simp
      show T (fun i => P₁ (h i)) - (BA (fun i => P₁ (h i)) -
          BA ((fun i => P₁ (h i)) ∘ Equiv.swap a b)) +
        (T ((fun i => P₁ (h i)) ∘ Equiv.swap a b) - (BA ((fun i => P₁ (h i)) ∘ Equiv.swap a b) -
          BA (((fun i => P₁ (h i)) ∘ Equiv.swap a b) ∘ Equiv.swap a b))) = 0
      rw [e2]
      linear_combination e1
    let t₂ : κ → Term K V d := fun k => (t' k).compLinear P₁
    have ht₂ : IsExpansion Set.univ T₂ j t₂ := by
      refine ⟨fun k => ⟨(ht'.1 k).1.compLinear P₁, (ht'.1 k).2.1, (ht'.1 k).2.2⟩,
        fun h _ => ?_⟩
      have e := ht'.2 (fun i => P₁ (h i)) fun _ => Set.mem_univ _
      beta_reduce at e
      rw [hE0 h, sub_zero] at e
      exact e
    obtain ⟨B₃, q₂, P₂, c₂, y₂, hB₃m, hB₃d, hq₂, hP₂, hT₂eq⟩ :=
      h₂ K V T₂ hT₂m hT₂ t₂ ht₂ hno'
    have hκ' : Fintype.card κ ≤ polyBound Cg1 (Fintype.card ι) := hκ.trans (hg1 _)
    have hR₃ : polyBound C₂ (Fintype.card κ) ≤ polyBound D₃ (Fintype.card ι) :=
      polyBound_comp hκ'
    have hR₄ : (Fintype.card Λ + 1) ^ (2 ^ d) + Fintype.card Λ ≤
        polyBound Cg2 (Fintype.card ι) := by
      refine le_trans ?_ (hg2 _)
      beta_reduce
      exact Nat.add_le_add (Nat.pow_le_pow_left (by omega) _) hΛ
    have hR₅ : (Fintype.card Λ + 1) ^ (2 ^ d) ≤ polyBound Cg2 (Fintype.card ι) := by omega
    have hR₆ : Fintype.card Λ ≤ polyBound Cg2 (Fintype.card ι) := by omega
    refine ⟨fun h => BA (fun i => P₁ (P₂ (h i))) + B₃ h, q₁ + q₂, P₁ ∘ₗ P₂,
      Fin.append (fun l => (c₁ l).comp P₂) c₂, Fin.append y₁ y₂,
      ((hBAm.comp_linearMap P₁).comp_linearMap P₂).add hB₃m, ?_, ?_, fun x => ?_, fun h => ?_⟩
    · have hBAd := decompOn_sum_labelEvalSdiff S π (fun x => (hg x).1) A fun L hL => hA0 L hL
      exact (((hBAd.comp_linearMap P₁).comp_linearMap P₂).add hB₃d).mono
        (polyBound_add hR₅ hR₃)
    · exact polyBound_add (hq₁.trans hR₆) (hq₂.trans hR₃)
    · have e1 := hP₂ x
      have e2 := hP₁ (P₂ x)
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, LinearMap.comp_apply]
      rw [← add_assoc, ← e2]
      exact e1
    · have e := hT₂eq h
      have e3 : (fun i => P₁ (P₂ ((h ∘ Equiv.swap a b) i))) =
          (fun i => P₁ (P₂ (h i))) ∘ Equiv.swap a b := rfl
      show T (fun i => P₁ (P₂ (h i))) = (BA (fun i => P₁ (P₂ (h i))) + B₃ h) -
        (BA (fun i => P₁ (P₂ ((h ∘ Equiv.swap a b) i))) + B₃ (h ∘ Equiv.swap a b))
      rw [e3]
      have e4 : T₂ (fun i => P₂ (h i)) = T (fun i => P₁ (P₂ (h i))) -
          (BA (fun i => P₁ (P₂ (h i))) - BA ((fun i => P₁ (P₂ (h i))) ∘ Equiv.swap a b)) := rfl
      rw [e4] at e
      linear_combination e

theorem exists_symmetric_of_swap_pair {S : Finset (Fin d)} (hS : IsUpperSet (S : Set (Fin d)))
    {a b : Fin d} (hab : a ≠ b) (haS : a ∈ S) (hbS : b ∈ S) (hS2 : ∀ x ∈ S, x = a ∨ x = b) :
    ∃ C : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
      (α : (Fin d → V) →ₘₗ[K] K) (r : ℕ),
      PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap a b)) r →
      ∃ α' : (Fin d → V) →ₘₗ[K] K, IsSymmetricOn S ⇑α' ∧
        PartitionRankLE (fun h => α h - α' h) (C * (1 + r) ^ C) := by
  set w := d * (d + 1) ^ d
  set E := (3 ^ (2 ^ d)) ^ (d - 1)
  obtain ⟨C, hC⟩ := pair_cocycle_reduction hS haS hbS hS2 w
  set C₁ := C * (1 + (E + 1)) ^ C + (E + 1) * C
  set C₀ := 2 ^ d * (d - 1) * (E + 1) + 2 ^ d * (d - 1) + (E + 1)
  refine ⟨(d * C₁ + d + C₁) + C₀ + C₁, fun K V _ _ _ α r hr => ?_⟩
  have hd : 2 ≤ d := by
    have h1 := a.isLt
    have h2 := b.isLt
    have h3 := Fin.val_injective.ne hab
    omega
  have hαm : IsMultilinearOn univ ⇑α := isMultilinearOn_univ α
  have hone : ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a → u = 1 :=
    fun u huS hua => perm_eq_one_of_pair hS2 huS hua
  have hαi : ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a →
      ∀ h, α (h ∘ u) = α h := fun u huS hu h => by
    rw [hone u huS hu]
    rfl
  obtain ⟨ι, _, t, hc, ht, hTe⟩ := decompOn_of_partitionRankLE hr Set.univ
  have hexp : IsExpansion Set.univ (fun h => α h - α (h ∘ Equiv.swap a b)) w t :=
    ⟨fun k => ⟨(ht k).1, (ht k).2, weight_le (ht k).1.part⟩, hTe⟩
  obtain ⟨C₂, hC₂m, -, hC₂d, κ, _, t', hκ, ht', hno'⟩ :=
    exists_block_removal_levels haS hbS w (d - 1) hαm hαi t hexp
  have hno : ∀ k J, J ∈ (t' k).P → ¬S ⊆ J := fun k J hJ hSJ => by
    have h1 := hno' k J hJ hSJ
    have h2 := ((ht'.1 k).1.part.nonempty J hJ).card_pos
    omega
  have hβm : IsMultilinearOn univ fun h => α h - C₂ h := hαm.sub hC₂m
  have hTm : IsMultilinearOn univ
      fun h => (α h - C₂ h) - (α (h ∘ Equiv.swap a b) - C₂ (h ∘ Equiv.swap a b)) := by
    refine hβm.sub ?_
    have := hβm.comp_perm (Equiv.swap a b)
    rwa [map_univ_perm] at this
  have hT : ∀ h, ((α h - C₂ h) - (α (h ∘ Equiv.swap a b) - C₂ (h ∘ Equiv.swap a b))) +
      ((α (h ∘ Equiv.swap a b) - C₂ (h ∘ Equiv.swap a b)) -
        (α ((h ∘ Equiv.swap a b) ∘ Equiv.swap a b) -
          C₂ ((h ∘ Equiv.swap a b) ∘ Equiv.swap a b))) = 0 := by
    intro h
    have e : (h ∘ Equiv.swap a b) ∘ Equiv.swap a b = h := by
      funext i
      simp
    rw [e]
    ring
  obtain ⟨B, q, P, c, y, hBm, hBd, hq, hP, hTB⟩ := hC K V _ hTm hT t' ht' hno
  let F : (Fin d → V) → K := fun h => α (fun i => P (h i)) - C₂ (fun i => P (h i)) - B h
  have hFm : IsMultilinearOn univ F :=
    ((hαm.comp_linearMap P).sub (hC₂m.comp_linearMap P)).sub hBm
  have hsym : ∀ π : Equiv.Perm (Fin d), (∀ x, x ∉ S → π x = x) → ∀ h, F (h ∘ π) = F h := by
    refine invariant_of_swap_on (f := F) hab haS hbS (fun u huS hu h => ?_) (fun h => ?_)
    · rw [hone u huS hu]
      rfl
    · have e := hTB h
      have e3 : (fun i => P ((h ∘ Equiv.swap a b) i)) = (fun i => P (h i)) ∘ Equiv.swap a b :=
        rfl
      show α (fun i => P ((h ∘ Equiv.swap a b) i)) - C₂ (fun i => P ((h ∘ Equiv.swap a b) i)) -
        B (h ∘ Equiv.swap a b) = α (fun i => P (h i)) - C₂ (fun i => P (h i)) - B h
      rw [e3]
      beta_reduce at e
      linear_combination (-1 : K) * e
  refine ⟨hFm.toMultilinearMapUniv, fun π hπ h => ?_, ?_⟩
  · rw [IsMultilinearOn.toMultilinearMapUniv_apply, IsMultilinearOn.toMultilinearMapUniv_apply]
    exact hsym π hπ h
  have hι : Fintype.card ι + 1 ≤ 1 + r := by omega
  have hpow : (Fintype.card ι + 1) ^ E ≤ polyBound (E + 1) r :=
    (Nat.pow_le_pow_left hι E).trans (pow_le_polyBound r E)
  have hκ' : Fintype.card κ ≤ polyBound (E + 1) r := by
    have : Fintype.card κ + 1 ≤ (Fintype.card ι + 1) ^ E := hκ
    omega
  have hBr : polyBound C (Fintype.card κ) ≤ polyBound C₁ r :=
    (polyBound_mono le_rfl hκ').trans (polyBound_comp (C₂ := C) (le_refl _))
  have hC₂r : 2 ^ d * (d - 1) * (Fintype.card ι + 1) ^ E ≤ polyBound C₀ r :=
    (Nat.mul_le_mul_left _ hpow).trans
      (polyBound_mul (le_polyBound_const (2 ^ d * (d - 1)) r) (le_refl _))
  have hdq : d * q ≤ polyBound (d * C₁ + d + C₁) r :=
    polyBound_mul (le_polyBound_const d r) (hq.trans hBr)
  have hsub := decompOn_sub_comp hd α P c y hP
  have hdec := (hsub.add (hC₂d.comp_linearMap P)).add hBd
  refine partitionRankLE_of_decompOn hd ((hdec.congr fun h _ => ?_).mono ?_)
  · rw [IsMultilinearOn.toMultilinearMapUniv_apply]
    show _ = α h - (α (fun i => P (h i)) - C₂ (fun i => P (h i)) - B h)
    ring
  · exact polyBound_add (polyBound_add hdq hC₂r) hBr

theorem exists_symmetric_of_card_two (d : ℕ) : ∃ C : ℕ, ∀ (K V : Type) [Field K]
    [AddCommGroup V] [Module K V] (A : Finset (Fin d)) (a b : Fin d)
    (α : (Fin d → V) →ₘₗ[K] K) (r : ℕ), a ∈ A → b ∈ A → a ≠ b → A.card = 2 →
    PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap a b)) r →
    ∃ α' : (Fin d → V) →ₘₗ[K] K, IsSymmetricOn A ⇑α' ∧
      PartitionRankLE (fun h => α h - α' h) (C * (1 + r) ^ C) := by
  have hq : ∀ q : Finset (Fin d) × Fin d × Fin d, ∃ C : ℕ,
      IsUpperSet ((q.1 : Finset (Fin d)) : Set (Fin d)) → q.2.1 ≠ q.2.2 → q.2.1 ∈ q.1 →
      q.2.2 ∈ q.1 → (∀ x ∈ q.1, x = q.2.1 ∨ x = q.2.2) →
      ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
      (α : (Fin d → V) →ₘₗ[K] K) (r : ℕ),
      PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap q.2.1 q.2.2)) r →
      ∃ α' : (Fin d → V) →ₘₗ[K] K, IsSymmetricOn q.1 ⇑α' ∧
        PartitionRankLE (fun h => α h - α' h) (C * (1 + r) ^ C) := by
    intro q
    by_cases hq : IsUpperSet ((q.1 : Finset (Fin d)) : Set (Fin d)) ∧ q.2.1 ≠ q.2.2 ∧
      q.2.1 ∈ q.1 ∧ q.2.2 ∈ q.1 ∧ ∀ x ∈ q.1, x = q.2.1 ∨ x = q.2.2
    · obtain ⟨hS, hab, haS, hbS, hS2⟩ := hq
      obtain ⟨C, hC⟩ := exists_symmetric_of_swap_pair hS hab haS hbS hS2
      exact ⟨C, fun _ _ _ _ _ => hC⟩
    · exact ⟨0, fun h1 h2 h3 h4 h5 => absurd ⟨h1, h2, h3, h4, h5⟩ hq⟩
  choose Cq hCq using hq
  refine ⟨∑ q, Cq q, fun K V _ _ _ A a b α r haA hbA hab hcard hr => ?_⟩
  have hd : 2 ≤ d := by
    have h1 := a.isLt
    have h2 := b.isLt
    have h3 := Fin.val_injective.ne hab
    omega
  have hA2 : ∀ x ∈ A, x = a ∨ x = b := by
    intro x hx
    by_contra hn
    push Not at hn
    have hsub : ({a, b, x} : Finset (Fin d)) ⊆ A := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with h | h | h
      · exact h ▸ haA
      · exact h ▸ hbA
      · exact h ▸ hx
    have h3 := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hab, hn.1.symm]), card_pair hn.2.symm] at h3
    omega
  obtain ⟨e, he⟩ := exists_upper_set_perm A (by omega)
  let S := A.map e.toEmbedding
  have hmem : ∀ x, x ∈ A → e x ∈ S := fun x hx => mem_map_of_mem _ hx
  let β := compPerm α e
  have hβr : PartitionRankLE (fun h => β h - β (h ∘ Equiv.swap (e a) (e b))) r := by
    have := partitionRankLE_comp_perm hd hr e
    refine partitionRankLE_congr this fun h => ?_
    show α (h ∘ e) - α ((h ∘ e) ∘ Equiv.swap a b) =
      α (h ∘ e) - α ((h ∘ Equiv.swap (e a) (e b)) ∘ e)
    congr 2
    funext x
    simp only [comp_apply]
    congr 1
    rw [Equiv.swap_apply_apply e a b]
    simp [Equiv.Perm.mul_apply]
  have hS2 : ∀ x ∈ S, x = e a ∨ x = e b := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_map.1 hx
    rcases hA2 z hz with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr (by rw [h]; rfl)
  obtain ⟨β', hβ's, hβ'r⟩ := hCq (S, e a, e b) he (fun h => hab (e.injective h))
    (hmem a haA) (hmem b hbA) hS2 K V β r hβr
  refine ⟨compPerm β' e.symm, ?_, ?_⟩
  · have := isSymmetricOn_comp_perm hβ's e.symm
    have hmap : S.map e.symm.toEmbedding = A := by
      simp only [S]
      exact Term.map_map_symm A e
    rw [hmap] at this
    exact this
  · have := partitionRankLE_comp_perm hd hβ'r e.symm
    refine partitionRankLE_mono hd (partitionRankLE_congr this fun h => ?_)
      (polyBound_mono (single_le_sum (f := Cq) (fun _ _ => Nat.zero_le _)
        (mem_univ (S, e a, e b))) le_rfl)
    show α ((h ∘ e.symm) ∘ e) - β' (h ∘ e.symm) = α h - β' (h ∘ e.symm)
    congr 2
    funext x
    simp

theorem properCharTwoTranspositionStep (d : ℕ) : ∃ C, ProperCharTwoTranspositionStep d C := by
  obtain ⟨C₁, hC₁⟩ := exists_symmetric_of_card_cast_eq_zero d
  obtain ⟨C₂, hC₂⟩ := exists_symmetric_of_card_two d
  refine ⟨C₁ + C₂, fun K V _ _ _ A a b α r haA hbA hab hlt _ hcard hα hr => ?_⟩
  have hd : 2 ≤ d := by
    have h1 := a.isLt
    have h2 := b.isLt
    have h3 := Fin.val_injective.ne hab
    omega
  have h2A : 2 ≤ A.card := by
    have : ({a, b} : Finset (Fin d)) ⊆ A := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact haA
      · rw [mem_singleton.1 hx]; exact hbA
    have := card_le_card this
    rwa [card_pair hab] at this
  by_cases h2 : A.card = 2
  · obtain ⟨α', hs, hb⟩ := hC₂ K V A a b α r haA hbA hab h2 hr
    exact ⟨α', hs, partitionRankLE_mono hd hb (polyBound_mono (by omega) le_rfl)⟩
  · obtain ⟨α', hs, hb⟩ := hC₁ K V A a b α r haA hbA hab (Or.inr ⟨by omega, hlt⟩) hcard hα hr
    exact ⟨α', hs, partitionRankLE_mono hd hb (polyBound_mono (by omega) le_rfl)⟩

theorem approximateSymmetrisation : Statements.ApproximateSymmetrisation := by
  intro d
  obtain ⟨C, hC⟩ := approximateSymmetrisation_of_step (fun d =>
    (properCharTwoTranspositionStep d).elim fun _ h =>
      (properModularTranspositionStep_of_charTwo h).elim fun _ h' =>
        transpositionStep_of_modular h') d
  refine ⟨if 2 ≤ d then C else 0, fun K V _ _ _ A α r hcond hα => ?_⟩
  by_cases hA : 2 ≤ A.card
  · have hd : 2 ≤ d := hA.trans (by simpa using card_le_univ A)
    have hC' : (if 2 ≤ d then C else 0) = C := by simp [hd]
    rw [hC']
    exact hC K V A α r hA hcond hα
  · refine ⟨α, fun π hπ h => ?_, ?_⟩
    · rw [perm_eq_one_of_card_le_one (by omega) hπ, Equiv.Perm.coe_one, Function.comp_id]
    · by_cases hd : 2 ≤ d
      · exact partitionRankLE_zero_sub hd α _
      · have h0 : (if 2 ≤ d then C else 0) * (1 + r) ^ (if 2 ≤ d then C else 0) = 0 := by
          simp [hd]
        rw [h0]
        exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun h => by simp⟩

end B0117
