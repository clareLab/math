module

public import B0075.Rank.Decomposition
public import B0075.Rank.Classical
public import B0075.Rank.Labelled
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace B0075

open Finset Function Labelling

open scoped Classical

theorem isSymmetricOn_blockEval {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d s : ℕ}
    {S : (Fin s → V) → K} (hS : IsSymmetricOn univ S) (B : Finset (Fin d)) :
    IsSymmetricOn B (blockEval S B) := fun σ hσ h => by
  rw [← blockEval_map_perm hS, show B.map σ.toEmbedding = B from
    Finset.map_perm fun i hi => Classical.byContradiction fun h => hi (hσ i h)]

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] {d : ℕ}

theorem IsMultilinearOn.piecewise_add {B A : Finset (Fin d)} {F : (Fin d → V) → ZMod p}
    (hF : IsMultilinearOn B F) (hAB : A ⊆ B) (a b : V) (y : Fin d → V) :
    F (A.piecewise (fun _ => a + b) y) =
      ∑ S ∈ A.powerset, F (S.piecewise (fun _ => a) (A.piecewise (fun _ => b) y)) := by
  induction A using Finset.induction_on generalizing y with
  | empty => simp
  | insert j A hj ih =>
    have hjB : j ∈ B := hAB (mem_insert_self j A)
    have hA : A ⊆ B := (subset_insert j A).trans hAB
    have hL : F ((insert j A).piecewise (fun _ => a + b) y) =
        F (A.piecewise (fun _ => a + b) (update y j a)) +
          F (A.piecewise (fun _ => a + b) (update y j b)) := by
      rw [piecewise_insert, hF.map_add _ j hjB, update_piecewise_of_notMem (hi := hj),
        update_piecewise_of_notMem (hi := hj)]
    have hb : (insert j A).piecewise (fun _ => b) y = A.piecewise (fun _ => b) (update y j b) := by
      rw [piecewise_insert, update_piecewise_of_notMem (hi := hj)]
    rw [hL, ih hA, ih hA, sum_powerset_insert hj, hb, add_comm]
    congr 1
    refine sum_congr rfl fun S hS => ?_
    have hjS : j ∉ S := fun h => hj (mem_powerset.1 hS h)
    rw [piecewise_insert, update_piecewise_of_notMem (hi := hjS),
      update_piecewise_of_notMem (hi := hj),
      update_idem]

theorem IsMultilinearOn.piecewise_smul {B A : Finset (Fin d)} {F : (Fin d → V) → ZMod p}
    (hF : IsMultilinearOn B F) (hAB : A ⊆ B) (c : ZMod p) (a : V) (y : Fin d → V) :
    F (A.piecewise (fun _ => c • a) y) = c ^ A.card * F (A.piecewise (fun _ => a) y) := by
  induction A using Finset.induction_on generalizing y with
  | empty => simp
  | insert j A hj ih =>
    have hjB : j ∈ B := hAB (mem_insert_self j A)
    have hA : A ⊆ B := (subset_insert j A).trans hAB
    rw [piecewise_insert, piecewise_insert, hF.map_smul _ j hjB,
      update_piecewise_of_notMem (hi := hj), update_piecewise_of_notMem (hi := hj), ih hA,
      card_insert_of_notMem hj, pow_succ]
    ring

theorem iterate_map_perm (c : Equiv.Perm (Fin d)) (n : ℕ) (S : Finset (Fin d)) :
    (fun S : Finset (Fin d) => S.map c.toEmbedding)^[n] S = S.map (c ^ n).toEmbedding := by
  induction n with
  | zero => rw [map_perm_pow_zero]; rfl
  | succ n ih => rw [iterate_succ_apply', ih, map_perm_pow_succ]

theorem diagonal_add {B A : Finset (Fin d)} {F : (Fin d → V) → ZMod p}
    (hF : IsMultilinearOn B F) (hFs : IsSymmetricOn B F) (hAB : A ⊆ B) (hA : A.card = p)
    (a b : V) (y : Fin d → V) :
    F (A.piecewise (fun _ => a + b) y) =
      F (A.piecewise (fun _ => a) y) + F (A.piecewise (fun _ => b) y) := by
  obtain ⟨c, hcp, hcA, htr⟩ := exists_cycle A hA hp.out.two_le
  have hcA' : ∀ i ∈ A, c i ∈ A := by
    intro i hi
    by_contra hn
    have h2' : c i = i := c.injective (hcA (c i) hn)
    rw [h2'] at hn
    exact hn hi
  have hcAs : ∀ i, i ∈ A ↔ c.symm i ∈ A := by
    intro i
    constructor
    · intro hi
      by_contra hn
      have := hcA _ hn
      rw [Equiv.apply_symm_apply] at this
      rw [← this] at hn
      exact hn hi
    · intro hi
      have := hcA' _ hi
      rwa [Equiv.apply_symm_apply] at this
  rw [hF.piecewise_add hAB]
  let G : Finset (Fin d) → ZMod p := fun S =>
    F (S.piecewise (fun _ => a) (A.piecewise (fun _ => b) y))
  have he : (fun S : Finset (Fin d) => S.map c.toEmbedding)^[p] = id := by
    funext S
    rw [iterate_map_perm, hcp, ← pow_zero c, map_perm_pow_zero]
    rfl
  have hX : ∀ S ∈ A.powerset, S.map c.toEmbedding ∈ A.powerset := by
    intro S hS
    rw [mem_powerset] at hS ⊢
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_map.1 hj
    exact hcA' i (hS hi)
  have hG : ∀ S ∈ A.powerset, G (S.map c.toEmbedding) = G S := by
    intro S _
    have hz : (S.map c.toEmbedding).piecewise (fun _ => a) (A.piecewise (fun _ => b) y) =
        S.piecewise (fun _ => a) (A.piecewise (fun _ => b) y) ∘ c.symm := by
      funext k
      simp only [comp_apply, Finset.piecewise, mem_map_equiv]
      by_cases h1 : c.symm k ∈ S
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : k ∈ A
        · simp [h2, (hcAs k).1 h2]
        · have : c.symm k = k := by
            rw [Equiv.symm_apply_eq]
            exact (hcA k h2).symm
          simp [h2, this]
    show F _ = F _
    rw [hz]
    exact hFs c.symm (fun i hi => by
      rw [Equiv.symm_apply_eq]
      exact (hcA i fun h => hi (hAB h)).symm) _
  have hsum := sum_eq_sum_fixed p (fun S : Finset (Fin d) => S.map c.toEmbedding) he A.powerset
    hX G hG
  rw [hsum]
  have hAne : A.Nonempty := by
    rw [← card_pos, hA]
    exact hp.out.pos
  have hfix : A.powerset.filter (fun S => S.map c.toEmbedding = S) = {∅, A} := by
    ext S
    simp only [mem_filter, mem_powerset, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hSA, hS⟩
      rcases S.eq_empty_or_nonempty with h | ⟨j, hj⟩
      · exact Or.inl h
      · refine Or.inr (subset_antisymm hSA fun j' hj' => ?_)
        obtain ⟨m, hm⟩ := htr j (hSA hj) j' hj'
        have hSm : S.map (c ^ m).toEmbedding = S := by
          rw [← iterate_map_perm]
          exact iterate_fixed hS m
        rw [← hSm, ← hm]
        exact mem_map_of_mem _ hj
    · rintro (rfl | rfl)
      · exact ⟨empty_subset _, by simp⟩
      · exact ⟨subset_rfl, eq_of_subset_of_card_le (fun j hj => by
          obtain ⟨i, hi, rfl⟩ := mem_map.1 hj
          exact hcA' i hi) (by rw [card_map])⟩
  rw [hfix, sum_pair (fun h => hAne.ne_empty h.symm)]
  have hAA : A.piecewise (fun _ => a) (A.piecewise (fun _ => b) y) =
      A.piecewise (fun _ => a) y := by
    funext k
    by_cases hk : k ∈ A <;> simp [Finset.piecewise, hk]
  simp only [G, piecewise_empty, hAA]
  exact add_comm _ _

theorem isMultilinearOn_comp {d' : ℕ} {B A : Finset (Fin d)} {F : (Fin d → V) → ZMod p}
    (hF : IsMultilinearOn B F) (hFs : IsSymmetricOn B F) (hAB : A ⊆ B)
    (hA : A = ∅ ∨ A.card = p) (κ : Fin d → Fin d') (hκA : ∀ j ∈ A, ∀ j' ∈ A, κ j = κ j')
    (hκ : ∀ j ∈ B, ∀ j' ∈ B, κ j = κ j' → j ∉ A → j = j') :
    IsMultilinearOn (B.image κ) (fun h' => F (h' ∘ κ)) := by
  have key : ∀ (h' : Fin d' → V) (i' : Fin d'), i' ∈ B.image κ →
      (∃ j₀ ∈ A, κ j₀ = i' ∧ A.card = p ∧ ∀ v, F (update h' i' v ∘ κ) =
        F (A.piecewise (fun _ => v) (h' ∘ κ))) ∨
      (∃ j ∈ B, ∀ v, F (update h' i' v ∘ κ) = F (update (h' ∘ κ) j v)) := by
    intro h' i' hi'
    by_cases hdiag : ∃ j₀ ∈ A, κ j₀ = i'
    · obtain ⟨j₀, hj₀, hκj₀⟩ := hdiag
      have hAp : A.card = p := hA.resolve_left (ne_empty_of_mem hj₀)
      refine Or.inl ⟨j₀, hj₀, hκj₀, hAp, fun v => hF.eq_of_eqOn _ _ fun j hj => ?_⟩
      by_cases hjA : j ∈ A
      · simp [Finset.piecewise, hjA, ← hκj₀, hκA j hjA j₀ hj₀]
      · have hne : κ j ≠ i' := fun h => hjA (by
          rw [hκ j hj j₀ (hAB hj₀) (h.trans hκj₀.symm) hjA]
          exact hj₀)
        simp [Finset.piecewise, hjA, hne]
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hi'
      have hjA : j ∉ A := fun h => hdiag ⟨j, h, rfl⟩
      refine Or.inr ⟨j, hj, fun v => hF.eq_of_eqOn _ _ fun j'' hj'' => ?_⟩
      by_cases hjj : j'' = j
      · subst hjj
        simp
      · have hne : κ j'' ≠ κ j := fun h => hjj (hκ j hj j'' hj'' h.symm hjA).symm
        simp [hne, hjj]
  refine .mk (fun h' h'' hh => hF.eq_of_eqOn _ _ fun j hj => ?_) (fun h' i' hi' a b => ?_)
    (fun h' i' hi' c a => ?_)
  · exact hh (κ j) (mem_image_of_mem κ hj)
  · rcases key h' i' hi' with ⟨j₀, hj₀, -, hAp, hv⟩ | ⟨j, hj, hv⟩
    · rw [hv, hv, hv, diagonal_add hF hFs hAB hAp]
    · rw [hv, hv, hv, hF.map_add _ j hj]
  · rcases key h' i' hi' with ⟨j₀, hj₀, -, hAp, hv⟩ | ⟨j, hj, hv⟩
    · rw [hv, hv, hF.piecewise_smul hAB, hAp, ZMod.pow_card]
    · rw [hv, hv, hF.map_smul _ j hj]

def contractionIndex (p r : ℕ) (i : Fin (r + p)) : Fin (r + 1) :=
  if h : (i : ℕ) < p then 0 else ⟨i - p + 1, by have := i.isLt; omega⟩

omit hp in
theorem contractionIndex_eq_zero_iff {r : ℕ} (i : Fin (r + p)) :
    contractionIndex p r i = 0 ↔ (i : ℕ) < p := by
  unfold contractionIndex
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    intro h0
    have := congrArg Fin.val h0
    simp at this

omit hp in
theorem contractionIndex_injOn {r : ℕ} {i j : Fin (r + p)} (hi : ¬(i : ℕ) < p)
    (hij : contractionIndex p r i = contractionIndex p r j) : i = j := by
  by_cases hj : (j : ℕ) < p
  · have := (contractionIndex_eq_zero_iff j).2 hj
    rw [← hij, contractionIndex_eq_zero_iff] at this
    exact absurd this hi
  · unfold contractionIndex at hij
    simp only [hi, hj, ↓reduceDIte, Fin.mk.injEq] at hij
    exact Fin.ext (by omega)

theorem contractionIndex_surjective {r : ℕ} : Surjective (contractionIndex p r) := by
  intro i'
  have hp1 := hp.out.pos
  by_cases h0 : i' = 0
  · refine ⟨⟨0, by omega⟩, ?_⟩
    rw [h0, contractionIndex_eq_zero_iff]
    exact hp1
  · refine ⟨⟨i' - 1 + p, by have := i'.isLt; omega⟩, ?_⟩
    have hi'0 : (i' : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
    unfold contractionIndex
    simp only [show ¬(i' - 1 + p < p) by omega, ↓reduceDIte]
    exact Fin.ext (by simp; omega)

omit hp [AddCommGroup V] [Module (ZMod p) V] in
theorem comp_contractionIndex {r : ℕ} (h' : Fin (r + 1) → V) :
    h' ∘ contractionIndex p r =
      Fin.append (fun _ : Fin p => h' 0) (Fin.tail h') ∘ finCongr (Nat.add_comm r p) := by
  funext i
  by_cases hi : (i : ℕ) < p
  · have : finCongr (Nat.add_comm r p) i = Fin.castAdd r ⟨i, hi⟩ := Fin.ext rfl
    simp only [comp_apply, this, Fin.append_left]
    rw [(contractionIndex_eq_zero_iff i).2 hi]
  · have : finCongr (Nat.add_comm r p) i = Fin.natAdd p ⟨i - p, by have := i.isLt; omega⟩ :=
      Fin.ext (by simp; omega)
    simp only [comp_apply, this, Fin.append_right, Fin.tail]
    unfold contractionIndex
    simp only [hi, ↓reduceDIte]
    rfl

theorem exists_contraction (D : ℕ) : ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), r + p = D →
    ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V] (T : (Fin (r + p) → V) → ZMod p)
      (L : Finset (Module.Dual (ZMod p) V)) (N : ℕ),
      IsMultilinearOn univ T → IsSymmetricOn univ T → DecompOn (kernel L) univ T N →
      ∃ L' : Finset (Module.Dual (ZMod p) V), L ⊆ L' ∧ L'.card ≤ L.card + polyBound C N ∧
        DecompOn (kernel L') univ (fun h : Fin (r + 1) → V => T (h ∘ contractionIndex p r))
          (polyBound C N) := by
  obtain ⟨C₀, hC₀⟩ := exists_decomposition_of_decompOn D
  refine ⟨C₀ + ((2 ^ D + 1) * (1 + C₀) ^ (2 ^ D + 1) + C₀ * (2 ^ D + 1)),
    fun p hpf r hrp V _ _ T L N hTm hTs hT => ?_⟩
  subst hrp
  obtain ⟨L', Λ, hΛf, g, c, hLL', hL', hΛ, hg, hTeq⟩ := hC₀ (ZMod p) V none
    (fun _ h => absurd h (by simp)) T L N hTm hTs (fun _ h => absurd h (by simp)) hT
  set κ := contractionIndex p r with hκdef
  let P₀ : Finset (Fin (r + p)) := univ.filter fun i => (i : ℕ) < p
  have hP₀ : P₀.card = p := by
    have : P₀ = univ.map (Fin.castLEEmb (by omega : p ≤ r + p)) := by
      ext i
      simp only [P₀, mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
      constructor
      · intro hi
        exact ⟨⟨i, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, -, rfl⟩
        exact j.isLt
    rw [this, card_map, card_univ, Fintype.card_fin]
  obtain ⟨cy, hcp, hcA, htr⟩ := exists_cycle P₀ hP₀ hpf.out.two_le
  have hsymm : ∀ x, IsSymmetricOn univ (g x).2 := fun x => (hg x).2.2.2.1
  let Yset := univ.filter fun Lb : Labelling Λ (r + p) => IsPartition univ Lb.supp ∧
    Lb.permLabel cy = Lb ∧ ∀ B x, Lb B = some x → B.card = (g x).1
  let Y := {Lb // Lb ∈ Yset}
  have hYprop : ∀ Lb ∈ Yset, IsPartition univ Lb.supp ∧ Lb.permLabel cy = Lb ∧
      ∀ B x, Lb B = some x → B.card = (g x).1 := fun Lb h => (mem_filter.1 h).2
  have hB₀ : ∀ Lb ∈ Yset, ∃ B₀ ∈ Lb.supp, P₀ ⊆ B₀ := by
    intro Lb hLb
    obtain ⟨hP, hfix, hsz⟩ := hYprop Lb hLb
    refine exists_superset_of_fixed hP (fun B hB => ?_) hpf.out hP₀ hcp hcA htr hfix
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB)
    rw [hsz B x hx]
    exact (hg x).1
  have hκ0 : ∀ i, κ i = 0 ↔ i ∈ P₀ := fun i => by
    rw [hκdef, contractionIndex_eq_zero_iff]
    simp [P₀]
  have hsep : ∀ Lb ∈ Yset, ∀ B₁ ∈ Lb.supp, ∀ B₂ ∈ Lb.supp, ∀ j₁ ∈ B₁, ∀ j₂ ∈ B₂,
      κ j₁ = κ j₂ → B₁ = B₂ := by
    intro Lb hLb B₁ hB₁ B₂ hB₂ j₁ hj₁ j₂ hj₂ hκj
    obtain ⟨hP, -, -⟩ := hYprop Lb hLb
    obtain ⟨B₀, hB₀s, hPB₀⟩ := hB₀ Lb hLb
    by_cases h1 : j₁ ∈ P₀
    · have h2 : j₂ ∈ P₀ := (hκ0 j₂).1 (hκj ▸ (hκ0 j₁).2 h1)
      rw [hP.eq_of_mem hB₁ hB₀s hj₁ (hPB₀ h1), hP.eq_of_mem hB₂ hB₀s hj₂ (hPB₀ h2)]
    · have hlt : ¬((j₁ : ℕ) < p) := fun h => h1 (by simp [P₀, h])
      have := contractionIndex_injOn hlt hκj
      subst this
      exact hP.eq_of_mem hB₁ hB₂ hj₁ hj₂
  let term : Y → Term (ZMod p) V (r + 1) := fun Lb =>
    ⟨Lb.1.supp.image fun B => B.image κ, fun B' h => ∏ B ∈ Lb.1.supp.filter
      (fun B => B.image κ = B'), (Lb.1 B).elim 1 fun x => blockEval (g x).2 B (h ∘ κ),
      c Lb.1.count⟩
  have hinj : ∀ Lb ∈ Yset, Set.InjOn (fun B : Finset (Fin (r + p)) => B.image κ) Lb.supp := by
    intro Lb hLb B₁ hB₁ B₂ hB₂ himg
    obtain ⟨hP, -, -⟩ := hYprop Lb hLb
    obtain ⟨j, hj⟩ := hP.nonempty B₁ hB₁
    have : κ j ∈ B₂.image κ := by
      have h1 : κ j ∈ B₁.image κ := mem_image_of_mem κ hj
      simp only at himg
      rwa [himg] at h1
    obtain ⟨j₂, hj₂, hκj⟩ := mem_image.1 this
    exact hsep Lb hLb B₁ hB₁ B₂ hB₂ j hj j₂ hj₂ hκj.symm
  have hcardY : Fintype.card Y ≤ polyBound (C₀ + ((2 ^ (r + p) + 1) * (1 + C₀) ^ (2 ^ (r + p) + 1)
      + C₀ * (2 ^ (r + p) + 1))) N := by
    calc Fintype.card Y ≤ Fintype.card (Labelling Λ (r + p)) := Fintype.card_subtype_le _
      _ = (1 + Fintype.card Λ) ^ (2 ^ (r + p)) := by
          simp only [Labelling, Fintype.card_fun, Fintype.card_option, Fintype.card_finset,
            Fintype.card_fin]
          ring
      _ ≤ polyBound (2 ^ (r + p) + 1) (Fintype.card Λ) := pow_le_polyBound _ _
      _ ≤ polyBound ((2 ^ (r + p) + 1) * (1 + C₀) ^ (2 ^ (r + p) + 1) +
          C₀ * (2 ^ (r + p) + 1)) N := polyBound_comp hΛ
      _ ≤ _ := polyBound_mono (by omega) le_rfl
  refine ⟨L', hLL', hL'.trans (Nat.add_le_add_left (polyBound_mono (by omega) le_rfl) _),
    Y, inferInstance, term, hcardY, fun Lb => ?_, fun h' hh' => ?_⟩
  · obtain ⟨hP, -, hsz⟩ := hYprop Lb.1 Lb.2
    obtain ⟨B₀, hB₀s, hPB₀⟩ := hB₀ Lb.1 Lb.2
    have hfib : ∀ B ∈ Lb.1.supp, Lb.1.supp.filter (fun B₂ => B₂.image κ = B.image κ) = {B} := by
      intro B hB
      ext B₂
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hB₂, himg⟩
        exact hinj Lb.1 Lb.2 hB₂ hB himg
      · rintro rfl
        exact ⟨hB, rfl⟩
    refine ⟨⟨⟨fun B' hB' => ?_, fun B₁' hB₁' B₂' hB₂' hne => ?_, fun i' => ?_⟩,
      fun B' hB' => ?_⟩, ?_⟩
    · obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
      exact (hP.nonempty B hB).image κ
    · obtain ⟨B₁, hB₁, rfl⟩ := mem_image.1 hB₁'
      obtain ⟨B₂, hB₂, rfl⟩ := mem_image.1 hB₂'
      rw [disjoint_left]
      intro i' hi₁ hi₂
      obtain ⟨j₁, hj₁, rfl⟩ := mem_image.1 hi₁
      obtain ⟨j₂, hj₂, hκj⟩ := mem_image.1 hi₂
      exact hne (by rw [hsep Lb.1 Lb.2 B₁ hB₁ B₂ hB₂ j₁ hj₁ j₂ hj₂ hκj.symm])
    · simp only [mem_univ, true_iff]
      obtain ⟨j, rfl⟩ := contractionIndex_surjective (p := p) (r := r) i'
      obtain ⟨B, hB, hjB⟩ := (hP.mem_iff j).1 (mem_univ j)
      exact ⟨B.image κ, mem_image_of_mem _ hB, mem_image_of_mem κ hjB⟩
    · obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB)
      show IsMultilinearOn _ fun h => ∏ B₂ ∈ Lb.1.supp.filter (fun B₂ => B₂.image κ = B.image κ),
        (Lb.1 B₂).elim 1 fun x => blockEval (g x).2 B₂ (h ∘ κ)
      rw [hfib B hB]
      simp only [prod_singleton, hx, Option.elim]
      have hF := blockEval_isMultilinearOn (hg x).2.2.1 B
      have hFs := isSymmetricOn_blockEval (hsymm x) B
      refine isMultilinearOn_comp hF hFs (A := B ∩ P₀) inter_subset_left ?_ κ ?_ ?_
      · by_cases hBB : B = B₀
        · subst hBB
          right
          rw [inter_eq_right.2 hPB₀, hP₀]
        · left
          rw [eq_empty_iff_forall_notMem]
          intro j hj
          exact hBB (hP.eq_of_mem hB hB₀s (mem_inter.1 hj).1 (hPB₀ (mem_inter.1 hj).2))
      · intro j hj j' hj'
        rw [(hκ0 j).2 (mem_inter.1 hj).2, (hκ0 j').2 (mem_inter.1 hj').2]
      · intro j hj j' _ hκj hjA
        have hjP : j ∉ P₀ := fun h => hjA (mem_inter.2 ⟨hj, h⟩)
        exact contractionIndex_injOn (fun h => hjP (by simp [P₀, h])) hκj
    · show 2 ≤ (Lb.1.supp.image fun B => B.image κ).card
      rw [card_image_of_injOn (hinj Lb.1 Lb.2)]
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨j0, -⟩ : ∃ j : Fin (r + p), True := ⟨⟨0, by have := hpf.out.pos; omega⟩, trivial⟩
      obtain ⟨B, hB, hjB⟩ := (hP.mem_iff j0).1 (mem_univ j0)
      have hone : Lb.1.supp = {B} := by
        refine eq_singleton_iff_unique_mem.2 ⟨hB, fun B₂ hB₂ => ?_⟩
        by_contra hne
        have : ({B, B₂} : Finset _) ⊆ Lb.1.supp := by
          intro X hX
          rcases mem_insert.1 hX with rfl | hX
          · exact hB
          · rw [mem_singleton.1 hX]; exact hB₂
        have := card_le_card this
        rw [card_pair (Ne.symm hne)] at this
        omega
      have hBuniv : B = univ := by
        rw [eq_univ_iff_forall]
        intro i
        obtain ⟨B', hB', hiB'⟩ := (hP.mem_iff i).1 (mem_univ i)
        rw [hone, mem_singleton] at hB'
        rw [← hB']
        exact hiB'
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB)
      have := hsz B x hx
      rw [hBuniv, card_univ, Fintype.card_fin] at this
      have := (hg x).2.1
      omega
  · have hh : ∀ i, (h' ∘ κ) i ∈ kernel L' := fun i => hh' (κ i)
    show T (h' ∘ κ) = _
    rw [hTeq _ hh]
    have hconst : (h' ∘ κ) ∘ cy = h' ∘ κ := by
      funext i
      by_cases hi : i ∈ P₀
      · have hci : cy i ∈ P₀ := by
          by_contra hn
          have h2' : cy (cy i) = cy i := hcA _ hn
          rw [cy.injective h2'] at hn
          exact hn hi
        simp only [comp_apply]
        rw [(hκ0 _).2 hci, (hκ0 _).2 hi]
      · simp [hcA i hi]
    have hfixed : ∀ μ, symmetrisedProduct g μ (h' ∘ κ) =
        ∑ Lb ∈ Yset.filter (fun Lb => Lb.count = μ), labelEval g Lb (h' ∘ κ) := by
      intro μ
      unfold symmetrisedProduct
      rw [sum_eq_sum_fixed p (permLabel cy)
        (by funext Lb; rw [iterate_permLabel, hcp, permLabel_one]; rfl)]
      · rw [← sum_filter_of_ne (p := fun Lb => ∀ B x, Lb B = some x → B.card = (g x).1)
          fun Lb _ hne => by
            by_contra hns
            simp only [not_forall, exists_prop] at hns
            obtain ⟨B, x, hBx, hne'⟩ := hns
            exact hne (labelEval_eq_zero_of_card_ne _ hBx hne' _)]
        refine sum_congr ?_ fun _ _ => rfl
        ext Lb
        simp only [partitionLabellings, mem_filter, mem_univ, true_and, Yset]
        tauto
      · intro Lb hLb
        obtain ⟨hP, hcnt⟩ := (mem_filter.1 hLb).2
        exact mem_filter.2 ⟨mem_univ _, isPartition_permLabel hP cy,
          by rw [count_permLabel, hcnt]⟩
      · intro Lb _
        rw [labelEval_permLabel hsymm, hconst]
    simp only [hfixed, mul_sum]
    have hfib : ∑ μ ∈ Fintype.piFinset (fun _ : Λ => range (r + p + 1)),
        ∑ Lb ∈ Yset.filter (fun Lb => Lb.count = μ), c μ * labelEval g Lb (h' ∘ κ) =
        ∑ Lb ∈ Yset, c Lb.count * labelEval g Lb (h' ∘ κ) := by
      rw [← sum_fiberwise_of_maps_to (g := fun Lb : Labelling Λ (r + p) => Lb.count)
        (t := Fintype.piFinset fun _ : Λ => range (r + p + 1)) fun Lb hLb =>
          Fintype.mem_piFinset.2 fun x => mem_range.2 (Nat.lt_succ_of_le
            (count_le Lb (hYprop Lb hLb).1 x))]
      refine sum_congr rfl fun μ _ => sum_congr rfl fun Lb hLb => ?_
      rw [(mem_filter.1 hLb).2]
    rw [hfib, ← sum_coe_sort Yset]
    refine sum_congr rfl fun Lb _ => ?_
    simp only [Term.eval, term]
    congr 1
    rw [prod_fiberwise_of_maps_to fun B hB => mem_image_of_mem _ hB, labelEval_eq]

end B0075
