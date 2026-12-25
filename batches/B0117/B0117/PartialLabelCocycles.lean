module

public import B0117.PartialOrbitCorrection
public import B0117.LabelCocycles

@[expose] public section

namespace B0117

open B0055

open Finset Function B0055.Labelling

open scoped Classical

variable {Λ : Type} {d : ℕ}

def IsBalancedLabellingOn (S : Finset (Fin d)) (L : Labelling Λ d) : Prop :=
  ∃ J : Finset (Fin d), J ⊆ S ∧ J ∈ L.supp ∧ S \ J ∈ L.supp ∧ L J = L (S \ J) ∧
    J.card = (S \ J).card

theorem fix_of_restrict {S I : Finset (Fin d)} {u u₁ : Equiv.Perm (Fin d)}
    (huS : ∀ x, x ∉ S → u x = x) (hu₁I : ∀ i ∈ I, u₁ i = u i) (hu₁c : ∀ i ∉ I, u₁ i = i) :
    ∀ x, x ∉ S → u₁ x = x := fun x hx => by
  by_cases hxI : x ∈ I
  · rw [hu₁I x hxI]; exact huS x hx
  · exact hu₁c x hxI

theorem exists_fixing_factors_on {S : Finset (Fin d)} (hSne : S.Nonempty) {L : Labelling Λ d}
    (hL : IsPartition univ L.supp) (hno : ∀ B ∈ L.supp, ¬S ⊆ B)
    (hne : ¬IsBalancedLabellingOn S L) {u : Equiv.Perm (Fin d)} (huS : ∀ x, x ∉ S → u x = x)
    (hu : L.permLabel u = L) :
    ∃ v w : Equiv.Perm (Fin d), (∀ x, x ∉ S → v x = x) ∧ (∀ x, x ∉ S → w x = x) ∧
      L.permLabel v = L ∧ L.permLabel w = L ∧ u = v * w ∧
      (∃ l ∈ S, v l = l) ∧ ∃ l ∈ S, w l = l := by
  have hdisj : ∀ B ∈ L.supp, ∀ C ∈ L.supp, B ≠ C → ∀ i ∈ C, i ∉ B := fun B hB C hC hBC i hi hiB =>
    disjoint_left.1 (hL.disjoint B hB C hC hBC) hiB hi
  have hmoved : ∀ B ∈ L.supp, B.map u.toEmbedding ≠ B → B ⊆ S := by
    intro B hB hBu x hx
    by_contra hxS
    have hB' := mem_supp_map_of_permLabel_eq hu hB
    have hxB' : x ∈ B.map u.toEmbedding := by
      have := mem_map_of_mem u.toEmbedding hx
      rwa [Equiv.toEmbedding_apply, huS x hxS] at this
    exact hdisj _ hB' B hB (Ne.symm (Ne.symm hBu)) x hx hxB'
  by_cases h1 : ∃ B ∈ L.supp, B.map u.toEmbedding = B ∧ (B ∩ S).Nonempty
  · obtain ⟨B, hB, hBu, hBS⟩ := h1
    obtain ⟨u₁, hu₁B, hu₁c⟩ := exists_perm_restrict (mem_iff_apply_mem_of_map_eq hBu)
    have hu₁S := fix_of_restrict huS hu₁B hu₁c
    have hv : L.permLabel u₁ = L := by
      refine permLabel_eq_self_of_maps fun C hC => ?_
      have : C.map u₁.toEmbedding = C := by
        by_cases hCB : C = B
        · subst hCB
          exact map_eq_of_forall_mem rfl fun i hi => by
            rw [hu₁B i hi]; exact (mem_iff_apply_mem_of_map_eq hBu i).1 hi
        · exact map_eq_of_fix fun i hi => hu₁c i (hdisj B hB C hC (Ne.symm hCB) i hi)
      rw [this]; exact ⟨hC, rfl⟩
    refine ⟨u₁, u₁⁻¹ * u, hu₁S, fix_mul (fix_inv hu₁S) huS, hv,
      permLabel_mul_of_eq (permLabel_inv_of_eq hv) hu, (mul_inv_cancel_left u₁ u).symm, ?_, ?_⟩
    · obtain ⟨l, hlS, hlB⟩ := not_subset.1 (hno B hB)
      exact ⟨l, hlS, hu₁c l hlB⟩
    · obtain ⟨i, hi⟩ := hBS
      obtain ⟨hiB, hiS⟩ := mem_inter.1 hi
      exact ⟨i, hiS, by rw [Equiv.Perm.mul_apply, ← hu₁B i hiB]; simp⟩
  simp only [not_exists, not_and] at h1
  by_cases h3 : ∃ B ∈ L.supp, B.map u.toEmbedding ≠ B ∧ ¬S ⊆ B ∪ B.map u.toEmbedding
  · obtain ⟨B, hB, hBne, hBU⟩ := h3
    set B' := B.map u.toEmbedding with hB'def
    have hB' : B' ∈ L.supp := mem_supp_map_of_permLabel_eq hu hB
    have hBB' : B ≠ B' := Ne.symm hBne
    have huB : ∀ x ∈ B, u x ∈ B' := fun x hx => mem_map_of_mem _ hx
    have huB' : ∀ x ∈ B', u⁻¹ x ∈ B := fun x hx => by
      rw [hB'def, mem_map_equiv] at hx; exact hx
    have hnB : ∀ x ∈ B', x ∉ B := fun x hx hxB => hdisj B' hB' B hB (Ne.symm hBB') x hxB hx
    have hBS := hmoved B hB hBne
    have hB'S : B' ⊆ S := fun x hx => by
      have := hBS (huB' x hx)
      by_contra hxS
      rw [fix_inv huS x hxS] at this
      exact hxS this
    let f : Fin d → Fin d := fun x => if x ∈ B then u x else if x ∈ B' then u⁻¹ x else x
    have hf : Involutive f := by
      intro x
      by_cases hx : x ∈ B
      · have h4 := huB x hx
        have h5 := hnB _ h4
        simp only [f, hx, h4, h5, ↓reduceIte, perm_inv_apply]
      · by_cases hx' : x ∈ B'
        · have h4 := huB' x hx'
          simp only [f, hx, hx', h4, ↓reduceIte, perm_apply_inv]
        · simp only [f, hx, hx', ↓reduceIte]
    let ρ := hf.toPerm f
    have hρ : ∀ x, ρ x = f x := fun x => rfl
    have hρS : ∀ x, x ∉ S → ρ x = x := fun x hx => by
      have hxB : x ∉ B := fun h => hx (hBS h)
      have hxB' : x ∉ B' := fun h => hx (hB'S h)
      rw [hρ]
      simp only [f, hxB, hxB', ↓reduceIte]
    have hρρ : ρ * ρ = 1 := by
      ext x; simp only [Equiv.Perm.mul_apply, hρ, Equiv.Perm.one_apply]; exact congrArg _ (hf x)
    have hρL : L.permLabel ρ = L := by
      refine permLabel_eq_self_of_maps fun C hC => ?_
      by_cases hCB : C = B
      · subst hCB
        have : C.map ρ.toEmbedding = B' := map_eq_of_forall_mem (by rw [hB'def, card_map])
          fun i hi => by rw [hρ]; simp only [f, hi, ↓reduceIte]; exact huB i hi
        rw [this]
        exact ⟨hB', apply_map_of_permLabel_eq hu C⟩
      · by_cases hCB' : C = B'
        · rw [hCB']
          have : B'.map ρ.toEmbedding = B := map_eq_of_forall_mem (by rw [hB'def, card_map])
            fun i hi => by rw [hρ]; simp only [f, hnB i hi, hi, ↓reduceIte]; exact huB' i hi
          rw [this]
          exact ⟨hB, (apply_map_of_permLabel_eq hu B).symm⟩
        · have : C.map ρ.toEmbedding = C := map_eq_of_fix fun i hi => by
            rw [hρ]
            simp only [f, hdisj B hB C hC (Ne.symm hCB) i hi,
              hdisj B' hB' C hC (Ne.symm hCB') i hi, ↓reduceIte]
          rw [this]; exact ⟨hC, rfl⟩
    refine ⟨ρ, ρ * u, hρS, fix_mul hρS huS, hρL, permLabel_mul_of_eq hρL hu,
      by rw [← mul_assoc, hρρ, one_mul], ?_, ?_⟩
    · obtain ⟨l, hlS, hl⟩ := not_subset.1 hBU
      rw [mem_union, not_or] at hl
      exact ⟨l, hlS, by rw [hρ]; simp only [f, hl.1, hl.2, ↓reduceIte]⟩
    · obtain ⟨i, hi⟩ := hL.nonempty B hB
      refine ⟨i, hBS hi, ?_⟩
      rw [Equiv.Perm.mul_apply, hρ]
      simp only [f, hnB _ (huB i hi), huB i hi, ↓reduceIte]
      simp
  simp only [not_exists, not_and, not_not] at h3
  exfalso
  obtain ⟨a, haS⟩ := hSne
  obtain ⟨B, hB, haB⟩ := (hL.mem_iff a).1 (mem_univ a)
  have hBne : B.map u.toEmbedding ≠ B := fun h => h1 B hB h ⟨a, mem_inter.2 ⟨haB, haS⟩⟩
  have hBS := hmoved B hB hBne
  have hB' := mem_supp_map_of_permLabel_eq hu hB
  have hcov := h3 B hB hBne
  have hcomp : B.map u.toEmbedding = S \ B := by
    ext i
    rw [mem_sdiff]
    constructor
    · intro hi
      refine ⟨?_, fun hiB => hdisj _ hB' B hB hBne i hiB hi⟩
      rw [mem_map_equiv] at hi
      by_contra hiS
      have e : u.symm i = i := by rw [Equiv.symm_apply_eq]; exact (huS i hiS).symm
      have := hBS hi
      rw [e] at this
      exact hiS this
    · rintro ⟨hiS, hiB⟩
      rcases mem_union.1 (hcov hiS) with h | h
      · exact absurd h hiB
      · exact h
  exact hne ⟨B, hBS, hB, hcomp ▸ hB', by rw [← hcomp]; exact (apply_map_of_permLabel_eq hu B).symm,
    by rw [← hcomp, card_map]⟩

theorem exists_fixing_factors_on_of_map_eq {S : Finset (Fin d)} {L : Labelling Λ d}
    (hL : IsPartition univ L.supp) {u : Equiv.Perm (Fin d)} (huS : ∀ x, x ∉ S → u x = x)
    (hu : L.permLabel u = L) {B : Finset (Fin d)} (hB : B ∈ L.supp)
    (hBu : B.map u.toEmbedding = B) (hBS : (B ∩ S).Nonempty) (hSB : ¬S ⊆ B) :
    ∃ v w : Equiv.Perm (Fin d), (∀ x, x ∉ S → v x = x) ∧ (∀ x, x ∉ S → w x = x) ∧
      L.permLabel v = L ∧ L.permLabel w = L ∧ u = v * w ∧
      (∃ l ∈ S, v l = l) ∧ ∃ l ∈ S, w l = l := by
  have hdisj : ∀ B ∈ L.supp, ∀ C ∈ L.supp, B ≠ C → ∀ i ∈ C, i ∉ B := fun B hB C hC hBC i hi hiB =>
    disjoint_left.1 (hL.disjoint B hB C hC hBC) hiB hi
  obtain ⟨u₁, hu₁B, hu₁c⟩ := exists_perm_restrict (mem_iff_apply_mem_of_map_eq hBu)
  have hu₁S := fix_of_restrict huS hu₁B hu₁c
  have hv : L.permLabel u₁ = L := by
    refine permLabel_eq_self_of_maps fun C hC => ?_
    have : C.map u₁.toEmbedding = C := by
      by_cases hCB : C = B
      · subst hCB
        exact map_eq_of_forall_mem rfl fun i hi => by
          rw [hu₁B i hi]; exact (mem_iff_apply_mem_of_map_eq hBu i).1 hi
      · exact map_eq_of_fix fun i hi => hu₁c i (hdisj B hB C hC (Ne.symm hCB) i hi)
    rw [this]; exact ⟨hC, rfl⟩
  refine ⟨u₁, u₁⁻¹ * u, hu₁S, fix_mul (fix_inv hu₁S) huS, hv,
    permLabel_mul_of_eq (permLabel_inv_of_eq hv) hu, (mul_inv_cancel_left u₁ u).symm, ?_, ?_⟩
  · obtain ⟨l, hlS, hlB⟩ := not_subset.1 hSB
    exact ⟨l, hlS, hu₁c l hlB⟩
  · obtain ⟨i, hi⟩ := hBS
    obtain ⟨hiB, hiS⟩ := mem_inter.1 hi
    exact ⟨i, hiS, by rw [Equiv.Perm.mul_apply, ← hu₁B i hiB]; simp⟩

variable {K : Type} [Field K]

theorem labelCocycle_self_on {S : Finset (Fin d)} {tab : Fin d → Fin d → Labelling Λ d → K}
    (h1 : ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, ∀ L, tab i j L + tab j l L = tab i l L) {i : Fin d}
    (hi : i ∈ S) (L : Labelling Λ d) : tab i i L = 0 := by
  have := h1 i hi i hi i hi L
  linear_combination this

theorem labelCocycle_apply_eq_zero_of_fix_on {S : Finset (Fin d)}
    {tab : Fin d → Fin d → Labelling Λ d → K}
    (h1 : ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, ∀ L, tab i j L + tab j l L = tab i l L)
    (h2 : ∀ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) → ∀ i ∈ S, ∀ j ∈ S, ∀ L,
      tab (g i) (g j) (L.permLabel g) = tab i j L)
    {L : Labelling Λ d} {v : Equiv.Perm (Fin d)} (hvS : ∀ x, x ∉ S → v x = x)
    (hv : L.permLabel v = L) {l : Fin d} (hlS : l ∈ S) (hl : v l = l) {j : Fin d}
    (hj : j ∈ S) : tab (v j) j L = 0 := by
  have hvj : v j ∈ S := perm_mem_of_fix hvS hj
  have e1 := h1 (v j) hvj l hlS j hj L
  have e2 := h2 v hvS j hj l hlS L
  rw [hv, hl] at e2
  have e3 := h1 j hj l hlS j hj L
  rw [labelCocycle_self_on h1 hj] at e3
  linear_combination -e1 + e2 + e3

theorem labelCocycle_apply_eq_zero_of_factors_on {S : Finset (Fin d)}
    {tab : Fin d → Fin d → Labelling Λ d → K}
    (h1 : ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, ∀ L, tab i j L + tab j l L = tab i l L)
    (h2 : ∀ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) → ∀ i ∈ S, ∀ j ∈ S, ∀ L,
      tab (g i) (g j) (L.permLabel g) = tab i j L)
    {L : Labelling Λ d} {u : Equiv.Perm (Fin d)}
    (hfac : ∃ v w : Equiv.Perm (Fin d), (∀ x, x ∉ S → v x = x) ∧ (∀ x, x ∉ S → w x = x) ∧
      L.permLabel v = L ∧ L.permLabel w = L ∧ u = v * w ∧
      (∃ l ∈ S, v l = l) ∧ ∃ l ∈ S, w l = l) {j : Fin d} (hj : j ∈ S) :
    tab (u j) j L = 0 := by
  obtain ⟨v, w, hvS, hwS, hv, hw, rfl, ⟨l, hlS, hl⟩, ⟨l', hl'S, hl'⟩⟩ := hfac
  have hwj : w j ∈ S := perm_mem_of_fix hwS hj
  have e := h1 (v (w j)) (perm_mem_of_fix hvS hwj) (w j) hwj j hj L
  rw [labelCocycle_apply_eq_zero_of_fix_on h1 h2 hvS hv hlS hl hwj,
    labelCocycle_apply_eq_zero_of_fix_on h1 h2 hwS hw hl'S hl' hj, zero_add] at e
  rw [Equiv.Perm.mul_apply, ← e]

theorem labelCocycle_stabilizer_permLabel_on {S : Finset (Fin d)}
    {tab : Fin d → Fin d → Labelling Λ d → K}
    (h2 : ∀ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) → ∀ i ∈ S, ∀ j ∈ S, ∀ L,
      tab (g i) (g j) (L.permLabel g) = tab i j L)
    {L : Labelling Λ d}
    (hL : ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → L.permLabel u = L →
      ∀ j ∈ S, tab (u j) j L = 0)
    {g : Equiv.Perm (Fin d)} (hgS : ∀ x, x ∉ S → g x = x) :
    ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) →
      (L.permLabel g).permLabel u = L.permLabel g → ∀ j ∈ S, tab (u j) j (L.permLabel g) = 0 := by
  intro u huS hu j hj
  have hu' : L.permLabel (g⁻¹ * u * g) = L := by
    rw [permLabel_mul, permLabel_mul, hu, ← permLabel_mul, inv_mul_cancel, permLabel_one]
  have hfix : ∀ x, x ∉ S → (g⁻¹ * u * g) x = x := fix_mul (fix_mul (fix_inv hgS) huS) hgS
  have hgj : g⁻¹ j ∈ S := perm_mem_of_fix (fix_inv hgS) hj
  have := hL _ hfix hu' (g⁻¹ j) hgj
  rw [← h2 g hgS _ (perm_mem_of_fix hfix hgj) _ hgj] at this
  simp only [Equiv.Perm.mul_apply, perm_apply_inv] at this
  exact this

theorem exists_cocycle_primitive_on {S : Finset (Fin d)}
    {tab : Fin d → Fin d → Labelling Λ d → K}
    (h1 : ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, ∀ L, tab i j L + tab j l L = tab i l L)
    (h2 : ∀ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) → ∀ i ∈ S, ∀ j ∈ S, ∀ L,
      tab (g i) (g j) (L.permLabel g) = tab i j L)
    {a b : Fin d} (haS : a ∈ S) (hbS : b ∈ S) :
    ∃ A : Labelling Λ d → K,
      (∀ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) → ∀ L, g a = a →
        A (L.permLabel g) = A L) ∧
      (∀ L, (∀ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) → ∀ i ∈ S, ∀ j ∈ S,
        tab i j (L.permLabel g) = 0) → A L = 0) ∧
      (∀ L, ¬(∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → L.permLabel u = L →
        ∀ j ∈ S, tab (u j) j L = 0) → A L = 0) ∧
      ∀ L, (∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → L.permLabel u = L →
        ∀ j ∈ S, tab (u j) j L = 0) →
        A L - A (L.permLabel (Equiv.swap a b)) = tab a b L := by
  let orb : Labelling Λ d → Labelling Λ d → Prop := fun L L' =>
    ∃ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) ∧ L.permLabel g = L'
  let rep : Labelling Λ d → Labelling Λ d := fun L => Classical.epsilon (orb L)
  have hrep : ∀ L, orb L (rep L) := fun L =>
    Classical.epsilon_spec (p := orb L) ⟨L, 1, fun _ _ => rfl, permLabel_one L⟩
  have horb : ∀ L (g : Equiv.Perm (Fin d)), (∀ x, x ∉ S → g x = x) →
      orb (L.permLabel g) = orb L := by
    intro L g hgS
    funext L'
    apply propext
    constructor
    · rintro ⟨g', hg'S, rfl⟩; exact ⟨g' * g, fix_mul hg'S hgS, permLabel_mul L g' g⟩
    · rintro ⟨g', hg'S, rfl⟩
      exact ⟨g' * g⁻¹, fix_mul hg'S (fix_inv hgS),
        by rw [← permLabel_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
  have hrep_eq : ∀ L (g : Equiv.Perm (Fin d)), (∀ x, x ∉ S → g x = x) →
      rep (L.permLabel g) = rep L := fun L g hgS => by
    simp only [rep, horb L g hgS]
  let e : Labelling Λ d → Equiv.Perm (Fin d) := fun L => (Classical.choose (hrep L))⁻¹
  have heS : ∀ L, ∀ x, x ∉ S → e L x = x := fun L =>
    fix_inv (Classical.choose_spec (hrep L)).1
  have he : ∀ L, (rep L).permLabel (e L) = L := by
    intro L
    have h := (Classical.choose_spec (hrep L)).2
    show (rep L).permLabel (Classical.choose (hrep L))⁻¹ = L
    calc (rep L).permLabel (Classical.choose (hrep L))⁻¹
        = (L.permLabel (Classical.choose (hrep L))).permLabel
            (Classical.choose (hrep L))⁻¹ := by rw [h]
      _ = L := by rw [← permLabel_mul, inv_mul_cancel, permLabel_one]
  let P : Labelling Λ d → Prop := fun L =>
    ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → L.permLabel u = L →
      ∀ j ∈ S, tab (u j) j L = 0
  have hP : ∀ L (g : Equiv.Perm (Fin d)), (∀ x, x ∉ S → g x = x) → P L →
      P (L.permLabel g) := fun L g hgS hL => labelCocycle_stabilizer_permLabel_on h2 hL hgS
  have hPrep : ∀ L, P L → P (rep L) := fun L hL => by
    obtain ⟨g, hgS, hg⟩ := hrep L
    rw [← hg]; exact hP L g hgS hL
  have heaS : ∀ L, (e L)⁻¹ a ∈ S := fun L => perm_mem_of_fix (fix_inv (heS L)) haS
  let A : Labelling Λ d → K := fun L => if P L then tab ((e L)⁻¹ a) a (rep L) else 0
  have key : ∀ L L' (g : Equiv.Perm (Fin d)), (∀ x, x ∉ S → g x = x) → P L →
      L' = L.permLabel g → ∃ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) ∧
        (rep L).permLabel u = rep L ∧ e L' = g * e L * u := by
    intro L L' g hgS _ hL'
    refine ⟨(g * e L)⁻¹ * e L', fix_mul (fix_inv (fix_mul hgS (heS L))) (heS L'), ?_,
      by rw [mul_inv_cancel_left]⟩
    have h3 : rep L' = rep L := by rw [hL', hrep_eq L g hgS]
    calc (rep L).permLabel ((g * e L)⁻¹ * e L')
        = ((rep L).permLabel (e L')).permLabel (g * e L)⁻¹ := permLabel_mul _ _ _
      _ = L'.permLabel (g * e L)⁻¹ := by rw [← h3, he]
      _ = (L.permLabel g).permLabel (g * e L)⁻¹ := by rw [hL']
      _ = L.permLabel ((g * e L)⁻¹ * g) := (permLabel_mul _ _ _).symm
      _ = ((rep L).permLabel (e L)).permLabel ((g * e L)⁻¹ * g) := by rw [he]
      _ = (rep L).permLabel ((g * e L)⁻¹ * g * e L) := (permLabel_mul _ _ _).symm
      _ = rep L := by rw [mul_assoc, inv_mul_cancel, permLabel_one]
  have hshift : ∀ L, P L → ∀ (u : Equiv.Perm (Fin d)), (∀ x, x ∉ S → u x = x) →
      (rep L).permLabel u = rep L → ∀ i ∈ S, tab (u⁻¹ i) a (rep L) = tab i a (rep L) := by
    intro L hL u huS hu i hi
    have h0 := hPrep L hL u⁻¹ (fix_inv huS) (permLabel_inv_of_eq hu) i hi
    have := h1 (u⁻¹ i) (perm_mem_of_fix (fix_inv huS) hi) i hi a haS (rep L)
    rw [h0, zero_add] at this
    exact this.symm
  refine ⟨A, fun g hgS L hg => ?_, fun L hL => ?_, fun L hL => by
    simp only [A]; exact ite_eq_right_iff.2 fun h => absurd h hL,
    fun L hL => ?_⟩
  · have hPg : P (L.permLabel g) ↔ P L := ⟨fun h => by
      have := hP _ g⁻¹ (fix_inv hgS) h
      rwa [← permLabel_mul, inv_mul_cancel, permLabel_one] at this, hP L g hgS⟩
    by_cases hPL : P L
    · simp only [A, hPL, hPg, ↓reduceIte, hrep_eq L g hgS]
      obtain ⟨u, huS, hu, heu⟩ := key L _ g hgS hPL rfl
      rw [heu]
      have : (g * e L * u)⁻¹ a = u⁻¹ ((e L)⁻¹ a) := by
        have hga : g⁻¹ a = a := by rw [Equiv.Perm.inv_eq_iff_eq, hg]
        rw [mul_inv_rev, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hga]
      rw [this, hshift L hPL u huS hu _ (heaS L)]
    · simp only [A, hPL, hPg, ↓reduceIte]
  · simp only [A]
    split_ifs
    · obtain ⟨g, hgS, hg⟩ := hrep L
      have := hL g hgS ((e L)⁻¹ a) (heaS L) a haS
      rw [hg] at this
      exact this
    · rfl
  · have hPL : P L := hL
    have hab : ∀ x, x ∉ S → Equiv.swap a b x = x := fix_swap haS hbS
    have hPτ : P (L.permLabel (Equiv.swap a b)) := hP L _ hab hL
    simp only [A, hPL, hPτ, ↓reduceIte, hrep_eq L _ hab]
    obtain ⟨u, huS, hu, heu⟩ := key L _ (Equiv.swap a b) hab hL rfl
    rw [heu]
    have : (Equiv.swap a b * e L * u)⁻¹ a = u⁻¹ ((e L)⁻¹ b) := by
      rw [mul_inv_rev, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_inv,
        Equiv.swap_apply_left]
    have hebS : (e L)⁻¹ b ∈ S := perm_mem_of_fix (fix_inv (heS L)) hbS
    rw [this, hshift L hL u huS hu _ hebS]
    have e1 := h1 ((e L)⁻¹ a) (heaS L) ((e L)⁻¹ b) hebS a haS (rep L)
    have e2 := h2 (e L) (heS L) ((e L)⁻¹ a) (heaS L) ((e L)⁻¹ b) hebS (rep L)
    rw [perm_apply_inv, perm_apply_inv, he] at e2
    linear_combination -e1 - e2

theorem map_eq_or_of_balanced {S : Finset (Fin d)} {L : Labelling Λ d}
    (hL : IsPartition univ L.supp) {J : Finset (Fin d)} (hJ : J ∈ L.supp)
    (hJc : S \ J ∈ L.supp) {u : Equiv.Perm (Fin d)} (huS : ∀ x, x ∉ S → u x = x)
    (hu : L.permLabel u = L) {B : Finset (Fin d)} (hB : B ∈ L.supp) (hBS : B ⊆ S) :
    B.map u.toEmbedding = J ∨ B.map u.toEmbedding = S \ J := by
  have hB' := mem_supp_map_of_permLabel_eq hu hB
  obtain ⟨x, hx⟩ := hL.nonempty _ hB'
  have hxS : x ∈ S := by
    rw [mem_map_equiv] at hx
    by_contra hxS
    have e : u.symm x = x := by rw [Equiv.symm_apply_eq]; exact (huS x hxS).symm
    rw [e] at hx
    exact hxS (hBS hx)
  by_cases hxJ : x ∈ J
  · exact Or.inl (hL.eq_of_mem hB' hJ hx hxJ)
  · exact Or.inr (hL.eq_of_mem hB' hJc hx (mem_sdiff.2 ⟨hxS, hxJ⟩))

theorem labelCocycle_apply_eq_zero_of_two_ne_zero_on {S : Finset (Fin d)}
    {tab : Fin d → Fin d → Labelling Λ d → K}
    (h1 : ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, ∀ L, tab i j L + tab j l L = tab i l L)
    (h2 : ∀ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) → ∀ i ∈ S, ∀ j ∈ S, ∀ L,
      tab (g i) (g j) (L.permLabel g) = tab i j L)
    (hSne : S.Nonempty) {L : Labelling Λ d} (hL : IsPartition univ L.supp)
    (hno : ∀ B ∈ L.supp, ¬S ⊆ B) (hK : (2 : K) ≠ 0) {u : Equiv.Perm (Fin d)}
    (huS : ∀ x, x ∉ S → u x = x) (hu : L.permLabel u = L) {j : Fin d} (hj : j ∈ S) :
    tab (u j) j L = 0 := by
  by_cases hne : IsBalancedLabellingOn S L
  swap
  · exact labelCocycle_apply_eq_zero_of_factors_on h1 h2
      (exists_fixing_factors_on hSne hL hno hne huS hu) hj
  obtain ⟨J, hJS, hJ, hJc, -, -⟩ := hne
  have hJne : (J ∩ S).Nonempty := by
    obtain ⟨x, hx⟩ := hL.nonempty J hJ
    exact ⟨x, mem_inter.2 ⟨hx, hJS hx⟩⟩
  have hSJ : ¬S ⊆ J := hno J hJ
  rcases map_eq_or_of_balanced hL hJ hJc huS hu hJ hJS with hJu | hJu
  · exact labelCocycle_apply_eq_zero_of_factors_on h1 h2
      (exists_fixing_factors_on_of_map_eq hL huS hu hJ hJu hJne hSJ) hj
  have hcu : (S \ J).map u.toEmbedding = J := by
    rcases map_eq_or_of_balanced hL hJ hJc huS hu hJc sdiff_subset with h | h
    · exact h
    · exfalso
      have e : J = S \ J := Finset.map_injective _ (hJu.trans h.symm)
      obtain ⟨x, hx⟩ := hL.nonempty J hJ
      have hx' := hx
      rw [e] at hx'
      exact (mem_sdiff.1 hx').2 hx
  have huu : L.permLabel (u * u) = L := permLabel_mul_of_eq hu hu
  have hJuu : J.map (u * u).toEmbedding = J := by
    rw [← map_map_perm, hJu, hcu]
  have huuS : ∀ x, x ∉ S → (u * u) x = x := fix_mul huS huS
  have huj : u j ∈ S := perm_mem_of_fix huS hj
  have e1 := labelCocycle_apply_eq_zero_of_factors_on h1 h2
    (exists_fixing_factors_on_of_map_eq hL huuS huu hJ hJuu hJne hSJ) hj
  have e2 := h2 u huS (u j) huj j hj L
  rw [hu] at e2
  have e3 := h1 (u (u j)) (perm_mem_of_fix huS huj) (u j) huj j hj L
  rw [Equiv.Perm.mul_apply] at e1
  rw [e1, e2] at e3
  have e4 : (2 : K) * tab (u j) j L = 0 := by linear_combination e3
  exact (mul_eq_zero.1 e4).resolve_left hK

end B0117
