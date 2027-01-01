module

public import B0199.Moment.Means.GridFacts
public import B0199.Moment.Means.BadMultiplicity
public import B0199.Moment.Means.BoxAssembly

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {x : List α} {l : List β}
    (h : List.Forall₂ R x l) {k : ℕ} {a : α} (hk : x[k]? = some a) :
    ∃ b, l[k]? = some b ∧ R a b := by
  induction h generalizing k with
  | nil => simp at hk
  | @cons a' b l₁ l₂ hab _ ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact ⟨b, by simp, hab⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk ⊢
      exact ih hk

theorem pairwise_of_forall₂ {α β : Type} {R : α → β → Prop} {f : α → ℤ} {g : β → ℤ}
    {x : List α} {l : List β} (h : List.Forall₂ R x l) (hfg : ∀ a b, R a b → f a = g b)
    (hl : l.Pairwise fun u v => g u < g v) : x.Pairwise fun u v => f u < f v := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a b l₁ l₂ hab ht ih =>
    rw [List.pairwise_cons] at hl ⊢
    refine ⟨fun a' ha' => ?_, ih hl.2⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ha'
    obtain ⟨b', hb', hab'⟩ := forall₂_getElem? ht hk
    rw [hfg a b hab, hfg a' b' hab']
    exact hl.1 b' (List.mem_of_getElem? hb')

theorem getElem?_inj_of_nodup {α : Type} {l : List α} (hl : l.Nodup) {i j : ℕ} {a : α}
    (hi : l[i]? = some a) (hj : l[j]? = some a) : i = j := by
  rw [List.getElem?_eq_some_iff] at hi hj
  obtain ⟨hi', rfl⟩ := hi
  obtain ⟨hj', hj''⟩ := hj
  exact (List.Nodup.getElem_inj_iff hl).1 hj''.symm

theorem card_points_axisList : (n : ℕ) → (ax : Fin n → Axis) →
    Fintype.card (Points (axisList n ax)) = ∏ i, Fintype.card (ax i).carrier
  | 0, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact Fintype.card_unit
  | n + 1, ax => by
    rw [Fin.prod_univ_succ, ← card_points_axisList n (fun i => ax i.succ)]
    exact Fintype.card_prod (ax 0).carrier (Points (axisList n fun i => ax i.succ))

theorem card_paddedAxis (H : ℝ) (k : ℤ) :
    Fintype.card (paddedAxis D H k).carrier = paddedLength D H k :=
  Fintype.card_fin _

theorem paddedCard_eq (fr : Shape D d m) :
    paddedCard fr = ∏ s, (paddedLength D fr.H (fr.record s).1 : ℝ) := by
  unfold paddedCard Shape.prefixAxes Shape.axisA Shape.axisB
  rw [card_points_axisList, Fintype.prod_sum_type, Fin.prod_univ_two]
  simp only [card_paddedAxis, Shape.record]
  push_cast
  simp [mul_assoc]

theorem shape_eq_of_fields {fr fr' : Shape D d m} (hH : fr.H = fr'.H) (hR : fr.R = fr'.R)
    (hrec : ∀ s, fr.record s = fr'.record s) (hin : fr.inactive = fr'.inactive)
    (hbase : fr.base = fr'.base) : fr = fr' := by
  have hA : fr.recordA = fr'.recordA := hrec (posA m)
  have hB : fr.recordB = fr'.recordB := by
    have := hrec (posB m)
    simpa [Shape.record, posB] using this
  have hP : fr.prefixRecords = fr'.prefixRecords := funext fun i => hrec (.inl i)
  cases fr
  cases fr'
  simp only at hH hR hA hB hP hin hbase
  subst hH hR hA hB hP hin hbase
  rfl

theorem tuple_not_mem_base {fr : Shape D d m} {t : ActiveTuple m D.F} (ha : fr.IsAdmissible t)
    (s : Position m) : t s ∉ supportSet D.p D.L (enlargedSet D) fr.base := by
  intro hs
  rw [ha.2.2.2] at hs
  exact Sum.inl_ne_inr (ha.2.2.1 (a₁ := .inl ⟨t s, hs⟩) (a₂ := .inr s) rfl)

theorem tuple_injective {fr : Shape D d m} {t : ActiveTuple m D.F} (ha : fr.IsAdmissible t) :
    Function.Injective t := fun _ _ e => Sum.inr_injective (ha.2.2.1 e)

def IsShapeGrid (H : ℝ) (fr : Shape D d m) (t : ActiveTuple m D.F) (σ : GridShape D m)
    (x : List (PrimeIdeal D.F)) (ι : Position m → ℕ) : Prop :=
  GridRegular D m H σ ∧ x ∈ gridTuples D m H σ ∧ fr.twistAt t ∈ gridFibre D m σ x ∧
    ∀ s, x[ι s]? = some (t s)

theorem gridZ_lt_of_candP {H : ℝ} {e : GridRecord D m} {q : PrimeIdeal D.F}
    (h : q ∈ candP D m H e) : gridZ H < primeNorm q := by
  obtain ⟨-, -, hZ, -, -⟩ := h
  exact hZ

theorem not_mem_of_candP {H : ℝ} {e : GridRecord D m} {q : PrimeIdeal D.F}
    (h : q ∈ candP D m H e) : q ∉ enlargedSet D := by
  obtain ⟨hS, -, -, -, -⟩ := h
  exact hS

theorem cellOf_of_candP {H : ℝ} {e : GridRecord D m} {q : PrimeIdeal D.F}
    (h : q ∈ candP D m H e) : cellOf H q = e.1 := by
  obtain ⟨-, -, -, hc, -⟩ := h
  exact hc

theorem exists_shapeGrid {C : ℝ} {E : ℕ} {H : ℝ} (hG : GridFacts D m C E H)
    (htame : Local.TameGeneratorP) (hES : Arith.EnlargedSetSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    {fr : Shape D d m} {t : ActiveTuple m D.F} (ha : fr.IsAdmissible t) (hH : fr.H = H)
    (hs : fr.twistAt t ∈ charSample D.p D.L (enlargedSet D) H)
    (hr : Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m) (regConstK D m).1
      (regConstK D m).2 H (fr.twistAt t)) :
    ∃ σ x ι, IsShapeGrid H fr t σ x ι := by
  obtain ⟨σ, hσ, x, hx, hχ⟩ := exists_gridShape hG hs hr
  have hι : ∀ s, ∃ k : ℕ, x[k]? = some (t s) := by
    intro s
    have hmem := mem_support_of_admissible htame hES hsec ha s
    rw [hχ.2.1] at hmem
    rcases hmem with h | h
    · exfalso
      have h1 := (hx.1.2.2 (t s) h).2.2
      have h2 := gridZ_lt_of_candP (ha.1 s)
      rw [hH] at h2
      linarith
    · exact List.mem_iff_getElem?.1 h
  choose ι hι using hι
  exact ⟨σ, x, ι, hσ, hx, hχ, hι⟩

theorem nodup_of_gridTuples {H : ℝ} {σ : GridShape D m} {x : List (PrimeIdeal D.F)}
    (hx : x ∈ gridTuples D m H σ) : x.Nodup := by
  have hp := pairwise_of_forall₂ (f := cellOf H) (g := fun e => e.1) hx.2
    (fun q e h => cellOf_of_candP h) hx.1.1
  exact hp.imp fun h e => by subst e; exact lt_irrefl _ h

def dfltRecord (D : Datum) (m : ℕ) : GridRecord D m := (0, fun _ => false, 0)

def recordOf (σ : GridShape D m) (ι : Position m → ℕ) (s : Position m) : GridRecord D m :=
  (σ.2[ι s]?).getD (dfltRecord D m)

theorem record_eq_recordOf (htame : Local.TameGeneratorP) (hES : Arith.EnlargedSetSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d)) {H : ℝ}
    {fr : Shape D d m} {t : ActiveTuple m D.F} {σ : GridShape D m} {x : List (PrimeIdeal D.F)}
    {ι : Position m → ℕ} (hH : fr.H = H) (ha : fr.IsAdmissible t)
    (hd : IsShapeGrid H fr t σ x ι) (s : Position m) :
    σ.2[ι s]? = some (fr.record s) := by
  obtain ⟨-, hx, hχ, hι⟩ := hd
  obtain ⟨e, he, hce⟩ := forall₂_getElem? hx.2 (hι s)
  obtain ⟨e', he', hγ⟩ := forall₂_getElem? hχ.2.2.2 (hι s)
  rw [he] at he'
  cases he'
  rw [he]
  congr 1
  refine record_eq_of_cand hce (hH ▸ ha.1 s) ?_
  exact hγ.symm.trans (twistAt_selTau htame hES hsec fr t (isAllowedTuple_of_admissible ha)
    (tuple_injective ha) s (tuple_not_mem_base ha s))

open scoped Classical in
def activeOff (σ : GridShape D m) (ι : Position m → ℕ) (x : List (PrimeIdeal D.F)) :
    Fin σ.2.length → Option (PrimeIdeal D.F) :=
  fun k => if (k : ℕ) ∈ Set.range ι then none else x[(k : ℕ)]?

open scoped Classical in
def inactiveOf (σ : GridShape D m) (y : Fin σ.2.length → Option (PrimeIdeal D.F)) :
    Finset (PrimeIdeal D.F) :=
  σ.1.support ∪ (Finset.univ.image y).eraseNone

open scoped Classical in
def coordOf (σ : GridShape D m) (y : Fin σ.2.length → Option (PrimeIdeal D.F))
    (q : PrimeIdeal D.F) : ZMod D.p :=
  if h : ∃ k, y k = some q then ((σ.2[(h.choose : ℕ)]?).getD (dfltRecord D m)).2.2 else σ.1 q

theorem activeOff_eq_some {σ : GridShape D m} {ι : Position m → ℕ} {x : List (PrimeIdeal D.F)}
    {k : Fin σ.2.length} {q : PrimeIdeal D.F} (h : activeOff σ ι x k = some q) :
    (k : ℕ) ∉ Set.range ι ∧ x[(k : ℕ)]? = some q := by
  unfold activeOff at h
  split_ifs at h with hk
  exact ⟨hk, h⟩

theorem inactive_eq_inactiveOf (htame : Local.TameGeneratorP) (hES : Arith.EnlargedSetSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d)) {H : ℝ}
    {fr : Shape D d m} {t : ActiveTuple m D.F} {σ : GridShape D m} {x : List (PrimeIdeal D.F)}
    {ι : Position m → ℕ} (hH : fr.H = H) (ha : fr.IsAdmissible t)
    (hd : IsShapeGrid H fr t σ x ι) : fr.inactive = inactiveOf σ (activeOff σ ι x) := by
  classical
  obtain ⟨-, hx, hχ, hι⟩ := hd
  have hsupp := supportSet_twistAt htame hES hsec fr t (isAllowedTuple_of_admissible ha)
    (tuple_injective ha) ha.2.1 (tuple_not_mem_base ha)
  have hsupp' := hχ.2.1
  have hlen : x.length = σ.2.length := hx.2.length_eq
  have hnd := nodup_of_gridTuples hx
  have hsmall : ∀ q ∈ σ.1.support, ∀ s, q ≠ t s := by
    intro q hq s e
    have h1 := (hx.1.2.2 q hq).2.2
    have h2 := gridZ_lt_of_candP (ha.1 s)
    rw [hH, ← e] at h2
    linarith
  ext q
  have hbase : q ∈ fr.inactive ↔ q ∈ supportSet D.p D.L (enlargedSet D) fr.base := by
    rw [ha.2.2.2]
    rfl
  rw [hbase, inactiveOf, Finset.mem_union, Finset.mem_eraseNone, Finset.mem_image]
  constructor
  · intro hq
    have hq' : q ∈ supportSet D.p D.L (enlargedSet D) (fr.twistAt t) := by
      rw [hsupp]
      exact Or.inl hq
    rw [hsupp'] at hq'
    rcases hq' with h | h
    · exact Or.inl h
    · right
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 h
      have hklt : k < σ.2.length := by
        rw [← hlen]
        exact (List.getElem?_eq_some_iff.1 hk).1
      refine ⟨⟨k, hklt⟩, Finset.mem_univ _, ?_⟩
      have hkr : k ∉ Set.range ι := by
        rintro ⟨s, rfl⟩
        rw [hι s] at hk
        cases hk
        exact tuple_not_mem_base ha s hq
      simp [activeOff, hkr, hk]
  · rintro (h | ⟨k, -, hk⟩)
    · have hq' : q ∈ supportSet D.p D.L (enlargedSet D) (fr.twistAt t) := by
        rw [hsupp']
        exact Or.inl h
      rw [hsupp] at hq'
      rcases hq' with h' | ⟨s, rfl⟩
      · exact h'
      · exact absurd rfl (hsmall _ h s)
    · obtain ⟨hkr, hk'⟩ := activeOff_eq_some hk
      have hq' : q ∈ supportSet D.p D.L (enlargedSet D) (fr.twistAt t) := by
        rw [hsupp']
        exact Or.inr (List.mem_of_getElem? hk')
      rw [hsupp] at hq'
      rcases hq' with h' | ⟨s, rfl⟩
      · exact h'
      · exact absurd ⟨s, getElem?_inj_of_nodup hnd (hι s) hk'⟩ hkr

theorem base_coord (htame : Local.TameGeneratorP) (hES : Arith.EnlargedSetSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d)) {H : ℝ}
    {fr : Shape D d m} {t : ActiveTuple m D.F} {σ : GridShape D m} {x : List (PrimeIdeal D.F)}
    {ι : Position m → ℕ} (hH : fr.H = H) (ha : fr.IsAdmissible t)
    (hd : IsShapeGrid H fr t σ x ι) (q : PrimeIdeal D.F) (hq : q ∈ fr.inactive) :
    Multiplicative.toAdd (fr.base.1 (selTau D q)) = coordOf σ (activeOff σ ι x) q := by
  classical
  have hin := inactive_eq_inactiveOf htame hES hsec hH ha hd
  obtain ⟨-, hx, hχ, -⟩ := hd
  have hqb : q ∈ supportSet D.p D.L (enlargedSet D) fr.base := by
    rw [ha.2.2.2]
    exact hq
  have hqS : q ∉ enlargedSet D := hqb.1
  have hqt : ∀ s, q ≠ t s := fun s e => tuple_not_mem_base ha s (e ▸ hqb)
  have hτ : selTau D q ∈ inertiaAt D q :=
    (htame D q (fun h => hqS ((hES D).2.1 q h))).1.1
  have heq := twistAt_inertia hsec fr t (isAllowedTuple_of_admissible ha) q hqS hqt
    (selTau D q) hτ
  rw [← heq]
  unfold coordOf
  split_ifs with h
  · obtain ⟨-, hk⟩ := activeOff_eq_some h.choose_spec
    obtain ⟨e, he, hγ⟩ := forall₂_getElem? hχ.2.2.2 hk
    rw [he, Option.getD_some]
    exact hγ
  · rw [hin, inactiveOf, Finset.mem_union, Finset.mem_eraseNone, Finset.mem_image] at hq
    rcases hq with hq | ⟨k, -, hk⟩
    · exact hχ.2.2.1 q hq
    · exact absurd ⟨k, hk⟩ h

def cellPrimes (D : Datum) (H : ℝ) (c : ℤ) : Finset (PrimeIdeal D.F) := by
  classical
  exact (primes_le_finite (D := D) (cellTop H c) (cellTop_nonneg H c)).toFinset.filter
    fun q => q ∉ enlargedSet D ∧ gridZ H < primeNorm q ∧ cellOf H q = c

open scoped Classical in
def activeChoices (H : ℝ) (σ : GridShape D m) (ι : Position m → ℕ) (k : Fin σ.2.length) :
    Finset (Option (PrimeIdeal D.F)) :=
  if (k : ℕ) ∈ Set.range ι then {none} else (cellPrimes D H (σ.2.get k).1).image some

theorem activeOff_mem {H : ℝ} {fr : Shape D d m} {t : ActiveTuple m D.F} {σ : GridShape D m}
    {x : List (PrimeIdeal D.F)} {ι : Position m → ℕ} (hd : IsShapeGrid H fr t σ x ι) :
    activeOff σ ι x ∈ Fintype.piFinset (activeChoices H σ ι) := by
  classical
  obtain ⟨-, hx, -, -⟩ := hd
  have hlen : x.length = σ.2.length := hx.2.length_eq
  rw [Fintype.mem_piFinset]
  intro k
  unfold activeOff activeChoices
  split_ifs with hk
  · exact Finset.mem_singleton_self _
  · have hkx : (k : ℕ) < x.length := lt_of_lt_of_eq k.2 hlen.symm
    rw [List.getElem?_eq_getElem hkx]
    refine Finset.mem_image_of_mem _ ?_
    obtain ⟨e, he, hce⟩ := forall₂_getElem? hx.2 (List.getElem?_eq_getElem hkx)
    have hek : σ.2.get k = e := by
      rw [List.get_eq_getElem]
      exact Option.some_injective _ ((List.getElem?_eq_getElem k.2).symm.trans he)
    rw [hek]
    unfold cellPrimes
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨candP_subset H e hce, not_mem_of_candP hce, gridZ_lt_of_candP hce,
      cellOf_of_candP hce⟩

theorem gridSize_pos (D : Datum) (H : ℝ) (c : ℤ) : 1 ≤ gridSize D H c := by
  unfold gridSize
  have hf : (0 : ℝ) < Module.finrank ℚ D.F := by
    exact_mod_cast Module.finrank_pos
  rw [Int.one_le_ceil_iff]
  have : (0 : ℝ) < (1 + Real.exp (-gridB H ^ 2)) ^ (c + 1) := zpow_pos (by positivity) _
  exact mul_pos (mul_pos (mul_pos two_pos hf) (Real.exp_pos _)) this

theorem paddedLength_eq (D : Datum) (H : ℝ) (c : ℤ) :
    (paddedLength D H c : ℝ) = (gridSize D H c : ℝ) := by
  have h1 := gridSize_pos D H c
  have h2 : paddedLength D H c = max 1 (gridSize D H c).toNat := rfl
  have h3 : 1 ≤ (gridSize D H c).toNat := by omega
  rw [h2, max_eq_right h3]
  exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ gridSize D H c)

theorem card_activeChoices_le {C : ℝ} {E : ℕ} {H : ℝ} (hG : GridFacts D m C E H)
    (σ : GridShape D m) (ι : Position m → ℕ) (k : Fin σ.2.length) :
    ((activeChoices H σ ι k).card : ℝ) ≤
      if (k : ℕ) ∈ Set.range ι then 1 else (gridSize D H (σ.2.get k).1 : ℝ) := by
  classical
  unfold activeChoices
  split_ifs with hk
  · simp
  · set c := (σ.2.get k).1
    have hsub : (↑(cellPrimes D H c) : Set (PrimeIdeal D.F)) ⊆
        {q | q ∉ enlargedSet D ∧ gridZ H < primeNorm q ∧ cellOf H q = c} := by
      intro q hq
      unfold cellPrimes at hq
      rw [Finset.coe_filter] at hq
      exact hq.2
    have hfin : {q : PrimeIdeal D.F | q ∉ enlargedSet D ∧ gridZ H < primeNorm q ∧
        cellOf H q = c}.Finite := by
      refine (primes_le_finite (D := D) (cellTop H c) (cellTop_nonneg H c)).subset ?_
      rintro q ⟨-, hZ, hc⟩
      exact (norm_lt_of_cell (Real.exp_pos _)
        (by linarith [Real.exp_pos (-Real.log (Real.log H) ^ 2)]) hZ hc).le
    have h1 := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset] at h1
    have h2 := hG.2.2.2.2.1 c
    have h3 : ((cellPrimes D H c).card : ℤ) ≤ gridSize D H c := (Nat.cast_le.2 h1).trans h2
    calc (((cellPrimes D H c).image some).card : ℝ) ≤ (cellPrimes D H c).card := by
          exact_mod_cast Finset.card_image_le
      _ ≤ (gridSize D H c : ℝ) := by exact_mod_cast h3

end B0199.Moment.Means
