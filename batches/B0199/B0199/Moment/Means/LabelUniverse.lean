module

public import B0199.Moment.Means.LocalCount
public import B0199.Moment.Means.ExpansionSum
public import B0199.Moment.Means.BadMultiplicity
public import B0199.Moment.Means.ExtendedModule

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube NumberField Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

open scoped Classical in
def oldPlaces (D : Datum) : Finset (Place D.F) :=
  (enlargedSet D).image Sum.inl ∪ Finset.univ.image Sum.inr

theorem mem_oldPlaces {v : Place D.F} : v ∈ oldPlaces D ↔ IsOld (enlargedSet D) v := by
  rcases v with q | w <;> simp [oldPlaces, IsOld]

def tableTwist (j : Triple D d m) (v : Place D.F) (g : decomposition D.L v) : ZMod D.p :=
  Multiplicative.toAdd (j.1.base.1 g.1) +
    ∑ s, j.1.γ s * (j.2.1 (.inr s) (.inr s)).scalar.localValue v 1 g

theorem tableTwist_eq (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    {j : Triple D d m} {t : ActiveTuple m D.F} (ht : j.1.table t = j.2.1)
    (hx : IsAllowedTuple t) {v : Place D.F}
    (hv : IsOld (enlargedSet D) v ∨ ∃ q ∈ j.1.inactive, v = .inl q) (g : decomposition D.L v) :
    Multiplicative.toAdd ((j.1.twistAt t).1 g.1) = tableTwist j v g := by
  rw [twistAt_spec hsec j.1 t hx, tableTwist, ← ht]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Shape.table, Shape.fixedPlaceTable, Shape.primeAt, sectionEntry, hv]

def oldLocal (j : Triple D d m) (v : Place D.F) :
    Set (decomposition D.L v → Residue D d.lattice (m - 1)) :=
  {z | (∃ χ : PChar D.p D.F D.L, ∀ g : decomposition D.L v,
      Multiplicative.toAdd (χ.1 g.1) = tableTwist j v g) ∧ IsLocallyConstant z ∧
    ∀ g h, z (g * h) = z g + (residueZ D d.lattice (m - 1) ^ (tableTwist j v g).val)
      (residueAct D d.lattice (m - 1) g.1 (z h))}

theorem oldLocal_encard (hLF : Arith.LocalCocycleFiniteness) (hlat : Main.LowLatticesSpec)
    (v : Place D.F) :
    ∃ N : ℕ, ∀ j : Triple D d m, (oldLocal j v).encard ≤ N := by
  obtain ⟨N, hN⟩ := local_cocycles_finite D d.lattice hLF ((hlat D).1 d.lattice d.1.1.2)
    (m - 1) v
  refine ⟨N, fun j => ?_⟩
  by_cases h : ∃ χ : PChar D.p D.F D.L, ∀ g : decomposition D.L v,
      Multiplicative.toAdd (χ.1 g.1) = tableTwist j v g
  · obtain ⟨χ, hχ⟩ := h
    refine le_trans (Set.encard_le_encard ?_) (hN (χ.1.comp (decomposition D.L v).subtype)
      (χ.2.comp_continuous continuous_subtype_val))
    rintro z ⟨-, hz1, hz2⟩
    refine ⟨hz1, fun g h => ?_⟩
    rw [hz2 g h, ← hχ g]
    rfl
  · have e : oldLocal j v = ∅ := by
      ext z
      simp only [oldLocal, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hz => h hz.1
    rw [e, Set.encard_empty]
    exact bot_le

def tableAct (j : Triple D d m) (v : Place D.F) (g : decomposition D.L v) :
    Module.End ℚ_[D.p] (SpaceP D.p D.n) :=
  D.Z ^ (tableTwist j v g).val * D.ρ g.1

theorem base_selTau_ne (htame : Local.TameGeneratorP) (hζ : Main.ZetaSpec)
    (hCF : Arith.CharacterFibres) (hES : Arith.EnlargedSetSpec) (χ : PChar D.p D.F D.L)
    {q : PrimeIdeal D.F} (hq : q ∈ supportSet D.p D.L (enlargedSet D) χ) :
    χ.1 (selTau D q) ≠ 1 := by
  obtain ⟨_, _, _, _, _, htau, _⟩ := hCF D.p D.F D.L (enlargedSet D) (hES D).2.1
  exact (htau (zetaL D) (selTau D) (hζ D)
    (fun q' hq' _ => (htame D q' (not_dvd_of_allowed hES hq')).1)).1 χ q hq

theorem realised_old (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    {j : Triple D d m} {t : ActiveTuple m D.F} (ht : BaseFixed j.1 j.2.1 j.2.2 t)
    {θ : Gal(D.L/D.F) → Residue D d.lattice (m - 1)}
    (hθ : θ ∈ representatives D d.lattice (m - 1) (j.1.twistAt t)) {v : Place D.F}
    (hv : IsOld (enlargedSet D) v) :
    (fun g : decomposition D.L v => θ g.1) ∈ oldLocal j v := by
  have hx := isAllowedTuple_of_admissible ht.1
  refine ⟨⟨j.1.twistAt t, fun g => tableTwist_eq hsec ht.2.2.1 hx (Or.inl hv) g⟩,
    hθ.1.comp_continuous continuous_subtype_val, fun g h => ?_⟩
  change θ (g.1 * h.1) = _
  rw [hθ.2.1, twistedAct_eq, tableTwist_eq hsec ht.2.2.1 hx (Or.inl hv) g]

theorem realised_inactive (htame : Local.TameGeneratorP) (hζ : Main.ZetaSpec)
    (hCF : Arith.CharacterFibres) (hES : Arith.EnlargedSetSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    {j : Triple D d m} {t : ActiveTuple m D.F} (ht : BaseFixed j.1 j.2.1 j.2.2 t)
    {θ : Gal(D.L/D.F) → Residue D d.lattice (m - 1)}
    (hθ : θ ∈ representatives D d.lattice (m - 1) (j.1.twistAt t)) {q : PrimeIdeal D.F}
    (hq : q ∈ j.1.inactive) :
    ∃ r : Residue D d.lattice (m - 1 + 1), (fun g : decomposition D.L (.inl q) => θ g.1) =
      coboundaryLabel D d.lattice (tableAct j (.inl q)) (m - 1) r := by
  have hadm := ht.1
  have hx := isAllowedTuple_of_admissible hadm
  have hqsupp : q ∈ supportSet D.p D.L (enlargedSet D) j.1.base := by
    rw [hadm.2.2.2]
    exact hq
  have hqS' : q ∉ enlargedSet D := hqsupp.1
  have hqS : q ∉ D.S := fun h => hqS' ((hES D).1 h)
  have hp := not_dvd_of_allowed hES hqS'
  have hτI : selTau D q ∈ inertiaAt D q := (htame D q hp).1.1
  have hτD : selTau D q ∈ decomposition D.L (.inl q) := Ideal.inertia_le_stabilizer _ hτI
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  have hρ : D.ρ (selTau D q) = 1 := D.unram q hqS (primeAbove D.L q) hP hl _ hτI
  have hqt : ∀ s, q ≠ t s := by
    intro s h
    have := hadm.2.2.1 (a₁ := .inl ⟨q, hq⟩) (a₂ := .inr s) h
    exact Sum.inl_ne_inr this
  have hne : Multiplicative.toAdd ((j.1.twistAt t).1 (selTau D q)) ≠ 0 := by
    rw [twistAt_inertia hsec j.1 t hx q hqS' hqt _ hτI]
    intro h
    exact base_selTau_ne htame hζ hCF hES j.1.base hqsupp (by simpa using h)
  obtain ⟨r, hr⟩ := localAllowed_coboundary D d.lattice hqS ⟨selTau D q, hτD⟩ hρ hne
    (hθ.2.2 (.inl q))
  refine ⟨r, hr.trans ?_⟩
  congr 1
  funext g
  rw [tableAct, twistP, tableTwist_eq hsec ht.2.2.1 hx (Or.inr ⟨q, hq, rfl⟩) g]

abbrev LabelDomain (j : Triple D d m) :=
  (↥j.1.separators → Residue D d.lattice (m - 1)) ×
  ((v : ↥(oldPlaces D)) → ↥(oldLocal j v.1)) ×
  (↥j.1.inactive → Residue D d.lattice (m - 1 + 1)) × (Position m → Residue D d.lattice (m - 1))

theorem inr_mem_oldPlaces (w : InfinitePlace D.F) : (Sum.inr w : Place D.F) ∈ oldPlaces D :=
  mem_oldPlaces.mpr trivial

open scoped Classical in
def assembleLabel (j : Triple D d m) (x : LabelDomain j) : j.1.StrictLabel (m - 1) :=
  (x.1, fun v => match v with
    | .inl q => fun g => if hv : (Sum.inl q : Place D.F) ∈ oldPlaces D then (x.2.1 ⟨_, hv⟩).1 g
        else if hq : q ∈ j.1.inactive then
          coboundaryLabel D d.lattice (tableAct j (.inl q)) (m - 1) (x.2.2.1 ⟨q, hq⟩) g
        else 0
    | .inr w => fun g => (x.2.1 ⟨_, inr_mem_oldPlaces w⟩).1 g, x.2.2.2)

theorem realised_mem_range (htame : Local.TameGeneratorP) (hζ : Main.ZetaSpec)
    (hCF : Arith.CharacterFibres) (hES : Arith.EnlargedSetSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    {j : Triple D d m} {t : ActiveTuple m D.F} (ht : BaseFixed j.1 j.2.1 j.2.2 t)
    {θ : Gal(D.L/D.F) → Residue D d.lattice (m - 1)}
    (hθ : θ ∈ representatives D d.lattice (m - 1) (j.1.twistAt t)) :
    j.1.strictLabel (m - 1) t θ ∈ Set.range (assembleLabel j) := by
  classical
  choose r hr using fun q : ↥j.1.inactive => realised_inactive htame hζ hCF hES hsec ht hθ q.2
  refine ⟨(fun g => θ g.1, fun v => ⟨fun g => θ g.1, realised_old hsec ht hθ
    (mem_oldPlaces.mp v.2)⟩, r, fun s => θ (selTau D (t s))), ?_⟩
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext v
  rcases v with q | w
  · funext g
    by_cases hv : (Sum.inl q : Place D.F) ∈ oldPlaces D
    · have hv' := mem_oldPlaces.mp hv
      simp [assembleLabel, Shape.strictLabel, hv, hv']
    · by_cases hq : q ∈ j.1.inactive
      · have e := congrFun (hr ⟨q, hq⟩) g
        simp only [assembleLabel, Shape.strictLabel, hv, hq, dite_false, dite_true]
        rw [← e]
        simp [hq]
      · have hn : ¬ (IsOld (enlargedSet D) (Sum.inl q : Place D.F) ∨
            ∃ q' ∈ j.1.inactive, (Sum.inl q : Place D.F) = .inl q') := by
          rintro (h | ⟨q', hq', e⟩)
          · exact hv (mem_oldPlaces.mpr h)
          · exact hq (Sum.inl_injective e ▸ hq')
        simp only [assembleLabel, Shape.strictLabel, hv, hq, hn, dite_false, ite_false]
  · funext g
    simp [assembleLabel, Shape.strictLabel, IsOld]

theorem card_arith {A B' O c s r P k Cs N : ℕ} (hc : 1 ≤ c) (hA : A ≤ c ^ k)
    (hB : B' ≤ c ^ (k + 1)) (hO : O ≤ N) (hs : s ≤ Cs * (1 + r)) :
    A ^ s * (O * (B' ^ r * A ^ P)) ≤ (c ^ (k * Cs + (k + 1) + k * P) * (N + 1)) ^ (1 + r) := by
  have h1 : A ^ s ≤ c ^ (k * Cs * (1 + r)) := by
    refine (Nat.pow_le_pow_left hA s).trans ?_
    rw [← pow_mul, mul_assoc]
    exact Nat.pow_le_pow_right hc (Nat.mul_le_mul_left k hs)
  have h2 : B' ^ r ≤ c ^ ((k + 1) * (1 + r)) := by
    refine (Nat.pow_le_pow_left hB r).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hc (Nat.mul_le_mul_left _ (by omega))
  have h3 : A ^ P ≤ c ^ (k * P * (1 + r)) := by
    refine (Nat.pow_le_pow_left hA P).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hc (Nat.le_mul_of_pos_right _ (by omega))
  have h4 : O ≤ (N + 1) ^ (1 + r) :=
    hO.trans ((Nat.le_succ N).trans (Nat.le_self_pow (by omega) _))
  calc A ^ s * (O * (B' ^ r * A ^ P))
      ≤ c ^ (k * Cs * (1 + r)) * ((N + 1) ^ (1 + r) *
          (c ^ ((k + 1) * (1 + r)) * c ^ (k * P * (1 + r)))) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul h4 (Nat.mul_le_mul h2 h3))
    _ = (c ^ (k * Cs + (k + 1) + k * P) * (N + 1)) ^ (1 + r) := by
        rw [mul_pow, ← pow_mul]
        ring

theorem label_universe (hlat : Main.LowLatticesSpec) (hLF : Arith.LocalCocycleFiniteness)
    (hSS : SeparatingSetSpec) (htame : Local.TameGeneratorP) (hζ : Main.ZetaSpec)
    (hCF : Arith.CharacterFibres) (hES : Arith.EnlargedSetSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (d : LowDatum D) (m : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ j : Triple D d m, ∃ T : Finset (j.1.StrictLabel (m - 1)),
      T.card ≤ B ^ (1 + j.1.inactive.card) ∧
      ∀ t, BaseFixed j.1 j.2.1 j.2.2 t → ∀ ℓ', LiftRealised j.1 j.2.2 t ℓ' → ℓ' ∈ T := by
  have hT := (hlat D).1 d.lattice d.1.1.2
  have hR1 := residue_finite D d.lattice hT
  have hc : 1 ≤ Nat.card (Residue D d.lattice 1) := Nat.card_pos
  obtain ⟨Cs, hCs⟩ := hSS D d
  choose Nf hNf using fun v => oldLocal_encard (d := d) (m := m) hLF hlat v
  refine ⟨Nat.card (Residue D d.lattice 1) ^ ((m - 1) * Cs + (m - 1 + 1) +
    (m - 1) * Fintype.card (Position m)) * (∏ v ∈ oldPlaces D, Nf v + 1),
    Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by omega)) (by omega)), fun j => ?_⟩
  have hfinR := residue_finite_of D d.lattice hT
  have hfinO : ∀ v : ↥(oldPlaces D), Finite ↥(oldLocal j v.1) := fun v =>
    (Set.finite_of_encard_le_coe (hNf v.1 j)).to_subtype
  have hfin : (Set.range (assembleLabel j)).Finite := Set.finite_range _
  refine ⟨hfin.toFinset, ?_, fun t ht ℓ' ⟨θ, hθ, hℓ, _⟩ => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]
    refine (Finite.card_range_le _).trans ?_
    have hO : ∏ v : ↥(oldPlaces D), Nat.card ↥(oldLocal j v.1) ≤ ∏ v ∈ oldPlaces D, Nf v := by
      rw [← Finset.prod_coe_sort (oldPlaces D) Nf]
      refine Finset.prod_le_prod fun v _ => ?_
      rw [Nat.card_coe_set_eq]
      exact (Set.encard_le_coe_iff_finite_ncard_le.mp (hNf v.1 j)).2
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_pi, Nat.card_eq_fintype_card,
      Fintype.card_coe]
    exact card_arith hc (card_residue_le D d.lattice hT (m - 1))
      (card_residue_le D d.lattice hT (m - 1 + 1)) hO ((hCs j.1.inactive).2)
  · rw [Set.Finite.mem_toFinset, ← hℓ]
    exact realised_mem_range htame hζ hCF hES hsec ht hθ

end B0199.Moment.Means
