module

public import B0198.RamifiedCharacters.Core.OffMatchingOn

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

theorem isFirstPair_unique_on {β : Type} {R : Set β} {key : β → ℝ} (hkey : Set.InjOn key R)
    {Bad : β → β → Prop} (hR : ∀ i j, Bad i j → i ∈ R ∧ j ∈ R) {i j i' j' : β}
    (h : IsFirstPair key Bad i j) (h' : IsFirstPair key Bad i' j') : i = i' ∧ j = j' := by
  have e := le_antisymm (h.2.2 i' j' h'.1 h'.2.1) (h'.2.2 i j h.1 h.2.1)
  have e' : (key i, key j) = (key i', key j') := toLex.injective e
  exact ⟨hkey (hR _ _ h.2.1).1 (hR _ _ h'.2.1).1 (Prod.mk.inj e').1,
    hkey (hR _ _ h.2.1).2 (hR _ _ h'.2.1).2 (Prod.mk.inj e').2⟩

theorem exists_isFirstPair_on {β : Type} (P : Finset β) {R : Set β} {key : β → ℝ}
    (hkey : Set.InjOn key R) {Bad : β → β → Prop} (hP : ∀ i j, Bad i j → i ∈ P ∧ j ∈ P)
    (hR : ∀ i j, Bad i j → i ∈ R ∧ j ∈ R) (hsymm : ∀ i j, Bad i j → Bad j i) {i₀ j₀ : β}
    (h₀ : Bad i₀ j₀) (hne : i₀ ≠ j₀) : ∃ i j, IsFirstPair key Bad i j := by
  classical
  set s := (P ×ˢ P).filter fun x => key x.1 < key x.2 ∧ Bad x.1 x.2
  have hs : s.Nonempty := by
    have hk : key i₀ ≠ key j₀ := fun e => hne (hkey (hR _ _ h₀).1 (hR _ _ h₀).2 e)
    rcases lt_or_gt_of_ne hk with h | h
    · exact ⟨(i₀, j₀), Finset.mem_filter.2 ⟨Finset.mem_product.2 (hP _ _ h₀), h, h₀⟩⟩
    · exact ⟨(j₀, i₀), Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨(hP _ _ h₀).2, (hP _ _ h₀).1⟩, h, hsymm _ _ h₀⟩⟩
  obtain ⟨x, hx, hmin⟩ := s.exists_min_image (fun x => toLex (key x.1, key x.2)) hs
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hx
  exact ⟨x.1, x.2, h1, h2, fun i' j' h1' h2' => hmin (i', j') (Finset.mem_filter.2
    ⟨Finset.mem_product.2 (hP _ _ h2'), h1', h2'⟩)⟩

theorem sum_eq_sum_firstPairs_on {β α : Type} [DecidableEq β] (P : Finset β) {R : Set β}
    {key : β → ℝ} (hkey : Set.InjOn key R) (Bad : α → β → β → Prop)
    [∀ x i j, Decidable (IsFirstPair key (Bad x) i j)] [∀ x, Decidable (∃ i j, Bad x i j)]
    (hP : ∀ x i j, Bad x i j → i ∈ P ∧ j ∈ P) (hR : ∀ x i j, Bad x i j → i ∈ R ∧ j ∈ R)
    (hsymm : ∀ x i j, Bad x i j → Bad x j i) (hirr : ∀ x i, ¬ Bad x i i) (s : Finset α)
    (f : α → ℝ) :
    ∑ x ∈ s with ∃ i j, Bad x i j, f x =
      ∑ i ∈ P, ∑ j ∈ P.erase i, ∑ x ∈ s with IsFirstPair key (Bad x) i j, f x := by
  have hcount : ∀ x ∈ s,
      (∑ i ∈ P, ∑ j ∈ P.erase i, if IsFirstPair key (Bad x) i j then f x else 0) =
        if ∃ i j, Bad x i j then f x else 0 := by
    intro x _
    by_cases hx : ∃ i j, Bad x i j
    · rw [ite_eq_left hx]
      obtain ⟨i₀, j₀, h₀⟩ := hx
      have hne : i₀ ≠ j₀ := fun e => hirr x i₀ (e ▸ h₀)
      obtain ⟨i, j, hij⟩ := exists_isFirstPair_on P hkey (hP x) (hR x) (hsymm x) h₀ hne
      have hi : i ∈ P := (hP x _ _ hij.2.1).1
      have hji : j ≠ i := by
        intro e
        rw [e] at hij
        exact lt_irrefl _ hij.1
      have hj : j ∈ P.erase i := Finset.mem_erase.2 ⟨hji, (hP x _ _ hij.2.1).2⟩
      refine (Finset.sum_eq_single_of_mem i hi ?_).trans ?_
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ => ?_
        rw [ite_eq_right fun h => hi' (isFirstPair_unique_on hkey (hR x) h hij).1]
      · refine (Finset.sum_eq_single_of_mem j hj ?_).trans ?_
        · intro j' _ hj'
          rw [ite_eq_right fun h => hj' (isFirstPair_unique_on hkey (hR x) h hij).2]
        · exact ite_eq_left hij
    · rw [ite_eq_right hx]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [ite_eq_right fun h => hx ⟨i, j, h.2.1⟩]
  rw [Finset.sum_filter]
  calc ∑ x ∈ s, (if ∃ i j, Bad x i j then f x else 0)
      = ∑ x ∈ s, ∑ i ∈ P, ∑ j ∈ P.erase i,
          (if IsFirstPair key (Bad x) i j then f x else 0) :=
        Finset.sum_congr rfl fun x hx => (hcount x hx).symm
    _ = ∑ i ∈ P, ∑ x ∈ s, ∑ j ∈ P.erase i,
          (if IsFirstPair key (Bad x) i j then f x else 0) :=
        Finset.sum_comm
    _ = ∑ i ∈ P, ∑ j ∈ P.erase i, ∑ x ∈ s,
          (if IsFirstPair key (Bad x) i j then f x else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_filter]

variable {D : Datum}

open scoped Classical in
def zeroExtendedDualTuples (d : LowDatum D) (P : Finset (PrimeIdeal D.F))
    (Q : Set (PrimeIdeal D.F)) : Finset (P → (Residue D d.lattice 1 →+ ZMod 2)) :=
  Fintype.piFinset fun x : P => Finset.univ.filter fun l : Residue D d.lattice 1 →+ ZMod 2 =>
    if x.1 ∈ Q then ∀ h ∈ frobeniusImage d x.1, l h = 0 else l = 0

def OffendingOn (d : LowDatum D) (X : ℕ) (P : Finset (PrimeIdeal D.F))
    (Q : Set (PrimeIdeal D.F)) (Dstar : ℝ) (m : P → Residue D d.lattice 1 × ZMod 2)
    (l : P → (Residue D d.lattice 1 →+ ZMod 2)) (p q : PrimeIdeal D.F) : Prop :=
  ∃ (hp : p ∈ P) (hq : q ∈ P), p ∈ Q ∧ q ∈ Q ∧ IsFar X Dstar p q ∧ ∃ σ : Gal(D.L/D.F),
    dualLift d (m ⟨q, hq⟩).1 (l ⟨q, hq⟩) (extendedAction d σ (m ⟨p, hp⟩)) +
      dualLift d (m ⟨p, hp⟩).1 (l ⟨p, hp⟩) (extendedAction d σ⁻¹ (m ⟨q, hq⟩)) ≠ 0

open scoped Classical in
def firstPairTerm (d : LowDatum D) (X : ℕ) (P : Finset (PrimeIdeal D.F))
    (Q : Set (PrimeIdeal D.F)) (Dstar : ℝ) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (p q : PrimeIdeal D.F) : ℝ :=
  ∑ m ∈ (Set.toFinite (fullLabelsOn d P Q zS)).toFinset,
    ∑ l ∈ (zeroExtendedDualTuples d P Q).filter
        (fun l => IsFirstPair (cellLogLog X) (OffendingOn d X P Q Dstar m l) p q),
      if ∑ x, l x (secondValueOn d zS x m) = 0 then (1 : ℝ) else -1

theorem offendingOn_symm {d : LowDatum D} {X : ℕ} {P : Finset (PrimeIdeal D.F)}
    {Q : Set (PrimeIdeal D.F)} {Dstar : ℝ} {m : P → Residue D d.lattice 1 × ZMod 2}
    {l : P → (Residue D d.lattice 1 →+ ZMod 2)} {p q : PrimeIdeal D.F}
    (h : OffendingOn d X P Q Dstar m l p q) : OffendingOn d X P Q Dstar m l q p := by
  obtain ⟨hp, hq, hpQ, hqQ, hf, σ, hσ⟩ := h
  refine ⟨hq, hp, hqQ, hpQ, ?_, σ⁻¹, ?_⟩
  · unfold IsFar at hf ⊢
    rwa [abs_sub_comm]
  · rwa [inv_inv, add_comm]

theorem not_offendingOn_self {d : LowDatum D} {X : ℕ} {P : Finset (PrimeIdeal D.F)}
    {Q : Set (PrimeIdeal D.F)} {Dstar : ℝ} (hD : 0 < Dstar)
    (m : P → Residue D d.lattice 1 × ZMod 2) (l : P → (Residue D d.lattice 1 →+ ZMod 2))
    (p : PrimeIdeal D.F) : ¬ OffendingOn d X P Q Dstar m l p p := by
  rintro ⟨-, -, -, -, hf, -⟩
  unfold IsFar at hf
  rw [sub_self, abs_zero] at hf
  linarith

open scoped Classical in
def zeroExtend {P : Finset (PrimeIdeal D.F)} {Q : Set (PrimeIdeal D.F)} {V : Type} [Zero V]
    (l : LargePositionOn P Q → V) (x : P) : V :=
  if h : x.1 ∈ Q then l ⟨x, h⟩ else 0

theorem zeroExtend_of_mem {P : Finset (PrimeIdeal D.F)} {Q : Set (PrimeIdeal D.F)} {V : Type}
    [Zero V] (l : LargePositionOn P Q → V) (x : P) (h : x.1 ∈ Q) : zeroExtend l x = l ⟨x, h⟩ :=
  dite_eq_left h

theorem zeroExtend_of_not_mem {P : Finset (PrimeIdeal D.F)} {Q : Set (PrimeIdeal D.F)}
    {V : Type} [Zero V] (l : LargePositionOn P Q → V) (x : P) (h : x.1 ∉ Q) :
    zeroExtend l x = 0 :=
  dite_eq_right h

theorem zeroExtend_restrict {P : Finset (PrimeIdeal D.F)} {Q : Set (PrimeIdeal D.F)} {V : Type}
    [Zero V] (l : LargePositionOn P Q → V) :
    (fun i : LargePositionOn P Q => zeroExtend l i.1) = l :=
  funext fun i => zeroExtend_of_mem l i.1 i.2

open scoped Classical in
theorem sum_zeroExtend {P : Finset (PrimeIdeal D.F)} {Q : Set (PrimeIdeal D.F)} {V : Type}
    [AddCommMonoid V] (l : LargePositionOn P Q → (V →+ ZMod 2)) (v : P → V) :
    ∑ x, zeroExtend l x (v x) = ∑ i : LargePositionOn P Q, l i (v i.1) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x : P => x.1 ∈ Q)]
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_eq_zero fun x _ => ?_)).trans (add_zero _)
  · rw [zeroExtend_of_mem l i.1 i.2]
  · rw [zeroExtend_of_not_mem l x.1 x.2, AddMonoidHom.zero_apply]

open scoped Classical in
theorem offMatchingOn_eq_sum_firstPairTerm (d : LowDatum D) (X : ℕ)
    (P : Finset (PrimeIdeal D.F)) (Q : Set (PrimeIdeal D.F)) {Dstar : ℝ} (hD : 0 < Dstar)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (hkey : Set.InjOn (cellLogLog X) {p | p ∈ P ∧ p ∈ Q}) :
    offMatchingOn d X P Q Dstar zS =
      ∑ p ∈ P, ∑ q ∈ P.erase p, firstPairTerm d X P Q Dstar zS p q := by
  unfold offMatchingOn firstPairTerm
  conv_rhs => arg 2; ext p; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : ∑ l ∈ (dualTuplesOn d P Q).filter (fun l => l ∉ matchingSetOn d X P Q Dstar m),
      (if ∑ i, l i (secondValueOn d zS i.1 m) = 0 then (1 : ℝ) else -1) =
      ∑ l ∈ (zeroExtendedDualTuples d P Q).filter
          (fun l => ∃ p q, OffendingOn d X P Q Dstar m l p q),
        (if ∑ x, l x (secondValueOn d zS x m) = 0 then (1 : ℝ) else -1) := by
    refine Finset.sum_nbij' zeroExtend (fun l i => l i.1) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
      refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun x => ?_, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_cases h : x.1 ∈ Q
        · rw [ite_eq_left h, zeroExtend_of_mem l x h]
          exact (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hl1 ⟨x, h⟩)).2
        · rw [ite_eq_right h, zeroExtend_of_not_mem l x h]
      · simp only [matchingSetOn, Set.mem_ofPred_eq] at hl2
        by_contra hc
        refine hl2 fun i j hij σ => ?_
        by_contra hne
        refine hc ⟨i.1.1, j.1.1, i.1.2, j.1.2, i.2, j.2, hij, σ, ?_⟩
        show dualLift d (m j.1).1 (zeroExtend l j.1) (extendedAction d σ (m i.1)) +
          dualLift d (m i.1).1 (zeroExtend l i.1) (extendedAction d σ⁻¹ (m j.1)) ≠ 0
        rw [zeroExtend_of_mem l j.1 j.2, zeroExtend_of_mem l i.1 i.2]
        exact (zmod_two_ne_iff _ _).1 hne
    · intro l hl
      obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
      refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have h := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hl1 i.1)).2
        rwa [ite_eq_left i.2] at h
      · obtain ⟨p, q, hp, hq, hpQ, hqQ, hf, σ, hσ⟩ := hl2
        simp only [matchingSetOn, Set.mem_ofPred_eq]
        intro h
        exact (zmod_two_ne_iff _ _).2 hσ (h ⟨⟨p, hp⟩, hpQ⟩ ⟨⟨q, hq⟩, hqQ⟩ hf σ)
    · intro l _
      exact zeroExtend_restrict l
    · intro l hl
      obtain ⟨hl1, -⟩ := Finset.mem_filter.1 hl
      funext x
      by_cases h : x.1 ∈ Q
      · rw [zeroExtend_of_mem _ x h]
      · rw [zeroExtend_of_not_mem _ x h]
        have h' := (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hl1 x)).2
        rw [ite_eq_right h] at h'
        exact h'.symm
    · intro l _
      rw [sum_zeroExtend]
  rw [e]
  exact sum_eq_sum_firstPairs_on P hkey (fun l => OffendingOn d X P Q Dstar m l)
    (fun l p q h => ⟨h.1, h.2.1⟩) (fun l p q h => ⟨⟨h.1, h.2.2.1⟩, ⟨h.2.1, h.2.2.2.1⟩⟩)
    (fun l p q h => offendingOn_symm h) (fun l p => not_offendingOn_self hD m l p) _ _

end B0198.Moment
