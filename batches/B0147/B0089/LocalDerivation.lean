module

public import B0089.Depth

@[expose] public section

namespace B0089

open B0009 B0009.Statements B0009.Resolution B0009.Pebbling B0009.Pebbling.XorPebbling
  B0009.Pebbling.Repeated B0009.Pebbling.Repeated.Batch Finset

def Allowed (cut i v : Nat) : Prop :=
  v.unpair.1 = 0 → cut ≤ offset v → index v = i

def AllowedClauses (cut i : Nat) (D : BlockCNF) : Prop :=
  ∀ C ∈ D, ∀ x ∈ C, Allowed cut i x.1

def AllowedConfig (cut i : Nat) (D : Family) : Prop :=
  ∀ X ∈ D, ∀ t ∈ X, ∀ x ∈ t, Allowed cut i x.1.unpair.1

def LocalDerived (Q : BlockCNF) (s cut : Nat) (D : Family) (l : Nat) : Prop :=
  ∃ S : ConfigurationSequence Q 1 s Syntax, S.config S.last = D ∧ S.length S.last ≤ l ∧
    ∀ t ≤ S.last, ∃ i, AllowedConfig cut i (S.config t)

def LocalAt (Q : BlockCNF) (s cut i : Nat) (D : Family) (l : Nat) :=
  LocalDerived Q s cut D l ∧ AllowedConfig cut i D

variable {Q : BlockCNF} {s cut i k l n : Nat} {D E : Family} {C : Clause}

theorem LocalDerived.empty : LocalDerived Q s cut ∅ 0 :=
  ⟨ConfigurationSequence.start Q 1 s Syntax, rfl, le_rfl,
    fun _ _ => ⟨0, by simp [ConfigurationSequence.start, AllowedConfig]⟩⟩

theorem LocalDerived.mono (h : LocalDerived Q s cut D l) (le : l ≤ n) :
    LocalDerived Q s cut D n := by
  obtain ⟨S, endAt, len, ok⟩ := h
  exact ⟨S, endAt, len.trans le, ok⟩

theorem LocalDerived.extend {a b : Nat} (h : LocalDerived Q s cut D l)
    (step : Move (Q.image asDNF) Syntax D E a b) (ok : Within 1 s E)
    (valid : AllowedConfig cut i E) : LocalDerived Q s cut E (l+b) := by
  obtain ⟨S, rfl, len, safe⟩ := h
  refine ⟨S.push step ok, by simp [ConfigurationSequence.push], ?_, ?_⟩
  · simpa [ConfigurationSequence.push] using Nat.add_le_add_right len b
  · intro t _
    by_cases prior : t ≤ S.last
    · simpa [ConfigurationSequence.push, prior] using safe t prior
    exact ⟨i, by simpa [ConfigurationSequence.push, prior] using valid⟩

theorem LocalDerived.erase (h : LocalDerived Q s cut D l) (sub : E ⊆ D) :
    LocalDerived Q s cut E l := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases same : E = D
    · exact same.symm ▸ h
    obtain ⟨X, hx, miss⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub, same⟩)
    have path := h
    obtain ⟨S, eq, _, all⟩ := path
    obtain ⟨i, loc⟩ := all S.last le_rfl
    have cap := S.within S.last le_rfl
    rw [eq] at loc cap
    exact ih _ (erase_ssubset hx)
      (h.extend (.drop hx) (cap.subset (erase_subset ..))
        (i := i) (fun Y hy => loc Y (mem_erase.mp hy).2))
      (fun _ hy => mem_erase.mpr ⟨fun e => miss (e ▸ hy), sub hy⟩)

theorem LocalAt.line (h : LocalAt Q s cut i D l) (cap : (insert (asDNF C) D).card ≤ s)
    (hsrc : asDNF C ∈ Q.image asDNF ∨ Syntax D (asDNF C))
    (safe : ∀ x ∈ C, Allowed cut i x.1.unpair.1) :
    LocalAt Q s cut i (insert (asDNF C) D) (l+1) := by
  have within : Within 1 s (insert (asDNF C) D) := by
    obtain ⟨S, eq, _⟩ := h.1
    have ok := S.within S.last le_rfl
    rw [eq] at ok
    refine ⟨cap, ?_⟩
    intro X hx t ht
    rcases mem_insert.mp hx with rfl | old
    · obtain ⟨x, _, rfl⟩ := mem_image.mp ht
      exact (card_singleton x).le
    exact ok.2 _ old t ht
  have keep : AllowedConfig cut i (insert (asDNF C) D) := by
    intro X hx
    rcases mem_insert.mp hx with rfl | old
    · intro t ht x hmem
      obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
      obtain rfl := mem_singleton.mp hmem
      exact safe _ hy
    exact h.2 X old
  refine ⟨?_, keep⟩
  exact hsrc.elim (fun ax => h.1.extend (.load ax) within keep)
    (fun rule => h.1.extend (.infer rule) within keep)

theorem LocalAt.erase (h : LocalAt Q s cut i D l) (sub : E ⊆ D) : LocalAt Q s cut i E l :=
  ⟨h.1.erase sub, fun X hx => h.2 X (sub hx)⟩

theorem LocalAt.batch (h : LocalAt Q s cut i D l) (V : Finset Nat) (sz : V.card ≤ n)
    (safe : ∀ x ∈ V, Allowed cut i x.unpair.1)
    (room : (D ∪ E).card + 2*n + 1 ≤ s)
    (each : ∀ Y ∈ E, ∃ C, Y = asDNF C ∧ (∀ x ∈ C, Allowed cut i x.1.unpair.1) ∧
      (asDNF C ∈ Q.image asDNF ∨
        ∃ F ⊆ D, Scoped F V ∧ ProperClause C ∧ Semantic F (asDNF C))) :
    LocalAt Q s cut i (D ∪ E) (l + E.card * nodes n) := by
  induction E using Finset.induction_on with
  | empty => simpa
  | @insert Y E hnotin ih =>
    rw [union_insert] at room ⊢
    have le := card_le_card (subset_insert Y (D ∪ E))
    have prev := ih (by omega) (fun Z hz => each _ (mem_insert_of_mem hz))
    obtain ⟨C, rfl, use, hsrc⟩ := each _ (mem_insert_self ..)
    rw [card_insert_of_notMem hnotin, Nat.succ_mul, ← Nat.add_assoc]
    rcases hsrc with ax | ⟨F, sub, scope, clean, ent⟩
    · have step := prev.line (C := C) (by omega) (.inl ax) use
      exact ⟨step.1.mono (by have := nodes_pos n; omega), step.2⟩
    exact resolve_local_with (P := LocalAt Q s cut i) (fun x => Allowed cut i x.unpair.1)
      (fun h le hsrc ok => h.line le (.inr hsrc) ok) (fun h sub => h.erase sub)
      (fun h le => ⟨h.1.mono le, h.2⟩) n V sz ent clean (scope.mono subset_union_left)
      (sub.trans subset_union_left) safe use prev (by omega)

structure LocalDerivable (p : Shape) (k m cut : Nat) (D : BlockCNF) (l : Nat) : Prop where
  short : ∀ A ∈ D, A.card ≤ 3
  proof : LocalDerived (problem p.graph k) (capacity k m) cut (encode k D) (l * stepLength k)

variable {p : Shape} {m : Nat} {D E P : BlockCNF} {X : Clause}

theorem LocalDerivable.empty : LocalDerivable p k m cut ∅ 0 :=
  ⟨by simp, by simp [encode]; exact LocalDerived.empty⟩

theorem LocalDerivable.erase (h : LocalDerivable p k m cut D l) (sub : E ⊆ D) :
    LocalDerivable p k m cut E l :=
  ⟨fun _ ha => h.short _ (sub ha), h.proof.erase (encode_mono _ sub)⟩

theorem LocalDerivable.mono (h : LocalDerivable p k m cut D l) (le : l ≤ n) :
    LocalDerivable p k m cut D n :=
  ⟨h.short, h.proof.mono (Nat.mul_le_mul_right _ le)⟩

theorem allowed_of_mem_expansion (hallowed : ∀ v ∈ X, Allowed cut i v.1)
    {C : Clause} (mem : C ∈ expansion (bits k) (xorSubst (bits k)) X) :
    ∀ x ∈ C, Allowed cut i x.1.unpair.1 := by
  obtain ⟨_, _, rfl⟩ := mem_image.mp mem
  intro x hx
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨v, hv, bitsAt⟩ := mem_biUnion.mp hu
  obtain ⟨a, _, rfl⟩ := mem_image.mp bitsAt
  simpa using hallowed v hv

theorem AllowedClauses.encode_allowed (hallowed : AllowedClauses cut i D) (k : Nat) :
    AllowedConfig cut i (encode k D) := by
  intro Y hy t ht x hx
  obtain ⟨A, ha, mem⟩ := mem_biUnion.mp hy
  obtain ⟨C, hc, rfl⟩ := mem_image.mp mem
  obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
  obtain rfl := mem_singleton.mp hx
  exact allowed_of_mem_expansion (hallowed A ha) hc _ hv

theorem LocalDerivable.step (h : LocalDerivable p k m cut D l) (fits : D.card ≤ m)
    (hallowed : AllowedClauses cut i D) (few : P.card ≤ 3)
    (sub : ∀ A ∈ P, A ∈ D ∨ (A ∈ formula p.graph ∧ ∀ x ∈ A, Allowed cut i x.1))
    (small : X.card ≤ 3) (out : ∀ x ∈ X, Allowed cut i x.1)
    (ent : ∀ a, (∀ A ∈ P, Sat idSubst a A) → Sat idSubst a X) :
    LocalDerivable p k m cut (insert X D) (l+1) := by
  classical
  have narrow (A : Clause) (ha : A ∈ P) : A.card ≤ 3 :=
    (sub A ha).elim (h.short A) (fun ax => p.parent_width A ax.1)
  have active : AllowedClauses cut i P := fun A ha =>
    (sub A ha).elim (hallowed A) (fun ax => ax.2)
  have old := (encode_count k h.short).trans (Nat.mul_le_mul_right _ fits)
  have need := (card_le_card (encode_mono k (sdiff_subset (s := P) (t := D)))).trans
    ((encode_count k narrow).trans (Nat.mul_le_mul_right _ few))
  have goal : (bundle k X).card ≤ expansionSize k := count k small
  have cap : (encode k D ∪ encode k (P \ D) ∪ bundle k X).card + 2*stepVars k + 1 ≤
      capacity k m := by
    have a := (card_union_le ..).trans (Nat.add_le_add old need)
    have b := (card_union_le ..).trans (Nat.add_le_add a goal)
    rw [capacity, Nat.add_mul]
    omega
  have prev : LocalAt (problem p.graph k) (capacity k m) cut i (encode k D)
      (l * stepLength k) :=
    ⟨h.proof, hallowed.encode_allowed k⟩
  have read := prev.batch (E := encode k (P \ D)) (n := 0) ∅ le_rfl (by simp)
    (by have := card_le_card (subset_union_left (s₁ := encode k D ∪ encode k (P \ D))
          (s₂ := bundle k X)); omega) (by
      intro Y hy
      obtain ⟨A, ha, mem⟩ := mem_biUnion.mp hy
      obtain ⟨C, hc, rfl⟩ := mem_image.mp mem
      obtain ⟨hp, unused⟩ := mem_sdiff.mp ha
      obtain ⟨ax, safe⟩ := (sub A hp).resolve_left unused
      exact ⟨C, rfl, allowed_of_mem_expansion safe hc,
        .inl (mem_image_of_mem _ (mem_biUnion.mpr ⟨A, ax, hc⟩))⟩)
  have avail : encode k P ⊆ encode k D ∪ encode k (P \ D) := by
    intro Y hy
    obtain ⟨A, ha, mem⟩ := mem_biUnion.mp hy
    by_cases keep : A ∈ D
    · exact mem_union_left _ (mem_biUnion.mpr ⟨A, keep, mem⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨A, mem_sdiff.mpr ⟨ha, keep⟩, mem⟩)
  obtain ⟨V, sz, scope⟩ := encode_scope k narrow few
  let W := V.filter (fun x => Allowed cut i x.unpair.1)
  have fields : Scoped (encode k P) W := by
    intro Y hy
    obtain ⟨A, rfl, use⟩ := scope _ hy
    exact ⟨A, rfl, fun v hv => mem_filter.mpr ⟨use v hv,
      active.encode_allowed k _ hy _ (mem_image_of_mem _ hv) _ (mem_singleton_self _)⟩⟩
  have final := read.batch (E := bundle k X) W ((card_filter_le ..).trans sz)
    (fun _ hx => (mem_filter.mp hx).2) cap (by
      intro Y hy
      obtain ⟨C, hc, rfl⟩ := mem_image.mp hy
      have clean := ((expansion_size (B := bits k) (read := xorSubst (bits k)) small
        (fun _ _ => (XorBlocks.row_card ..).le)).2 C hc).1
      refine ⟨C, rfl, allowed_of_mem_expansion out hc, .inr ⟨_, avail, fields, clean, ?_⟩⟩
      intro a ha
      exact (bundle_models k X a).mpr (ent _ ((encode_models ..).mp ha)) _
        (mem_image_of_mem _ hc))
  have keep : encode k (insert X D) ⊆ encode k D ∪ encode k (P \ D) ∪ bundle k X := by
    intro Z hz
    obtain ⟨A, ha, mem⟩ := mem_biUnion.mp hz
    rcases mem_insert.mp ha with rfl | old
    · exact mem_union_right _ mem
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨A, old, mem⟩))
  refine ⟨fun A ha => (mem_insert.mp ha).elim (fun e => e.symm ▸ small) (h.short A),
    (final.1.erase keep).mono ?_⟩
  rw [nodes, Nat.mul_one, Nat.succ_mul]
  have := Nat.mul_le_mul_right (nodes (stepVars k)) goal
  unfold stepLength
  omega

end B0089
