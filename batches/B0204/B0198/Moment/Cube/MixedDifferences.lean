module

public import B0198.Moment.Cube.ActivePositionExistence

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

section MixedDifference

variable {ι M : Type} [DecidableEq ι] [AddCommGroup M]

def mixedDifference (c : (ι → Bool) → M) : List ι → (ι → Bool) → M
  | [], ε => c ε
  | i :: L, ε => mixedDifference c L (Function.update ε i true) -
      mixedDifference c L (Function.update ε i false)

def updateTrue : List ι → (ι → Bool) → ι → Bool
  | [], ε => ε
  | i :: L, ε => updateTrue L (Function.update ε i true)

def powerMultiples (M : Type) [AddCommGroup M] (r : ℕ) : AddSubgroup M :=
  (nsmulAddMonoidHom (2 ^ r) : M →+ M).range

theorem mem_powerMultiples {r : ℕ} {x : M} : x ∈ powerMultiples M r ↔ ∃ y, 2 ^ r • y = x :=
  AddMonoidHom.mem_range

theorem mem_powerMultiples_zero (x : M) : x ∈ powerMultiples M 0 :=
  mem_powerMultiples.mpr ⟨x, by rw [pow_zero, one_smul]⟩

theorem powerMultiples_antitone {r s : ℕ} (h : r ≤ s) :
    powerMultiples M s ≤ powerMultiples M r := by
  intro x hx
  obtain ⟨y, rfl⟩ := mem_powerMultiples.mp hx
  refine mem_powerMultiples.mpr ⟨2 ^ (s - r) • y, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]

theorem sign_sub_one_smul_mem {s : ℤ} (hs : s = 1 ∨ s = -1) {r : ℕ} {x : M}
    (hx : x ∈ powerMultiples M r) : (s - 1) • x ∈ powerMultiples M (r + 1) := by
  rcases hs with rfl | rfl
  · rw [sub_self, zero_smul]
    exact zero_mem _
  · obtain ⟨y, rfl⟩ := mem_powerMultiples.mp hx
    refine mem_powerMultiples.mpr ⟨-y, ?_⟩
    rw [pow_succ, mul_comm, ← smul_smul, two_nsmul, smul_neg, sub_smul, neg_smul, one_smul]
    abel

theorem mixedDifference_congr {c c' : (ι → Bool) → M} (h : ∀ ε, c ε = c' ε) (L : List ι)
    (ε : ι → Bool) : mixedDifference c L ε = mixedDifference c' L ε := by
  rw [show c = c' from funext h]

theorem mixedDifference_add (c c' : (ι → Bool) → M) :
    ∀ (L : List ι) (ε : ι → Bool), mixedDifference (fun ε => c ε + c' ε) L ε =
      mixedDifference c L ε + mixedDifference c' L ε
  | [], _ => rfl
  | i :: L, ε => by
    simp only [mixedDifference, mixedDifference_add c c' L]
    abel

theorem mixedDifference_sub (c c' : (ι → Bool) → M) :
    ∀ (L : List ι) (ε : ι → Bool), mixedDifference (fun ε => c ε - c' ε) L ε =
      mixedDifference c L ε - mixedDifference c' L ε
  | [], _ => rfl
  | i :: L, ε => by
    simp only [mixedDifference, mixedDifference_sub c c' L]
    abel

theorem mixedDifference_map {M' : Type} [AddCommGroup M'] (φ : M →+ M') (c : (ι → Bool) → M) :
    ∀ (L : List ι) (ε : ι → Bool), mixedDifference (fun ε => φ (c ε)) L ε =
      φ (mixedDifference c L ε)
  | [], _ => rfl
  | i :: L, ε => by
    simp only [mixedDifference, mixedDifference_map φ c L, map_sub]

theorem mixedDifference_zsmul (z : ℤ) (c : (ι → Bool) → M) :
    ∀ (L : List ι) (ε : ι → Bool), mixedDifference (fun ε => z • c ε) L ε =
      z • mixedDifference c L ε
  | [], _ => rfl
  | i :: L, ε => by
    simp only [mixedDifference, mixedDifference_zsmul z c L, smul_sub]

theorem mixedDifference_mem (P : AddSubgroup M) {c : (ι → Bool) → M} (h : ∀ ε, c ε ∈ P) :
    ∀ (L : List ι) (ε : ι → Bool), mixedDifference c L ε ∈ P
  | [], ε => h ε
  | _ :: L, _ => sub_mem (mixedDifference_mem P h L _) (mixedDifference_mem P h L _)

theorem mixedDifference_update (c : (ι → Bool) → M) {i : ι} {b : Bool} :
    ∀ (L : List ι), i ∉ L → ∀ ε, mixedDifference (fun ε => c (Function.update ε i b)) L ε =
      mixedDifference c L (Function.update ε i b)
  | [], _, _ => rfl
  | j :: L, h, ε => by
    have hij : i ≠ j := fun e => h (e ▸ List.mem_cons_self)
    have hL : i ∉ L := fun e => h (List.mem_cons_of_mem _ e)
    simp only [mixedDifference]
    rw [mixedDifference_update c L hL, mixedDifference_update c L hL,
      Function.update_comm (β := fun _ => Bool) hij b true,
      Function.update_comm (β := fun _ => Bool) hij b false]

theorem mixedDifference_cons (c : (ι → Bool) → M) {i : ι} {L : List ι} (hi : i ∉ L)
    (ε : ι → Bool) : mixedDifference c (i :: L) ε =
      mixedDifference (fun ε => c (Function.update ε i true)) L ε -
        mixedDifference (fun ε => c (Function.update ε i false)) L ε := by
  simp only [mixedDifference]
  rw [mixedDifference_update c L hi, mixedDifference_update c L hi]

theorem updateTrue_update {i : ι} {b : Bool} :
    ∀ (L : List ι), i ∉ L → ∀ ε, updateTrue L (Function.update ε i b) =
      Function.update (updateTrue L ε) i b
  | [], _, _ => rfl
  | j :: L, h, ε => by
    have hij : i ≠ j := fun e => h (e ▸ List.mem_cons_self)
    have hL : i ∉ L := fun e => h (List.mem_cons_of_mem _ e)
    simp only [updateTrue]
    rw [Function.update_comm (β := fun _ => Bool) hij b true, updateTrue_update L hL]

theorem mixedDifference_sign (N : ℕ) (s : ι → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ∀ (L : List ι), L.Nodup → ∀ (σ : (ι → Bool) → ℤ),
    (∀ i ∈ L, ∀ ε, σ (Function.update ε i true) = s i * σ (Function.update ε i false)) →
    ∀ (c : (ι → Bool) → M) (a : ℕ),
    (∀ J : List ι, J.Sublist L → J.length < L.length → ∀ ε,
      mixedDifference c J ε ∈ powerMultiples M (min (J.length + a) N)) →
    ∀ ε, mixedDifference (fun ε => σ ε • c ε) L ε -
      σ (updateTrue L ε) • mixedDifference c L ε ∈ powerMultiples M (min (L.length + a) N)
  | [], _, σ, _, c, a, _, ε => by
    simp only [mixedDifference, updateTrue, sub_self]
    exact zero_mem _
  | i :: L, hnd, σ, hσ, c, a, hc, ε => by
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp hnd
    let σ' : (ι → Bool) → ℤ := fun ε => σ (Function.update ε i false)
    have hσ' : ∀ j ∈ L, ∀ ε, σ' (Function.update ε j true) =
        s j * σ' (Function.update ε j false) := by
      intro j hj ε
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      show σ (Function.update (Function.update ε j true) i false) =
        s j * σ (Function.update (Function.update ε j false) i false)
      rw [Function.update_comm (β := fun _ => Bool) hji true false,
        Function.update_comm (β := fun _ => Bool) hji false false,
        hσ j (List.mem_cons_of_mem _ hj)]
    let c₀ : (ι → Bool) → M := fun ε => c (Function.update ε i false)
    let d : (ι → Bool) → M := fun ε => c (Function.update ε i true) - c₀ ε
    have e1 : mixedDifference (fun ε => σ ε • c ε) (i :: L) ε =
        s i • mixedDifference (fun ε => σ' ε • d ε) L ε +
          (s i - 1) • mixedDifference (fun ε => σ' ε • c₀ ε) L ε := by
      simp only [σ', d, c₀]
      rw [mixedDifference_cons _ hi]
      have h1 : ∀ ε, σ (Function.update ε i true) • c (Function.update ε i true) =
          s i • (σ (Function.update ε i false) •
            (c (Function.update ε i true) - c (Function.update ε i false))) +
          s i • (σ (Function.update ε i false) • c (Function.update ε i false)) := by
        intro ε
        rw [hσ i List.mem_cons_self ε, mul_smul, ← smul_add, ← smul_add, sub_add_cancel]
      rw [mixedDifference_congr h1, mixedDifference_add, mixedDifference_zsmul,
        mixedDifference_zsmul, sub_smul, one_smul]
      abel
    have e2 : σ (updateTrue (i :: L) ε) • mixedDifference c (i :: L) ε =
        s i • (σ' (updateTrue L ε) • mixedDifference d L ε) := by
      simp only [σ', d, c₀]
      rw [mixedDifference_cons _ hi, mixedDifference_sub]
      simp only [updateTrue]
      rw [updateTrue_update L hi, hσ i List.mem_cons_self, mul_smul]
    have hd : ∀ J : List ι, J.Sublist L → J.length < L.length → ∀ ε,
        mixedDifference d J ε ∈ powerMultiples M (min (J.length + (a + 1)) N) := by
      intro J hJ hJl ε
      have hiJ : i ∉ J := fun h => hi (hJ.subset h)
      have h := hc (i :: J) (hJ.cons_cons i) (by simp only [List.length_cons]; omega) ε
      rw [mixedDifference_cons _ hiJ, ← mixedDifference_sub] at h
      rwa [List.length_cons, Nat.add_right_comm, Nat.add_assoc] at h
    have hc₀ : ∀ J : List ι, J.Sublist L → J.length < L.length → ∀ ε,
        mixedDifference c₀ J ε ∈ powerMultiples M (min (J.length + a) N) := by
      intro J hJ hJl ε
      have hiJ : i ∉ J := fun h => hi (hJ.subset h)
      show mixedDifference (fun ε => c (Function.update ε i false)) J ε ∈ _
      rw [mixedDifference_update c J hiJ]
      exact hc J (hJ.trans (List.sublist_cons_self i L))
        (by simp only [List.length_cons]; omega) _
    have hA := mixedDifference_sign N s hs L hL σ' hσ' d (a + 1) hd ε
    have hB := mixedDifference_sign N s hs L hL σ' hσ' c₀ a hc₀ ε
    have hB' : mixedDifference c₀ L ε ∈ powerMultiples M (min (L.length + a) N) := by
      show mixedDifference (fun ε => c (Function.update ε i false)) L ε ∈ _
      rw [mixedDifference_update c L hi]
      exact hc L (List.sublist_cons_self i L) (by simp only [List.length_cons]; omega) _
    have hB'' : mixedDifference (fun ε => σ' ε • c₀ ε) L ε ∈
        powerMultiples M (min (L.length + a) N) := by
      have := add_mem hB (zsmul_mem hB' (σ' (updateTrue L ε)))
      rwa [sub_add_cancel] at this
    rw [e1, e2, add_sub_right_comm, ← smul_sub]
    refine add_mem (zsmul_mem ?_ _) ?_
    · rwa [List.length_cons, Nat.add_right_comm, Nat.add_assoc]
    · refine powerMultiples_antitone ?_ (sign_sub_one_smul_mem (hs i) hB'')
      simp only [List.length_cons]
      omega

theorem mixedDifference_const {c : (ι → Bool) → M} (h : ∀ ε ε', c ε = c ε') :
    ∀ (L : List ι) (ε ε' : ι → Bool), mixedDifference c L ε = mixedDifference c L ε'
  | [], ε, ε' => h ε ε'
  | i :: L, ε, ε' => by
    simp only [mixedDifference]
    rw [mixedDifference_const h L (Function.update ε i true) (Function.update ε' i true),
      mixedDifference_const h L (Function.update ε i false) (Function.update ε' i false)]

theorem mixedDifference_eq_zero_of_const {c : (ι → Bool) → M} (h : ∀ ε ε', c ε = c ε')
    {L : List ι} (hL : L ≠ []) (ε : ι → Bool) : mixedDifference c L ε = 0 := by
  obtain ⟨i, L, rfl⟩ := List.exists_cons_of_ne_nil hL
  simp only [mixedDifference]
  rw [mixedDifference_const h L (Function.update ε i true) (Function.update ε i false), sub_self]

theorem mixedDifference_coord {c : (ι → Bool) → M} {y : ι}
    (h : ∀ ε ε', ε y = ε' y → c ε = c ε') :
    ∀ (L : List ι) (ε ε' : ι → Bool), ε y = ε' y → mixedDifference c L ε = mixedDifference c L ε'
  | [], ε, ε', he => h ε ε' he
  | i :: L, ε, ε', he => by
    have hb : ∀ b, Function.update ε i b y = Function.update ε' i b y := by
      intro b
      by_cases hiy : y = i
      · subst hiy
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hiy, Function.update_of_ne hiy, he]
    simp only [mixedDifference]
    rw [mixedDifference_coord h L _ _ (hb true), mixedDifference_coord h L _ _ (hb false)]

theorem mixedDifference_eq_zero_of_coord {c : (ι → Bool) → M} {y : ι}
    (h : ∀ ε ε', ε y = ε' y → c ε = c ε') :
    ∀ (L : List ι), L.Nodup → 2 ≤ L.length → ∀ ε, mixedDifference c L ε = 0 := by
  have hB : ∀ (i : ι) (L : List ι) (ε : ι → Bool), i ≠ y → mixedDifference c (i :: L) ε = 0 := by
    intro i L ε hiy
    simp only [mixedDifference]
    rw [mixedDifference_coord h L (Function.update ε i true) (Function.update ε i false)
      (by rw [Function.update_of_ne (Ne.symm hiy), Function.update_of_ne (Ne.symm hiy)]),
      sub_self]
  intro L hnd hlen ε
  match L, hnd, hlen with
  | [], _, h => simp at h
  | [_], _, h => simp at h
  | i :: i' :: L', hnd, _ =>
    by_cases hiy : i = y
    · have hii : i' ≠ y := by
        intro e
        apply (List.nodup_cons.mp hnd).1
        rw [hiy, ← e]
        exact List.mem_cons_self
      change mixedDifference c (i' :: L') (Function.update ε i true) -
        mixedDifference c (i' :: L') (Function.update ε i false) = 0
      rw [hB i' L' _ hii, hB i' L' _ hii, sub_self]
    · exact hB i (i' :: L') ε hiy

theorem isLocallyConstant_mixedDifference {X : Type} [TopologicalSpace X]
    (c : (ι → Bool) → X → M) (hc : ∀ ε, IsLocallyConstant (c ε)) :
    ∀ (L : List ι) (ε : ι → Bool), IsLocallyConstant fun x => mixedDifference (fun ε => c ε x) L ε
  | [], ε => hc ε
  | _ :: L, _ => (isLocallyConstant_mixedDifference c hc L _).sub
      (isLocallyConstant_mixedDifference c hc L _)

end MixedDifference

section Division

variable {D : Datum} {T : Set (Space D.n)}

def divideResidue (r j : ℕ) (x : Residue D T j) : Residue D T 1 :=
  toResidue D T 1 (Classical.epsilon fun u : Lat D T => x = toResidue D T j (2 ^ r • u))

theorem pow_nsmul_cancel {r : ℕ} {v w : Space D.n} (h : 2 ^ r • v = 2 ^ r • w) : v = w := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ', ← smul_smul, ← smul_smul] at h
    exact ih (two_nsmul_cancel h)

theorem toResidue_one_eq_of_pow {r j : ℕ} (hr : r < j) {u u' : Lat D T}
    (h : toResidue D T j (2 ^ r • u) = toResidue D T j (2 ^ r • u')) :
    toResidue D T 1 u = toResidue D T 1 u' := by
  unfold toResidue at h ⊢
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h ⊢
  obtain ⟨w, hw, e⟩ := AddSubgroup.mem_map.mp h
  refine AddSubgroup.mem_map.mpr ⟨2 ^ (j - r - 1) • w, AddSubgroup.nsmul_mem _ hw _, ?_⟩
  simp only [nsmulAddMonoidHom_apply, AddSubgroup.coe_add, AddSubgroup.coe_neg,
    AddSubgroup.coe_nsmul] at e ⊢
  apply pow_nsmul_cancel (r := r)
  rw [smul_smul, smul_smul, ← pow_add, ← pow_add, show r + 1 + (j - r - 1) = j by omega, e,
    smul_add, smul_neg]

theorem divideResidue_mk {r j : ℕ} (hr : r < j) (u : Lat D T) :
    divideResidue r j (toResidue D T j (2 ^ r • u)) = toResidue D T 1 u := by
  unfold divideResidue
  have ex : ∃ u' : Lat D T, toResidue D T j (2 ^ r • u) = toResidue D T j (2 ^ r • u') :=
    ⟨u, rfl⟩
  exact (toResidue_one_eq_of_pow hr (Classical.epsilon_spec ex)).symm

theorem mem_powerMultiples_iff_mk {r j : ℕ} (x : Residue D T j) :
    x ∈ powerMultiples (Residue D T j) r ↔ ∃ u : Lat D T, x = toResidue D T j (2 ^ r • u) := by
  rw [mem_powerMultiples]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨u, ?_⟩
    unfold toResidue
    rw [QuotientAddGroup.mk_nsmul]
  · rintro ⟨u, rfl⟩
    refine ⟨toResidue D T j u, ?_⟩
    unfold toResidue
    rw [QuotientAddGroup.mk_nsmul]

theorem divideResidue_zero {r j : ℕ} (hr : r < j) : divideResidue (T := T) r j 0 = 0 := by
  have h := divideResidue_mk (T := T) hr 0
  rw [smul_zero] at h
  unfold toResidue at h
  rwa [QuotientAddGroup.mk_zero, QuotientAddGroup.mk_zero] at h

theorem divideResidue_add {r j : ℕ} (hr : r < j) {x x' : Residue D T j}
    (hx : x ∈ powerMultiples (Residue D T j) r) (hx' : x' ∈ powerMultiples (Residue D T j) r) :
    divideResidue r j (x + x') = divideResidue r j x + divideResidue r j x' := by
  obtain ⟨u, rfl⟩ := (mem_powerMultiples_iff_mk x).mp hx
  obtain ⟨u', rfl⟩ := (mem_powerMultiples_iff_mk x').mp hx'
  have e : toResidue D T j (2 ^ r • u) + toResidue D T j (2 ^ r • u') =
      toResidue D T j (2 ^ r • (u + u')) := by
    rw [smul_add]
    rfl
  rw [e, divideResidue_mk hr, divideResidue_mk hr, divideResidue_mk hr]
  rfl

theorem divideResidue_eq_zero {r j : ℕ} (hr : r + 1 ≤ j) {x : Residue D T j}
    (hx : x ∈ powerMultiples (Residue D T j) (r + 1)) : divideResidue r j x = 0 := by
  obtain ⟨u, rfl⟩ := (mem_powerMultiples_iff_mk x).mp hx
  rw [pow_succ, ← smul_smul, divideResidue_mk (show r < j by omega)]
  refine (mem_scaled_iff 1 (2 • u)).mpr ⟨u, u.2, ?_⟩
  rw [pow_one, AddSubgroup.coe_nsmul]

theorem mem_succ_of_divideResidue {r j : ℕ} (hr : r + 1 ≤ j) {x : Residue D T j}
    (hx : x ∈ powerMultiples (Residue D T j) r) (h : divideResidue r j x = 0) :
    x ∈ powerMultiples (Residue D T j) (r + 1) := by
  obtain ⟨u, rfl⟩ := (mem_powerMultiples_iff_mk x).mp hx
  rw [divideResidue_mk (show r < j by omega), mem_scaled_iff] at h
  obtain ⟨w, hw, e⟩ := h
  refine (mem_powerMultiples_iff_mk _).mpr ⟨⟨w, hw⟩, ?_⟩
  congr 1
  apply Subtype.ext
  rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul, ← e, smul_smul, ← pow_add]

theorem divideResidue_action (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) {r j : ℕ} (hr : r < j)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (g : Gal(D.L/D.F)) {x : Residue D T j}
    (hx : x ∈ powerMultiples (Residue D T j) r) :
    divideResidue r j (s • residueAction D T j g x) =
      residueAction D T 1 g (divideResidue r j x) := by
  obtain ⟨u, rfl⟩ := (mem_powerMultiples_iff_mk x).mp hx
  rw [residueAction_mk hT, map_nsmul]
  have e : s • toResidue D T j (2 ^ r • latMap hT g u) =
      toResidue D T j (2 ^ r • (s • latMap hT g u)) := by
    unfold toResidue
    rw [← QuotientAddGroup.mk_zsmul, smul_comm]
  rw [e, divideResidue_mk hr, divideResidue_mk hr, residueAction_mk hT]
  unfold toResidue
  rw [QuotientAddGroup.mk_zsmul]
  rcases hs with rfl | rfl
  · rw [one_smul]
  · rw [neg_smul, one_smul, neg_eq_self_one]

theorem mem_powerMultiples_one {j : ℕ} (hj : 1 ≤ j) {x : Residue D T j}
    (h : residueMap D T j 1 x = 0) : x ∈ powerMultiples (Residue D T j) 1 := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  change residueMap D T j 1 (toResidue D T j u) = 0 at h
  rw [residueMap_mk hj, mem_scaled_iff] at h
  obtain ⟨w, hw, e⟩ := h
  refine (mem_powerMultiples_iff_mk _).mpr ⟨⟨w, hw⟩, ?_⟩
  change toResidue D T j u = _
  congr 1
  apply Subtype.ext
  rw [AddSubgroup.coe_nsmul, ← e]

theorem residueHom_mem_powerMultiples (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) {r j : ℕ}
    (g : Gal(D.L/D.F)) {x : Residue D T j} (hx : x ∈ powerMultiples (Residue D T j) r) :
    residueHom hT j g x ∈ powerMultiples (Residue D T j) r := by
  obtain ⟨y, rfl⟩ := mem_powerMultiples.mp hx
  exact mem_powerMultiples.mpr ⟨residueHom hT j g y, (map_nsmul _ _ _).symm⟩

end Division

section Characters

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem quadraticCharacter_coe (a : SquareClass F) (g : Gal(L/F)) :
    ((quadraticCharacter L a g : ℤˣ) : ℤ) = if quadraticBit L a g = 0 then 1 else -1 := by
  split_ifs with h0
  · simp [(quadraticBit_eq_zero_iff a g).mp h0]
  · rcases Int.units_eq_one_or (quadraticCharacter L a g) with h | h
    · exact absurd ((quadraticBit_eq_zero_iff a g).mpr h) h0
    · simp [h]

theorem sign_identity : ∀ A B C R : ZMod 2,
    (if A + (B + R) = 0 then (1 : ℤ) else -1) =
      (if B - C = 0 then 1 else -1) * (if A + (C + R) = 0 then 1 else -1) := by
  decide

end Characters

section Cube

variable {D : Datum}

def positionPrime {k : ℕ} {F : Type} [Field F] [NumberField F] (t : ActiveTuple k F) :
    Fin k ⊕ Bool → PrimeIdeal F
  | .inl i => t.1 i
  | .inr false => t.2.1
  | .inr true => t.2.2

def cornerAt {k : ℕ} {F : Type} [Field F] [NumberField F] (t₀ t₁ : ActiveTuple k F)
    (ε : Fin k ⊕ Bool → Bool) : ActiveTuple k F :=
  (fun i => if ε (.inl i) then t₁.1 i else t₀.1 i, if ε (.inr false) then t₁.2.1 else t₀.2.1,
    if ε (.inr true) then t₁.2.2 else t₀.2.2)

theorem positionPrime_cornerAt {k : ℕ} {F : Type} [Field F] [NumberField F]
    (t₀ t₁ : ActiveTuple k F) (ε : Fin k ⊕ Bool → Bool) :
    ∀ y, positionPrime (cornerAt t₀ t₁ ε) y =
      if ε y then positionPrime t₁ y else positionPrime t₀ y
  | .inl _ => rfl
  | .inr false => rfl
  | .inr true => rfl

def labelAt (fr : CubeFrame D) {m : ℕ} (ℓ : fr.StrictLabel m) :
    Fin fr.k ⊕ Bool → Residue D fr.d.lattice m
  | .inl i => ℓ.2.2.1 i
  | .inr false => ℓ.2.2.2.1
  | .inr true => ℓ.2.2.2.2

namespace CubeFrame

variable (fr : CubeFrame D)

theorem primeAt_inr (t : ActiveTuple fr.k D.F) :
    ∀ y, fr.primeAt t (.inr y) = positionPrime t y
  | .inl _ => rfl
  | .inr false => rfl
  | .inr true => rfl

theorem strictLabel_position {m : ℕ} {t : ActiveTuple fr.k D.F}
    {θ : Gal(D.L/D.F) → Residue D fr.d.lattice m} {ℓ : fr.StrictLabel m}
    (h : fr.strictLabel m t θ = ℓ) : ∀ y, θ (selTau D.L (positionPrime t y)) = labelAt fr ℓ y := by
  subst h
  intro y
  rcases y with i | _ | _ <;> rfl

theorem quadraticBit_twistAt_position (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (g : Gal(D.L/D.F)) :
    quadraticBit D.L (fr.twistAt t) g = quadraticBit D.L fr.base g +
      ∑ y, sectionScalar fr.d (positionPrime t y) 1 g := by
  rw [fr.twistAt_spec hS hsec t ht g, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [positionPrime]
  ring

theorem mixedDifference_mem_powerMultiples (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hsep : IsSeparating fr.d (fr.inactive : Set (PrimeIdeal D.F))
      ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))))
    {j : ℕ} (hj : 1 ≤ j) (t₀ t₁ : ActiveTuple fr.k D.F)
    (hadm : ∀ ε, fr.IsAdmissible (cornerAt t₀ t₁ ε))
    (c : (Fin fr.k ⊕ Bool → Bool) → Gal(D.L/D.F) → Residue D fr.d.lattice j)
    (hc : ∀ ε, c ε ∈ representatives fr.d j (fr.twistAt (cornerAt t₀ t₁ ε)))
    (ℓ : fr.StrictLabel j) (hℓ : ∀ ε, fr.strictLabel j (cornerAt t₀ t₁ ε) (c ε) = ℓ)
    (hcol : ∀ ε g, residueMap D fr.d.lattice j 1 (c ε g) = fr.d.column g) :
    ∀ (L : List (Fin fr.k ⊕ Bool)), L.Nodup → ∀ ε g,
      mixedDifference (fun ε => c ε g) L ε ∈
        powerMultiples (Residue D fr.d.lattice j) (min L.length j) := by
  have hT := lowLattice_stable fr.d
  have htame : ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ∉ fr.inactive →
      ∃ y, ∀ ε ε', ε y = ε' y → c ε (selTau D.L q) = c ε' (selTau D.L q) := by
    intro q hqS hqI
    have hq2 := odd_of_not_mem_enlargedSet hS hqS
    have zero : ∀ ε, (∀ y, positionPrime (cornerAt t₀ t₁ ε) y ≠ q) →
        c ε (selTau D.L q) = 0 := by
      intro ε hne
      have hχ := fr.quadraticCharacter_twistAt_selTau hS hsec _ (hadm ε) q hq2 hqS hqI
        (fun i e => hne (.inl i) e.symm) (fun e => hne (.inr false) e.symm)
        (fun e => hne (.inr true) e.symm)
      exact representative_inertia_eq_zero fr.d j _ (hc ε) q (fun h => hqS (hS.1 h))
        (selTau_spec (L := D.L) q hq2).1 hχ
    by_cases hex : ∃ y, ∃ b : Bool, positionPrime (if b then t₁ else t₀) y = q
    · obtain ⟨y, b, hyb⟩ := hex
      have huniq : ∀ ε y', positionPrime (cornerAt t₀ t₁ ε) y' = q → y' = y := by
        intro ε y' hy'
        by_contra hne
        have h1 : positionPrime (cornerAt t₀ t₁ (Function.update ε y b)) y = q := by
          rw [positionPrime_cornerAt, Function.update_self]
          cases b <;> simpa using hyb
        have h2 : positionPrime (cornerAt t₀ t₁ (Function.update ε y b)) y' = q := by
          rw [positionPrime_cornerAt, Function.update_of_ne hne]
          rw [positionPrime_cornerAt] at hy'
          exact hy'
        have h3 : (Sum.inr y : Position fr) = Sum.inr y' :=
          (hadm (Function.update ε y b)).2.2.2.1 (by rw [fr.primeAt_inr, fr.primeAt_inr, h1, h2])
        exact hne (Sum.inr_injective h3).symm
      refine ⟨y, fun ε ε' hεε' => ?_⟩
      have hsame : positionPrime (cornerAt t₀ t₁ ε) y =
          positionPrime (cornerAt t₀ t₁ ε') y := by
        rw [positionPrime_cornerAt, positionPrime_cornerAt, hεε']
      by_cases hε : positionPrime (cornerAt t₀ t₁ ε) y = q
      · have a1 := fr.strictLabel_position (hℓ ε) y
        have a2 := fr.strictLabel_position (hℓ ε') y
        rw [hε] at a1
        rw [← hsame, hε] at a2
        rw [a1, a2]
      · have hε' : positionPrime (cornerAt t₀ t₁ ε') y ≠ q := hsame ▸ hε
        rw [zero ε fun y' e => hε ((huniq ε y' e) ▸ e),
          zero ε' fun y' e => hε' ((huniq ε' y' e) ▸ e)]
    · refine ⟨.inr false, fun ε ε' _ => ?_⟩
      have hno : ∀ ε, ∀ y, positionPrime (cornerAt t₀ t₁ ε) y ≠ q := by
        intro ε y e
        refine hex ⟨y, ε y, ?_⟩
        rw [positionPrime_cornerAt] at e
        cases h : ε y <;> simpa [h] using e
      rw [zero ε (hno ε), zero ε' (hno ε')]
  let s : Gal(D.L/D.F) → Fin fr.k ⊕ Bool → ℤ := fun g y =>
    if sectionScalar fr.d (positionPrime t₁ y) 1 g -
      sectionScalar fr.d (positionPrime t₀ y) 1 g = 0 then 1 else -1
  let σ : Gal(D.L/D.F) → (Fin fr.k ⊕ Bool → Bool) → ℤ := fun g ε =>
    ((quadraticCharacter D.L (fr.twistAt (cornerAt t₀ t₁ ε)) g : ℤˣ) : ℤ)
  have hs : ∀ g y, s g y = 1 ∨ s g y = -1 := by
    intro g y
    simp only [s]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hσ1 : ∀ g ε, σ g ε = 1 ∨ σ g ε = -1 := by
    intro g ε
    simp only [σ]
    rcases Int.units_eq_one_or (quadraticCharacter D.L (fr.twistAt (cornerAt t₀ t₁ ε)) g)
      with h | h <;> simp [h]
  have hbit : ∀ g ε, quadraticBit D.L (fr.twistAt (cornerAt t₀ t₁ ε)) g =
      quadraticBit D.L fr.base g +
        ∑ y, sectionScalar fr.d (positionPrime (cornerAt t₀ t₁ ε) y) 1 g :=
    fun g ε => fr.quadraticBit_twistAt_position hS hsec (hadm ε) g
  have hsum : ∀ g ε y b, ∑ y', sectionScalar fr.d
      (positionPrime (cornerAt t₀ t₁ (Function.update ε y b)) y') 1 g =
      sectionScalar fr.d (positionPrime (if b then t₁ else t₀) y) 1 g +
        ∑ y' ∈ Finset.univ.erase y,
          sectionScalar fr.d (positionPrime (cornerAt t₀ t₁ ε) y') 1 g := by
    intro g ε y b
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), positionPrime_cornerAt,
      Function.update_self]
    congr 1
    · cases b <;> simp
    · refine Finset.sum_congr rfl fun y' hy' => ?_
      rw [positionPrime_cornerAt, positionPrime_cornerAt,
        Function.update_of_ne (Finset.ne_of_mem_erase hy')]
  have hsign : ∀ g y ε,
      σ g (Function.update ε y true) = s g y * σ g (Function.update ε y false) := by
    intro g y ε
    simp only [σ, s, quadraticCharacter_coe, hbit, hsum]
    exact sign_identity _ _ _ _
  suffices H : ∀ n (L : List (Fin fr.k ⊕ Bool)), L.length = n → L.Nodup → ∀ ε g,
      mixedDifference (fun ε => c ε g) L ε ∈
        powerMultiples (Residue D fr.d.lattice j) (min n j) by
    intro L hL ε g
    exact H _ L rfl hL ε g
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hlen hnd
    suffices K : ∀ r, r ≤ min n j → ∀ ε g, mixedDifference (fun ε => c ε g) L ε ∈
        powerMultiples (Residue D fr.d.lattice j) r from fun ε g => K _ le_rfl ε g
    intro r
    induction r with
    | zero => exact fun _ _ _ => mem_powerMultiples_zero _
    | succ r ihr =>
      intro hr ε g
      have hrn : r + 1 ≤ n := le_trans hr (min_le_left _ _)
      have hrj : r + 1 ≤ j := le_trans hr (min_le_right _ _)
      have hL0 : L ≠ [] := fun h => by
        rw [h, List.length_nil] at hlen
        omega
      rcases Nat.eq_zero_or_pos r with h0 | hpos
      · subst h0
        apply mem_powerMultiples_one hj
        let φ : Residue D fr.d.lattice j →+ Residue D fr.d.lattice 1 :=
          AddMonoidHom.mk' (residueMap D fr.d.lattice j 1) (residueMap_add hj)
        change φ _ = 0
        rw [← mixedDifference_map]
        exact mixedDifference_eq_zero_of_const (fun ε ε' => by
          simp only [φ, AddMonoidHom.mk'_apply, hcol]) hL0 ε
      · have hrj' : r < j := by omega
        have hsub : ∀ h, ∀ J : List (Fin fr.k ⊕ Bool), J.Sublist L → J.length < L.length →
            ∀ ε, mixedDifference (fun ε => c ε h) J ε ∈
              powerMultiples (Residue D fr.d.lattice j) (min (J.length + 0) j) := by
          intro h J hJ hJl ε
          rw [Nat.add_zero]
          exact ih J.length (hlen ▸ hJl) J rfl (hnd.sublist hJ) ε h
        have hle : powerMultiples (Residue D fr.d.lattice j) (min (L.length + 0) j) ≤
            powerMultiples (Residue D fr.d.lattice j) (r + 1) :=
          powerMultiples_antitone (by rw [Nat.add_zero, hlen]; exact hr)
        have hP : ∀ ε g, mixedDifference (fun ε => c ε g) L ε ∈
            powerMultiples (Residue D fr.d.lattice j) r := fun ε g => ihr (by omega) ε g
        let e : Gal(D.L/D.F) → Residue D fr.d.lattice 1 := fun g =>
          divideResidue r j (mixedDifference (fun ε => c ε g) L ε)
        have he : e = 0 := by
          refine hsep.1 e ?_ ?_ ?_ ?_
          · exact (isLocallyConstant_mixedDifference c (fun ε => (hc ε).1) L ε).comp
              (divideResidue r j)
          · intro g h
            have hcr : ∀ ε, c ε (g * h) = c ε g + residueHom hT j g (σ g ε • c ε h) := by
              intro ε
              rw [(hc ε).2.1 g h, map_zsmul, residueHom_apply]
              rfl
            have hw : mixedDifference (fun ε => σ g ε • c ε h) L ε -
                σ g (updateTrue L ε) • mixedDifference (fun ε => c ε h) L ε ∈
                  powerMultiples (Residue D fr.d.lattice j) (min (L.length + 0) j) :=
              mixedDifference_sign j (s g) (hs g) L hnd (σ g) (fun y _ ε => hsign g y ε)
                (fun ε => c ε h) 0 (hsub h) ε
            have hW := residueHom_mem_powerMultiples hT g (hle hw)
            have hEgh : mixedDifference (fun ε => c ε (g * h)) L ε =
                mixedDifference (fun ε => c ε g) L ε +
                  σ g (updateTrue L ε) • residueHom hT j g
                    (mixedDifference (fun ε => c ε h) L ε) +
                  residueHom hT j g (mixedDifference (fun ε => σ g ε • c ε h) L ε -
                    σ g (updateTrue L ε) • mixedDifference (fun ε => c ε h) L ε) := by
              rw [mixedDifference_congr hcr, mixedDifference_add, mixedDifference_map,
                map_sub, map_zsmul]
              abel
            have hD := zsmul_mem (residueHom_mem_powerMultiples hT g (hP ε h))
              (σ g (updateTrue L ε))
            show divideResidue r j _ = divideResidue r j _ + residueAction D fr.d.lattice 1 g
              (divideResidue r j _)
            rw [hEgh, divideResidue_add hrj' (add_mem (hP ε g) hD)
                (powerMultiples_antitone (Nat.le_succ r) hW),
              divideResidue_add hrj' (hP ε g) hD, divideResidue_eq_zero hrj hW,
              residueHom_apply, divideResidue_action hT hrj' _ (hσ1 g _) g (hP ε h), add_zero]
          · intro g hg
            obtain ⟨q, hqS, hqI, -, rfl⟩ := hg
            obtain ⟨y, hy⟩ := htame q hqS hqI
            show divideResidue r j _ = 0
            rw [mixedDifference_eq_zero_of_coord hy L hnd (by omega) ε]
            exact divideResidue_zero hrj'
          · intro g hg
            have hconst : ∀ ε, c ε g = ℓ.1 ⟨g, hg⟩ := fun ε =>
              congrFun (congrArg Prod.fst (hℓ ε)) ⟨g, hg⟩
            show divideResidue r j _ = 0
            rw [mixedDifference_eq_zero_of_const (fun ε ε' => by rw [hconst, hconst]) hL0 ε]
            exact divideResidue_zero hrj'
        exact mem_succ_of_divideResidue hrj (hP ε g) (congrFun he g)


end CubeFrame

end Cube

end B0198.Moment.Cube
