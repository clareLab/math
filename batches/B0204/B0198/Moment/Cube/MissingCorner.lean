module

public import B0198.Moment.Cube.CubeCompletion
public import B0198.Moment.Cube.PrefixExistence
public import B0198.Moment.Cube.UnramifiedLocal
public import B0198.Moment.Cube.TableData
public import B0198.Moment.Cube.SeparatingSet

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

section Vertices

def mixPoint : (n : ℕ) → (ax : Fin n → B0198.Sums.Axis) → (Fin n → Bool) →
    B0198.Sums.Points (axisList n ax) → B0198.Sums.Points (axisList n ax) →
    B0198.Sums.Points (axisList n ax)
  | 0, _, _, _, _ => ()
  | n + 1, ax, δ, x, y => B0198.Sums.join (if δ 0 then x.1 else y.1)
      (mixPoint n (fun i => ax i.succ) (fun i => δ i.succ) x.2 y.2)

theorem mixPoint_succ {n : ℕ} (ax : Fin (n + 1) → B0198.Sums.Axis) (δ : Fin (n + 1) → Bool)
    (x y : B0198.Sums.Points (axisList (n + 1) ax)) :
    mixPoint (n + 1) ax δ x y = B0198.Sums.join (if δ 0 then x.1 else y.1)
      (mixPoint n (fun i => ax i.succ) (fun i => δ i.succ) x.2 y.2) := rfl

theorem corners_iff : ∀ (n : ℕ) (ax : Fin n → B0198.Sums.Axis)
    (P : B0198.Sums.Points (axisList n ax) → Prop) (x y : B0198.Sums.Points (axisList n ax)),
    B0198.Sums.corners (axisList n ax) P x y ↔ ∀ δ, P (mixPoint n ax δ x y)
  | 0, _, _, _, _ => ⟨fun h _ => h, fun h => h fun i => i.elim0⟩
  | n + 1, ax, P, x, y => by
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    change (B0198.Sums.corners (axisList n fun i => ax i.succ)
        (fun z => P (B0198.Sums.join a z)) x y ∧
      B0198.Sums.corners (axisList n fun i => ax i.succ)
        (fun z => P (B0198.Sums.join b z)) x y) ↔
      ∀ δ : Fin (n + 1) → Bool, P (B0198.Sums.join (if δ 0 then a else b)
        (mixPoint n (fun i => ax i.succ) (fun i => δ i.succ) x y))
    rw [corners_iff n _ _ x y, corners_iff n _ _ x y]
    constructor
    · rintro ⟨h1, h2⟩ δ
      cases h : δ 0
      · simpa [h] using h2 fun i => δ i.succ
      · simpa [h] using h1 fun i => δ i.succ
    · intro h
      refine ⟨fun δ => ?_, fun δ => ?_⟩
      · simpa using h (Fin.cons true δ)
      · simpa using h (Fin.cons false δ)

theorem faces_iff : ∀ (n : ℕ) (ax : Fin n → B0198.Sums.Axis)
    (P : B0198.Sums.Points (axisList n ax) → Prop) (x y : B0198.Sums.Points (axisList n ax)),
    B0198.Sums.faces (axisList n ax) P x y ↔
      ∀ δ, δ ≠ (fun _ => true) → P (mixPoint n ax δ x y)
  | 0, _, _, _, _ => ⟨fun _ _ hδ => (hδ (funext fun i => i.elim0)).elim, fun _ => trivial⟩
  | n + 1, ax, P, x, y => by
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    change (B0198.Sums.faces (axisList n fun i => ax i.succ)
        (fun z => P (B0198.Sums.join a z)) x y ∧
      B0198.Sums.corners (axisList n fun i => ax i.succ)
        (fun z => P (B0198.Sums.join b z)) x y) ↔
      ∀ δ : Fin (n + 1) → Bool, δ ≠ (fun _ => true) → P (B0198.Sums.join
        (if δ 0 then a else b) (mixPoint n (fun i => ax i.succ) (fun i => δ i.succ) x y))
    rw [faces_iff n _ _ x y, corners_iff n _ _ x y]
    constructor
    · rintro ⟨h1, h2⟩ δ hδ
      cases h : δ 0
      · simpa [h] using h2 fun i => δ i.succ
      · have ht : (fun i : Fin n => δ i.succ) ≠ (fun _ => true) := by
          intro e
          apply hδ
          funext i
          cases i using Fin.cases with
          | zero => exact h
          | succ i => exact congrFun e i
        simpa [h] using h1 _ ht
    · intro h
      refine ⟨fun δ hδ => ?_, fun δ => ?_⟩
      · have hne : (Fin.cons true δ : Fin (n + 1) → Bool) ≠ (fun _ => true) := by
          intro e
          apply hδ
          funext i
          simpa using congrFun e i.succ
        simpa using h _ hne
      · have hne : (Fin.cons false δ : Fin (n + 1) → Bool) ≠ (fun _ => true) := by
          intro e
          simpa using congrFun e 0
        simpa using h _ hne

theorem pointValue_mixPoint : ∀ (n : ℕ) (ax : Fin n → B0198.Sums.Axis) (δ : Fin n → Bool)
    (x y : B0198.Sums.Points (axisList n ax)) (i : Fin n),
    pointValue n ax (mixPoint n ax δ x y) i =
      if δ i then pointValue n ax x i else pointValue n ax y i
  | 0, _, _, _, _, i => i.elim0
  | n + 1, ax, δ, x, y, i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact pointValue_mixPoint n (fun i => ax i.succ) (fun i => δ i.succ) x.2 y.2 i

end Vertices

section Residues

variable {D : Datum} {T : Set (Space D.n)}

theorem eq_zero_of_mem_powerMultiples {j : ℕ} {x : Residue D T j}
    (h : x ∈ powerMultiples (Residue D T j) j) : x = 0 := by
  obtain ⟨u, rfl⟩ := (mem_powerMultiples_iff_mk x).mp h
  exact (mem_scaled_iff j _).mpr ⟨u, u.2, by rw [AddSubgroup.coe_nsmul]⟩

theorem residueMap_missingValue {ι : Type} [Fintype ι] [DecidableEq ι] {j l : ℕ} (h : l ≤ j)
    (c : (ι → Bool) → Residue D T j) :
    residueMap D T j l (missingValue c) = missingValue fun ε => residueMap D T j l (c ε) :=
  (missingValue_map (AddMonoidHom.mk' (residueMap D T j l) (residueMap_add h)) c).symm

theorem localAllowed_sub {d : LowDatum D} {m : ℕ} {a : SquareClass D.F} {v : Place D.F}
    {x x' : decomposition D.L v → Residue D d.lattice m} (hx : x ∈ localAllowed d m a v)
    (hx' : x' ∈ localAllowed d m a v) : (fun g => x g - x' g) ∈ localAllowed d m a v := by
  obtain ⟨u, hu1, hu2, hu, hxu⟩ := hx
  obtain ⟨u', hu1', hu2', hu', hxu'⟩ := hx'
  refine ⟨u - u', fun ho => ?_, fun ho => ?_, fun g => sub_mem (hu g) (hu' g), fun g => ?_⟩
  · rw [Submodule.Quotient.mk_sub]
    exact sub_mem (hu1 ho) (hu1' ho)
  · rw [Submodule.Quotient.mk_sub, hu2 ho, hu2' ho, sub_self]
  · change x g - x' g = _
    rw [hxu g, hxu' g]
    exact (QuotientAddGroup.mk_sub _ _ _).symm

theorem zero_mem_localAllowed (d : LowDatum D) (m : ℕ) (a : SquareClass D.F) (v : Place D.F) :
    (0 : decomposition D.L v → Residue D d.lattice m) ∈ localAllowed d m a v := by
  refine ⟨0, fun _ => ?_, fun _ => ?_, ⟨fun _ => zero_mem _, fun g => ?_⟩⟩
  · rw [Submodule.Quotient.mk_zero]
    exact zero_mem _
  · exact Submodule.Quotient.mk_zero _
  · exact (QuotientAddGroup.mk_zero _).symm

def localSubgroup (d : LowDatum D) (m : ℕ) (a : SquareClass D.F) (v : Place D.F) :
    AddSubgroup (decomposition D.L v → Residue D d.lattice m) where
  carrier := localAllowed d m a v
  zero_mem' := zero_mem_localAllowed d m a v
  add_mem' := by
    intro x y hx hy
    have h := localAllowed_sub hx (localAllowed_sub (zero_mem_localAllowed d m a v) hy)
    have e : (fun g => x g - ((0 : decomposition D.L v → Residue D d.lattice m) g - y g)) =
        x + y := by
      funext g
      simp
    rwa [e] at h
  neg_mem' := by
    intro x hx
    have h := localAllowed_sub (zero_mem_localAllowed d m a v) hx
    have e : (fun g => (0 : decomposition D.L v → Residue D d.lattice m) g - x g) = -x := by
      funext g
      simp
    rwa [e] at h

theorem localAllowed_congr {d : LowDatum D} {m : ℕ} {a a' : SquareClass D.F} {v : Place D.F}
    (h : ∀ g : decomposition D.L v, quadraticCharacter D.L a g.1 = quadraticCharacter D.L a' g.1) :
    localAllowed d m a v = localAllowed d m a' v := by
  have hψ : (quadraticCharacter D.L a).comp (decomposition D.L v).subtype =
      (quadraticCharacter D.L a').comp (decomposition D.L v).subtype := MonoidHom.ext h
  unfold localAllowed
  rw [hψ]

end Residues

section Corners

variable {k : ℕ} {F : Type} [Field F] [NumberField F]

theorem cornerAt_top (t₀ t₁ : ActiveTuple k F) : cornerAt t₀ t₁ (fun _ => true) = t₁ :=
  activeTuple_ext fun y => by
    rw [positionPrime_cornerAt]
    simp

theorem positionPrime_cornerAt_true {t₀ t₁ : ActiveTuple k F} {ε : Fin k ⊕ Bool → Bool}
    {y : Fin k ⊕ Bool} (h : ε y = true) :
    positionPrime (cornerAt t₀ t₁ ε) y = positionPrime t₁ y := by
  rw [positionPrime_cornerAt, ite_eq_left h]

theorem positionPrime_cornerAt_false {t₀ t₁ : ActiveTuple k F} {ε : Fin k ⊕ Bool → Bool}
    {y : Fin k ⊕ Bool} (h : ε y = false) :
    positionPrime (cornerAt t₀ t₁ ε) y = positionPrime t₀ y := by
  rw [positionPrime_cornerAt, h]
  rfl

theorem cornerAt_update_of_eq {t₀ t₁ : ActiveTuple k F} {y : Fin k ⊕ Bool}
    (h : positionPrime t₀ y = positionPrime t₁ y) :
    cornerAt t₀ t₁ (Function.update (fun _ => true) y false) = t₁ :=
  activeTuple_ext fun z => by
    rw [positionPrime_cornerAt]
    by_cases hz : z = y
    · subst hz
      simp [h]
    · simp [Function.update_of_ne hz]

theorem update_ne_top (y : Fin k ⊕ Bool) :
    Function.update (fun _ => true) y false ≠ (fun _ : Fin k ⊕ Bool => true) := by
  intro e
  simpa using congrFun e y

theorem exists_ne_ne (hk : 1 ≤ k) (a b : Fin k ⊕ Bool) : ∃ z, z ≠ a ∧ z ≠ b := by
  rcases a with a | a <;> rcases b with b | b
  · exact ⟨.inr false, by simp, by simp⟩
  · exact ⟨.inr (!b), by simp, by cases b <;> simp⟩
  · exact ⟨.inr (!a), by cases a <;> simp, by simp⟩
  · exact ⟨.inl ⟨0, hk⟩, by simp, by simp⟩

end Corners

variable {D : Datum}

namespace CubeFrame

variable (fr : CubeFrame D)

def posIndex : Position fr → Fin fr.k ⊕ Bool
  | .inl _ => .inr false
  | .inr y => y

theorem primeAt_cornerAt_of {t₀ t₁ : ActiveTuple fr.k D.F} {ε : Fin fr.k ⊕ Bool → Bool}
    {P : Position fr} (h : ∀ y, P = .inr y → ε y = true) :
    fr.primeAt (cornerAt t₀ t₁ ε) P = fr.primeAt t₁ P := by
  rcases P with p | y
  · rfl
  · rw [fr.primeAt_inr, fr.primeAt_inr, positionPrime_cornerAt_true (h y rfl)]

theorem exists_corner_pair (hk : 1 ≤ fr.k) (P Q : Position fr) :
    ∃ ε : Fin fr.k ⊕ Bool → Bool, ε ≠ (fun _ => true) ∧ ∀ t₀ t₁ : ActiveTuple fr.k D.F,
      fr.primeAt (cornerAt t₀ t₁ ε) P = fr.primeAt t₁ P ∧
        fr.primeAt (cornerAt t₀ t₁ ε) Q = fr.primeAt t₁ Q := by
  obtain ⟨z, hzP, hzQ⟩ := exists_ne_ne hk (fr.posIndex P) (fr.posIndex Q)
  refine ⟨Function.update (fun _ => true) z false, update_ne_top z, fun t₀ t₁ => ⟨?_, ?_⟩⟩
  · refine fr.primeAt_cornerAt_of ?_
    rintro y rfl
    have hy : y ≠ z := fun e => hzP (by subst e; rfl)
    rw [Function.update_of_ne hy]
  · refine fr.primeAt_cornerAt_of ?_
    rintro y rfl
    have hy : y ≠ z := fun e => hzQ (by subst e; rfl)
    rw [Function.update_of_ne hy]

theorem admissible_top (hk : 1 ≤ fr.k) {t₀ t₁ : ActiveTuple fr.k D.F}
    (h : ∀ ε, ε ≠ (fun _ => true) → fr.IsAdmissible (cornerAt t₀ t₁ ε)) :
    fr.IsAdmissible t₁ := by
  refine ⟨fun i => ?_, ?_, ?_, fun P Q hPQ => ?_, ?_⟩
  · obtain ⟨ε, hε, hP⟩ := fr.exists_corner_pair hk (.inr (.inl i)) (.inr (.inl i))
    have e : (cornerAt t₀ t₁ ε).1 i = t₁.1 i := (hP t₀ t₁).1
    have := (h ε hε).1 i
    rwa [e] at this
  · obtain ⟨ε, hε, hP⟩ := fr.exists_corner_pair hk (.inr (.inr false)) (.inr (.inr false))
    have e : (cornerAt t₀ t₁ ε).2.1 = t₁.2.1 := (hP t₀ t₁).1
    have := (h ε hε).2.1
    rwa [e] at this
  · obtain ⟨ε, hε, hP⟩ := fr.exists_corner_pair hk (.inr (.inr true)) (.inr (.inr true))
    have e : (cornerAt t₀ t₁ ε).2.2 = t₁.2.2 := (hP t₀ t₁).1
    have := (h ε hε).2.2.1
    rwa [e] at this
  · obtain ⟨ε, hε, hP⟩ := fr.exists_corner_pair hk P Q
    obtain ⟨e1, e2⟩ := hP t₀ t₁
    exact (h ε hε).2.2.2.1 (by rw [e1, e2]; exact hPQ)
  · obtain ⟨ε, hε, -⟩ := fr.exists_corner_pair hk (.inr (.inr false)) (.inr (.inr false))
    exact (h ε hε).2.2.2.2

theorem table_top (hk : 1 ≤ fr.k) {spec : Specification fr} {t₀ t₁ : ActiveTuple fr.k D.F}
    (tab : PrimeIdeal D.F → PrimeIdeal D.F → TableEntry fr)
    (h : ∀ ε, ε ≠ (fun _ => true) → ∀ P Q, tab (fr.primeAt (cornerAt t₀ t₁ ε) P)
      (fr.primeAt (cornerAt t₀ t₁ ε) Q) = spec.table P Q) :
    ∀ P Q, tab (fr.primeAt t₁ P) (fr.primeAt t₁ Q) = spec.table P Q := by
  intro P Q
  obtain ⟨ε, hε, hP⟩ := fr.exists_corner_pair hk P Q
  obtain ⟨e1, e2⟩ := hP t₀ t₁
  rw [← e1, ← e2]
  exact h ε hε P Q

variable {fr}

theorem positionPrime_injective {t : ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t)
    {y y' : Fin fr.k ⊕ Bool} (h : positionPrime t y = positionPrime t y') : y = y' :=
  Sum.inr_injective (ht.2.2.2.1 (by rw [fr.primeAt_inr, fr.primeAt_inr]; exact h))

theorem positionPrime_ne_inactive {t : ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t)
    (y : Fin fr.k ⊕ Bool) : positionPrime t y ∉ fr.inactive := by
  intro hp
  have h := ht.2.2.2.1 ((fr.primeAt_inr t y).trans rfl :
    fr.primeAt t (.inr y) = fr.primeAt t (.inl ⟨_, hp⟩))
  cases h

theorem positionPrime_not_mem {t : ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t)
    (y : Fin fr.k ⊕ Bool) : positionPrime t y ∉ enlargedSet D := by
  rw [← fr.primeAt_inr t y]
  exact fr.primeAt_not_mem ht _

theorem positionPrime_zero_injective {t₀ t₁ : ActiveTuple fr.k D.F}
    (hadm : ∀ ε, ε ≠ (fun _ => true) → fr.IsAdmissible (cornerAt t₀ t₁ ε))
    {y y' : Fin fr.k ⊕ Bool} (h : positionPrime t₀ y = positionPrime t₀ y') : y = y' := by
  have hne : (fun _ => false) ≠ (fun _ : Fin fr.k ⊕ Bool => true) := by
    intro e
    simpa using congrFun e (.inr false)
  refine positionPrime_injective (hadm _ hne) ?_
  simp only [positionPrime_cornerAt, Bool.false_eq_true, ↓reduceIte]
  exact h

theorem positionPrime_ne_of_corner {t₀ t₁ : ActiveTuple fr.k D.F}
    (hadm : ∀ ε, ε ≠ (fun _ => true) → fr.IsAdmissible (cornerAt t₀ t₁ ε))
    (hne : ∀ y, positionPrime t₀ y ≠ positionPrime t₁ y) (y y' : Fin fr.k ⊕ Bool) :
    positionPrime t₀ y ≠ positionPrime t₁ y' := by
  by_cases hyy : y = y'
  · subst hyy
    exact hne y
  · intro e
    have h1 : positionPrime (cornerAt t₀ t₁ (Function.update (fun _ => true) y false)) y =
        positionPrime t₀ y := positionPrime_cornerAt_false (Function.update_self _ _ _)
    have h2 : positionPrime (cornerAt t₀ t₁ (Function.update (fun _ => true) y false)) y' =
        positionPrime t₁ y' :=
      positionPrime_cornerAt_true (by rw [Function.update_of_ne fun h => hyy h.symm])
    exact hyy (positionPrime_injective (hadm _ (update_ne_top y)) (h1.trans (e.trans h2.symm)))

theorem character_inertia_of_avoid (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) {q : PrimeIdeal D.F} (hqS : q ∉ enlargedSet D)
    (hqi : q ∉ fr.inactive) (hav : ∀ y, positionPrime t y ≠ q) {g : Gal(D.L/D.F)}
    (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) :
    quadraticCharacter D.L (fr.twistAt t) g = 1 :=
  fr.quadraticCharacter_twistAt_inertia hS hsec t ht q hqS hqi (fun i e => hav (.inl i) e.symm)
    (fun e => hav (.inr false) e.symm) (fun e => hav (.inr true) e.symm) hg

open scoped Classical in
theorem strictLabel_local (m : ℕ) (t : ActiveTuple fr.k D.F)
    (θ : Gal(D.L/D.F) → Residue D fr.d.lattice m) (v : Place D.F) (g : decomposition D.L v) :
    (fr.strictLabel m t θ).2.1 v g =
      if IsOld (enlargedSet D) v ∨ ∃ p ∈ fr.inactive, v = .inl p then θ g.1 else 0 := rfl

theorem missing_mem_representatives (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hsep : IsSeparating fr.d (fr.inactive : Set (PrimeIdeal D.F))
      ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))))
    {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ fr.k + 1) {t₀ t₁ : ActiveTuple fr.k D.F}
    (hne : ∀ y, positionPrime t₀ y ≠ positionPrime t₁ y)
    (hadm : ∀ ε, ε ≠ (fun _ => true) → fr.IsAdmissible (cornerAt t₀ t₁ ε))
    (hadm₁ : fr.IsAdmissible t₁)
    (hold : ∀ ε, ε ≠ (fun _ => true) → ∀ v : Place D.F,
      (IsOld (enlargedSet D) v ∨ ∃ p ∈ fr.inactive, v = .inl p) →
        localAllowed fr.d j (fr.twistAt (cornerAt t₀ t₁ ε)) v =
          localAllowed fr.d j (fr.twistAt t₁) v)
    (hpos : ∀ ε, ε ≠ (fun _ => true) → ∀ y, ε y = true →
      ∀ g : decomposition D.L (.inl (positionPrime t₁ y)),
        quadraticCharacter D.L (fr.twistAt (cornerAt t₀ t₁ ε)) g.1 =
          quadraticCharacter D.L (fr.twistAt t₁) g.1)
    (c : (Fin fr.k ⊕ Bool → Bool) → Gal(D.L/D.F) → Residue D fr.d.lattice j)
    (hc : ∀ ε, ε ≠ (fun _ => true) →
      c ε ∈ representatives fr.d j (fr.twistAt (cornerAt t₀ t₁ ε)))
    (ℓ : fr.StrictLabel j)
    (hℓ : ∀ ε, ε ≠ (fun _ => true) → fr.strictLabel j (cornerAt t₀ t₁ ε) (c ε) = ℓ)
    (hcol : ∀ ε, ε ≠ (fun _ => true) →
      ∀ g, residueMap D fr.d.lattice j 1 (c ε g) = fr.d.column g) :
    (fun g => missingValue fun ε => c ε g) ∈ representatives fr.d j (fr.twistAt t₁) ∧
      fr.strictLabel j t₁ (fun g => missingValue fun ε => c ε g) = ℓ := by
  have hT := lowLattice_stable fr.d
  set cT : Gal(D.L/D.F) → Residue D fr.d.lattice j := fun g => missingValue fun ε => c ε g
    with hcT
  obtain ⟨ĉ, hĉ, hĉtop⟩ : ∃ ĉ : (Fin fr.k ⊕ Bool → Bool) → Gal(D.L/D.F) →
      Residue D fr.d.lattice j, (∀ ε, ε ≠ (fun _ => true) → ĉ ε = c ε) ∧
        ĉ (fun _ => true) = cT :=
    ⟨Function.update c (fun _ => true) cT, fun ε hε => Function.update_of_ne hε _ _,
      Function.update_self _ _ _⟩
  have hsum0 : ∀ g, ∑ ε, cornerParity ε • ĉ ε g = 0 := by
    intro g
    have e : ∀ ε, ĉ ε g = Function.update (fun ε => c ε g) (fun _ => true) (cT g) ε := by
      intro ε
      by_cases hε : ε = fun _ => true
      · rw [hε, hĉtop, Function.update_self]
      · rw [hĉ ε hε, Function.update_of_ne hε]
    simp only [e]
    exact sum_cornerParity_missing fun ε => c ε g
  have hlenAll : (Finset.univ : Finset (Fin fr.k ⊕ Bool)).toList.length = fr.k + 2 := by
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_bool]
  have hface : ∀ y g, ∑ ε ∈ Finset.univ.filter (fun ε : Fin fr.k ⊕ Bool → Bool => ε y = false),
      cornerParity ε • c ε g = 0 := by
    intro y g
    rw [sum_face_eq (fun ε => c ε g) y (ε₀ := fun _ => false) rfl, neg_eq_zero]
    have hlen : (faceList y).length = fr.k + 1 := by
      rw [length_faceList, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      rfl
    have hm := fr.face_mem_powerMultiples hS hsec hsep hj t₀ t₁ hadm c hc ℓ hℓ hcol _
      (faceList_nodup y) (fun _ => false) (not_mem_faceList y) rfl g
    rw [hlen, min_eq_right hjk] at hm
    exact eq_zero_of_mem_powerMultiples hm
  have hmissing : ∀ y g, cT g = -∑ ε ∈ (Finset.univ.erase (fun _ => true)).filter
      (fun ε : Fin fr.k ⊕ Bool → Bool => ε y = true), cornerParity ε • c ε g :=
    fun y g => missingValue_face y (hface y g)
  have hadmAll : ∀ ε, fr.IsAdmissible (cornerAt t₀ t₁ ε) := by
    intro ε
    by_cases hε : ε = fun _ => true
    · rw [hε, cornerAt_top]
      exact hadm₁
    · exact hadm ε hε
  have hcross : ∀ g h, cT (g * h) = cT g +
      twistedAction D fr.d.lattice j (fr.twistAt t₁) g (cT h) := by
    intro g h
    obtain ⟨σ, hσdef⟩ : ∃ σ : (Fin fr.k ⊕ Bool → Bool) → ℤ, ∀ ε,
        σ ε = ((quadraticCharacter D.L (fr.twistAt (cornerAt t₀ t₁ ε)) g : ℤˣ) : ℤ) :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨s, hsdef⟩ : ∃ s : Fin fr.k ⊕ Bool → ℤ, ∀ y,
        s y = if sectionScalar fr.d (positionPrime t₁ y) 1 g -
          sectionScalar fr.d (positionPrime t₀ y) 1 g = 0 then 1 else -1 :=
      ⟨_, fun _ => rfl⟩
    have hs : ∀ y, s y = 1 ∨ s y = -1 := by
      intro y
      rw [hsdef]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hbit : ∀ ε, quadraticBit D.L (fr.twistAt (cornerAt t₀ t₁ ε)) g =
        quadraticBit D.L fr.base g +
          ∑ y, sectionScalar fr.d (positionPrime (cornerAt t₀ t₁ ε) y) 1 g :=
      fun ε => fr.quadraticBit_twistAt_position hS hsec (hadmAll ε) g
    have hsum : ∀ ε y b, ∑ y', sectionScalar fr.d
        (positionPrime (cornerAt t₀ t₁ (Function.update ε y b)) y') 1 g =
        sectionScalar fr.d (positionPrime (if b then t₁ else t₀) y) 1 g +
          ∑ y' ∈ Finset.univ.erase y,
            sectionScalar fr.d (positionPrime (cornerAt t₀ t₁ ε) y') 1 g := by
      intro ε y b
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), positionPrime_cornerAt,
        Function.update_self]
      congr 1
      · cases b <;> simp
      · refine Finset.sum_congr rfl fun y' hy' => ?_
        rw [positionPrime_cornerAt, positionPrime_cornerAt,
          Function.update_of_ne (Finset.ne_of_mem_erase hy')]
    have hsign : ∀ y ε, σ (Function.update ε y true) = s y * σ (Function.update ε y false) := by
      intro y ε
      simp only [hσdef, hsdef, quadraticCharacter_coe, hbit, hsum]
      exact sign_identity _ _ _ _
    have hfaces : ∀ J : List (Fin fr.k ⊕ Bool),
        J.Sublist (Finset.univ : Finset (Fin fr.k ⊕ Bool)).toList →
        J.length < (Finset.univ : Finset (Fin fr.k ⊕ Bool)).toList.length → ∀ ε,
        (∃ y ∈ (Finset.univ : Finset (Fin fr.k ⊕ Bool)).toList, y ∉ J ∧ ε y = false) →
        mixedDifference (fun ε => ĉ ε h) J ε ∈
          powerMultiples (Residue D fr.d.lattice j) (min (J.length + 0) j) := by
      rintro J hJ - ε ⟨y, -, hyJ, hεy⟩
      rw [Nat.add_zero]
      exact fr.face_mem_powerMultiples hS hsec hsep hj t₀ t₁ hadm ĉ
        (fun ε hε => by rw [hĉ ε hε]; exact hc ε hε) ℓ
        (fun ε hε => by rw [hĉ ε hε]; exact hℓ ε hε)
        (fun ε hε g => by rw [hĉ ε hε]; exact hcol ε hε g) J
        ((Finset.nodup_toList _).sublist hJ) ε hyJ hεy h
    have hw := mixedDifference_sign_of_face j s hs _ (Finset.nodup_toList _) σ
      (fun y _ ε => hsign y ε) (fun ε => ĉ ε h) 0 hfaces (fun _ => true)
    rw [hlenAll, Nat.add_zero, min_eq_right (by omega)] at hw
    have hw0 := eq_zero_of_mem_powerMultiples hw
    rw [← sum_eq_mixedDifference, ← sum_eq_mixedDifference, hsum0 h, smul_zero,
      sub_zero] at hw0
    have hσc : missingValue (fun ε => σ ε • c ε h) = σ (fun _ => true) • cT h := by
      rw [missingValue_eq_of_sum (c := fun ε => σ ε • c ε h) (u := fun ε => σ ε • ĉ ε h) hw0
        (fun ε hε => by rw [hĉ ε hε]), hĉtop]
    have hcr : ∀ ε, ε ≠ (fun _ => true) →
        c ε (g * h) = c ε g + residueHom hT j g (σ ε • c ε h) := by
      intro ε hε
      rw [(hc ε hε).2.1 g h, map_zsmul, residueHom_apply, hσdef]
      rfl
    show missingValue (fun ε => c ε (g * h)) = missingValue (fun ε => c ε g) + _
    rw [missingValue_congr hcr, missingValue_add, missingValue_map (residueHom hT j g), hσc,
      map_zsmul, residueHom_apply, hσdef, cornerAt_top]
    rfl
  have hlc : IsLocallyConstant cT := by
    have h1 := isLocallyConstant_finset_sum (Finset.univ.erase fun _ => true)
      (fun ε g => cornerParity ε • c ε g) fun ε hε =>
        (hc ε (Finset.ne_of_mem_erase hε)).1.comp fun x => cornerParity ε • x
    exact h1.comp fun x => -x
  have hloc : ∀ v, (fun g : decomposition D.L v => cT g.1) ∈
      localAllowed fr.d j (fr.twistAt t₁) v := by
    have old : ∀ v, (IsOld (enlargedSet D) v ∨ ∃ p ∈ fr.inactive, v = .inl p) →
        (fun g : decomposition D.L v => cT g.1) ∈ localAllowed fr.d j (fr.twistAt t₁) v := by
      intro v hv
      have e : (fun g : decomposition D.L v => cT g.1) =
          missingValue fun ε (g : decomposition D.L v) => c ε g.1 := by
        funext g
        exact (missingValue_apply (fun ε (g : decomposition D.L v) => c ε g.1) g).symm
      rw [e]
      refine missingValue_mem (localSubgroup fr.d j (fr.twistAt t₁) v) fun ε hε => ?_
      show _ ∈ localAllowed fr.d j (fr.twistAt t₁) v
      rw [← hold ε hε v hv]
      exact (hc ε hε).2.2 v
    rintro (q | w)
    · by_cases hqS : q ∈ enlargedSet D
      · exact old _ (Or.inl hqS)
      by_cases hqI : q ∈ fr.inactive
      · exact old _ (Or.inr ⟨q, hqI, rfl⟩)
      by_cases hq1 : ∃ y, positionPrime t₁ y = q
      · obtain ⟨y, rfl⟩ := hq1
        have e : (fun g : decomposition D.L (.inl (positionPrime t₁ y)) => cT g.1) =
            -∑ ε ∈ (Finset.univ.erase (fun _ => true)).filter
              (fun ε : Fin fr.k ⊕ Bool → Bool => ε y = true),
              cornerParity ε •
                fun g : decomposition D.L (.inl (positionPrime t₁ y)) => c ε g.1 := by
          funext g
          rw [hmissing y g.1]
          simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply]
        rw [e]
        show _ ∈ localSubgroup fr.d j (fr.twistAt t₁) _
        refine neg_mem (sum_mem fun ε hε => zsmul_mem ?_ _)
        obtain ⟨hε1, hεy⟩ := Finset.mem_filter.mp hε
        have hε1 := Finset.ne_of_mem_erase hε1
        show _ ∈ localAllowed fr.d j (fr.twistAt t₁) _
        rw [← localAllowed_congr (hpos ε hε1 y hεy)]
        exact (hc ε hε1).2.2 _
      · simp only [not_exists] at hq1
        obtain ⟨y₀, hy₀⟩ : ∃ y₀, ∀ y, positionPrime t₀ y = q → y = y₀ := by
          by_cases hex : ∃ y, positionPrime t₀ y = q
          · obtain ⟨y₀, h₀⟩ := hex
            exact ⟨y₀, fun y hy => positionPrime_zero_injective hadm (hy.trans h₀.symm)⟩
          · exact ⟨.inr false, fun y hy => absurd ⟨y, hy⟩ hex⟩
        have havoid : ∀ ε : Fin fr.k ⊕ Bool → Bool, ε y₀ = true →
            ∀ z, positionPrime (cornerAt t₀ t₁ ε) z ≠ q := by
          intro ε hε z
          rw [positionPrime_cornerAt]
          split_ifs with hz
          · exact hq1 z
          · intro e
            have := hy₀ z e
            subst this
            exact hz hε
        have hzero : ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), cT g = 0 := by
          intro g hg
          rw [hmissing y₀ g]
          refine neg_eq_zero.mpr (Finset.sum_eq_zero fun ε hε => ?_)
          obtain ⟨hε1, hεy⟩ := Finset.mem_filter.mp hε
          have hε1 := Finset.ne_of_mem_erase hε1
          rw [representative_inertia_eq_zero fr.d j _ (hc ε hε1) q (fun h => hqS (hS.1 h)) hg
            (character_inertia_of_avoid hS hsec (hadm ε hε1) hqS hqI (havoid ε hεy) hg),
            smul_zero]
        exact unramified_mem_localAllowed fr.d j (fr.twistAt t₁) q (fun h => hqS (hS.1 h))
          (fun g hg => character_inertia_of_avoid hS hsec hadm₁ hqS hqI hq1 hg) _
          (hlc.comp_continuous continuous_subtype_val) (fun g h => hcross g.1 h.1)
          (fun g hg => hzero g.1 hg)
    · exact old _ (Or.inl trivial)
  refine ⟨⟨hlc, hcross, hloc⟩, ?_⟩
  have hε₁ := update_ne_top (k := fr.k) (.inr false)
  have htame : ∀ y, cT (selTau D.L (positionPrime t₁ y)) = labelAt fr ℓ y := by
    intro y
    have hcard : 2 ≤ Fintype.card (Fin fr.k ⊕ Bool) := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      omega
    refine missingValue_coord y hcard (labelAt fr ℓ y) fun ε hε => ?_
    cases hεy : ε y
    · rw [ite_eq_right Bool.false_ne_true]
      have hav : ∀ z, positionPrime (cornerAt t₀ t₁ ε) z ≠ positionPrime t₁ y := by
        intro z
        rw [positionPrime_cornerAt]
        split_ifs with hz
        · intro e
          have := positionPrime_injective hadm₁ e
          subst this
          rw [hεy] at hz
          exact Bool.false_ne_true hz
        · exact positionPrime_ne_of_corner hadm hne z y
      have hq := positionPrime_not_mem hadm₁ y
      have hτ := (selTau_spec (L := D.L) _ (odd_of_not_mem_enlargedSet hS hq)).1
      exact representative_inertia_eq_zero fr.d j _ (hc ε hε) _ (fun h => hq (hS.1 h)) hτ
        (character_inertia_of_avoid hS hsec (hadm ε hε) hq
          (positionPrime_ne_inactive hadm₁ y) hav hτ)
    · rw [ite_eq_left rfl]
      have := fr.strictLabel_position (hℓ ε hε) y
      rwa [positionPrime_cornerAt_true hεy] at this
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · funext g
    exact missingValue_const _ fun ε hε => congrFun (congrArg Prod.fst (hℓ ε hε)) g
  · funext v g
    rw [strictLabel_local]
    have hv : ∀ ε, ε ≠ (fun _ => true) → (fr.strictLabel j (cornerAt t₀ t₁ ε) (c ε)).2.1 v g =
        ℓ.2.1 v g := fun ε hε => congrFun (congrFun (congrArg (fun l => l.2.1) (hℓ ε hε)) v) g
    by_cases hcond : IsOld (enlargedSet D) v ∨ ∃ p ∈ fr.inactive, v = .inl p
    · rw [ite_eq_left hcond]
      refine missingValue_const _ fun ε hε => ?_
      have := hv ε hε
      rwa [strictLabel_local, ite_eq_left hcond] at this
    · rw [ite_eq_right hcond]
      have := hv _ hε₁
      rwa [strictLabel_local, ite_eq_right hcond] at this
  · funext i
    exact htame (.inl i)
  · exact htame (.inr false)
  · exact htame (.inr true)

end CubeFrame

end B0198.Moment.Cube
