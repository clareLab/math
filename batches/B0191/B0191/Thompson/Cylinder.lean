module

public import B0191.Statements.Groups

@[expose] public section

namespace B0191

open Statements

noncomputable section

def tailSeq (n : ℕ) (x : ℕ → Bool) : ℕ → Bool := fun i => x (i + n)

def initialSegment (n : ℕ) (x : ℕ → Bool) : List Bool := List.ofFn fun i : Fin n => x i

def InCylinder (p : List Bool) (x : ℕ → Bool) : Prop := ∃ y, x = prefixAppend p y

def Incomparable (a b : List Bool) : Prop := ¬ a <+: b ∧ ¬ b <+: a

def ReplacesPrefix (g : Equiv.Perm (ℕ → Bool)) (a b : List Bool) : Prop :=
  ∀ y, g (prefixAppend a y) = prefixAppend b y

theorem perm_inv_apply_self (g : Equiv.Perm (ℕ → Bool)) (x : ℕ → Bool) : g⁻¹ (g x) = x :=
  g.symm_apply_apply x

theorem perm_apply_inv_self (g : Equiv.Perm (ℕ → Bool)) (x : ℕ → Bool) : g (g⁻¹ x) = x :=
  g.apply_symm_apply x

theorem prefixAppend_lt {p : List Bool} {i : ℕ} (y : ℕ → Bool) (h : i < p.length) :
    prefixAppend p y i = p[i] := by
  simp [prefixAppend, h]

theorem prefixAppend_ge {p : List Bool} {i : ℕ} (y : ℕ → Bool) (h : p.length ≤ i) :
    prefixAppend p y i = y (i - p.length) := by
  simp [prefixAppend, Nat.not_lt.mpr h]

theorem prefixAppend_nil (y : ℕ → Bool) : prefixAppend [] y = y := by
  funext i
  simp [prefixAppend]

theorem prefixAppend_append (p q : List Bool) (y : ℕ → Bool) :
    prefixAppend p (prefixAppend q y) = prefixAppend (p ++ q) y := by
  funext i
  by_cases h1 : i < p.length
  · have h2 : i < (p ++ q).length := by simp; omega
    rw [prefixAppend_lt _ h1, prefixAppend_lt _ h2, List.getElem_append_left h1]
  · by_cases h3 : i - p.length < q.length
    · have h2 : i < (p ++ q).length := by simp; omega
      rw [prefixAppend_ge _ (Nat.le_of_not_lt h1), prefixAppend_lt _ h3, prefixAppend_lt _ h2,
        List.getElem_append_right (Nat.le_of_not_lt h1)]
    · have h2 : (p ++ q).length ≤ i := by simp; omega
      rw [prefixAppend_ge _ (Nat.le_of_not_lt h1), prefixAppend_ge _ (Nat.le_of_not_lt h3),
        prefixAppend_ge _ h2, List.length_append, Nat.sub_sub]

theorem tailSeq_prefixAppend (p : List Bool) (y : ℕ → Bool) :
    tailSeq p.length (prefixAppend p y) = y := by
  funext i
  simp [tailSeq, prefixAppend]

theorem length_initialSegment (n : ℕ) (x : ℕ → Bool) : (initialSegment n x).length = n := by
  simp [initialSegment]

theorem prefixAppend_initialSegment (n : ℕ) (x : ℕ → Bool) :
    prefixAppend (initialSegment n x) (tailSeq n x) = x := by
  funext i
  by_cases h : i < n
  · have h' : i < (initialSegment n x).length := by rw [length_initialSegment]; exact h
    rw [prefixAppend_lt _ h']
    simp [initialSegment]
  · have h' : (initialSegment n x).length ≤ i := by rw [length_initialSegment]; omega
    rw [prefixAppend_ge _ h', length_initialSegment]
    simp only [tailSeq]
    congr 1
    omega

theorem prefixAppend_injective (p : List Bool) : Function.Injective (prefixAppend p) := by
  intro y z h
  rw [← tailSeq_prefixAppend p y, h, tailSeq_prefixAppend]

theorem prefix_of_prefixAppend_eq {p q : List Bool} {y z : ℕ → Bool}
    (h : prefixAppend p y = prefixAppend q z) (hl : p.length ≤ q.length) : p <+: q := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  have h3 : i < q.length := by omega
  have := congrFun h i
  rw [prefixAppend_lt _ h1, prefixAppend_lt _ h3] at this
  rw [this, List.getElem_take]

theorem exists_eq_append_of_prefixAppend_eq {p q : List Bool} {y z : ℕ → Bool}
    (h : prefixAppend p y = prefixAppend q z) (hl : p.length ≤ q.length) :
    ∃ r, q = p ++ r ∧ y = prefixAppend r z := by
  obtain ⟨r, rfl⟩ := prefix_of_prefixAppend_eq h hl
  refine ⟨r, rfl, ?_⟩
  rw [← prefixAppend_append] at h
  exact prefixAppend_injective p h

theorem prefix_or_prefix_of_prefixAppend_eq {p q : List Bool} {y z : ℕ → Bool}
    (h : prefixAppend p y = prefixAppend q z) : p <+: q ∨ q <+: p := by
  rcases le_total p.length q.length with hl | hl
  · exact Or.inl (prefix_of_prefixAppend_eq h hl)
  · exact Or.inr (prefix_of_prefixAppend_eq h.symm hl)

theorem inCylinder_prefixAppend (p : List Bool) (y : ℕ → Bool) :
    InCylinder p (prefixAppend p y) :=
  ⟨y, rfl⟩

theorem inCylinder_iff_prefix {p q : List Bool} (y : ℕ → Bool) (hl : p.length ≤ q.length) :
    InCylinder p (prefixAppend q y) ↔ p <+: q := by
  constructor
  · rintro ⟨z, hz⟩
    exact prefix_of_prefixAppend_eq hz.symm hl
  · rintro ⟨r, rfl⟩
    exact ⟨prefixAppend r y, (prefixAppend_append p r y).symm⟩

theorem inCylinder_append {p q : List Bool} {x : ℕ → Bool} (h : InCylinder (p ++ q) x) :
    InCylinder p x := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨prefixAppend q y, (prefixAppend_append p q y).symm⟩

theorem Incomparable.symm {a b : List Bool} (h : Incomparable a b) : Incomparable b a :=
  ⟨h.2, h.1⟩

theorem Incomparable.not_inCylinder {a b : List Bool} {x : ℕ → Bool} (h : Incomparable a b)
    (ha : InCylinder a x) : ¬ InCylinder b x := by
  rintro ⟨z, rfl⟩
  obtain ⟨y, hy⟩ := ha
  rcases prefix_or_prefix_of_prefixAppend_eq hy with h' | h'
  · exact h.2 h'
  · exact h.1 h'

theorem incomparable_append (r : List Bool) {a b : List Bool} (h : Incomparable a b) :
    Incomparable (r ++ a) (r ++ b) := by
  simpa [Incomparable] using h

theorem Incomparable.append_left {a b : List Bool} (h : Incomparable a b) (c : List Bool) :
    Incomparable (a ++ c) b := by
  refine ⟨fun h' => h.1 ((List.prefix_append a c).trans h'), fun h' => ?_⟩
  rcases List.prefix_or_prefix_of_prefix h' (List.prefix_append a c) with h'' | h''
  · exact h.2 h''
  · exact h.1 h''

theorem Incomparable.append_right {a b : List Bool} (h : Incomparable a b) (c : List Bool) :
    Incomparable a (b ++ c) :=
  (h.symm.append_left c).symm

theorem ext_of_cylinder (p : List Bool) {f g : (ℕ → Bool) → ℕ → Bool}
    (h1 : ∀ y, f (prefixAppend p y) = g (prefixAppend p y))
    (h2 : ∀ x, ¬ InCylinder p x → f x = g x) : f = g := by
  funext x
  by_cases hx : InCylinder p x
  · obtain ⟨y, rfl⟩ := hx
    exact h1 y
  · exact h2 x hx

open Classical in
def cylinderSwapFun (a b : List Bool) (x : ℕ → Bool) : ℕ → Bool :=
  if InCylinder a x then prefixAppend b (tailSeq a.length x)
  else if InCylinder b x then prefixAppend a (tailSeq b.length x) else x

theorem cylinderSwapFun_left (a b : List Bool) (y : ℕ → Bool) :
    cylinderSwapFun a b (prefixAppend a y) = prefixAppend b y := by
  rw [cylinderSwapFun, ite_eq_left (inCylinder_prefixAppend a y), tailSeq_prefixAppend]

theorem cylinderSwapFun_right {a b : List Bool} (h : Incomparable a b) (y : ℕ → Bool) :
    cylinderSwapFun a b (prefixAppend b y) = prefixAppend a y := by
  rw [cylinderSwapFun, ite_eq_right (h.symm.not_inCylinder (inCylinder_prefixAppend b y)),
    ite_eq_left (inCylinder_prefixAppend b y), tailSeq_prefixAppend]

theorem cylinderSwapFun_of_not {a b : List Bool} {x : ℕ → Bool} (ha : ¬ InCylinder a x)
    (hb : ¬ InCylinder b x) : cylinderSwapFun a b x = x := by
  rw [cylinderSwapFun, ite_eq_right ha, ite_eq_right hb]

theorem cylinderSwapFun_involutive {a b : List Bool} (h : Incomparable a b) :
    Function.Involutive (cylinderSwapFun a b) := by
  intro x
  by_cases ha : InCylinder a x
  · obtain ⟨y, rfl⟩ := ha
    rw [cylinderSwapFun_left, cylinderSwapFun_right h]
  · by_cases hb : InCylinder b x
    · obtain ⟨y, rfl⟩ := hb
      rw [cylinderSwapFun_right h, cylinderSwapFun_left]
    · rw [cylinderSwapFun_of_not ha hb, cylinderSwapFun_of_not ha hb]

open Classical in
def cylinderSwap (a b : List Bool) : Equiv.Perm (ℕ → Bool) :=
  if h : Incomparable a b then Function.Involutive.toPerm _ (cylinderSwapFun_involutive h) else 1

theorem cylinderSwap_apply {a b : List Bool} (h : Incomparable a b) (x : ℕ → Bool) :
    cylinderSwap a b x = cylinderSwapFun a b x := by
  rw [cylinderSwap, dite_eq_left h]
  rfl

theorem cylinderSwap_apply_of_not {a b : List Bool} {x : ℕ → Bool} (ha : ¬ InCylinder a x)
    (hb : ¬ InCylinder b x) : cylinderSwap a b x = x := by
  unfold cylinderSwap
  split_ifs
  · exact cylinderSwapFun_of_not ha hb
  · rfl

theorem replacesPrefix_cylinderSwap_left {a b : List Bool} (h : Incomparable a b) :
    ReplacesPrefix (cylinderSwap a b) a b := fun y => by
  rw [cylinderSwap_apply h, cylinderSwapFun_left]

theorem replacesPrefix_cylinderSwap_right {a b : List Bool} (h : Incomparable a b) :
    ReplacesPrefix (cylinderSwap a b) b a := fun y => by
  rw [cylinderSwap_apply h, cylinderSwapFun_right h]

theorem replacesPrefix_cylinderSwap_of_incomparable {a b c : List Bool} (hca : Incomparable c a)
    (hcb : Incomparable c b) : ReplacesPrefix (cylinderSwap a b) c c := fun y =>
  cylinderSwap_apply_of_not (hca.not_inCylinder (inCylinder_prefixAppend c y))
    (hcb.not_inCylinder (inCylinder_prefixAppend c y))

theorem eq_cylinderSwap {a b : List Bool} (h : Incomparable a b) {σ : Equiv.Perm (ℕ → Bool)}
    (ha : ReplacesPrefix σ a b) (hb : ReplacesPrefix σ b a)
    (hab : ∀ x, ¬ InCylinder a x → ¬ InCylinder b x → σ x = x) : σ = cylinderSwap a b := by
  refine Equiv.ext fun x => ?_
  by_cases hx : InCylinder a x
  · obtain ⟨y, rfl⟩ := hx
    rw [ha y, replacesPrefix_cylinderSwap_left h y]
  · by_cases hx' : InCylinder b x
    · obtain ⟨y, rfl⟩ := hx'
      rw [hb y, replacesPrefix_cylinderSwap_right h y]
    · rw [hab x hx hx', cylinderSwap_apply_of_not hx hx']

theorem cylinderSwap_comm (a b : List Bool) : cylinderSwap a b = cylinderSwap b a := by
  by_cases h : Incomparable a b
  · exact eq_cylinderSwap h.symm (replacesPrefix_cylinderSwap_right h)
      (replacesPrefix_cylinderSwap_left h) (fun x hb ha => cylinderSwap_apply_of_not ha hb)
  · have h' : ¬ Incomparable b a := fun h' => h h'.symm
    rw [cylinderSwap, dite_eq_right h, cylinderSwap, dite_eq_right h']

theorem cylinderSwap_mul_self (a b : List Bool) : cylinderSwap a b * cylinderSwap a b = 1 := by
  by_cases h : Incomparable a b
  · refine Equiv.ext fun x => ?_
    rw [Equiv.Perm.mul_apply, cylinderSwap_apply h, cylinderSwap_apply h,
      cylinderSwapFun_involutive h]
    rfl
  · rw [cylinderSwap, dite_eq_right h, one_mul]

theorem replacesPrefix_one (a : List Bool) : ReplacesPrefix 1 a a := fun _ => rfl

theorem ReplacesPrefix.mul {g h : Equiv.Perm (ℕ → Bool)} {a b c : List Bool}
    (hg : ReplacesPrefix g a b) (hh : ReplacesPrefix h b c) : ReplacesPrefix (h * g) a c :=
  fun y => by rw [Equiv.Perm.mul_apply, hg, hh]

theorem ReplacesPrefix.inv {g : Equiv.Perm (ℕ → Bool)} {a b : List Bool}
    (hg : ReplacesPrefix g a b) : ReplacesPrefix g⁻¹ b a :=
  fun y => by rw [← hg y, perm_inv_apply_self]

theorem ReplacesPrefix.append {g : Equiv.Perm (ℕ → Bool)} {a b : List Bool}
    (hg : ReplacesPrefix g a b) (c : List Bool) : ReplacesPrefix g (a ++ c) (b ++ c) :=
  fun y => by rw [← prefixAppend_append, hg, prefixAppend_append]

theorem ReplacesPrefix.not_inCylinder {g : Equiv.Perm (ℕ → Bool)} {a b : List Bool}
    (hg : ReplacesPrefix g a b) {x : ℕ → Bool} (hx : ¬ InCylinder b x) :
    ¬ InCylinder a (g⁻¹ x) := by
  rintro ⟨y, hy⟩
  apply hx
  exact ⟨y, by rw [← hg y, ← hy, perm_apply_inv_self]⟩

theorem conj_cylinderSwap {g : Equiv.Perm (ℕ → Bool)} {a b a' b' : List Bool}
    (h : Incomparable a b) (h' : Incomparable a' b') (ha : ReplacesPrefix g a a')
    (hb : ReplacesPrefix g b b') : g * cylinderSwap a b * g⁻¹ = cylinderSwap a' b' := by
  apply eq_cylinderSwap h'
  · have := (ha.inv.mul (replacesPrefix_cylinderSwap_left h)).mul hb
    rwa [← mul_assoc] at this
  · have := (hb.inv.mul (replacesPrefix_cylinderSwap_right h)).mul ha
    rwa [← mul_assoc] at this
  · intro x hxa hxb
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      cylinderSwap_apply_of_not (ha.not_inCylinder hxa) (hb.not_inCylinder hxb),
      perm_apply_inv_self]

open Classical in
def prefixEmbeddingFun (p : List Bool) (g : Equiv.Perm (ℕ → Bool)) (x : ℕ → Bool) : ℕ → Bool :=
  if InCylinder p x then prefixAppend p (g (tailSeq p.length x)) else x

theorem prefixEmbeddingFun_prefixAppend (p : List Bool) (g : Equiv.Perm (ℕ → Bool))
    (y : ℕ → Bool) : prefixEmbeddingFun p g (prefixAppend p y) = prefixAppend p (g y) := by
  rw [prefixEmbeddingFun, ite_eq_left (inCylinder_prefixAppend p y), tailSeq_prefixAppend]

theorem prefixEmbeddingFun_of_not {p : List Bool} (g : Equiv.Perm (ℕ → Bool)) {x : ℕ → Bool}
    (hx : ¬ InCylinder p x) : prefixEmbeddingFun p g x = x := by
  rw [prefixEmbeddingFun, ite_eq_right hx]

theorem prefixEmbeddingFun_mul (p : List Bool) (g h : Equiv.Perm (ℕ → Bool)) :
    prefixEmbeddingFun p (g * h) = prefixEmbeddingFun p g ∘ prefixEmbeddingFun p h := by
  apply ext_of_cylinder p
  · intro y
    simp only [Function.comp, prefixEmbeddingFun_prefixAppend, Equiv.Perm.mul_apply]
  · intro x hx
    simp only [Function.comp, prefixEmbeddingFun_of_not _ hx]

theorem prefixEmbeddingFun_one (p : List Bool) : prefixEmbeddingFun p 1 = id := by
  apply ext_of_cylinder p
  · intro y
    rw [prefixEmbeddingFun_prefixAppend]
    rfl
  · intro x hx
    rw [prefixEmbeddingFun_of_not _ hx]
    rfl

def prefixEmbedding (p : List Bool) : Equiv.Perm (ℕ → Bool) →* Equiv.Perm (ℕ → Bool) where
  toFun g :=
    { toFun := prefixEmbeddingFun p g
      invFun := prefixEmbeddingFun p g⁻¹
      left_inv := fun x => by
        show (prefixEmbeddingFun p g⁻¹ ∘ prefixEmbeddingFun p g) x = x
        rw [← prefixEmbeddingFun_mul, inv_mul_cancel, prefixEmbeddingFun_one]
        rfl
      right_inv := fun x => by
        show (prefixEmbeddingFun p g ∘ prefixEmbeddingFun p g⁻¹) x = x
        rw [← prefixEmbeddingFun_mul, mul_inv_cancel, prefixEmbeddingFun_one]
        rfl }
  map_one' := Equiv.ext fun x => by
    show prefixEmbeddingFun p 1 x = x
    rw [prefixEmbeddingFun_one]
    rfl
  map_mul' g h := Equiv.ext fun x => by
    show prefixEmbeddingFun p (g * h) x = prefixEmbeddingFun p g (prefixEmbeddingFun p h x)
    rw [prefixEmbeddingFun_mul]
    rfl

theorem prefixEmbedding_prefixAppend (p : List Bool) (g : Equiv.Perm (ℕ → Bool))
    (y : ℕ → Bool) : prefixEmbedding p g (prefixAppend p y) = prefixAppend p (g y) :=
  prefixEmbeddingFun_prefixAppend p g y

theorem prefixEmbedding_of_not {p : List Bool} (g : Equiv.Perm (ℕ → Bool)) {x : ℕ → Bool}
    (hx : ¬ InCylinder p x) : prefixEmbedding p g x = x :=
  prefixEmbeddingFun_of_not g hx

theorem replacesPrefix_prefixEmbedding {g : Equiv.Perm (ℕ → Bool)} {a b : List Bool}
    (hg : ReplacesPrefix g a b) (p : List Bool) :
    ReplacesPrefix (prefixEmbedding p g) (p ++ a) (p ++ b) := fun y => by
  rw [← prefixAppend_append, prefixEmbedding_prefixAppend, hg, prefixAppend_append]

theorem replacesPrefix_prefixEmbedding_of_incomparable {p c : List Bool} (h : Incomparable p c)
    (g : Equiv.Perm (ℕ → Bool)) : ReplacesPrefix (prefixEmbedding p g) c c := fun y =>
  prefixEmbedding_of_not g (h.symm.not_inCylinder (inCylinder_prefixAppend c y))

theorem prefixEmbedding_nil (g : Equiv.Perm (ℕ → Bool)) : prefixEmbedding [] g = g := by
  refine Equiv.ext fun x => ?_
  have h := prefixEmbedding_prefixAppend [] g x
  rwa [prefixAppend_nil, prefixAppend_nil] at h

theorem prefixEmbedding_append (p q : List Bool) (g : Equiv.Perm (ℕ → Bool)) :
    prefixEmbedding p (prefixEmbedding q g) = prefixEmbedding (p ++ q) g := by
  refine Equiv.ext fun x => ?_
  by_cases hx : InCylinder p x
  · obtain ⟨y, rfl⟩ := hx
    rw [prefixEmbedding_prefixAppend]
    by_cases hy : InCylinder q y
    · obtain ⟨z, rfl⟩ := hy
      simp only [prefixEmbedding_prefixAppend, prefixAppend_append]
    · rw [prefixEmbedding_of_not g hy]
      have h : ¬ InCylinder (p ++ q) (prefixAppend p y) := by
        rintro ⟨z, hz⟩
        apply hy
        exact ⟨z, prefixAppend_injective p (by rw [hz, prefixAppend_append])⟩
      rw [prefixEmbedding_of_not g h]
  · rw [prefixEmbedding_of_not _ hx, prefixEmbedding_of_not g (fun h => hx (inCylinder_append h))]

theorem conj_prefixEmbedding {h : Equiv.Perm (ℕ → Bool)} {p q : List Bool}
    (hh : ReplacesPrefix h p q) (g : Equiv.Perm (ℕ → Bool)) :
    h * prefixEmbedding p g * h⁻¹ = prefixEmbedding q g := by
  refine Equiv.ext fun x => ?_
  simp only [Equiv.Perm.mul_apply]
  by_cases hx : InCylinder q x
  · obtain ⟨y, rfl⟩ := hx
    rw [hh.inv y, prefixEmbedding_prefixAppend, hh, prefixEmbedding_prefixAppend]
  · rw [prefixEmbedding_of_not g (hh.not_inCylinder hx), perm_apply_inv_self,
      prefixEmbedding_of_not g hx]

theorem prefixEmbedding_cylinderSwap (p a b : List Bool) :
    prefixEmbedding p (cylinderSwap a b) = cylinderSwap (p ++ a) (p ++ b) := by
  by_cases h : Incomparable a b
  · apply eq_cylinderSwap (incomparable_append p h)
    · exact replacesPrefix_prefixEmbedding (replacesPrefix_cylinderSwap_left h) p
    · exact replacesPrefix_prefixEmbedding (replacesPrefix_cylinderSwap_right h) p
    · intro x ha hb
      by_cases hx : InCylinder p x
      · obtain ⟨y, rfl⟩ := hx
        rw [prefixEmbedding_prefixAppend, cylinderSwap_apply_of_not]
        · rintro ⟨z, rfl⟩
          exact ha ⟨z, prefixAppend_append p a z⟩
        · rintro ⟨z, rfl⟩
          exact hb ⟨z, prefixAppend_append p b z⟩
      · exact prefixEmbedding_of_not _ hx
  · have h' : ¬ Incomparable (p ++ a) (p ++ b) := by simpa [Incomparable] using h
    rw [cylinderSwap, dite_eq_right h, cylinderSwap, dite_eq_right h', map_one]

theorem prefixEmbedding_injective (p : List Bool) : Function.Injective (prefixEmbedding p) := by
  intro g h hgh
  refine Equiv.ext fun y => prefixAppend_injective p ?_
  rw [← prefixEmbedding_prefixAppend, hgh, prefixEmbedding_prefixAppend]

end

end B0191
