module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.MapFold

@[expose] public section

namespace B0192

universe u

mutual

inductive RationalTerm (U : Type u) : Type u
  | mono : RationalMonomial U → RationalTerm U
  | add : RationalMonomial U → RationalTerm U → RationalTerm U

inductive RationalMonomial (U : Type u) : Type u
  | unit : U → RationalMonomial U
  | atom : RationalTerm U → RationalMonomial U → RationalMonomial U

end

namespace RationalTerm

variable {U : Type*}

def map (φ : RationalMonomial U → RationalMonomial U) : RationalTerm U → RationalTerm U
  | .mono m => .mono (φ m)
  | .add m t => .add (φ m) (t.map φ)

def toMultiset : RationalTerm U → Multiset (RationalMonomial U)
  | .mono m => {m}
  | .add m t => m ::ₘ t.toMultiset

theorem toMultiset_map (φ : RationalMonomial U → RationalMonomial U) :
    ∀ t : RationalTerm U, (t.map φ).toMultiset = t.toMultiset.map φ
  | .mono _ => rfl
  | .add m t => by
    change φ m ::ₘ (t.map φ).toMultiset = (m ::ₘ t.toMultiset).map φ
    rw [toMultiset_map φ t, Multiset.map_cons]

theorem map_map (φ ψ : RationalMonomial U → RationalMonomial U) :
    ∀ t : RationalTerm U, (t.map φ).map ψ = t.map (ψ ∘ φ)
  | .mono _ => rfl
  | .add m t => by
    change RationalTerm.add (ψ (φ m)) ((t.map φ).map ψ) = .add (ψ (φ m)) (t.map (ψ ∘ φ))
    rw [map_map φ ψ t]

theorem map_id : ∀ t : RationalTerm U, t.map id = t
  | .mono _ => rfl
  | .add m t => by
    change RationalTerm.add m (t.map id) = .add m t
    rw [map_id t]

theorem map_congr {φ ψ : RationalMonomial U → RationalMonomial U} (h : ∀ m, φ m = ψ m)
    (t : RationalTerm U) : t.map φ = t.map ψ := by
  rw [funext h]

def append : RationalTerm U → RationalTerm U → RationalTerm U
  | .mono m, t' => .add m t'
  | .add m t, t' => .add m (t.append t')

theorem toMultiset_append :
    ∀ t t' : RationalTerm U, (t.append t').toMultiset = t.toMultiset + t'.toMultiset
  | .mono m, t' => by
    change m ::ₘ t'.toMultiset = {m} + t'.toMultiset
    rw [Multiset.singleton_add]
  | .add m t, t' => by
    change m ::ₘ (t.append t').toMultiset = m ::ₘ t.toMultiset + t'.toMultiset
    rw [toMultiset_append t t', Multiset.cons_add]

end RationalTerm

namespace RationalMonomial

variable {U : Type*} [Group U]

def mulRight (v : U) : RationalMonomial U → RationalMonomial U
  | .unit u => .unit (u * v)
  | .atom f m => .atom f (m.mulRight v)

theorem mulRight_mulRight (v v' : U) :
    ∀ m : RationalMonomial U, (m.mulRight v).mulRight v' = m.mulRight (v * v')
  | .unit u => congrArg RationalMonomial.unit (mul_assoc u v v')
  | .atom f m => congrArg (RationalMonomial.atom f) (mulRight_mulRight v v' m)

theorem mulRight_one : ∀ m : RationalMonomial U, m.mulRight 1 = m
  | .unit u => congrArg RationalMonomial.unit (mul_one u)
  | .atom f m => congrArg (RationalMonomial.atom f) (mulRight_one m)

end RationalMonomial

namespace RationalTerm

variable {U : Type*} [Group U]

def mulRight (v : U) (t : RationalTerm U) : RationalTerm U :=
  t.map (RationalMonomial.mulRight v)

theorem mulRight_mulRight (v v' : U) (t : RationalTerm U) :
    (t.mulRight v).mulRight v' = t.mulRight (v * v') := by
  rw [mulRight, mulRight, map_map]
  exact map_congr (fun m => RationalMonomial.mulRight_mulRight v v' m) t

theorem mulRight_one (t : RationalTerm U) : t.mulRight 1 = t := by
  exact (map_congr RationalMonomial.mulRight_one t).trans (map_id t)

end RationalTerm

namespace RationalMonomial

variable {U : Type*} [Group U]

def mulLeft (u : U) : RationalMonomial U → RationalMonomial U
  | .unit u' => .unit (u * u')
  | .atom f m => .atom (f.mulRight u⁻¹) m

theorem mulLeft_mulLeft (u u' : U) (m : RationalMonomial U) :
    (m.mulLeft u').mulLeft u = m.mulLeft (u * u') := by
  cases m with
  | unit a => exact congrArg RationalMonomial.unit (mul_assoc u u' a).symm
  | atom f m =>
    change RationalMonomial.atom ((f.mulRight u'⁻¹).mulRight u⁻¹) m =
      .atom (f.mulRight (u * u')⁻¹) m
    rw [RationalTerm.mulRight_mulRight, mul_inv_rev]

theorem mulLeft_one (m : RationalMonomial U) : m.mulLeft 1 = m := by
  cases m with
  | unit a => exact congrArg RationalMonomial.unit (one_mul a)
  | atom f m =>
    change RationalMonomial.atom (f.mulRight 1⁻¹) m = .atom f m
    rw [inv_one, RationalTerm.mulRight_one]

theorem mulLeft_mulRight (u v : U) (m : RationalMonomial U) :
    (m.mulRight v).mulLeft u = (m.mulLeft u).mulRight v := by
  cases m with
  | unit a => exact congrArg RationalMonomial.unit (mul_assoc u a v).symm
  | atom f m => rfl

def mul : RationalMonomial U → RationalMonomial U → RationalMonomial U
  | .unit u, m' => m'.mulLeft u
  | .atom f m, m' => .atom f (m.mul m')

theorem mulLeft_mul (a : U) (m m' : RationalMonomial U) :
    (m.mul m').mulLeft a = (m.mulLeft a).mul m' := by
  cases m with
  | unit u =>
    change (m'.mulLeft u).mulLeft a = m'.mulLeft (a * u)
    exact mulLeft_mulLeft a u m'
  | atom f m => rfl

end RationalMonomial

namespace RationalTerm

variable {U : Type*} [Group U]

def mulLeft (u : U) (t : RationalTerm U) : RationalTerm U :=
  t.map (RationalMonomial.mulLeft u)

theorem mulLeft_mulLeft (u u' : U) (t : RationalTerm U) :
    (t.mulLeft u').mulLeft u = t.mulLeft (u * u') := by
  rw [mulLeft, mulLeft, map_map]
  exact map_congr (fun m => RationalMonomial.mulLeft_mulLeft u u' m) t

theorem mulLeft_one (t : RationalTerm U) : t.mulLeft 1 = t := by
  exact (map_congr RationalMonomial.mulLeft_one t).trans (map_id t)

theorem mulLeft_mulRight (u v : U) (t : RationalTerm U) :
    (t.mulRight v).mulLeft u = (t.mulLeft u).mulRight v := by
  rw [mulLeft, mulRight, mulLeft, mulRight, map_map, map_map]
  exact map_congr (fun m => RationalMonomial.mulLeft_mulRight u v m) t

theorem mulLeft_inv_mulLeft (w : U) (t : RationalTerm U) : (t.mulLeft w⁻¹).mulLeft w = t := by
  rw [mulLeft_mulLeft, mul_inv_cancel, mulLeft_one]

def mul : RationalTerm U → RationalTerm U → RationalTerm U
  | .mono m, t' => t'.map (m.mul ·)
  | .add m t, t' => (t'.map (m.mul ·)).append (t.mul t')

theorem toMultiset_mul : ∀ t t' : RationalTerm U,
    (t.mul t').toMultiset = t.toMultiset.bind fun m => t'.toMultiset.map (m.mul ·)
  | .mono m, t' => by
    change (t'.map (m.mul ·)).toMultiset = ({m} : Multiset _).bind _
    rw [toMultiset_map, Multiset.singleton_bind]
  | .add m t, t' => by
    change ((t'.map (m.mul ·)).append (t.mul t')).toMultiset = (m ::ₘ t.toMultiset).bind _
    rw [toMultiset_append, toMultiset_map, toMultiset_mul t t', Multiset.cons_bind]

def star (t : RationalTerm U) : RationalTerm U :=
  .mono (.atom t (.unit 1))

def ofUnit (u : U) : RationalTerm U :=
  .mono (.unit u)

end RationalTerm

namespace RationalMonomial

variable {U : Type*} [Group U]

def RelOf (R : RationalTerm U → RationalTerm U → Prop) :
    RationalMonomial U → RationalMonomial U → Prop
  | .unit u, .unit u' => u = u'
  | .atom f m, .atom f' m' => ∃ w : U, R (f.mulLeft w⁻¹) f' ∧ RelOf R (m.mulLeft w⁻¹) m'
  | _, _ => False
termination_by structural _ m => m

theorem relOf_mono {R R' : RationalTerm U → RationalTerm U → Prop}
    (h : ∀ t t', R t t' → R' t t') :
    ∀ {m m' : RationalMonomial U}, RelOf R m m' → RelOf R' m m'
  | .unit _, .unit _, hm => hm
  | .unit _, .atom _ _, hm => hm.elim
  | .atom _ _, .unit _, hm => hm.elim
  | .atom _ _, .atom _ _, ⟨w, h1, h2⟩ => ⟨w, h _ _ h1, relOf_mono h h2⟩
termination_by structural _ m' => m'

end RationalMonomial

namespace RationalTerm

variable {U : Type*} [Group U]

structure IsCompatible (R : RationalTerm U → RationalTerm U → Prop) : Prop where
  symm : ∀ {t t'}, R t t' → R t' t
  trans : ∀ {t t' t''}, R t t' → R t' t'' → R t t''
  mulLeft : ∀ (u : U) {t t'}, R t t' → R (t.mulLeft u) (t'.mulLeft u)
  mulRight : ∀ (v : U) {t t'}, R t t' → R (t.mulRight v) (t'.mulRight v)

end RationalTerm

namespace RationalMonomial

variable {U : Type*} [Group U] {R : RationalTerm U → RationalTerm U → Prop}

theorem relOf_mulRight (hR : RationalTerm.IsCompatible R) (v : U) :
    ∀ {m m' : RationalMonomial U}, RelOf R m m' → RelOf R (m.mulRight v) (m'.mulRight v)
  | .unit u, .unit u', hm => congrArg (· * v) (hm : u = u')
  | .unit _, .atom _ _, hm => hm.elim
  | .atom _ _, .unit _, hm => hm.elim
  | .atom _ m, .atom _ m', ⟨w, h1, h2⟩ => by
    refine ⟨w, h1, ?_⟩
    rw [mulLeft_mulRight]
    exact relOf_mulRight hR v h2
termination_by structural _ m' => m'

theorem relOf_mulLeft (hR : RationalTerm.IsCompatible R) (u : U) {m m' : RationalMonomial U}
    (hm : RelOf R m m') : RelOf R (m.mulLeft u) (m'.mulLeft u) := by
  cases m' with
  | unit u' =>
    cases m with
    | unit a => exact congrArg (u * ·) (hm : a = u')
    | atom f m => exact hm.elim
  | atom f' m' =>
    cases m with
    | unit a => exact hm.elim
    | atom f m =>
      obtain ⟨w, h1, h2⟩ := hm
      refine ⟨w, ?_, h2⟩
      rw [RationalTerm.mulLeft_mulRight]
      exact hR.mulRight u⁻¹ h1

theorem relOf_symm (hR : RationalTerm.IsCompatible R) :
    ∀ {m m' : RationalMonomial U}, RelOf R m m' → RelOf R m' m
  | .unit u, .unit u', hm => (hm : u = u').symm
  | .unit _, .atom _ _, hm => hm.elim
  | .atom _ _, .unit _, hm => hm.elim
  | .atom _ m, .atom _ m', ⟨w, h1, h2⟩ => by
    refine ⟨w⁻¹, ?_, ?_⟩
    · have h3 := hR.mulLeft w h1
      rw [RationalTerm.mulLeft_inv_mulLeft] at h3
      rw [inv_inv]
      exact hR.symm h3
    · have h3 := relOf_mulLeft hR w h2
      rw [mulLeft_mulLeft, mul_inv_cancel, mulLeft_one] at h3
      rw [inv_inv]
      exact relOf_symm hR h3
termination_by structural m => m

theorem relOf_trans (hR : RationalTerm.IsCompatible R) :
    ∀ {m m' m'' : RationalMonomial U}, RelOf R m m' → RelOf R m' m'' → RelOf R m m''
  | .unit u, .unit u', .unit _, hm, hm' => (hm : u = u').trans hm'
  | .unit _, .atom _ _, _, hm, _ => hm.elim
  | .atom _ _, .unit _, _, hm, _ => hm.elim
  | _, .unit _, .atom _ _, _, hm' => hm'.elim
  | _, .atom _ _, .unit _, _, hm' => hm'.elim
  | .atom _ m, .atom _ m', .atom _ m'', ⟨w, h1, h2⟩, ⟨w', h1', h2'⟩ => by
    refine ⟨w * w', ?_, ?_⟩
    · have h3 := hR.mulLeft w'⁻¹ h1
      rw [RationalTerm.mulLeft_mulLeft, ← mul_inv_rev] at h3
      exact hR.trans h3 h1'
    · have h3 := relOf_mulLeft hR w'⁻¹ h2
      rw [mulLeft_mulLeft, ← mul_inv_rev] at h3
      exact relOf_trans hR h3 h2'
termination_by structural _ _ m'' => m''

end RationalMonomial

namespace RationalTerm

variable {U : Type*} [Group U]

def relOf (R : RationalTerm U → RationalTerm U → Prop) (t t' : RationalTerm U) : Prop :=
  Multiset.Rel (RationalMonomial.RelOf R) t.toMultiset t'.toMultiset

theorem isCompatible_relOf {R : RationalTerm U → RationalTerm U → Prop} (hR : IsCompatible R) :
    IsCompatible (relOf R) where
  symm h := Multiset.rel_flip.2 (h.mono fun _ _ _ _ h' => RationalMonomial.relOf_symm hR h')
  trans h h' := by
    have : IsTrans (RationalMonomial U) (RationalMonomial.RelOf R) :=
      ⟨fun _ _ _ => RationalMonomial.relOf_trans hR⟩
    exact Multiset.Rel.trans _ h h'
  mulLeft := fun u {t t'} h => by
    change Multiset.Rel _ (t.map _).toMultiset (t'.map _).toMultiset
    rw [toMultiset_map, toMultiset_map, Multiset.rel_map]
    exact h.mono fun _ _ _ _ h' => RationalMonomial.relOf_mulLeft hR u h'
  mulRight := fun v {t t'} h => by
    change Multiset.Rel _ (t.map _).toMultiset (t'.map _).toMultiset
    rw [toMultiset_map, toMultiset_map, Multiset.rel_map]
    exact h.mono fun _ _ _ _ h' => RationalMonomial.relOf_mulRight hR v h'

def relLevel : ℕ → RationalTerm U → RationalTerm U → Prop
  | 0 => relOf fun _ _ => False
  | n + 1 => relOf (relLevel n)

theorem isCompatible_relLevel (n : ℕ) : IsCompatible (relLevel (U := U) n) := by
  induction n with
  | zero =>
    exact isCompatible_relOf ⟨fun {_ _} h => h.elim, fun {_ _ _} h _ => h.elim,
      fun _ {_ _} h => h.elim,
      fun _ {_ _} h => h.elim⟩
  | succ n ih => exact isCompatible_relOf ih

theorem relLevel_succ_of_relLevel {n : ℕ} {t t' : RationalTerm U} (h : relLevel n t t') :
    relLevel (n + 1) t t' := by
  induction n generalizing t t' with
  | zero => exact h.mono fun _ _ _ _ h' => RationalMonomial.relOf_mono (fun _ _ h'' => h''.elim) h'
  | succ n ih => exact h.mono fun _ _ _ _ h' => RationalMonomial.relOf_mono (fun _ _ => ih) h'

theorem relLevel_mono {n n' : ℕ} (hn : n ≤ n') {t t' : RationalTerm U} (h : relLevel n t t') :
    relLevel n' t t' := by
  induction hn with
  | refl => exact h
  | step _ ih => exact relLevel_succ_of_relLevel ih

def Equiv (t t' : RationalTerm U) : Prop :=
  ∃ n, relLevel n t t'

theorem isCompatible_equiv : IsCompatible (Equiv (U := U)) where
  symm := fun ⟨n, h⟩ => ⟨n, (isCompatible_relLevel n).symm h⟩
  trans := fun ⟨n, h⟩ ⟨n', h'⟩ =>
    ⟨max n n', (isCompatible_relLevel _).trans (relLevel_mono (le_max_left n n') h)
      (relLevel_mono (le_max_right n n') h')⟩
  mulLeft := fun u {_ _} ⟨n, h⟩ => ⟨n, (isCompatible_relLevel n).mulLeft u h⟩
  mulRight := fun v {_ _} ⟨n, h⟩ => ⟨n, (isCompatible_relLevel n).mulRight v h⟩

theorem relOf_equiv_of_relLevel {n : ℕ} {t t' : RationalTerm U} (h : relLevel n t t') :
    relOf Equiv t t' := by
  cases n with
  | zero => exact h.mono fun _ _ _ _ h' => RationalMonomial.relOf_mono (fun _ _ h'' => h''.elim) h'
  | succ n => exact h.mono fun _ _ _ _ h' =>
      RationalMonomial.relOf_mono (fun _ _ h'' => ⟨n, h''⟩) h'

theorem exists_relLevel_of_relOf_equiv :
    ∀ {m m' : RationalMonomial U}, RationalMonomial.RelOf Equiv m m' →
      ∃ n, RationalMonomial.RelOf (relLevel n) m m'
  | .unit _, .unit _, h => ⟨0, h⟩
  | .unit _, .atom _ _, h => h.elim
  | .atom _ _, .unit _, h => h.elim
  | .atom _ _, .atom _ _, ⟨w, ⟨n, h1⟩, h2⟩ => by
    obtain ⟨n', h2'⟩ := exists_relLevel_of_relOf_equiv h2
    exact ⟨max n n', w, relLevel_mono (le_max_left n n') h1,
      RationalMonomial.relOf_mono (fun _ _ => relLevel_mono (le_max_right n n')) h2'⟩
termination_by structural _ m' => m'

theorem equiv_iff_relOf {t t' : RationalTerm U} : Equiv t t' ↔ relOf Equiv t t' := by
  refine ⟨fun ⟨n, h⟩ => relOf_equiv_of_relLevel h, fun h => ?_⟩
  have key : ∀ {s s' : Multiset (RationalMonomial U)},
      Multiset.Rel (RationalMonomial.RelOf Equiv) s s' →
        ∃ n, Multiset.Rel (RationalMonomial.RelOf (relLevel n)) s s' := by
    intro s s' hs
    induction hs with
    | zero => exact ⟨0, Multiset.Rel.zero⟩
    | cons hab _ ih =>
      obtain ⟨n, hn⟩ := exists_relLevel_of_relOf_equiv hab
      obtain ⟨n', hn'⟩ := ih
      exact ⟨max n n', Multiset.Rel.cons
        (RationalMonomial.relOf_mono (fun _ _ => relLevel_mono (le_max_left n n')) hn)
        (hn'.mono fun _ _ _ _ h' =>
          RationalMonomial.relOf_mono (fun _ _ => relLevel_mono (le_max_right n n')) h')⟩
  obtain ⟨n, hn⟩ := key h
  exact ⟨n + 1, hn⟩

mutual

theorem equiv_refl : ∀ t : RationalTerm U, Equiv t t
  | .mono m => by
    obtain ⟨n, hn⟩ := relOf_refl_monomial m
    exact ⟨n + 1, Multiset.Rel.cons hn Multiset.Rel.zero⟩
  | .add m t => by
    obtain ⟨n, hn⟩ := relOf_refl_monomial m
    obtain ⟨n', hn'⟩ := equiv_refl t
    have ht : relLevel (max n n' + 1) t t := relLevel_mono (by omega) hn'
    exact ⟨max n n' + 1, Multiset.Rel.cons
      (RationalMonomial.relOf_mono (fun _ _ => relLevel_mono (le_max_left n n')) hn) ht⟩

theorem relOf_refl_monomial :
    ∀ m : RationalMonomial U, ∃ n, RationalMonomial.RelOf (relLevel n) m m
  | .unit _ => ⟨0, rfl⟩
  | .atom f m => by
    obtain ⟨n, hn⟩ := equiv_refl f
    obtain ⟨n', hn'⟩ := relOf_refl_monomial m
    refine ⟨max n n', 1, ?_, ?_⟩
    · rw [inv_one, mulLeft_one]
      exact relLevel_mono (le_max_left n n') hn
    · rw [inv_one, RationalMonomial.mulLeft_one]
      exact RationalMonomial.relOf_mono (fun _ _ => relLevel_mono (le_max_right n n')) hn'

end

theorem relOf_refl_equiv (m : RationalMonomial U) : RationalMonomial.RelOf Equiv m m := by
  obtain ⟨n, hn⟩ := relOf_refl_monomial m
  exact RationalMonomial.relOf_mono (fun _ _ h => ⟨n, h⟩) hn

theorem equiv_append {t₁ t₁' t₂ t₂' : RationalTerm U} (h₁ : Equiv t₁ t₁') (h₂ : Equiv t₂ t₂') :
    Equiv (t₁.append t₂) (t₁'.append t₂') := by
  rw [equiv_iff_relOf] at h₁ h₂ ⊢
  change Multiset.Rel _ (t₁.append t₂).toMultiset (t₁'.append t₂').toMultiset
  rw [toMultiset_append, toMultiset_append]
  exact h₁.add h₂

theorem equiv_star {t t' : RationalTerm U} (h : Equiv t t') : Equiv t.star t'.star := by
  rw [equiv_iff_relOf]
  refine Multiset.Rel.cons ⟨1, ?_, ?_⟩ Multiset.Rel.zero
  · rw [inv_one, mulLeft_one]
    exact h
  · change (1 : U)⁻¹ * 1 = 1
    rw [inv_one, one_mul]

theorem relOf_mul :
    ∀ {m₁ m₁' m₂ m₂' : RationalMonomial U}, RationalMonomial.RelOf Equiv m₁ m₁' →
      RationalMonomial.RelOf Equiv m₂ m₂' → RationalMonomial.RelOf Equiv (m₁.mul m₂) (m₁'.mul m₂')
  | .unit u, .unit u', _, _, h₁, h₂ => by
    have hu : u = u' := h₁
    subst hu
    exact RationalMonomial.relOf_mulLeft isCompatible_equiv u h₂
  | .unit _, .atom _ _, _, _, h₁, _ => h₁.elim
  | .atom _ _, .unit _, _, _, h₁, _ => h₁.elim
  | .atom _ m, .atom _ m', m₂, _, ⟨w, h1, h2⟩, h₂ => by
    refine ⟨w, h1, ?_⟩
    rw [RationalMonomial.mulLeft_mul]
    exact relOf_mul h2 h₂
termination_by structural _ m₁' => m₁'

theorem equiv_mul {t₁ t₁' t₂ t₂' : RationalTerm U} (h₁ : Equiv t₁ t₁') (h₂ : Equiv t₂ t₂') :
    Equiv (t₁.mul t₂) (t₁'.mul t₂') := by
  rw [equiv_iff_relOf] at h₁ h₂ ⊢
  change Multiset.Rel _ (t₁.mul t₂).toMultiset (t₁'.mul t₂').toMultiset
  rw [toMultiset_mul, toMultiset_mul]
  refine Multiset.rel_bind (fun m m' hm => ?_) h₁
  rw [Multiset.rel_map]
  exact h₂.mono fun _ _ _ _ h' => relOf_mul hm h'

end RationalTerm

end B0192
