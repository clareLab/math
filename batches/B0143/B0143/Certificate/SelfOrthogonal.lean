module

public import B0143.Statements.Main

@[expose] public section

namespace B0143

open Finset

namespace Network

variable (N : Network) {F : Type*} [Field F]

def IsIncident (v : N.V) (a : N.E ⊕ N.S) : Prop :=
  (N.augmentedEnds a).1 = v ∨ (N.augmentedEnds a).2 = v

instance instDecidableIsIncident (v : N.V) (a : N.E ⊕ N.S) : Decidable (N.IsIncident v a) :=
  inferInstanceAs (Decidable (_ ∨ _))

def zeroSlot (hcap : ∀ e, 0 < N.cap e) (e : N.E) : N.Slot 1 :=
  ⟨e, ⟨0, by rw [mul_one]; exact hcap e⟩⟩

def readAt (hcap : ∀ e, 0 < N.cap e) (v : N.V) (u : N.View 1 1 v → F) : N.E ⊕ N.S → F
  | .inl e => if h : (N.ends e).1 = v ∨ (N.ends e).2 = v then u (.inl ⟨N.zeroSlot hcap e, h⟩)
      else 0
  | .inr i => if h : N.src i = v then u (.inr (.inl ⟨(i, 0), h⟩))
      else if h' : N.snk i = v then u (.inr (.inr ⟨(i, 0), h'⟩)) else 0

def localRead (hcap : ∀ e, 0 < N.cap e) (v : N.V) : (N.View 1 1 v → F) →ₗ[F] (N.E ⊕ N.S → F) where
  toFun := N.readAt hcap v
  map_add' u u' := by
    funext a
    rcases a with e | i <;> simp only [readAt, Pi.add_apply] <;> split_ifs <;>
      first | rfl | exact (add_zero 0).symm
  map_smul' r u := by
    funext a
    rcases a with e | i <;> simp only [readAt, Pi.smul_apply, RingHom.id_apply] <;>
      split_ifs <;> first | rfl | exact (mul_zero r).symm

variable {N}

theorem localRead_inl (hcap : ∀ e, 0 < N.cap e) {v : N.V} {e : N.E}
    (hv : (N.ends e).1 = v ∨ (N.ends e).2 = v) (x : N.Slot 1 → F) (a c : N.S × Fin 1 → F) :
    N.localRead hcap v (N.view v x a c) (.inl e) = x (N.zeroSlot hcap e) := by
  change N.readAt hcap v _ (.inl e) = _
  simp only [readAt]
  rw [dite_eq_left hv]
  rfl

theorem localRead_src (hcap : ∀ e, 0 < N.cap e) {v : N.V} {i : N.S} (hv : N.src i = v)
    (x : N.Slot 1 → F) (a c : N.S × Fin 1 → F) :
    N.localRead hcap v (N.view v x a c) (.inr i) = a (i, 0) := by
  change N.readAt hcap v _ (.inr i) = _
  simp only [readAt]
  rw [dite_eq_left hv]
  rfl

theorem localRead_snk (hcap : ∀ e, 0 < N.cap e) {v : N.V} {i : N.S} (hv : N.snk i = v)
    (hv' : N.src i ≠ v) (x : N.Slot 1 → F) (a c : N.S × Fin 1 → F) :
    N.localRead hcap v (N.view v x a c) (.inr i) = c (i, 0) := by
  change N.readAt hcap v _ (.inr i) = _
  simp only [readAt]
  rw [dite_eq_right hv', dite_eq_left hv]
  rfl

theorem localRead_view_complete (hcap : ∀ e, 0 < N.cap e) (h : N.S → N.E ⊕ N.S → F)
    (hh : ∀ i i', h i (.inr i') = if i' = i then 1 else 0) (v : N.V) (a : N.S × Fin 1 → F) :
    N.localRead hcap v (N.view v (fun s => ∑ i, a (i, 0) * h i (.inl s.1)) a a) =
      ∑ i, a (i, 0) • fun b => if N.IsIncident v b then h i b else 0 := by
  funext b
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rcases b with e | i
  · by_cases hv : (N.ends e).1 = v ∨ (N.ends e).2 = v
    · rw [localRead_inl hcap hv]
      have hi : N.IsIncident v (.inl e) := hv
      simp only [hi, ↓reduceIte]
      rfl
    · have hi : ¬ N.IsIncident v (.inl e) := hv
      change N.readAt hcap v _ (.inl e) = _
      simp only [readAt]
      rw [dite_eq_right hv]
      simp only [hi, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · have hsum : ∑ i', a (i', 0) * h i' (.inr i) = a (i, 0) := by
      simp only [hh, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp
    by_cases hs : N.src i = v
    · have hi : N.IsIncident v (.inr i) := Or.inl hs
      rw [localRead_src hcap hs]
      simp only [hi, ↓reduceIte]
      exact hsum.symm
    · by_cases ht : N.snk i = v
      · have hi : N.IsIncident v (.inr i) := Or.inr ht
        rw [localRead_snk hcap ht hs]
        simp only [hi, ↓reduceIte]
        exact hsum.symm
      · have hi : ¬ N.IsIncident v (.inr i) := by
          rintro (h1 | h1)
          · exact hs h1
          · exact ht h1
        change N.readAt hcap v _ (.inr i) = _
        simp only [readAt]
        rw [dite_eq_right hs, dite_eq_right ht]
        simp only [hi, ↓reduceIte, mul_zero, Finset.sum_const_zero]

theorem certifiesRate_of_selfOrthogonal (hcap : ∀ e, 0 < N.cap e) (side : N.V → Bool)
    (hside : ∀ a, side (N.augmentedEnds a).1 = true ∧ side (N.augmentedEnds a).2 = false)
    (D : N.V → Submodule F (N.E ⊕ N.S → F))
    (horth : ∀ v, ∀ u ∈ D v, ∀ u' ∈ D v, ∑ a, u a * u' a = 0)
    (h : N.S → N.E ⊕ N.S → F) (hh : ∀ i i', h i (.inr i') = if i' = i then 1 else 0)
    (hmem : ∀ i v, (fun a => if N.IsIncident v a then h i a else 0) ∈ D v) :
    N.CertifiesRate F 1 1 := by
  refine ⟨⟨fun v => (D v).comap (N.localRead hcap v), fun a => ?_, fun x a c hacc => ?_⟩⟩
  · refine ⟨fun s => ∑ i, a (i, 0) * h i (.inl s.1), fun v => ?_⟩
    rw [Submodule.mem_comap, localRead_view_complete hcap h hh]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i v)
  · obtain ⟨U, hU⟩ : ∃ U : N.V → N.E ⊕ N.S → F,
        ∀ v, U v = N.localRead hcap v (N.view v x a c) := ⟨_, fun _ => rfl⟩
    have hUmem : ∀ v, U v ∈ D v := fun v => by
      rw [hU]
      exact hacc v
    funext ⟨i₀, t⟩
    have ht : t = 0 := Subsingleton.elim _ _
    subst ht
    have key : ∀ v, ∑ b, U v b * (if N.IsIncident v b then h i₀ b else 0) = 0 :=
      fun v => horth v _ (hUmem v) _ (hmem i₀ v)
    have hb : ∀ b, ∑ v, (if side v then (1 : F) else -1) *
        (U v b * (if N.IsIncident v b then h i₀ b else 0)) =
        (U (N.augmentedEnds b).1 b - U (N.augmentedEnds b).2 b) * h i₀ b := by
      intro b
      have h1 := (hside b).1
      have h2 := (hside b).2
      have hpq : (N.augmentedEnds b).1 ≠ (N.augmentedEnds b).2 := by
        intro hpq
        rw [hpq, h2] at h1
        exact Bool.false_ne_true h1
      rw [Fintype.sum_eq_add _ _ hpq]
      · have i1 : N.IsIncident (N.augmentedEnds b).1 b := Or.inl rfl
        have i2 : N.IsIncident (N.augmentedEnds b).2 b := Or.inr rfl
        simp only [h1, h2, i1, i2, Bool.false_eq_true, ↓reduceIte]
        ring
      · rintro v ⟨hv1, hv2⟩
        have hi : ¬ N.IsIncident v b := by
          rintro (h3 | h3)
          · exact hv1 h3.symm
          · exact hv2 h3.symm
        simp only [hi, ↓reduceIte, mul_zero]
    have htotal : ∑ b, (U (N.augmentedEnds b).1 b - U (N.augmentedEnds b).2 b) * h i₀ b = 0 := by
      simp only [← hb]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, key, mul_zero, Finset.sum_const_zero]
    rw [Fintype.sum_sum_type] at htotal
    have hE : ∀ e : N.E, U (N.augmentedEnds (.inl e)).1 (.inl e) =
        U (N.augmentedEnds (.inl e)).2 (.inl e) := by
      intro e
      rw [hU, hU]
      show N.localRead hcap (N.ends e).1 (N.view (N.ends e).1 x a c) (.inl e) =
        N.localRead hcap (N.ends e).2 (N.view (N.ends e).2 x a c) (.inl e)
      rw [localRead_inl hcap (Or.inl rfl), localRead_inl hcap (Or.inr rfl)]
    have hS : ∀ i : N.S, U (N.augmentedEnds (.inr i)).1 (.inr i) -
        U (N.augmentedEnds (.inr i)).2 (.inr i) = a (i, 0) - c (i, 0) := by
      intro i
      have hpq : N.src i ≠ N.snk i := by
        intro hpq
        have h1 := (hside (.inr i)).1
        have h2 := (hside (.inr i)).2
        change side (N.src i) = true at h1
        change side (N.snk i) = false at h2
        rw [hpq, h2] at h1
        exact Bool.false_ne_true h1
      rw [hU, hU]
      show N.localRead hcap (N.src i) (N.view (N.src i) x a c) (.inr i) -
        N.localRead hcap (N.snk i) (N.view (N.snk i) x a c) (.inr i) = _
      rw [localRead_src hcap rfl, localRead_snk hcap rfl hpq]
    simp only [hE, sub_self, zero_mul, Finset.sum_const_zero, zero_add, hS, hh, mul_ite,
      mul_one, mul_zero] at htotal
    rw [Finset.sum_ite_eq'] at htotal
    simp only [Finset.mem_univ, ↓reduceIte] at htotal
    exact (sub_eq_zero.1 htotal).symm

end Network

end B0143
