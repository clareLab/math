module

public import B0128.Statements.Main
public import B0082.Certificate.Circulation

@[expose] public section

namespace B0128

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network

namespace Network

abbrev RelabelCoordinate (N N' : Network) (k n : ℕ) : Type :=
  N'.Slot n ⊕ ((N'.S × Fin k) ⊕ ((N'.S × Fin k) ⊕ N.Slot n))

variable {N N' : Network} {K : Type*} [Field K] {k n : ℕ}

section Relabel

variable (ι : N'.E → N.E) (hcap : ∀ e', N.cap (ι e') = N'.cap e')

def slotEmb (s' : N'.Slot n) : N.Slot n :=
  ⟨ι s'.1, Fin.cast (congrArg (· * n) (hcap s'.1).symm) s'.2⟩

variable {ι hcap}

theorem slotEmb_injective (hι : Function.Injective ι) :
    Function.Injective (slotEmb (n := n) ι hcap) := by
  rintro ⟨e1, t1⟩ ⟨e2, t2⟩ h
  have h' := Sigma.mk.inj_iff.1 h
  have he : e1 = e2 := hι h'.1
  subst he
  have h3 := congrArg Fin.val (eq_of_heq h'.2)
  exact Sigma.ext rfl (heq_of_eq (Fin.ext h3))

theorem exists_slotEmb_eq {s : N.Slot n} (hs : ∃ e', ι e' = s.1) :
    ∃ s', slotEmb ι hcap s' = s := by
  obtain ⟨e, t⟩ := s
  obtain ⟨e', he⟩ := hs
  simp only at he
  subst he
  exact ⟨⟨e', Fin.cast (congrArg (· * n) (hcap e')) t⟩, Sigma.ext rfl (heq_of_eq (Fin.ext rfl))⟩

variable (ι hcap) (σ : N.S ≃ N'.S)

open Classical in
noncomputable def relabelIndex (v : N.V) : N.View k n v → RelabelCoordinate N N' k n
  | .inl s => if h : ∃ s', slotEmb ι hcap s' = s.1 then .inl h.choose else .inr (.inr (.inr s.1))
  | .inr (.inl j) => .inr (.inl (σ j.1.1, j.1.2))
  | .inr (.inr j) => .inr (.inr (.inl (σ j.1.1, j.1.2)))

def relabelIndex' (v' : N'.V) : N'.View k n v' → RelabelCoordinate N N' k n
  | .inl s => .inl s.1
  | .inr (.inl j) => .inr (.inl j.1)
  | .inr (.inr j) => .inr (.inr (.inl j.1))

end Relabel

theorem certifiesRate_of_relabel (β : N.V → N'.V) (ι : N'.E → N.E) (_hι : Function.Injective ι)
    (σ : N.S ≃ N'.S)
    (hends : ∀ e', β (N.ends (ι e')).1 = (N'.ends e').1 ∧ β (N.ends (ι e')).2 = (N'.ends e').2)
    (hcap : ∀ e', N.cap (ι e') = N'.cap e')
    (hint : ∀ e, (∀ e', ι e' ≠ e) → β (N.ends e).1 = β (N.ends e).2)
    (hsrc : ∀ i, N'.src (σ i) = β (N.src i)) (hsnk : ∀ i, N'.snk (σ i) = β (N.snk i))
    (hC : N.CertifiesRate K k n) : N'.CertifiesRate K k n := by
  classical
  obtain ⟨C⟩ := hC
  let idx : (v : N.V) → N.View k n v → RelabelCoordinate N N' k n :=
    fun v => relabelIndex (k := k) ι hcap σ v
  let idx' : (v' : N'.V) → N'.View k n v' → RelabelCoordinate N N' k n :=
    fun v' => relabelIndex' (N := N) (k := k) v'
  let W : (v' : N'.V) → Submodule K (RelabelCoordinate N N' k n → K) := fun v' =>
    ⨅ (v : N.V) (_ : β v = v'), (C.check v).comap (LinearMap.funLeft K K (idx v))
  have hW1 : ∀ v' z, (∀ v, β v = v' → z ∘ idx v ∈ C.check v) → z ∈ W v' :=
    fun v' z h => (Submodule.mem_iInf _).2 fun v => (Submodule.mem_iInf _).2 fun hv =>
      Submodule.mem_comap.2 (h v hv)
  have hW2 : ∀ v' z, z ∈ W v' → ∀ v, β v = v' → z ∘ idx v ∈ C.check v :=
    fun v' z h v hv =>
      Submodule.mem_comap.1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h v) hv)
  refine ⟨⟨fun v' => (W v').map (LinearMap.funLeft K K (idx' v')), fun a' => ?_,
    fun x' a' c' hacc => ?_⟩⟩
  · let a : N.S × Fin k → K := fun j => a' (σ j.1, j.2)
    obtain ⟨x, hx⟩ := C.complete a
    let z : RelabelCoordinate N N' k n → K := fun γ => match γ with
      | .inl s' => x (slotEmb ι hcap s')
      | .inr (.inl j) => a' j
      | .inr (.inr (.inl j)) => a' j
      | .inr (.inr (.inr s)) => x s
    refine ⟨fun s' => x (slotEmb ι hcap s'), fun v' => ⟨z, hW1 v' z fun v _ => ?_, ?_⟩⟩
    · have : z ∘ idx v = N.view v x a a := by
        funext t
        rcases t with ⟨s, hs⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
        · show z (relabelIndex ι hcap σ v (.inl ⟨s, hs⟩)) = x s
          simp only [relabelIndex]
          split_ifs with h
          · show x (slotEmb ι hcap h.choose) = x s
            rw [h.choose_spec]
          · rfl
        · rfl
        · rfl
      rw [this]
      exact hx v
    · funext t
      rcases t with ⟨s, hs⟩ | ⟨j, hj⟩ | ⟨j, hj⟩ <;> rfl
  · have hz : ∀ v', ∃ z ∈ W v', z ∘ idx' v' = N'.view v' x' a' c' := fun v' => by
      obtain ⟨z, hz, hzv⟩ := hacc v'
      exact ⟨z, hz, hzv⟩
    choose z hzW hzv using hz
    have hzslot : ∀ v' (s' : N'.Slot n), ((N'.ends s'.1).1 = v' ∨ (N'.ends s'.1).2 = v') →
        z v' (.inl s') = x' s' := fun v' s' hs' => congrFun (hzv v') (.inl ⟨s', hs'⟩)
    have hzin : ∀ v' (j : N'.S × Fin k), N'.src j.1 = v' → z v' (.inr (.inl j)) = a' j :=
      fun v' j hj => congrFun (hzv v') (.inr (.inl ⟨j, hj⟩))
    have hzcl : ∀ v' (j : N'.S × Fin k), N'.snk j.1 = v' →
        z v' (.inr (.inr (.inl j))) = c' j := fun v' j hj => congrFun (hzv v') (.inr (.inr ⟨j, hj⟩))
    let x : N.Slot n → K := fun s =>
      if h : ∃ s', slotEmb ι hcap s' = s then x' h.choose
      else z (β (N.ends s.1).1) (.inr (.inr (.inr s)))
    let a : N.S × Fin k → K := fun j => a' (σ j.1, j.2)
    let c : N.S × Fin k → K := fun j => c' (σ j.1, j.2)
    have hacc' : ∀ v, N.view v x a c ∈ C.check v := by
      intro v
      have hmem := hW2 (β v) (z (β v)) (hzW (β v)) v rfl
      have : N.view v x a c = z (β v) ∘ idx v := by
        funext t
        rcases t with ⟨s, hs⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
        · show x s = z (β v) (relabelIndex ι hcap σ v (.inl ⟨s, hs⟩))
          simp only [relabelIndex, x]
          split_ifs with h
          · symm
            apply hzslot
            rw [← h.choose_spec] at hs
            have he := hends h.choose.1
            rcases hs with hs | hs
            · left
              rw [← he.1]
              exact congrArg β hs
            · right
              rw [← he.2]
              exact congrArg β hs
          · have hext : ∀ e', ι e' ≠ s.1 := fun e' he' => h (exists_slotEmb_eq ⟨e', he'⟩)
            rcases hs with hs | hs
            · rw [hs]
            · rw [hint s.1 hext, hs]
        · show a' (σ j.1, j.2) = z (β v) (.inr (.inl (σ j.1, j.2)))
          rw [hzin (β v) (σ j.1, j.2) (by show N'.src (σ j.1) = β v; rw [hsrc, hj])]
        · show c' (σ j.1, j.2) = z (β v) (.inr (.inr (.inl (σ j.1, j.2))))
          rw [hzcl (β v) (σ j.1, j.2) (by show N'.snk (σ j.1) = β v; rw [hsnk, hj])]
      rw [this]
      exact hmem
    have hca := C.sound x a c hacc'
    funext j
    obtain ⟨i', l⟩ := j
    have := congrFun hca (σ.symm i', l)
    simp only [a, c, Equiv.apply_symm_apply] at this
    exact this

end Network

end B0128
