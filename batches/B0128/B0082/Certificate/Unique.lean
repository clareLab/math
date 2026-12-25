module

public import B0082.Certificate.Circulation

@[expose] public section

namespace B0082

open B0073 B0073.Network

namespace Network

variable {N : Network} {K : Type*} [Field K] {k n : ℕ}

theorem view_add (v : N.V) (x y : N.Slot n → K) (a b c d : N.S × Fin k → K) :
    N.view v (x + y) (a + b) (c + d) = N.view v x a c + N.view v y b d := by
  funext t
  rcases t with s | j | j <;> rfl

theorem view_sub (v : N.V) (x y : N.Slot n → K) (a b c d : N.S × Fin k → K) :
    N.view v (x - y) (a - b) (c - d) = N.view v x a c - N.view v y b d := by
  funext t
  rcases t with s | j | j <;> rfl

theorem view_smul (v : N.V) (r : K) (x : N.Slot n → K) (a c : N.S × Fin k → K) :
    N.view v (r • x) (r • a) (r • c) = r • N.view v x a c := by
  funext t
  rcases t with s | j | j <;> rfl

theorem view_zero (v : N.V) :
    N.view v (0 : N.Slot n → K) (0 : N.S × Fin k → K) 0 = 0 := by
  funext t
  rcases t with s | j | j <;> rfl

def LinearCertificate.Accepts (C : N.LinearCertificate K k n) (x : N.Slot n → K)
    (a c : N.S × Fin k → K) : Prop :=
  ∀ v, N.view v x a c ∈ C.check v

namespace LinearCertificate

variable (C : N.LinearCertificate K k n)

theorem accepts_zero : C.Accepts 0 0 0 := fun v => by
  rw [view_zero]
  exact zero_mem _

theorem Accepts.add {C : N.LinearCertificate K k n} {x y : N.Slot n → K}
    {a b c d : N.S × Fin k → K} (h₁ : C.Accepts x a c) (h₂ : C.Accepts y b d) :
    C.Accepts (x + y) (a + b) (c + d) := fun v => by
  rw [view_add]
  exact add_mem (h₁ v) (h₂ v)

theorem Accepts.sub {C : N.LinearCertificate K k n} {x y : N.Slot n → K}
    {a b c d : N.S × Fin k → K} (h₁ : C.Accepts x a c) (h₂ : C.Accepts y b d) :
    C.Accepts (x - y) (a - b) (c - d) := fun v => by
  rw [view_sub]
  exact sub_mem (h₁ v) (h₂ v)

theorem Accepts.smul {C : N.LinearCertificate K k n} {x : N.Slot n → K}
    {a c : N.S × Fin k → K} (r : K) (h : C.Accepts x a c) :
    C.Accepts (r • x) (r • a) (r • c) := fun v => by
  rw [view_smul]
  exact Submodule.smul_mem _ r (h v)

def RestrictionSurjective (Z : Finset (N.Slot n)) : Prop :=
  ∀ t : N.Slot n → K, ∃ w, C.Accepts w 0 0 ∧ ∀ z ∈ Z, w z = t z

theorem exists_coordinates : ∃ Z : Finset (N.Slot n), C.RestrictionSurjective Z ∧
    ∀ w, C.Accepts w 0 0 → (∀ z ∈ Z, w z = 0) → w = 0 := by
  classical
  have h0 : (∅ : Finset (N.Slot n)) ∈
      (Finset.univ.powerset.filter fun Z => C.RestrictionSurjective Z) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_powerset.2 (Finset.empty_subset _), fun _ => ⟨0, C.accepts_zero,
      fun z hz => absurd hz (Finset.notMem_empty z)⟩⟩
  obtain ⟨Z, hZ, hmax⟩ := Finset.exists_max_image _ Finset.card ⟨_, h0⟩
  rw [Finset.mem_filter] at hZ
  refine ⟨Z, hZ.2, fun w hw hwZ => ?_⟩
  by_contra hne
  obtain ⟨s, hs⟩ : ∃ s, w s ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hsZ : s ∉ Z := fun h => hs (hwZ s h)
  have hsurj : C.RestrictionSurjective (insert s Z) := by
    intro t
    obtain ⟨w', hw', hw'Z⟩ := hZ.2 t
    refine ⟨w' + ((t s - w' s) / w s) • w, ?_, fun z hz => ?_⟩
    · have := hw'.add (hw.smul ((t s - w' s) / w s))
      simpa using this
    · rcases Finset.mem_insert.1 hz with h | hz
      · rw [h]
        have hs' : w s ≠ 0 := hs
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hs']
        ring
      · simp [hw'Z z hz, hwZ z hz]
  have hle := hmax (insert s Z) (Finset.mem_filter.2
    ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hsurj⟩)
  rw [Finset.card_insert_of_notMem hsZ] at hle
  omega

def zeroSubmodule (Z : Finset (N.Slot n)) (v : N.V) : Submodule K (N.View k n v → K) where
  carrier := {y | ∀ s ∈ Z, ∀ h : (N.ends s.1).1 = v, y (.inl ⟨s, Or.inl h⟩) = 0}
  add_mem' := fun ha hb s hs h =>
    (congrArg₂ (· + ·) (ha s hs h) (hb s hs h)).trans (add_zero 0)
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun r _ hy s hs h => (congrArg (r • ·) (hy s hs h)).trans (smul_zero r)

theorem exists_unique_certificate (C : N.LinearCertificate K k n) :
    ∃ C' : N.LinearCertificate K k n, ∀ a, ∃! x, ∀ v, N.view v x a a ∈ C'.check v := by
  obtain ⟨Z, hsurj, hinj⟩ := C.exists_coordinates
  have hacc : ∀ x a c, (∀ v, N.view v x a c ∈ C.check v ⊓ zeroSubmodule Z v) ↔
      C.Accepts x a c ∧ ∀ s ∈ Z, x s = 0 := by
    intro x a c
    refine ⟨fun h => ⟨fun v => (h v).1, fun s hs => (h _).2 s hs rfl⟩,
      fun h v => ⟨h.1 v, fun s hs _ => h.2 s hs⟩⟩
  refine ⟨⟨fun v => C.check v ⊓ zeroSubmodule Z v, fun a => ?_, fun x a c h => ?_⟩,
    fun a => ?_⟩
  · obtain ⟨x, hx⟩ := C.complete a
    obtain ⟨w, hw, hwZ⟩ := hsurj x
    refine ⟨x - w, (hacc _ _ _).2 ⟨?_, fun s hs => by simp [hwZ s hs]⟩⟩
    have := (show C.Accepts x a a from hx).sub hw
    simpa using this
  · exact C.sound x a c fun v => ((hacc x a c).1 h).1 v
  · obtain ⟨x, hx⟩ := C.complete a
    obtain ⟨w, hw, hwZ⟩ := hsurj x
    have hex : ∀ v, N.view v (x - w) a a ∈ C.check v ⊓ zeroSubmodule Z v := by
      refine (hacc _ _ _).2 ⟨?_, fun s hs => by simp [hwZ s hs]⟩
      have := (show C.Accepts x a a from hx).sub hw
      simpa using this
    refine ⟨x - w, hex, fun y hy => ?_⟩
    obtain ⟨hy1, hy2⟩ := (hacc _ _ _).1 hy
    obtain ⟨hx1, hx2⟩ := (hacc _ _ _).1 hex
    have h := hinj (y - (x - w)) (by simpa using hy1.sub hx1)
      (fun z hz => by simp [hy2 z hz, hx2 z hz])
    exact sub_eq_zero.1 h

end LinearCertificate

end Network

end B0082
