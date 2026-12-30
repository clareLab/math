module

public import B0192.Criteria.PermutationEquations

@[expose] public section

namespace B0192.PermutationEquations

universe u

variable {A B X : Type u} [Group A] [Group B]
  {V : Finset ℕ} {E : Edges A} {F : Edges B} {i j : ℕ}

theorem Identified.incident (h : Identified E i j) (hn : i ≠ j) :
    ∃ e ∈ E, (e.1 = i ∧ e.2.2 ≠ i) ∨ (e.1 ≠ i ∧ e.2.2 = i) := by
  by_contra! hh
  let x (n : ℕ) : ULift.{u} ℕ := ⟨if n = i then 1 else 0⟩
  have he : Solution E 1 x := by
    intro e he
    change x e.1 = x e.2.2
    obtain ⟨ha, hb⟩ := hh e he
    by_cases hs : e.1 = i
    · simp [x, hs, ha hs]
    simp [x, hs, hb hs]
  have ht := h _ 1 x he
  simp [x, Ne.symm hn] at ht

def redirect (i j n : ℕ) : ℕ := if n = i then j else n

theorem redirect_mem (hj : j ∈ V) (hn : i ≠ j) {n : ℕ} (hm : n ∈ V) :
    redirect i j n ∈ V.erase i := by
  by_cases h : n = i
  · simpa only [redirect, ite_eq_left h] using Finset.mem_erase.mpr ⟨Ne.symm hn, hj⟩
  simpa only [redirect, ite_eq_right h] using Finset.mem_erase.mpr ⟨h, hm⟩

def substitute (p : ℕ → ℕ) (d : ℕ → A) (e : ℕ × A × ℕ) : ℕ × A × ℕ :=
  (p e.1, (d e.2.2)⁻¹ * (e.2.1 * d e.1), p e.2.2)

theorem Inside.image [DecidableEq A] (he : Inside V E) (hj : j ∈ V) (hn : i ≠ j)
    (d : ℕ → A) :
    Inside (V.erase i) (E.image (substitute (redirect i j) d)) := by
  intro e h
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
  exact ⟨redirect_mem hj hn (he t ht).1, redirect_mem hj hn (he t ht).2⟩

theorem Solution.substitute [DecidableEq A] {σ : A →* Equiv.Perm X} {x : ℕ → X}
    {p : ℕ → ℕ} {d : ℕ → A} (h : Solution (E.image (substitute p d)) σ x) :
    Solution E σ (fun n => σ (d n) (x (p n))) := by
  intro e he
  have hh := h _ (Finset.mem_image_of_mem (PermutationEquations.substitute p d) he)
  change σ ((d e.2.2)⁻¹ * (e.2.1 * d e.1)) (x (p e.1)) = x (p e.2.2) at hh
  have ht := congrArg (σ (d e.2.2)) hh
  rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left, map_mul,
    Equiv.Perm.mul_apply] at ht
  exact ht

theorem contract_edge [DecidableEq A] (he : Inside V E) (e : ℕ × A × ℕ) (hm : e ∈ E)
    (ht : (e.1 = i ∧ e.2.2 ≠ i) ∨ (e.1 ≠ i ∧ e.2.2 = i)) :
    ∃ E' : Edges A, Inside (V.erase i) E' ∧ E'.card < E.card ∧
      ∀ (X : Type u) (σ : A →* Equiv.Perm X) (x : ℕ → X), Solution E' σ x →
        ∃ y : ℕ → X, Solution E σ y ∧ ∀ n, n ≠ i → y n = x n := by
  obtain ⟨k, a, hk, hn, hp, hd⟩ : ∃ (k : ℕ) (a : A), k ∈ V ∧ i ≠ k ∧
      redirect i k e.1 = redirect i k e.2.2 ∧
      e.2.1 * (if e.1 = i then a else 1) = (if e.2.2 = i then a else 1) := by
    rcases ht with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨_, e.2.1⁻¹, (he e hm).2, Ne.symm h', by simp [redirect, h, h'], by simp [h, h']⟩
    exact ⟨_, e.2.1, (he e hm).1, Ne.symm h, by simp [redirect, h, h'], by simp [h, h']⟩
  let d (n : ℕ) := if n = i then a else 1
  have hi : Inside V (E.erase e) := fun t h => he t (Finset.mem_of_mem_erase h)
  refine ⟨_, hi.image hk hn d, lt_of_le_of_lt Finset.card_image_le
    (Finset.card_erase_lt_of_mem hm), ?_⟩
  intro X σ x hx
  let y (n) := σ (d n) (x (redirect i k n))
  refine ⟨y, ?_, fun n h => by simp [y, d, redirect, h]⟩
  intro t h
  by_cases hte : t = e
  · subst t
    change e.2.1 * d e.1 = d e.2.2 at hd
    unfold y
    rw [← Equiv.Perm.mul_apply, ← map_mul, hd, hp]
  exact hx.substitute t (Finset.mem_erase.mpr ⟨hte, h⟩)

theorem Rigid.contract (hr : Rigid V E F) (he : Inside V E) (hf : Inside V F)
    (hj : j ∈ V) (hn : i ≠ j) (h : Identified E i j) :
    ∃ (E' : Edges A) (F' : Edges B), Inside (V.erase i) E' ∧ Inside (V.erase i) F' ∧
      Rigid (V.erase i) E' F' ∧ E'.card + F'.card < E.card + F.card := by
  classical
  obtain ⟨e, hm, ht⟩ := h.incident hn
  obtain ⟨E', he', hc, hs⟩ := contract_edge he e hm ht
  refine ⟨E', _, he', hf.image hj hn (fun _ => 1), ?_,
    Nat.add_lt_add_of_lt_of_le hc Finset.card_image_le⟩
  intro X σ τ x hx ht' n hm'
  obtain ⟨y, hy, hxy⟩ := hs X σ x hx
  have hy' : Solution F τ y := by
    have hu : (fun z => τ 1 (x (redirect i j z))) = y := by
      funext z
      by_cases hz : z = i
      · subst z
        rw [h X σ y hy, hxy j (Ne.symm hn), map_one]
        simp [redirect]
      simp [redirect, hz, hxy z hz]
    rw [← hu]
    exact ht'.substitute
  obtain ⟨ha, hb⟩ := Finset.mem_erase.mp hm'
  obtain ⟨hu, hs', ht''⟩ := hr X σ τ y hy hy' n hb
  rw [hxy n ha] at hu hs' ht''
  refine ⟨fun m hm => ?_, hs', ht''⟩
  obtain ⟨ha', hb'⟩ := Finset.mem_erase.mp hm
  exact (hu m hb').trans (hxy m ha')

theorem generator_bound (hv : V.Nonempty) (he : Inside V E) (hf : Inside V F)
    (hr : Rigid V E F) :
    ∃ (a : Finset A) (b : Finset B), Subgroup.closure (a : Set A) = ⊤ ∧
      Subgroup.closure (b : Set B) = ⊤ ∧
      a.card + b.card + V.card ≤ E.card + F.card + 1 := by
  induction V using Finset.strongInductionOn generalizing E F with
  | _ V ih =>
    by_cases ha : ∀ i ∈ V, ∀ j ∈ V, Identified E i j → i = j
    · by_cases hb : ∀ i ∈ V, ∀ j ∈ V, Identified F i j → i = j
      · have ht := subsingleton_of_separation hf hr ha hb
        have hc : V.card ≤ 1 := Finset.card_le_one.mpr fun _ h _ h' => ht h h'
        obtain ⟨a, h₁, h₂⟩ := hr.generates hv
        obtain ⟨b, h₃, h₄⟩ := hr.symm.generates hv
        exact ⟨a, b, h₁, h₃, by omega⟩
      push Not at hb
      obtain ⟨i, hi, j, hj, h, hn⟩ := hb
      obtain ⟨F', E', hf', he', hr', hc⟩ := hr.symm.contract hf he hj hn h
      obtain ⟨a, b, h₁, h₂, hu⟩ := ih _ (Finset.erase_ssubset hi)
        ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hn, hj⟩⟩ he' hf' hr'.symm
      rw [Finset.card_erase_of_mem hi] at hu
      exact ⟨a, b, h₁, h₂, by omega⟩
    push Not at ha
    obtain ⟨i, hi, j, hj, h, hn⟩ := ha
    obtain ⟨E', F', he', hf', hr', hc⟩ := hr.contract he hf hj hn h
    obtain ⟨a, b, h₁, h₂, hu⟩ := ih _ (Finset.erase_ssubset hi)
      ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hn, hj⟩⟩ he' hf' hr'
    rw [Finset.card_erase_of_mem hi] at hu
    exact ⟨a, b, h₁, h₂, by omega⟩

end B0192.PermutationEquations
