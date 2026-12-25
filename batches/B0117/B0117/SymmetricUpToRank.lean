module

public import B0117.SliceSymmetrisation

@[expose] public section

namespace B0117

open B0055

open Finset Function

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

omit [Field K] [AddCommGroup V] [Module K V] in
theorem _root_.B0055.IsSymmetricOn.comp_perm {I : Finset (Fin d)} {f : (Fin d → V) → K}
    (hf : IsSymmetricOn I f) (σ : Equiv.Perm (Fin d)) :
    IsSymmetricOn (I.map σ.toEmbedding) (fun x => f (x ∘ σ)) := by
  intro ρ hρ x
  have e : (x ∘ ρ) ∘ σ = (x ∘ σ) ∘ ⇑(σ⁻¹ * ρ * σ) := by
    funext i; simp
  have hfix : ∀ i, i ∉ I → (σ⁻¹ * ρ * σ) i = i := by
    intro i hi
    have : σ i ∉ I.map σ.toEmbedding := by simpa [mem_map_equiv] using hi
    simp [Equiv.Perm.mul_apply, hρ _ this]
  show f ((x ∘ ρ) ∘ σ) = f (x ∘ σ)
  rw [e, hf _ hfix]

omit [Field K] [AddCommGroup V] [Module K V] in
theorem piecewise_comp_of_map {I I' : Finset (Fin d)} {e : Equiv.Perm (Fin d)}
    (he : I.map e.toEmbedding = I') (x y : Fin d → V) :
    I'.piecewise x y ∘ e = I.piecewise (x ∘ e) (y ∘ e) := by
  funext i
  have hi : e i ∈ I' ↔ i ∈ I := by rw [← he]; simp
  by_cases h : i ∈ I
  · simp [Finset.piecewise, h, hi]
  · simp [Finset.piecewise, h, hi]

omit [Field K] [AddCommGroup V] [Module K V] in
theorem piecewise_comp_of_fix {I : Finset (Fin d)} {g : Equiv.Perm (Fin d)}
    (hg : ∀ i ∈ I, g i = i) (x y : Fin d → V) :
    I.piecewise x (y ∘ g) = I.piecewise x y ∘ g := by
  funext i
  by_cases h : i ∈ I
  · simp [Finset.piecewise, h, hg i h]
  · have hgi : g i ∉ I := fun h' => h (by
      have := hg _ h'
      rw [g.injective this] at h'
      exact h')
    simp [Finset.piecewise, h, hgi]

omit [Field K] [AddCommGroup V] [Module K V] in
theorem map_eq_of_fix {I : Finset (Fin d)} {g : Equiv.Perm (Fin d)} (hg : ∀ i ∈ I, g i = i) :
    I.map g.toEmbedding = I := by
  ext i
  simp only [mem_map_equiv]
  constructor
  · intro h
    have := hg _ h
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    exact h
  · intro h
    have := hg i h
    rw [← this, Equiv.symm_apply_apply]
    exact h

theorem isPartition_pair_of {I A B : Finset (Fin d)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : Disjoint A B) (hI : A ∪ B = I) : IsPartition I {A, B} where
  nonempty C hC := by
    simp only [mem_insert, mem_singleton] at hC
    rcases hC with h | h
    · rw [h]; exact hA
    · rw [h]; exact hB
  disjoint C hC C' hC' hne := by
    simp only [mem_insert, mem_singleton] at hC hC'
    rcases hC with h1 | h1 <;> rcases hC' with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]; exact hAB
    · rw [h1, h2]; exact hAB.symm
    · exact absurd (h1.trans h2.symm) hne
  mem_iff i := by
    rw [← hI, mem_union]
    simp

theorem decompOn_mul {I A B : Finset (Fin d)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : Disjoint A B) (hI : A ∪ B = I) {f g : (Fin d → V) → K} (hf : IsMultilinearOn A f)
    (hg : IsMultilinearOn B g) : DecompOn Set.univ I (fun x => f x * g x) 1 := by
  have hne : A ≠ B := by
    rintro rfl
    obtain ⟨i, hi⟩ := hA
    exact disjoint_left.1 hAB hi hi
  refine ⟨Unit, inferInstance, fun _ => ⟨{A, B}, fun C => if C = A then f else g, 1⟩, by simp,
    fun _ => ⟨⟨isPartition_pair_of hA hB hAB hI, fun C hC => ?_⟩, ?_⟩, fun x _ => ?_⟩
  · rcases mem_insert.1 hC with rfl | hC
    · simp only [↓reduceIte]; exact hf
    · rw [mem_singleton.1 hC]; simp only [hne.symm, ↓reduceIte]; exact hg
  · show 2 ≤ ({A, B} : Finset (Finset (Fin d))).card
    rw [card_pair hne]
  · simp only [Finset.univ_unique, Finset.sum_singleton, Term.eval, one_mul]
    rw [prod_pair hne]
    simp [hne.symm]

def IsSymmetricUpToRank (I : Finset (Fin d)) (u : (Fin d → V) → K) (N : ℕ) : Prop :=
  ∃ s : (Fin d → V) → K, IsMultilinearOn I s ∧ IsSymmetricOn I s ∧
    DecompOn Set.univ I (fun x => u x - s x) N

namespace IsSymmetricUpToRank

variable {I : Finset (Fin d)} {u v : (Fin d → V) → K} {N M : ℕ}

theorem of_symmetric (hm : IsMultilinearOn I u) (hs : IsSymmetricOn I u) :
    IsSymmetricUpToRank I u 0 :=
  ⟨u, hm, hs, (DecompOn.zero.congr fun x _ => (sub_self (u x)).symm)⟩

theorem of_decompOn (hu : DecompOn Set.univ I u N) : IsSymmetricUpToRank I u N :=
  ⟨fun _ => 0, IsMultilinearOn.zero, fun _ _ _ => rfl, hu.congr fun _ _ => (sub_zero _).symm⟩

theorem mono (hu : IsSymmetricUpToRank I u N) (hNM : N ≤ M) : IsSymmetricUpToRank I u M := by
  obtain ⟨s, hm, hs, hd⟩ := hu
  exact ⟨s, hm, hs, hd.mono hNM⟩

theorem congr (hu : IsSymmetricUpToRank I u N) (huv : ∀ x, u x = v x) :
    IsSymmetricUpToRank I v N := by
  obtain ⟨s, hm, hs, hd⟩ := hu
  exact ⟨s, hm, hs, hd.congr fun x _ => by rw [huv]⟩

theorem add (hu : IsSymmetricUpToRank I u N) (hv : IsSymmetricUpToRank I v M) :
    IsSymmetricUpToRank I (fun x => u x + v x) (N + M) := by
  obtain ⟨s, hm, hs, hd⟩ := hu
  obtain ⟨s', hm', hs', hd'⟩ := hv
  exact ⟨fun x => s x + s' x, hm.add hm', hs.add hs',
    (hd.add hd').congr fun x _ => by ring⟩

theorem const_mul (hu : IsSymmetricUpToRank I u N) (r : K) :
    IsSymmetricUpToRank I (fun x => r * u x) N := by
  obtain ⟨s, hm, hs, hd⟩ := hu
  exact ⟨fun x => r * s x, hm.const_mul r, hs.const_mul r,
    (hd.const_mul r).congr fun x _ => by ring⟩

theorem neg (hu : IsSymmetricUpToRank I u N) : IsSymmetricUpToRank I (fun x => -u x) N :=
  (hu.const_mul (-1)).congr fun x => by ring

theorem sub (hu : IsSymmetricUpToRank I u N) (hv : IsSymmetricUpToRank I v M) :
    IsSymmetricUpToRank I (fun x => u x - v x) (N + M) :=
  (hu.add hv.neg).congr fun x => by ring

theorem zero : IsSymmetricUpToRank I (fun _ : Fin d → V => (0 : K)) 0 :=
  of_symmetric IsMultilinearOn.zero fun _ _ _ => rfl

theorem sum {ι : Type*} (s : Finset ι) {F : ι → (Fin d → V) → K}
    (hF : ∀ x ∈ s, IsSymmetricUpToRank I (F x) N) :
    IsSymmetricUpToRank I (fun h => ∑ x ∈ s, F x h) (s.card * N) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero : IsSymmetricUpToRank I (fun _ : Fin d → V => (0 : K)) 0)
  | insert x s hx ih =>
    have h1 := (hF x (mem_insert_self x s)).add (ih fun y hy => hF y (mem_insert_of_mem hy))
    refine (h1.congr fun h => by rw [sum_insert hx]).mono ?_
    rw [card_insert_of_notMem hx]; ring_nf; omega

theorem perm (hu : IsSymmetricUpToRank I u N) (σ : Equiv.Perm (Fin d)) :
    IsSymmetricUpToRank (I.map σ.toEmbedding) (fun x => u (x ∘ σ)) N := by
  obtain ⟨s, hm, hs, hd⟩ := hu
  exact ⟨fun x => s (x ∘ σ), hm.comp_perm σ, hs.comp_perm σ, hd.perm σ⟩

theorem perm_of_map (hu : IsSymmetricUpToRank I u N) {σ : Equiv.Perm (Fin d)}
    (hσ : I.map σ.toEmbedding = I) : IsSymmetricUpToRank I (fun x => u (x ∘ σ)) N := by
  have := hu.perm σ
  rwa [hσ] at this

end IsSymmetricUpToRank

theorem hasSliceProperty_of_upToRank {I : Finset (Fin d)} {T : (Fin d → V) → K} {N : ℕ}
    (h : ∀ y : Fin d → V, IsSymmetricUpToRank I (fun x => T (I.piecewise x y)) N) :
    HasSliceProperty Set.univ I T N := fun y _ => h y

end B0117
