module

public import B0175.Entropy.MarkerImages

@[expose] public section

namespace B0175

section Surjectivity

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] {M : Subgroup Γ}
  (N : Subgroup Γ) (j : ℕ) {Λ : Type*} [Fintype Λ] {d : ℕ}
  {L : Λ → MarkerClass p → Subgroup Γ} {C Y : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)}
  (J : ℕ)

omit [Fact p.Prime] in
theorem exists_linePhases {I : Type*} (pts : I → Γ ⧸ N) (vals : I → ZMod (p ^ (2 * j)))
    (hsep : ∀ i i' (m : M), (m : Γ) • pts i = pts i' → i = i') :
    ∃ ζ : MulAction.orbitRel.Quotient M (Γ ⧸ N) → ZMod (p ^ (2 * j)),
      ∀ i, ζ (Quotient.mk _ (pts i)) = vals i := by
  classical
  refine ⟨fun O => if h : ∃ i, Quotient.mk (MulAction.orbitRel M (Γ ⧸ N)) (pts i) = O then
    vals h.choose else 0, fun i => ?_⟩
  have h : ∃ i', Quotient.mk (MulAction.orbitRel M (Γ ⧸ N)) (pts i') =
      Quotient.mk (MulAction.orbitRel M (Γ ⧸ N)) (pts i) := ⟨i, rfl⟩
  simp only [dite_eq_left h]
  obtain ⟨m, hm⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.exact h.choose_spec))
  exact congrArg vals (hsep i h.choose m hm).symm

theorem exists_exactSubgroup_pattern [N.Normal] {Lk : Subgroup Γ}
    {Ck : AddSubgroup (Lk → Fin d → ZMod p)}
    (hCinv : ∀ l₀ : Lk, ∀ y ∈ Ck, (fun l => y (l₀ * l)) ∈ Ck)
    (hCper : ∀ y ∈ Ck, ∀ m : Lk, (m : Γ) ∈ N → ∀ l, y (m * l) = y l)
    (W : Finset Γ) {I : Type*} (pts : I → Γ ⧸ N)
    (hsep : ∀ (i i' : I) (w w' : W) (l : Lk),
      (l : Γ) • (((w : Γ) : Γ ⧸ Lk).out⁻¹ • pts i) = ((w' : Γ) : Γ ⧸ Lk).out⁻¹ • pts i' →
        i = i' ∧ ((w : Γ) : Γ ⧸ Lk) = ((w' : Γ) : Γ ⧸ Lk))
    (π : I → W → Fin d → ZMod p) (hπ : ∀ i, π i ∈ cosetPatterns Lk W (Ck : Set _)) :
    ∃ φ ∈ exactSubgroup N Lk Ck, ∀ i (w : W), φ ((w : Γ)⁻¹ • pts i) = π i w := by
  have h := image_namePatterns_eq (C := Ck) hCinv hCper W pts hsep
  have hmem : (fun q : I × W => π q.1 q.2) ∈
      (fun φ : Γ ⧸ N → Fin d → ZMod p => fun q : I × W => φ ((q.2 : Γ)⁻¹ • pts q.1)) ''
        exactMicrostates N (coinduced Lk (Ck : Set (Lk → Fin d → ZMod p))) := by
    rw [h]
    exact fun i => hπ i
  obtain ⟨φ, hφ, hφπ⟩ := hmem
  exact ⟨φ, hφ, fun i w => congrFun hφπ (i, w)⟩

variable (hCinv : ∀ i κ, ∀ l₀ : L i κ, ∀ y ∈ C i κ, (fun l => y (l₀ * l)) ∈ C i κ)
  (hCper : ∀ i κ, ∀ y ∈ C i κ, ∀ m : L i κ, (m : Γ) ∈ N → ∀ l, y (m * l) = y l)
  {W : Finset Γ} (hpat : ∀ i (κ : classesBelow (p := p) J),
    (fun y : L i κ → Fin d → ZMod p => fun f : offsetSet (L i κ) W => y f) ''
        (C i κ : Set _) =
      (fun y : L i κ → Fin d → ZMod p => fun f : offsetSet (L i κ) W => y f) ''
        (Y i κ : Set _))

include hCinv hCper hpat in
theorem exists_microData_eq [N.Normal] {K : Type*} (v : K → Γ ⧸ N)
    (hsepM : ∀ (k k' : K) (c c' : windowBlocks M W) (m : M),
      (m : Γ) • ((c : Γ ⧸ M).out⁻¹ • v k) = (c' : Γ ⧸ M).out⁻¹ • v k' → k = k' ∧ c = c')
    (hsepL : ∀ i (κ : classesBelow (p := p) J) (k k' : K) (w w' : W) (l : L i κ),
      (l : Γ) • (((w : Γ) : Γ ⧸ L i κ).out⁻¹ • v k) = ((w' : Γ) : Γ ⧸ L i κ).out⁻¹ • v k' →
        k = k' ∧ ((w : Γ) : Γ ⧸ L i κ) = ((w' : Γ) : Γ ⧸ L i κ))
    (x : K → PatternData p M j Λ d J W) (hx : ∀ k, x k ∈ patternImage M j J L Y W) :
    ∃ e : MarkerRandomness M N j L C J, ∀ k, microData M N j L C J (W := W) (v k) e = x k := by
  classical
  obtain ⟨ζ, hζ⟩ := exists_linePhases (M := M) N j (I := K × windowBlocks M W)
    (fun q => (q.2 : Γ ⧸ M).out⁻¹ • v q.1) (fun q => (x q.1).1 q.2)
    (fun q q' m hm => by
      obtain ⟨h1, h2⟩ := hsepM q.1 q'.1 q.2 q'.2 m hm
      exact Prod.ext h1 h2)
  have hval : ∀ i (κ : classesBelow (p := p) J), ∃ φ ∈ exactSubgroup N (L i κ) (C i κ),
      ∀ k (w : W), φ ((w : Γ)⁻¹ • v k) = (x k).2 w i κ := by
    intro i κ
    refine exists_exactSubgroup_pattern N (hCinv i κ) (hCper i κ) W v (hsepL i κ)
      (fun k w => (x k).2 w i κ) fun k => ?_
    have h := (mem_patternImage_iff j J).mp (hx k) i κ
    rwa [← cosetPatterns_eq W (offsetSet (L i κ) W) (cosetOffset_mem_offsetSet (L i κ) W)
      (hpat i κ)] at h
  choose φ hφ hφx using hval
  refine ⟨(ζ, fun i κ => ⟨φ i κ, hφ i κ⟩), fun k => ?_⟩
  exact Prod.ext (funext fun c => hζ (k, c))
    (funext fun w => funext fun i => funext fun κ => hφx i κ k w)

include hCinv hCper hpat in
theorem range_microData [N.Normal] (v : Γ ⧸ N)
    (hsepM : ∀ (c c' : windowBlocks M W) (m : M),
      (m : Γ) • ((c : Γ ⧸ M).out⁻¹ • v) = (c' : Γ ⧸ M).out⁻¹ • v → c = c')
    (hsepL : ∀ i (κ : classesBelow (p := p) J) (w w' : W) (l : L i κ),
      (l : Γ) • (((w : Γ) : Γ ⧸ L i κ).out⁻¹ • v) = ((w' : Γ) : Γ ⧸ L i κ).out⁻¹ • v →
        ((w : Γ) : Γ ⧸ L i κ) = ((w' : Γ) : Γ ⧸ L i κ)) :
    Set.range (microData M N j L C J (W := W) v) =
      (patternImage M j J L Y W : Set (PatternData p M j Λ d J W)) := by
  ext x
  constructor
  · rintro ⟨e, rfl⟩
    exact mem_patternImage_of_microData N j J hpat v e
  · intro hx
    obtain ⟨e, he⟩ := exists_microData_eq N j J hCinv hCper hpat (K := Unit) (fun _ => v)
      (fun _ _ c c' m hm => ⟨rfl, hsepM c c' m hm⟩)
      (fun i κ _ _ w w' l hl => ⟨rfl, hsepL i κ w w' l hl⟩) (fun _ => x) fun _ => hx
    exact ⟨e, he ()⟩

include hCinv hCper hpat in
theorem range_microData_prod [N.Normal] (v v' : Γ ⧸ N)
    (hsepM : ∀ (b b' : Bool) (c c' : windowBlocks M W) (m : M),
      (m : Γ) • ((c : Γ ⧸ M).out⁻¹ • cond b v' v) = (c' : Γ ⧸ M).out⁻¹ • cond b' v' v →
        b = b' ∧ c = c')
    (hsepL : ∀ i (κ : classesBelow (p := p) J) (b b' : Bool) (w w' : W) (l : L i κ),
      (l : Γ) • (((w : Γ) : Γ ⧸ L i κ).out⁻¹ • cond b v' v) =
          ((w' : Γ) : Γ ⧸ L i κ).out⁻¹ • cond b' v' v →
        b = b' ∧ ((w : Γ) : Γ ⧸ L i κ) = ((w' : Γ) : Γ ⧸ L i κ)) :
    Set.range ((microData M N j L C J (W := W) v).prod (microData M N j L C J (W := W) v')) =
      (patternImage M j J L Y W : Set (PatternData p M j Λ d J W)) ×ˢ
        (patternImage M j J L Y W : Set (PatternData p M j Λ d J W)) := by
  ext ⟨x, x'⟩
  constructor
  · rintro ⟨e, he⟩
    simp only [AddMonoidHom.prod_apply, Prod.mk.injEq] at he
    rw [← he.1, ← he.2]
    exact ⟨mem_patternImage_of_microData N j J hpat v e,
      mem_patternImage_of_microData N j J hpat v' e⟩
  · rintro ⟨hx1, hx2⟩
    obtain ⟨e, he⟩ := exists_microData_eq N j J hCinv hCper hpat (K := Bool)
      (fun b => cond b v' v) hsepM hsepL (fun b => cond b x' x) fun b => by
        cases b
        · exact hx1
        · exact hx2
    refine ⟨e, ?_⟩
    simp only [AddMonoidHom.prod_apply]
    exact Prod.ext (he false) (he true)

end Surjectivity

end B0175
