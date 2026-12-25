module

public import B0120.Characters
public import B0120.Heisenberg.Operators
public import B0120.Lattice.GroupAverage
public import B0120.Lattice.HarderNarasimhan

@[expose] public section

namespace B0120

open Module

section Blocks

variable {K V Λ : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype Λ]

omit [Fintype Λ] in
theorem pi_inf_pi (A B : Λ → Submodule K V) :
    Submodule.pi Set.univ A ⊓ Submodule.pi Set.univ B =
      Submodule.pi Set.univ (fun x => A x ⊓ B x) := by
  ext v
  simp only [Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ, true_implies]
  exact ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩⟩

omit [Fintype Λ] in
theorem map_funCongrLeft_pi (e : Λ ≃ Λ) (A : Λ → Submodule K V) :
    (Submodule.pi Set.univ A).map (LinearEquiv.funCongrLeft K V e : (Λ → V) →ₗ[K] Λ → V) =
      Submodule.pi Set.univ (fun x => A (e x)) := by
  ext w
  simp only [Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, true_implies,
    LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩ x
    exact hv (e x)
  · intro h
    refine ⟨fun y => w (e.symm y), fun y => ?_, funext fun x => by simp⟩
    have := h (e.symm y)
    rwa [Equiv.apply_symm_apply] at this

variable [FiniteDimensional K V]

theorem finrank_pi_univ (A : Λ → Submodule K V) :
    finrank K ↥(Submodule.pi Set.univ A) = ∑ x, finrank K ↥(A x) := by
  rw [LinearEquiv.finrank_eq (piSubmoduleEquiv A), Module.finrank_pi_fintype]

theorem finrank_pi_const (U : Submodule K V) :
    finrank K ↥(Submodule.pi Set.univ (fun _ : Λ => U)) = Fintype.card Λ * finrank K U := by
  rw [finrank_pi_univ, Finset.sum_const, Finset.card_univ, smul_eq_mul]

end Blocks

section Representation

variable {K V G Λ : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G] [Fintype Λ]
  (χ : Λ → G →* Kˣ)

def characterRepresentation : Representation K G (Λ → V) where
  toFun t := LinearMap.pi fun x => ((χ x t : Kˣ) : K) • LinearMap.proj x
  map_one' := by
    refine LinearMap.ext fun v => funext fun x => ?_
    simp
  map_mul' s t := by
    refine LinearMap.ext fun v => funext fun x => ?_
    simp [mul_smul]

omit [Fintype Λ] in
theorem characterRepresentation_apply (t : G) (v : Λ → V) (x : Λ) :
    characterRepresentation (V := V) χ t v x = ((χ x t : Kˣ) : K) • v x := rfl

omit [Fintype Λ] in
theorem pi_invariant (A : Λ → Submodule K V) (t : G) :
    (Submodule.pi Set.univ A).map (characterRepresentation χ t) ≤ Submodule.pi Set.univ A := by
  rintro _ ⟨v, hv, rfl⟩
  rw [Submodule.mem_pi]
  intro x _
  rw [characterRepresentation_apply]
  exact Submodule.smul_mem _ _ ((Submodule.mem_pi.1 hv) x (Set.mem_univ x))

variable [Fintype G] [DecidableEq Λ]

theorem single_mem_of_characterRepresentation (hχ : Function.Injective χ)
    {P : Submodule K (Λ → V)} (hP : ∀ t, P.map (characterRepresentation χ t) ≤ P)
    {v : Λ → V} (hv : v ∈ P) (x : Λ) : Pi.single x (v x) ∈ P := by
  obtain ⟨a, ha⟩ := exists_dual_coefficients χ hχ x
  have hmem : ∑ t, a t • characterRepresentation χ t v ∈ P :=
    Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hP t (Submodule.mem_map_of_mem hv))
  convert hmem using 1
  funext y
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, characterRepresentation_apply, smul_smul]
  rw [← Finset.sum_smul, ha y]
  by_cases hy : y = x
  · subst hy; simp
  · simp [hy]

theorem eq_pi_of_invariant (hχ : Function.Injective χ) {P : Submodule K (Λ → V)}
    (hP : ∀ t, P.map (characterRepresentation χ t) ≤ P) :
    P = Submodule.pi Set.univ fun x => P.comap (LinearMap.single K (fun _ : Λ => V) x) := by
  ext v
  simp only [Submodule.mem_pi, Set.mem_univ, true_implies, Submodule.mem_comap,
    LinearMap.coe_single]
  constructor
  · intro hv x
    exact single_mem_of_characterRepresentation χ hχ hP hv x
  · intro h
    rw [← Finset.univ_sum_single v]
    exact Submodule.sum_mem _ fun x _ => h x

omit [Fintype Λ] in
theorem funCongrLeft_single (e : Λ ≃ Λ) {x y : Λ} (h : e y = x) (w : V) :
    LinearEquiv.funCongrLeft K V e (Pi.single x w) = Pi.single y w := by
  funext z
  simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  by_cases hz : z = y
  · subst hz; rw [h]; simp
  · rw [Pi.single_eq_of_ne hz, Pi.single_eq_of_ne]
    intro hez
    exact hz (e.injective (hez.trans h.symm))

variable [FiniteDimensional K V] [Nonempty Λ]

theorem sum_finrank_orbit_le_pairing {ι : Type*} [Fintype ι] (hχ : Function.Injective χ)
    (S : Set (Λ ≃ Λ)) (hS : ∀ x y : Λ, ∃ e ∈ S, e x = y)
    (hcard : Fintype.card ι = Fintype.card Λ) (W : ι → Submodule K V)
    (Y H : Submodule K (Λ → V))
    (hYS : ∀ e ∈ S, Y.map (LinearEquiv.funCongrLeft K V e : (Λ → V) →ₗ[K] Λ → V) ≤ Y)
    (hY : ∀ U : Submodule K V, finrank K ↥(Y ⊓ Submodule.pi Set.univ (fun _ => U)) =
      ∑ i, finrank K ↥(W i ⊓ U))
    {P : ℕ → Submodule K V} {s : ℕ → ℝ}
    (hP : IsHarderNarasimhanFiltration (familyDegree W) P s) :
    (∑ t, (finrank K ↥(Y.map (characterRepresentation χ t) ⊓ H) : ℝ)) ≤
      Fintype.card G * ∑ j ∈ Finset.range (finrank K V), s (j + 1) *
        ((finrank K ↥(H ⊓ Submodule.pi Set.univ (fun _ => P (j + 1))) : ℝ) -
          finrank K ↥(H ⊓ Submodule.pi Set.univ (fun _ => P j))) := by
  set ρ := characterRepresentation (V := V) χ with hρ
  have hn : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  refine sum_finrank_inf_le_layers ρ (fun j => Submodule.pi Set.univ (fun _ : Λ => P j)) s
    (finrank K V) ?_ ?_ ?_ ?_ (fun j => hP.nonneg _) Y H ?_
  · simp only [hP.zero]; exact Submodule.pi_univ_bot
  · intro i j hij
    exact Submodule.pi_mono fun x _ => hP.mono hij
  · simp only [hP.top]; exact Submodule.pi_top _
  · intro j t
    exact pi_invariant χ _ t
  intro j R hR hjR _
  replace hjR : Submodule.pi Set.univ (fun _ : Λ => P j) ≤ R := hjR
  show (finrank K ↥(Y ⊓ R) : ℝ) - finrank K ↥(Y ⊓ Submodule.pi Set.univ (fun _ : Λ => P j)) ≤
    s (j + 1) * (finrank K R - finrank K ↥(Submodule.pi Set.univ (fun _ : Λ => P j)))
  set Pj := Submodule.pi Set.univ (fun _ : Λ => P j) with hPj
  let L : Submodule K (Λ → V) → Prop := fun R => (∀ t, R.map (ρ t) ≤ R) ∧ Pj ≤ R
  let f : Submodule K (Λ → V) → ℝ := fun R =>
    (finrank K ↥(Y ⊓ R) : ℝ) - s (j + 1) * finrank K R
  have hfin : (f '' {R | L R}).Finite :=
    finite_image_of_eq f (fun R => finrank K ↥(Y ⊓ R)) (fun R => finrank K R)
      (finrank K (Λ → V)) (fun a b => (a : ℝ) - s (j + 1) * b) (fun R => Submodule.finrank_le _)
      (fun R => Submodule.finrank_le _) (fun R => rfl) _
  have hsm : ∀ A B, L A → L B → f A + f B ≤ f (A ⊔ B) + f (A ⊓ B) := by
    intro A B _ _
    have h1 := finrank_inf_add_finrank_inf_le Y A B
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq A B
    have h1' : (finrank K ↥(Y ⊓ A) : ℝ) + finrank K ↥(Y ⊓ B) ≤
        finrank K ↥(Y ⊓ (A ⊔ B)) + finrank K ↥(Y ⊓ (A ⊓ B)) := by exact_mod_cast h1
    have h2' : (finrank K ↥(A ⊔ B) : ℝ) + finrank K ↥(A ⊓ B) = finrank K A + finrank K B := by
      exact_mod_cast h2
    have h3 : s (j + 1) * finrank K ↥(A ⊔ B) + s (j + 1) * finrank K ↥(A ⊓ B) =
        s (j + 1) * finrank K A + s (j + 1) * finrank K B := by
      rw [← mul_add, ← mul_add, h2']
    simp only [f]
    linarith
  obtain ⟨Rs, ⟨hRsinv, hRsP⟩, hmax, hlarge⟩ := exists_largest_maximiser L f
    ⟨Pj, fun t => pi_invariant χ _ t, le_rfl⟩
    (fun A B hA hB => ⟨fun t => by rw [Submodule.map_sup]; exact sup_le_sup (hA.1 t) (hB.1 t),
      le_sup_of_le_left hA.2⟩)
    (fun A B hA hB => ⟨fun t => (Submodule.map_inf_le _).trans (inf_le_inf (hA.1 t) (hB.1 t)),
      le_inf hA.2 hB.2⟩) hfin hsm
  have hRseq := eq_pi_of_invariant χ hχ hRsinv
  set Bl := fun x => Rs.comap (LinearMap.single K (fun _ : Λ => V) x) with hBl
  have hfix : ∀ e ∈ S, Rs.map (LinearEquiv.funCongrLeft K V e : (Λ → V) →ₗ[K] Λ → V) ≤ Rs := by
    intro e he
    set φ := (LinearEquiv.funCongrLeft K V e : (Λ → V) →ₗ[K] Λ → V)
    have hmapRs : Rs.map φ = Submodule.pi Set.univ (fun x => Bl (e x)) := by
      conv_lhs => rw [hRseq]
      exact map_funCongrLeft_pi e Bl
    have hYe : Y.map φ = Y := Submodule.eq_of_le_of_finrank_le (hYS e he)
      (LinearEquiv.finrank_map_eq (LinearEquiv.funCongrLeft K V e) Y).ge
    refine hlarge _ ⟨?_, ?_⟩ ?_
    · rw [hmapRs]; exact fun t => pi_invariant χ _ t
    · calc Pj = Pj.map φ := (map_funCongrLeft_pi e (fun _ => P j)).symm
        _ ≤ Rs.map φ := Submodule.map_mono hRsP
    · simp only [f]
      have e1 : Y ⊓ Rs.map φ = (Y ⊓ Rs).map φ := by
        rw [Submodule.map_inf _ (LinearEquiv.funCongrLeft K V e).injective, hYe]
      rw [e1, LinearEquiv.finrank_map_eq (LinearEquiv.funCongrLeft K V e),
        LinearEquiv.finrank_map_eq (LinearEquiv.funCongrLeft K V e)]
  have hBle : ∀ x y, Bl x ≤ Bl y := by
    intro x y w hw
    obtain ⟨e, he, hey⟩ := hS y x
    have h1 : Pi.single x w ∈ Rs := hw
    have h2 : Pi.single y w ∈ Rs.map (LinearEquiv.funCongrLeft K V e : (Λ → V) →ₗ[K] Λ → V) := by
      rw [← funCongrLeft_single (K := K) e hey w]
      exact Submodule.mem_map_of_mem h1
    exact hfix e he h2
  set x₀ := Classical.arbitrary Λ
  set Bs := Bl x₀
  have hRsc : Rs = Submodule.pi Set.univ (fun _ : Λ => Bs) := by
    rw [hRseq]
    congr 1
    funext x
    exact le_antisymm (hBle x x₀) (hBle x₀ x)
  have hPB : P j ≤ Bs := by
    intro w hw
    show Pi.single x₀ w ∈ Rs
    refine hRsP ?_
    simp only [hPj, Submodule.mem_pi, Set.mem_univ, true_implies]
    intro x
    by_cases hx : x = x₀
    · subst hx; simpa using hw
    · rw [Pi.single_eq_of_ne hx]; exact Submodule.zero_mem _
  have hslope := hP.slope j Bs hPB
  simp only [familyDegree] at hslope
  rw [div_sub_div_same, div_le_iff₀ (by rw [hcard]; exact hn)] at hslope
  have hfR := hmax R ⟨hR, hjR⟩
  simp only [f] at hfR
  rw [hRsc, hY, finrank_pi_const] at hfR
  have hYPj := hY (P j)
  have hdPj := finrank_pi_const (Λ := Λ) (P j)
  rw [← hPj] at hYPj hdPj
  rw [hcard] at hslope
  push_cast at hfR hslope
  rw [hYPj, hdPj]
  push_cast
  linarith

end Representation

end B0120
