module

public import B0188.ProP.RowDifferential

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w z t

variable {k : Type u} [Field k] {C : Type v} [Group C] [Fintype C]
  {Q : Type w} [Group Q] (π : C →* Q) {V : Type z} [AddCommGroup V] [Module k V]
  (ρ : C →* Module.End k V) {a b c : ℕ}

local notation "B" => MonoidAlgebra k C

variable {n : ℕ} (F : GradedDifferential k n k V)

namespace RowModule

variable [Fintype Q] {π ρ F} {T : Mat (MonoidAlgebra k C) a b}
  {A : Mat (MonoidAlgebra k Q) a b} (hT : T.map (mapDomainAlgHom k k π) = A)
  (hf : EquivariantDifferential ρ F)

local notation "S" => MonoidAlgebra k Q
local notation "Y" => RowModule π ρ T
local notation "Z" => RowModule (MonoidHom.id Q) (1 : Q →* Module.End k k) A

theorem coordinates_pow (m : ℕ) (x : Y) (i : Fin b) (q : Q) :
    coordinates (((differential hT hf).d ^ m) x) i q = (F.d ^ m) (coordinates x i q) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ' F.d, mul_apply_eq_comp]
    change F.d (coordinates (((differential hT hf).d ^ m) x) i q) = _
    rw [ih]

variable {D : Type*} [Group D] [Fintype D] {W : Type z} [AddCommGroup W] [Module k W]
  {σ : D →* Module.End k W} {ψ : D →* Q} {L : Mat (MonoidAlgebra k D) a b}
  {E : GradedDifferential k n k W} (hL : L.map (mapDomainAlgHom k k ψ) = A)
  (he : EquivariantDifferential σ E) (τ : C →* D) (hπ : ∀ g, ψ (τ g) = π g)
  (ht : T.map (mapDomainAlgHom k k τ) = L)
  (l : F.Transition E) (hl : ∀ g v, l.map (ρ g v) = σ (τ g) (l.map v))

def transition (hπ : ∀ g, ψ (τ g) = π g) (ht : T.map (mapDomainAlgHom k k τ) = L)
    (hl : ∀ g v, l.map (ρ g v) = σ (τ g) (l.map v)) :
    (differential hT hf).Transition (differential hL he) where
  map := map l.map (map_mem τ hπ ht _ hl)
  comm x := ext fun i q => l.comm (coordinates x i q)
  projection m x := ext fun i q => l.projection m (coordinates x i q)
  augmentation x := ext fun i q => l.augmentation (coordinates x i q)

variable {H : Type*} [Group H] [Fintype H] {s : ℕ} (f : H →* C) (r : Fin s → C)
  (hb : Function.Bijective (cosetMap f r)) (hs : Function.Surjective π) (hk : π.ker ≤ f.range)
  (J : Mat (MonoidAlgebra k H) (b * s) (a * s))
  (hj : cosetMatrix f r T * J * cosetMatrix f r T = cosetMatrix f r T)

include hb hs hk hj in
theorem transition_vanishes (hv : l.Vanishes) : (transition hT hf hL he τ l hπ ht hl).Vanishes := by
  intro m j hj₀ hjn x hx hd ha
  let M : Submodule k V :=
    { carrier := {y | F.proj m y = y ∧ (F.d ^ j) y = 0 ∧ (m = 0 → F.aug y = 0)}
      zero_mem' := by simp
      add_mem' := by
        rintro u v ⟨hu, h₁, h₂⟩ ⟨hw, h₃, h₄⟩
        exact ⟨by rw [map_add, hu, hw], by rw [map_add, h₁, h₃, add_zero],
          fun h => by rw [map_add, h₂ h, h₄ h, add_zero]⟩
      smul_mem' := by
        rintro a u ⟨hu, h₁, h₂⟩
        exact ⟨by rw [map_smul, hu], by rw [map_smul, h₁, smul_zero],
          fun h => by rw [map_smul, h₂ h, smul_zero]⟩ }
  have hm (g : C) : ∀ y ∈ M, ρ g y ∈ M := by
    rintro y ⟨hy, h₁, h₂⟩
    refine ⟨by rw [hf.proj, hy], ?_, fun h => (hf.aug g y).trans (h₂ h)⟩
    have hc : Commute F.d (ρ g) := LinearMap.ext (hf.differential g)
    rw [← mul_apply_eq_comp, (hc.pow_left j).eq, mul_apply_eq_comp, h₁, map_zero]
  have hmem (i : Fin b) (q : Q) : coordinates x i q ∈ M := by
    refine ⟨congrArg (fun y : Y => coordinates y i q) hx, ?_, ?_⟩
    · rw [← coordinates_pow hT hf, hd, map_zero]
      rfl
    · intro h
      have hh := congrArg (fun y : Z => coordinates y i q) (ha h)
      exact hh
  obtain ⟨w, hw, hwm⟩ := exists_rowAction_lift π ρ f r hb hs hk M hm T J hj _
    (mem x) hmem
  choose v hve using fun i q => hv m j hj₀ hjn (w i q) (hwm i q).1
    (hwm i q).2.1 (hwm i q).2.2
  let z := ofMem (rowAction ψ σ L v) (LinearMap.mem_range_self _ _)
  refine ⟨z, ext fun i q => ?_⟩
  rw [coordinates_pow]
  have hc (g : D) : Commute E.d (σ g) := LinearMap.ext (he.differential g)
  have heq := rowAction_natural ψ σ σ (E.d ^ (n + 1 - j))
    (fun g y => LinearMap.congr_fun ((hc g).pow_left _) y) L v
  have heq' := rowAction_map π ρ τ ψ hπ σ l.map hl T w
  rw [ht, hw] at heq'
  simp only [hve, heq'] at heq
  exact congrFun (congrFun heq.symm i) q

end RowModule

end B0188
