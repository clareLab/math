module

public import B0198.Cohomology.Inflation
import Mathlib.Tactic.Abel

public section

namespace B0198.Cohomology

variable {G Q A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] [Group Q] [TopologicalSpace Q] [T2Space Q]
  [IsTopologicalGroup Q] [AddCommGroup A] {π : G →* Q}

theorem central_inflation (hp : Continuous π) (hs : Function.Surjective π)
    (odd : ∀ U : Subgroup π.ker, IsOpen (U : Set π.ker) → Odd U.index)
    (h2 : ∀ a : A, a + a = 0) :
    (∀ c : G → G → A, CentralCocycle c →
      ∃ d : Q → Q → A, CentralCocycle d ∧ CentralBoundary (fun g h => c g h - d (π g) (π h))) ∧
    ∀ d : Q → Q → A, CentralCocycle d →
      CentralBoundary (fun g h => d (π g) (π h)) → CentralBoundary d := by
  let trivialAction (H : Type) [Group H] : DistribMulAction H A :=
    { smul := fun _ a => a
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  let _ := trivialAction G
  let _ := trivialAction Q
  exact oddKernelInflation G Q A π hp hs odd (fun _ _ => rfl)
    (fun a => IsLocallyConstant.const a) 1 (fun a => by rw [pow_one, two_smul, h2])

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
    [T2Space Q] [IsTopologicalGroup Q] in
theorem central_pull (hp : Continuous π) {d : Q → Q → A} (hd : CentralCocycle d) :
    CentralCocycle (fun g h => d (π g) (π h)) :=
  ⟨hd.1.comp_continuous (hp.prodMap hp), fun g h k => by
    simp only [map_mul, hd.2]⟩

end B0198.Cohomology
