module

public import B0096.ArtinGroup.Defs
public import Mathlib.SetTheory.Cardinal.Free

@[expose] public section

namespace B0096

namespace RightAngledArtinGroup

noncomputable section

variable {W W' : Type*} {Gr : SimpleGraph W} {Gr' : SimpleGraph W'}

theorem lift_eq_one {G : Type*} [Group G] {f : W → G}
    (hf : ∀ u v, Gr.Adj u v → Commute (f u) (f v)) :
    ∀ r ∈ commutatorRelators Gr, FreeGroup.lift f r = 1 := by
  rintro _ ⟨u, v, h, rfl⟩
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
  rw [(hf u v h).eq, mul_inv_cancel_right, mul_inv_cancel]

def lift {G : Type*} [Group G] (f : W → G) (hf : ∀ u v, Gr.Adj u v → Commute (f u) (f v)) :
    RightAngledArtinGroup Gr →* G :=
  PresentedGroup.toGroup (lift_eq_one hf)

theorem lift_of {G : Type*} [Group G] (f : W → G) (hf : ∀ u v, Gr.Adj u v → Commute (f u) (f v))
    (w : W) : lift f hf (PresentedGroup.of w) = f w :=
  PresentedGroup.toGroup.of _

theorem hom_ext {G : Type*} [Group G] {φ ψ : RightAngledArtinGroup Gr →* G}
    (h : ∀ w, φ (PresentedGroup.of w) = ψ (PresentedGroup.of w)) : φ = ψ :=
  PresentedGroup.ext h

theorem commute_of {u v : W} (h : Gr.Adj u v) :
    Commute (PresentedGroup.of u : RightAngledArtinGroup Gr) (PresentedGroup.of v) := by
  have hr := PresentedGroup.one_of_mem (rels := commutatorRelators Gr) ⟨u, v, h, rfl⟩
  simp only [map_mul, map_inv] at hr
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hr)

def map (f : W → W') (hf : ∀ u v, Gr.Adj u v → Gr'.Adj (f u) (f v)) :
    RightAngledArtinGroup Gr →* RightAngledArtinGroup Gr' :=
  lift (fun w => PresentedGroup.of (f w)) fun u v h => commute_of (hf u v h)

theorem map_of (f : W → W') (hf : ∀ u v, Gr.Adj u v → Gr'.Adj (f u) (f v)) (w : W) :
    map f hf (PresentedGroup.of w) = PresentedGroup.of (f w) :=
  lift_of _ _ w

theorem ofIso_eq_map (f : Gr ≃g Gr) :
    RightAngledArtinGroup.ofIso f = map f fun _ _ h => f.map_rel_iff.2 h :=
  hom_ext fun w => by rw [ofIso_of, map_of]

def inclusion (U : Set W) : RightAngledArtinGroup (Gr.induce U) →* RightAngledArtinGroup Gr :=
  map (fun w => w.1) fun _ _ h => h

theorem inclusion_of (U : Set W) (w : U) :
    inclusion (Gr := Gr) U (PresentedGroup.of w) = PresentedGroup.of w.1 :=
  map_of _ _ w

open Classical in
def retraction (U : Set W) : RightAngledArtinGroup Gr →* RightAngledArtinGroup (Gr.induce U) :=
  lift (fun w => if h : w ∈ U then PresentedGroup.of ⟨w, h⟩ else 1) fun u v huv => by
    by_cases hu : u ∈ U
    · by_cases hv : v ∈ U
      · simp only [hu, hv, ↓reduceDIte]
        exact commute_of (Gr := Gr.induce U) huv
      · simp only [hv, ↓reduceDIte]
        exact Commute.one_right _
    · simp only [hu, ↓reduceDIte]
      exact Commute.one_left _

theorem retraction_of_mem (U : Set W) {w : W} (h : w ∈ U) :
    retraction (Gr := Gr) U (PresentedGroup.of w) = PresentedGroup.of ⟨w, h⟩ := by
  simp only [retraction, lift_of, h, ↓reduceDIte]

theorem retraction_of_not_mem (U : Set W) {w : W} (h : w ∉ U) :
    retraction (Gr := Gr) U (PresentedGroup.of w) = 1 := by
  simp only [retraction, lift_of, h, ↓reduceDIte]

theorem retraction_comp_inclusion (U : Set W) :
    (retraction (Gr := Gr) U).comp (inclusion U) = MonoidHom.id _ :=
  hom_ext fun w => (congrArg (retraction U) (inclusion_of U w)).trans (retraction_of_mem U w.2)

theorem retraction_inclusion (U : Set W) (a : RightAngledArtinGroup (Gr.induce U)) :
    retraction U (inclusion U a) = a :=
  DFunLike.congr_fun (retraction_comp_inclusion U) a

theorem inclusion_injective (U : Set W) :
    Function.Injective (inclusion (Gr := Gr) U) :=
  Function.LeftInverse.injective (retraction_inclusion U)

theorem range_inclusion_mono {U U' : Set W} (h : U ⊆ U') :
    (inclusion (Gr := Gr) U).range ≤ (inclusion U').range := by
  rintro _ ⟨a, rfl⟩
  have key : a ∈ (inclusion (Gr := Gr) U').range.comap (inclusion U) :=
    PresentedGroup.generated_by _ _ (fun j => Subgroup.mem_comap.2 (MonoidHom.mem_range.2
      ⟨PresentedGroup.of ⟨j.1, h j.2⟩, (inclusion_of _ _).trans (inclusion_of _ _).symm⟩)) a
  exact Subgroup.mem_comap.1 key

theorem exists_finset_mem_range (a : RightAngledArtinGroup Gr) :
    ∃ U : Finset W, a ∈ (inclusion (Gr := Gr) (U : Set W)).range := by
  classical
  induction a using PresentedGroup.induction_on with
  | H z =>
    induction z using FreeGroup.induction_on with
    | one => exact ⟨∅, by rw [map_one]; exact Subgroup.one_mem _⟩
    | of x =>
      refine ⟨{x}, MonoidHom.mem_range.2 ⟨PresentedGroup.of ⟨x, by simp⟩, ?_⟩⟩
      exact inclusion_of _ _
    | inv_of x ih =>
      obtain ⟨U, hU⟩ := ih
      exact ⟨U, by rw [map_inv]; exact Subgroup.inv_mem _ hU⟩
    | mul x y hx hy =>
      obtain ⟨U, hU⟩ := hx
      obtain ⟨U', hU'⟩ := hy
      refine ⟨U ∪ U', ?_⟩
      rw [map_mul]
      refine Subgroup.mul_mem _ ?_ ?_
      · exact range_inclusion_mono (by simp) hU
      · exact range_inclusion_mono (by simp) hU'

open Classical in
def exponentSum (w : W) : RightAngledArtinGroup Gr →* Multiplicative ℤ :=
  lift (fun u => if u = w then Multiplicative.ofAdd 1 else 1) fun _ _ _ => Commute.all _ _

theorem exponentSum_of_self (w : W) :
    exponentSum (Gr := Gr) w (PresentedGroup.of w) = Multiplicative.ofAdd 1 := by
  simp only [exponentSum, lift_of, ↓reduceIte]

theorem zpow_of_ne_one (w : W) {n : ℤ} (hn : n ≠ 0) :
    (PresentedGroup.of w : RightAngledArtinGroup Gr) ^ n ≠ 1 := by
  intro h
  have := congrArg (exponentSum (Gr := Gr) w) h
  rw [map_zpow, exponentSum_of_self, map_one (exponentSum w), ← ofAdd_zsmul, ofAdd_eq_one,
    smul_eq_mul, mul_one] at this
  exact hn this

theorem pow_of_ne_one (w : W) {n : ℕ} (hn : 0 < n) :
    (PresentedGroup.of w : RightAngledArtinGroup Gr) ^ n ≠ 1 := by
  have := zpow_of_ne_one (Gr := Gr) w (n := n) (by exact_mod_cast hn.ne')
  rwa [zpow_natCast] at this

instance [Countable W] : Countable (RightAngledArtinGroup Gr) :=
  (PresentedGroup.mk_surjective _).countable

end

end RightAngledArtinGroup

end B0096
