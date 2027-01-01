module

public import B0198.Arithmetic.LocalMass

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {S T : Finset (PrimeIdeal K)} (h : S ⊆ T)

def restrictClasses (h : S ⊆ T) (η : LocalClasses T) : LocalClasses S :=
  ⟨fun p => η.1 ⟨p.val, h p.property⟩, η.2⟩

noncomputable def replaceClasses (ξ : LocalClasses S) (η : LocalClasses T) : LocalClasses T :=
  ⟨fun p => if hp : p.val ∈ S then ξ.1 ⟨p.val, hp⟩ else η.1 p, ξ.2⟩

theorem restrict_replace (ξ : LocalClasses S) (η : LocalClasses T) :
    restrictClasses h (replaceClasses ξ η) = ξ := by
  refine Prod.ext ?_ rfl
  funext p
  simp [restrictClasses, replaceClasses]

theorem replace_restrict (ξ : LocalClasses S) (η : LocalClasses T) :
    replaceClasses (restrictClasses h η) (replaceClasses ξ η) = η := by
  refine Prod.ext ?_ rfl
  funext p
  by_cases hp : p.val ∈ S <;> simp [replaceClasses, restrictClasses, hp]

noncomputable def localFactor (η : LocalClasses T) (p : PrimeIdeal K) : ℝ :=
  if hp : p ∈ T then primeNorm p ^ discriminantExponent p (η.1 ⟨p, hp⟩) else 1

theorem localWeight_eq (η : LocalClasses T) :
    localWeight T η = (∏ p ∈ T, localFactor η p)⁻¹ := by
  rw [← prod_coe_sort]
  apply congrArg Inv.inv
  exact prod_congr rfl fun p _ => by simp [localFactor, p.property]

noncomputable def remainingWeight (S : Finset (PrimeIdeal K)) (η : LocalClasses T) : ℝ :=
  (∏ p ∈ T \ S, localFactor η p)⁻¹

theorem remainingWeight_replace (ξ : LocalClasses S) (η : LocalClasses T) :
    remainingWeight S (replaceClasses ξ η) = remainingWeight S η := by
  apply congrArg Inv.inv
  apply prod_congr rfl
  intro p hp
  obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
  simp [localFactor, replaceClasses, hp, hn]

theorem localWeight_mul (η : LocalClasses T) :
    localWeight T η = localWeight S (restrictClasses h η) * remainingWeight S η := by
  rw [localWeight_eq, localWeight_eq, remainingWeight, ← mul_inv,
    ← prod_sdiff h (f := localFactor η), mul_comm]
  congr 2
  apply prod_congr rfl
  intro p hp
  simp [localFactor, restrictClasses, hp, h hp]

theorem sum_localWeight_fiber [Fintype (LocalClasses T)] (h : S ⊆ T) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ : LocalClasses S,
    ∑ η : LocalClasses T with restrictClasses h η = ξ, localWeight T η = c * localWeight S ξ := by
  let f (ξ : LocalClasses S) := univ.filter (fun η => restrictClasses h η = ξ)
  let ξ₀ := localize S 1
  let c := ∑ η ∈ f ξ₀, remainingWeight S η
  have he (ξ : LocalClasses S) :
      ∑ η ∈ f ξ, localWeight T η = c * localWeight S ξ := by
    rw [show c = _ from rfl, sum_mul]
    refine sum_bij' (fun η _ => replaceClasses ξ₀ η) (fun η _ => replaceClasses ξ η)
      (fun η _ => mem_filter.mpr ⟨mem_univ _, restrict_replace h ξ₀ η⟩)
      (fun η _ => mem_filter.mpr ⟨mem_univ _, restrict_replace h ξ η⟩) ?_ ?_ ?_
    · intro η hη
      exact (mem_filter.mp hη).2 ▸ replace_restrict h ξ₀ η
    · intro η hη
      exact (mem_filter.mp hη).2 ▸ replace_restrict h ξ η
    · intro η hη
      rw [localWeight_mul h, remainingWeight_replace, (mem_filter.mp hη).2, mul_comm]
  refine ⟨c, ?_, he⟩
  have hp : 0 < ∑ η ∈ f ξ₀, localWeight T η :=
    sum_pos (fun η _ => localWeight_pos T η)
      ⟨localize T 1, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  rw [he] at hp
  exact pos_of_mul_pos_left hp (localWeight_pos S ξ₀).le

open Filter
open scoped Topology

theorem twistCount_projection [Fintype (LocalClasses T)] (h : S ⊆ T)
    (hf : ∀ X : ℕ, {a : SquareClass K | discriminantNorm a ≤ X}.Finite)
    {c : ℝ} (hc : 0 < c) (hl : ∀ η : LocalClasses T,
      Tendsto (fun X => twistCount T {η} X / X) atTop (𝓝 (c * localWeight T η))) :
    ∃ d : ℝ, 0 < d ∧ ∀ ξ : LocalClasses S,
      Tendsto (fun X => twistCount S {ξ} X / X) atTop (𝓝 (d * localWeight S ξ)) := by
  obtain ⟨d, hd, he⟩ := sum_localWeight_fiber h
  refine ⟨c * d, mul_pos hc hd, fun ξ => ?_⟩
  let Ω : Set (LocalClasses T) := {η | restrictClasses h η = ξ}
  have hw : ∑ η, Ω.indicator (localWeight T) η = d * localWeight S ξ := by
    rw [← he ξ, sum_filter]
    exact sum_congr rfl fun η _ => by simp [Set.indicator, Ω]
  have hm := twistCount_limit T hf hl Ω
  rw [hw, ← mul_assoc] at hm
  exact hm

end B0198.Arithmetic
