module

public import B0185.Arrays.Witness
public import B0185.Rigidity.Disjoint
public import B0184.Extraction.Entropy

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real Classical Filter Topology

variable {A B L N Ω : Type} [Fintype A] [Fintype B] [Fintype L] [Fintype N] [Fintype Ω]

theorem abs_sub_le_two_tv (p q : L → ℝ) (i : L) : |p i - q i| ≤ 2 * tv p q := by
  rw [← two_tv]
  exact single_le_sum (f := fun i => |p i - q i|) (fun _ _ => abs_nonneg _) (mem_univ i)

theorem mixture_error {ν : Ω → ℝ} (hν : IsLaw ν) (Z : Ω → A × B) (F : Ω → L) (G : Ω → N)
    {κ : L → N → A × B → ℝ} (hκl : ∀ f g, IsLaw (κ f g))
    (hκ : ∀ f g, 0 < law ν (fun ω => (F ω, G ω)) (f, g) →
      κ f g = law (given ν (fun ω => (F ω, G ω)) (f, g)) Z) (z : A × B) :
    |(∑ f, law ν F f * rowTable (law ν G) κ f z) - law ν Z z| ≤
      2 * √(mutualInfo ν G F / 2) := by
  have he : law ν Z z = ∑ ω, ν ω * posterior ν Z F ω z := by
    unfold posterior law
    simp only [prob_eq_sum_indic]
    exact (sum_given_tower hν.1 F (fun i => indic (Z i = z))).symm
  rw [he, sum_law_mul hν.1 F (fun f => rowTable (law ν G) κ f z), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mean_le_sqrt hν (posterior_tv hν G F))
    (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rcases (hν.1 ω).eq_or_lt with h | h
  · simp [← h]
  rw [← mul_sub, abs_mul, abs_of_pos h, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((abs_sub_le_two_tv _ _ _).trans ?_) h.le
  rw [tv_comm (posterior ν G F ω)]
  exact mul_le_mul_of_nonneg_left
    (mixture_tv hν Z F G hκl hκ (law_pos_of_mem hν.1 (mem_supportImage.mpr ⟨ω, h, rfl⟩))
      (law ν G)) two_pos.le

structure LabelModel (A B : Type) [Fintype A] [Fintype B] where
  Row : Type
  Col : Type
  [rows : Fintype Row]
  [cols : Fintype Col]
  α : Row → ℝ
  β : Col → ℝ
  K : Row → Col → Table A B
  left : IsLaw α
  right : IsLaw β
  kernel : ∀ c d, IsLaw (K c d)

attribute [instance] LabelModel.rows LabelModel.cols

namespace LabelModel

variable (m : LabelModel A B)

def row := rowTable m.β m.K
def col := colTable m.α m.K
def source (z : A × B) := ∑ c, m.α c * m.row c z
def weights (k : ℕ) := labelWeight m.α m.β m.K k

theorem rowLaw (c : m.Row) : IsLaw (m.row c) := by
  refine ⟨fun z => sum_nonneg fun d _ => mul_nonneg (m.right.1 d) ((m.kernel c d).1 z), ?_⟩
  unfold row rowTable
  rw [sum_comm]
  simp only [← mul_sum, (m.kernel _ _).2, mul_one]
  exact m.right.2

theorem colLaw (d : m.Col) : IsLaw (m.col d) := by
  refine ⟨fun z => sum_nonneg fun c _ => mul_nonneg (m.left.1 c) ((m.kernel c d).1 z), ?_⟩
  unfold col colTable
  rw [sum_comm]
  simp only [← mul_sum, (m.kernel _ _).2, mul_one]
  exact m.left.2

def Approximates (P : Table A B) (ε : ℝ) : Prop :=
  (∀ z, |m.source z - P z| ≤ ε) ∧
  (∑ c, m.α c * productDistance (m.row c)) ≤ ε ∧
  (∑ d, m.β d * productDistance (m.col d)) ≤ ε

end LabelModel

theorem approximation_of_cost {ν : Ω → ℝ} (hν : IsLaw ν) (Z : Ω → A × B)
    (F : Ω → L) (G : Ω → N) {ε : ℝ} (hε : 0 < ε)
    (hc : costTOf ν (fun i => (Z i).1) (fun i => (Z i).2) F G ≤ 2 * (ε / 4) ^ 2) :
    ∃ m : LabelModel A B, m.Approximates (law ν Z) ε := by
  let J := fun i => (F i, G i)
  let κ := fun f g => if 0 < law ν J (f, g) then law (given ν J (f, g)) Z else law ν Z
  have hl : ∀ f g, IsLaw (κ f g) := by
    intro f g
    unfold κ
    split_ifs with h
    · exact isLaw_law (isLaw_given hν h) _
    · exact isLaw_law hν _
  have h1 : ∀ f g, 0 < law ν J (f, g) → κ f g = law (given ν J (f, g)) Z :=
    fun f g h => by simp [κ, h]
  have h2 : ∀ g f, 0 < law ν (fun i => (G i, F i)) (g, f) →
      κ f g = law (given ν (fun i => (G i, F i)) (g, f)) Z := by
    intro g f
    have e : (fun i => J i = (f, g)) = (fun i => (G i, F i) = (g, f)) := by
      funext i
      simp [J, and_comm]
    unfold law given
    rw [← e]
    exact h1 f g
  refine ⟨⟨L, N, law ν F, law ν G, κ, isLaw_law hν _, isLaw_law hν _, hl⟩, ?_⟩
  have b : ∀ x : ℝ, x ≤ 2 * (ε / 4) ^ 2 → √(x / 2) ≤ ε / 4 :=
    fun x hx => (Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩)
  let X := fun i => (Z i).1
  let Y := fun i => (Z i).2
  unfold costTOf at hc
  have hf := condMutualInfo_nonneg hν X Y F
  have hg := condMutualInfo_nonneg hν X Y G
  have hi := mutualInfo_nonneg hν F G
  have bf := b (condMutualInfo ν X Y F) (by linarith)
  have bg := b (condMutualInfo ν X Y G) (by linarith)
  have bi := b (mutualInfo ν F G) (by linarith)
  have bj : √(mutualInfo ν G F / 2) ≤ ε / 4 := by rw [mutualInfo_comm hν]; exact bi
  refine ⟨fun z => (mixture_error hν Z F G hl h1 z).trans (by linarith),
    (mixture_productDistance hν Z F G hl h1).trans (by linarith),
    (mixture_productDistance hν Z G F (κ := fun g f => κ f g)
      (fun g f => hl f g) h2).trans (by linarith)⟩

theorem label_approximation {P : Table A B} (hP : IsLaw P) (h : T P = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ m : LabelModel A B, m.Approximates P ε := by
  let _ := nonempty_extension hP
  obtain ⟨r, hr⟩ := exists_costT_lt (P := P) (show 0 < 2 * (ε / 4) ^ 2 by positivity)
  rw [h, zero_add] at hr
  rw [← r.marginal]
  apply approximation_of_cost r.isLaw (fun i => (r.X i, r.Y i))
    (boundedCode r.C) (boundedCode r.D) hε
  rw [← costTOf_comp_aux r.isLaw.1 r.X r.Y (boundedCode r.C) (boundedCode r.D)
    Fin.val_injective Fin.val_injective]
  exact hr.le

end B0185
