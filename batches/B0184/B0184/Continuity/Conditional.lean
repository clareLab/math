module

public import B0184.Continuity.Correction
public import B0184.Ratios.Addition

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω A B U V : Type} [Fintype Ω] [Fintype A] {μ : Ω → ℝ}

theorem entropy_transport {P Q : A → ℝ} (hp : IsLaw P) (hq : IsLaw Q) {d : ℕ}
    (hd : Fintype.card A ≤ d) {t : ℝ} (ht : tv P Q ≤ t) :
    entropy Q id ≤ entropy P id + entropyModulus d t := by
  let M := corrected P id Q
  have hw : IsLaw M := isLaw_corrected hp id hq
  have he : errorProbability M Prod.fst Prod.snd ≤ t := by
    change errorProbability M (fun z => id z.1) Prod.snd ≤ t
    unfold M
    rw [corrected_error hp id hq, show law P id = P by ext; simp [law_def, sum_filter]]
    exact ht
  have eh : entropy M Prod.fst = entropy P id := corrected_entropy hp id hq id
  have eh' : entropy M Prod.snd = entropy Q id := by
    apply entropy_eq_of_law_eq hw.1 hq.1
    intro x
    unfold M
    rw [corrected_snd hp id hq]
    simp [law_def, sum_filter]
  have e : errorProbability M Prod.snd Prod.fst = errorProbability M Prod.fst Prod.snd := by
    unfold errorProbability
    congr 1
    ext z
    exact ne_comm
  have hu := error_bound hw Prod.snd Prod.fst hd (e.trans_le he)
  have hl := entropy_le_joint (X := Prod.snd) (Y := Prod.fst) hw
  linarith

def condEntropy (μ : Ω → ℝ) (X : Ω → B) (F : Ω → U) :=
  entropy μ (fun i => (X i, F i)) - entropy μ F

def posterior (μ : Ω → ℝ) (X : Ω → B) (F : Ω → U) (i : Ω) :=
  law (given μ F (F i)) X

theorem condEntropy_nonneg (hμ : IsLaw μ) (X : Ω → B) (F : Ω → U) :
    0 ≤ condEntropy μ X F := sub_nonneg.mpr (entropy_le_pair hμ.1 X F)

theorem condEntropy_le (hμ : IsLaw μ) (X : Ω → B) (F : Ω → U) :
    condEntropy μ X F ≤ entropy μ X := by
  unfold condEntropy
  linarith [entropy_pair_le_add hμ X F]

theorem condEntropy_mono (hμ : IsLaw μ) (X : Ω → B) {F : Ω → U} {G : Ω → V}
    (h : IsFnOf μ G F) : condEntropy μ X F ≤ condEntropy μ X G := by
  have hh := condMutualInfo_nonneg hμ X F G
  unfold condMutualInfo at hh
  rw [entropy_congr hμ.1 (f := fun i => (F i, G i)) (g := F)
    (fun i j hi hj => ⟨fun e => (Prod.mk.inj e).1, fun e => Prod.ext e (h i j hi hj e)⟩),
    entropy_congr hμ.1 (f := fun i => (X i, F i, G i)) (g := fun i => (X i, F i))
      (fun i j hi hj => by
        simp only [Prod.mk.injEq]; exact and_congr_right (fun _ =>
          ⟨And.left, fun e => ⟨e, h i j hi hj e⟩⟩))] at hh
  unfold condEntropy
  linarith

theorem condInfo_expansion (hμ : IsLaw μ) (X : Ω → B) (Y : Ω → V) (F : Ω → U) :
    condMutualInfo μ X Y F = condEntropy μ X F + condEntropy μ Y F -
      condEntropy μ (fun i => (X i, Y i)) F := by
  unfold condMutualInfo condEntropy
  rw [entropy_congr hμ.1 (f := fun i => (X i, Y i, F i)) (g := fun i => ((X i, Y i), F i))
    (fun _ _ _ _ => by simp [and_assoc])]
  ring

theorem posterior_law (hμ : IsLaw μ) (X : Ω → A) (F : Ω → U) {i : Ω} (hi : 0 < μ i) :
    IsLaw (posterior μ X F i) :=
  isLaw_law (isLaw_given hμ (law_pos hμ.1 F hi)) _

theorem condEntropy_mean (hμ : IsLaw μ) (X : Ω → A) (F : Ω → U) :
    condEntropy μ X F = ∑ i, μ i * entropy (posterior μ X F i) id := by
  rw [condEntropy, entropy_congr hμ.1 (g := fun i => (F i, X i))
    (fun _ _ _ _ => by simp [and_comm]), entropy_given hμ, add_sub_cancel_left]
  unfold posterior
  rw [sum_mul_comp hμ.1 F (fun a => entropy (law (given μ F a) X) id)]
  exact sum_congr rfl fun a _ => congrArg (fun x => law μ F a * x)
    ((Alphabet.H_law _ X).trans (Alphabet.H_id _))

end B0184
