module

public import B0176.Series.PrincipalRank

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w

variable {B : Type u} [Ring B] {X : Type w} {m r : ℕ}

theorem C_mem_degreewiseFinite (b : B) : C b ∈ degreewiseFinite B X := by
  intro n
  refine (Set.finite_singleton ([] : List X)).subset fun w hw => ?_
  apply List.length_eq_zero_iff.mp
  by_contra h
  exact hw.2 (by rw [coeff_C, ite_eq_right h])

theorem rightQuotient_mem_degreewiseFinite (x : X) {f : Series B X}
    (hf : f ∈ degreewiseFinite B X) : rightQuotient x f ∈ degreewiseFinite B X := by
  intro n
  refine ((hf (n + 1)).image (List.take n)).subset ?_
  intro w hw
  refine ⟨w ++ [x], ⟨by simp [hw.1], hw.2⟩, ?_⟩
  rw [← hw.1, List.take_left]

theorem mulVec_mem_degreewiseFinite {U : Mat (Series B X) m r}
    (hU : ∀ i j, U i j ∈ degreewiseFinite B X) {f : Fin r → Series B X}
    (hf : ∀ j, f j ∈ degreewiseFinite B X) (i : Fin m) :
    (U *ᵥ f) i ∈ degreewiseFinite B X :=
  Subring.sum_mem _ fun j _ => (degreewiseFinite B X).mul_mem (hU i j) (hf j)

def DetectsConstants (U : Mat (Series B X) m r) (F : Finset (List X)) : Prop :=
  ∀ f : Fin r → Series B X, (∀ w ∈ F, coeffVec (U *ᵥ f) w = 0) → coeffVec f [] = 0

theorem detectsConstants_singleton (U : Mat (Series B X) m r)
    (h : ∀ d, coeffMatrix U [] *ᵥ d = 0 → d = 0) : DetectsConstants U {[]} := by
  intro f hf
  apply h
  have he := hf [] (Finset.mem_singleton_self _)
  simpa [coeffVec_mulVec] using he

theorem detectsConstants_of_injective {K : Type v} [Field K] (U : Mat (Series K X) m r)
    (hU : ∀ u, U *ᵥ u = 0 → u = 0) : ∃ F, DetectsConstants U F := by
  obtain ⟨F, g, hg⟩ := exists_constant_formula U hU
  refine ⟨F, fun f hf => ?_⟩
  rw [hg f]
  have h : (fun p : F × Fin m => coeffVec (U *ᵥ f) p.1.1 p.2) = 0 :=
    funext fun p => congrFun (hf p.1.1 p.1.2) p.2
  rw [h, map_zero]

theorem coeffVec_mulVec_append (U : Mat (Series B X) m r) (f : Fin r → Series B X)
    (w : List X) (h : ∀ v : List X, v.length < w.length → coeffVec f v = 0) (z : List X) :
    coeffVec (U *ᵥ f) (z ++ w) =
      coeffVec (U *ᵥ fun j => ⟨fun t => (f j).coeff (t ++ w)⟩) z := by
  induction w using List.reverseRecOn generalizing f z with
  | nil => simp
  | append_singleton w x ih =>
    let g : Fin r → Series B X := fun j => rightQuotient x (f j)
    have hg : ∀ v : List X, v.length < w.length → coeffVec g v = 0 :=
      fun v hv => h (v ++ [x]) (by simp [hv])
    have h0 := h [] (by simp)
    have he := rightQuotient_mulVec x U f
    have hc : (fun j => C ((f j).coeff [])) = (0 : Fin r → Series B X) := by
      funext j
      rw [show (f j).coeff [] = 0 from congrFun h0 j]
      ext v
      simp [coeff_C]
    rw [hc, Matrix.mulVec_zero, add_zero] at he
    rw [← List.append_assoc]
    change coeffVec (fun i => rightQuotient x ((U *ᵥ f) i)) (z ++ w) = _
    rw [he, ih g hg z]
    simp [g, coeff_rightQuotient]

theorem DetectsConstants.finite_support {U : Mat (Series B X) m r} {F : Finset (List X)}
    (hF : DetectsConstants U F) (f : Fin r → Series B X)
    (hf : ∀ i, (U *ᵥ f) i ∈ degreewiseFinite B X) (n : ℕ)
    (h : ∀ v : List X, v.length < n → coeffVec f v = 0) (j : Fin r) :
    {w : List X | w.length = n ∧ (f j).coeff w ≠ 0}.Finite := by
  classical
  refine (F.finite_toSet.biUnion fun z _ =>
    Set.finite_univ.biUnion fun i _ =>
      ((hf i) (z.length + n)).image (List.drop z.length)).subset ?_
  intro w hw
  by_contra hn
  apply hw.2
  have h0 : coeffVec (fun i => (⟨fun t => (f i).coeff (t ++ w)⟩ : Series B X)) [] = 0 := by
    refine hF _ (fun z hz => ?_)
    rw [← coeffVec_mulVec_append U f w (by rw [hw.1]; exact h)]
    funext i
    by_contra hne
    refine hn (Set.mem_iUnion₂.mpr ⟨z, hz, Set.mem_iUnion₂.mpr
      ⟨i, Set.mem_univ _, z ++ w, ⟨by simp [hw.1], hne⟩, ?_⟩⟩)
    simp
  exact congrFun h0 j

theorem DetectsConstants.mem_degreewiseFinite {U : Mat (Series B X) m r} {F : Finset (List X)}
    (hF : DetectsConstants U F) (hU : ∀ i j, U i j ∈ degreewiseFinite B X)
    {f : Fin r → Series B X} (hf : ∀ i, (U *ᵥ f) i ∈ degreewiseFinite B X) :
    ∀ j, f j ∈ degreewiseFinite B X := by
  have ht : ∀ n : ℕ, ∃ g : Fin r → Series B X, (∀ i, (U *ᵥ g) i ∈ degreewiseFinite B X) ∧
      ∀ v : List X, coeffVec g v = if v.length < n then 0 else coeffVec f v := by
    intro n
    induction n with
    | zero => exact ⟨f, hf, fun v => by simp⟩
    | succ n ih =>
      obtain ⟨g, hg, he⟩ := ih
      let p : Fin r → Series B X := fun j => ⟨fun w => if w.length = n then (g j).coeff w else 0⟩
      have hp : ∀ j, p j ∈ degreewiseFinite B X := by
        intro j k
        refine (hF.finite_support g hg n (fun v hv => by rw [he, ite_eq_left hv]) j).subset ?_
        intro w hw
        have hne : (if w.length = n then (g j).coeff w else 0) ≠ 0 := hw.2
        split_ifs at hne with hw'
        · exact ⟨hw', hne⟩
        · exact absurd rfl hne
      refine ⟨g - p, fun i => ?_, fun v => ?_⟩
      · rw [Matrix.mulVec_sub, Pi.sub_apply]
        exact (degreewiseFinite B X).sub_mem (hg i) (mulVec_mem_degreewiseFinite hU hp i)
      · rw [coeffVec_sub]
        by_cases hv : v.length = n
        · have hpv : coeffVec p v = coeffVec g v := by
            funext j
            simp [coeffVec, p, hv]
          rw [hpv, sub_self, ite_eq_left (by omega : v.length < n + 1)]
        · have hpv : coeffVec p v = 0 := by
            funext j
            simp [coeffVec, p, hv]
          rw [hpv, sub_zero, he]
          split_ifs <;> first | rfl | omega
  intro j n
  obtain ⟨g, hg, he⟩ := ht n
  refine (hF.finite_support g hg n (fun v hv => by rw [he, ite_eq_left hv]) j).subset ?_
  intro w hw
  have he' : coeffVec g w = coeffVec f w := by rw [he, ite_eq_right (by rw [hw.1]; omega)]
  exact ⟨hw.1, fun h => hw.2 ((congrFun he' j).symm.trans h)⟩

end B0176.Series
