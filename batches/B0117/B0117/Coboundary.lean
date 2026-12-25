module

public import B0117.MultilinearExtension
public import B0117.PartialSliceBasis
public import B0117.SymmetricUpToRank

@[expose] public section

namespace B0117

open B0055

open Finset Function

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

theorem exists_ne_ne_of_three {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (i j : Fin d) : ∃ l, (l = a ∨ l = b ∨ l = c) ∧ l ≠ i ∧ l ≠ j := by
  by_cases h1 : a ≠ i ∧ a ≠ j
  · exact ⟨a, Or.inl rfl, h1.1, h1.2⟩
  by_cases h2 : b ≠ i ∧ b ≠ j
  · exact ⟨b, Or.inr (Or.inl rfl), h2.1, h2.2⟩
  have h1' : a = i ∨ a = j := by tauto
  have h2' : b = i ∨ b = j := by tauto
  refine ⟨c, Or.inr (Or.inr rfl), fun h => ?_, fun h => ?_⟩ <;> subst h <;>
    rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;> simp_all

noncomputable def transportedForm (F : (Fin d → V) → K) (p : Fin d → Fin d → Equiv.Perm (Fin d))
    (i j : Fin d) (h : Fin d → V) : K :=
  if i = j then 0 else F (h ∘ p i j)

section Transported

variable {S : Finset (Fin d)} {a b c : Fin d} {F : (Fin d → V) → K}
  {p : Fin d → Fin d → Equiv.Perm (Fin d)}

omit [AddCommGroup V] [Module K V] in
theorem transportedForm_add (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (haS : a ∈ S)
    (hbS : b ∈ S) (hcS : c ∈ S) (hF : IsPartialCocycleForm S a b c F)
    (hp : ∀ i j x, x ∉ S → p i j x = x)
    (hpab : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → p i j a = i ∧ p i j b = j) {i j l : Fin d} (hi : i ∈ S)
    (hj : j ∈ S) (hl : l ∈ S) (h : Fin d → V) :
    transportedForm F p i j h + transportedForm F p j l h = transportedForm F p i l h := by
  unfold transportedForm
  by_cases hij : i = j
  · subst hij; simp
  by_cases hjl : j = l
  · subst hjl; simp
  by_cases hil : i = l
  · subst hil
    rw [ite_eq_right hij, ite_eq_right hjl, ite_eq_left (rfl : i = i)]
    exact hF.comp_add_comp_swap haS hbS (hp i j) (hp j i)
      ((hpab i hi j hj hij).1.trans (hpab j hj i hi hjl).2.symm)
      ((hpab i hi j hj hij).2.trans (hpab j hj i hi hjl).1.symm) h
  rw [ite_eq_right hij, ite_eq_right hjl, ite_eq_right hil]
  exact hF.comp_add_comp hab hac hbc haS hbS hcS (hp i j) (hp j l) (hp i l)
    ((hpab i hi j hj hij).1.trans (hpab i hi l hl hil).1.symm)
    ((hpab i hi j hj hij).2.trans (hpab j hj l hl hjl).1.symm)
    ((hpab j hj l hl hjl).2.trans (hpab i hi l hl hil).2.symm)
    (by rw [(hpab j hj l hl hjl).2, (hpab i hi j hj hij).1]; exact Ne.symm hil) h

omit [AddCommGroup V] [Module K V] in
theorem transportedForm_comp_perm (hF : IsPartialCocycleForm S a b c F)
    (hp : ∀ i j x, x ∉ S → p i j x = x)
    (hpab : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → p i j a = i ∧ p i j b = j) {g : Equiv.Perm (Fin d)}
    (hg : ∀ x, x ∉ S → g x = x) {i j : Fin d} (hi : i ∈ S) (hj : j ∈ S) (h : Fin d → V) :
    transportedForm F p (g i) (g j) h = transportedForm F p i j (h ∘ g) := by
  unfold transportedForm
  by_cases hij : i = j
  · subst hij; simp
  have hgij : g i ≠ g j := fun e => hij (g.injective e)
  rw [ite_eq_right hij, ite_eq_right hgij, ← comp_perm_mul]
  have h1 := hpab i hi j hj hij
  have h2 := hpab _ (perm_mem_of_fix hg hi) _ (perm_mem_of_fix hg hj) hgij
  exact hF.comp_eq (fix_mul hg (hp i j)) (hp _ _)
    (by rw [Equiv.Perm.mul_apply, h1.1, h2.1]) (by rw [Equiv.Perm.mul_apply, h1.2, h2.2]) h

omit [AddCommGroup V] [Module K V] in
theorem transportedForm_eq (hab : a ≠ b) (haS : a ∈ S) (hbS : b ∈ S)
    (hF : IsPartialCocycleForm S a b c F) (hp : ∀ i j x, x ∉ S → p i j x = x)
    (hpab : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → p i j a = i ∧ p i j b = j) (h : Fin d → V) :
    transportedForm F p a b h = F h := by
  unfold transportedForm
  rw [ite_eq_right hab]
  have h1 := hpab a haS b hbS hab
  exact hF.comp_eq (g := 1) (fun _ _ => rfl) (hp a b) (by rw [h1.1]; rfl) (by rw [h1.2]; rfl) h

omit [AddCommGroup V] [Module K V] in
theorem transportedForm_eq_zero (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (haS : a ∈ S)
    (hbS : b ∈ S) (hcS : c ∈ S) (hF : IsPartialCocycleForm S a b c F)
    (hp : ∀ i j x, x ∉ S → p i j x = x)
    (hpab : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → p i j a = i ∧ p i j b = j) {i j : Fin d} (hi : i ∈ S)
    (hj : j ∈ S) {h : Fin d → V} (hh : h i = h j) : transportedForm F p i j h = 0 := by
  obtain ⟨l, hl, hli, hlj⟩ := exists_ne_ne_of_three hab hac hbc i j
  have hlS : l ∈ S := by rcases hl with rfl | rfl | rfl <;> assumption
  have e1 := transportedForm_add hab hac hbc haS hbS hcS hF hp hpab hi hlS hj h
  have e2 := transportedForm_comp_perm hF hp hpab (fix_swap hi hj) hlS hi h
  rw [Equiv.swap_apply_of_ne_of_ne hli hlj, Equiv.swap_apply_left] at e2
  have hsw : h ∘ ⇑(Equiv.swap i j) = h := by
    funext x
    by_cases hxi : x = i
    · subst hxi; simp [hh]
    by_cases hxj : x = j
    · subst hxj; simp [hh]
    · simp [Equiv.swap_apply_of_ne_of_ne hxi hxj]
  rw [hsw] at e2
  have e3 := transportedForm_add hab hac hbc haS hbS hcS hF hp hpab hi hlS hi h
  have e4 : transportedForm F p i i h = 0 := by simp [transportedForm]
  linear_combination -e1 + e2 + e3 + e4

end Transported

theorem image_comp_perm_of_fix {I : Type} [DecidableEq I] {S : Finset (Fin d)} (u : Fin d → I)
    {g : Equiv.Perm (Fin d)} (hg : ∀ x, x ∉ S → g x = x) : S.image (u ∘ g) = S.image u := by
  rw [← Finset.image_image]
  congr 1
  have := map_eq_self_of_fix hg
  rw [Finset.map_eq_image] at this
  exact this

set_option maxHeartbeats 1000000 in
theorem exists_invariant_coboundary {S : Finset (Fin d)} (hSc : Sᶜ.Nonempty) {a b c : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S)
    {F : (Fin d → V) → K} (hF : IsPartialCocycleForm S a b c F) {ι : Type} [Fintype ι]
    (A B : ι → (Fin d → V) → K) (hA : ∀ t, IsMultilinearOn S (A t))
    (hB : ∀ t, IsMultilinearOn Sᶜ (B t)) (hFAB : ∀ h, F h = ∑ t, A t h * B t h) :
    ∃ Y : (Fin d → V) → K, IsMultilinearOn univ Y ∧
      (∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a → ∀ h, Y (h ∘ u) = Y h) ∧
      DecompOn Set.univ univ Y (Fintype.card ι) ∧
      ∀ h, F h = Y h - Y (h ∘ Equiv.swap a b) := by
  have hSne : S.Nonempty := ⟨a, haS⟩
  have hpp : ∀ i j : Fin d, ∃ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) ∧
      (i ∈ S → j ∈ S → i ≠ j → g a = i ∧ g b = j) := by
    intro i j
    by_cases hij : i ∈ S ∧ j ∈ S ∧ i ≠ j
    · obtain ⟨g, hg, h1, h2⟩ := exists_perm_fix_pair hab hij.2.2 haS hbS hij.1 hij.2.1
      exact ⟨g, hg, fun _ _ _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun _ _ => rfl, fun hi hj hne => absurd ⟨hi, hj, hne⟩ hij⟩
  choose p hp hpab' using hpp
  have hpab : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → p i j a = i ∧ p i j b = j :=
    fun i hi j hj hij => hpab' i j hi hj hij
  have hadd := fun {i j l : Fin d} (hi : i ∈ S) (hj : j ∈ S) (hl : l ∈ S) (h : Fin d → V) =>
    transportedForm_add hab hac hbc haS hbS hcS hF hp hpab hi hj hl h
  have hperm := fun {g : Equiv.Perm (Fin d)} (hg : ∀ x, x ∉ S → g x = x) {i j : Fin d}
    (hi : i ∈ S) (hj : j ∈ S) (h : Fin d → V) => transportedForm_comp_perm hF hp hpab hg hi hj h
  have hzero := fun {i j : Fin d} (hi : i ∈ S) (hj : j ∈ S) {h : Fin d → V} (hh : h i = h j) =>
    transportedForm_eq_zero hab hac hbc haS hbS hcS hF hp hpab hi hj hh
  have hFm : IsMultilinearOn univ F :=
    (IsMultilinearOn.sum univ fun t _ => isMultilinearOn_mul_compl hSne hSc (hA t) (hB t)).congr
      fun h => (hFAB h).symm
  let bV := Module.Basis.ofVectorSpace K V
  have hval : ∀ s : Finset (Module.Basis.ofVectorSpaceIndex K V), s.Nonempty → ∃ x, x ∈ s :=
    fun s hs => hs
  choose val hvalmem using hval
  have hvalc : ∀ (s s' : Finset (Module.Basis.ofVectorSpaceIndex K V)) (hs : s.Nonempty)
      (hs' : s'.Nonempty), s = s' → val s hs = val s' hs' := by
    intro s s' hs hs' e
    subst e
    rfl
  have hne : ∀ u : Fin d → Module.Basis.ofVectorSpaceIndex K V, (S.image u).Nonempty :=
    fun u => ⟨u a, mem_image_of_mem u haS⟩
  have hpos : ∀ u : Fin d → Module.Basis.ofVectorSpaceIndex K V,
      ∃ j ∈ S, u j = val (S.image u) (hne u) := by
    intro u
    obtain ⟨j, hj, e⟩ := mem_image.1 (hvalmem _ (hne u))
    exact ⟨j, hj, e⟩
  choose J hJS hJv using hpos
  have hW : ∀ (u : Fin d → Module.Basis.ofVectorSpaceIndex K V) (j j' : Fin d), j ∈ S →
      j' ∈ S → u j = u j' →
      transportedForm F p a j (fun i => bV (u i)) =
        transportedForm F p a j' (fun i => bV (u i)) := by
    intro u j j' hj hj' e
    have := hadd haS hj' hj (fun i => bV (u i))
    rw [hzero hj' hj (h := fun i => bV (u i)) (by simp only [e]), add_zero] at this
    exact this.symm
  let ext : (S → Module.Basis.ofVectorSpaceIndex K V) → Fin d →
      Module.Basis.ofVectorSpaceIndex K V :=
    fun v i => if hi : i ∈ S then v ⟨i, hi⟩ else v ⟨a, haS⟩
  let cf : ι → (S → Module.Basis.ofVectorSpaceIndex K V) → K := fun t v =>
    if a = J (ext v) then 0 else A t ((fun i => bV (ext v i)) ∘ p a (J (ext v)))
  let Yt : ι → (Fin d → V) → K := fun t h => multilinearExtension bV S (cf t) (fun i => h i)
  let Y : (Fin d → V) → K := fun h => ∑ t, Yt t h * B t h
  have hYt : ∀ t, IsMultilinearOn S (Yt t) := fun t =>
    multilinearExtension_isMultilinearOn bV S (cf t)
  have hYm : IsMultilinearOn univ Y :=
    IsMultilinearOn.sum univ fun t _ => isMultilinearOn_mul_compl hSne hSc (hYt t) (hB t)
  have hYg : ∀ g : Equiv.Perm (Fin d), IsMultilinearOn univ fun h => Y (h ∘ g) := by
    intro g
    have := hYm.comp_perm g
    rwa [map_univ_perm] at this
  have hY : ∀ u : Fin d → Module.Basis.ofVectorSpaceIndex K V,
      Y (fun i => bV (u i)) = transportedForm F p a (J u) (fun i => bV (u i)) := by
    intro u
    let v : S → Module.Basis.ofVectorSpaceIndex K V := fun i => u i
    have hext : ∀ i ∈ S, ext v i = u i := fun i hi => by simp [ext, v, hi]
    set j₀ := J (ext v) with hj₀
    have hj₀S : j₀ ∈ S := hJS _
    have hj₀u : u j₀ = u (J u) := by
      rw [← hext j₀ hj₀S, hj₀, hJv (ext v), hJv u]
      exact hvalc _ _ _ _ (image_congr fun i hi => hext i hi)
    rw [← hW u j₀ (J u) hj₀S (hJS u) hj₀u]
    have hYv : ∀ t, Yt t (fun i => bV (u i)) = cf t v := fun t => by
      show multilinearExtension bV S (cf t) (fun i : S => bV (u i)) = cf t v
      exact multilinearExtension_basis bV S (cf t) v
    show ∑ t, Yt t (fun i => bV (u i)) * B t (fun i => bV (u i)) = _
    simp only [hYv]
    by_cases ha : a = j₀
    · have hc : ∀ t, cf t v = 0 := fun t => ite_eq_left (ha.trans hj₀)
      simp only [hc, zero_mul, Finset.sum_const_zero]
      rw [← ha]
      simp [transportedForm]
    · have ha' : ¬a = J (ext v) := by rw [← hj₀]; exact ha
      have hc : ∀ t, cf t v = A t ((fun i => bV (ext v i)) ∘ p a j₀) := fun t => by
        rw [hj₀]; exact ite_eq_right ha'
      simp only [hc]
      unfold transportedForm
      rw [ite_eq_right ha, hFAB]
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      · refine (hA t).eq_of_eqOn _ _ fun i hi => ?_
        simp only [comp_apply]
        rw [hext _ (perm_mem_of_fix (hp a j₀) hi)]
      · refine (hB t).eq_of_eqOn _ _ fun i hi => ?_
        simp only [comp_apply]
        rw [hp a j₀ i (mem_compl.1 hi)]
  refine ⟨Y, hYm, fun g hg hga h => ?_, ?_, fun h => ?_⟩
  · refine eq_of_basis bV (hYg g) hYm (fun u => ?_) h
    show Y (fun i => bV ((u ∘ ⇑g) i)) = Y (fun i => bV (u i))
    rw [hY, hY]
    have e := hperm hg haS (hJS (u ∘ g)) (fun i => bV (u i))
    rw [hga] at e
    refine e.symm.trans (hW u _ _ (perm_mem_of_fix hg (hJS _)) (hJS u) ?_)
    have h1 := hJv (u ∘ g)
    have h2 := hJv u
    simp only [comp_apply] at h1
    rw [h1, h2]
    exact hvalc _ _ _ _ (image_comp_perm_of_fix u hg)
  · have := DecompOn.sum (W := Set.univ) (B := univ) (N := 1) (univ : Finset ι)
      (F := fun t h => Yt t h * B t h) fun t _ =>
        decompOn_mul hSne hSc disjoint_compl_right (union_compl S) (hYt t) (hB t)
    refine this.mono ?_
    rw [card_univ, mul_one]
  · have hτ := fix_swap (S := S) haS hbS
    refine eq_of_basis bV hFm (hYm.sub (hYg (Equiv.swap a b))) (fun u => ?_) h
    show F (fun i => bV (u i)) = Y (fun i => bV (u i)) -
      Y (fun i => bV ((u ∘ ⇑(Equiv.swap a b)) i))
    rw [hY, hY]
    have hj := hJS u
    have hτj : Equiv.swap a b (J u) ∈ S := perm_mem_of_fix hτ hj
    have e1 : transportedForm F p a (J (u ∘ ⇑(Equiv.swap a b)))
        (fun i => bV ((u ∘ ⇑(Equiv.swap a b)) i)) =
        transportedForm F p a (Equiv.swap a b (J u))
          (fun i => bV ((u ∘ ⇑(Equiv.swap a b)) i)) := by
      refine hW (u ∘ Equiv.swap a b) _ _ (hJS _) hτj ?_
      rw [hJv (u ∘ Equiv.swap a b)]
      simp only [comp_apply, Equiv.swap_apply_self]
      rw [hJv u]
      exact hvalc _ _ _ _ (image_comp_perm_of_fix u hτ)
    have e2 := hperm hτ haS hτj (fun i => bV (u i))
    rw [Equiv.swap_apply_left, Equiv.swap_apply_self] at e2
    have e3 := hadd haS hbS hj (fun i => bV (u i))
    rw [transportedForm_eq hab haS hbS hF hp hpab] at e3
    rw [e1]
    change _ = _ - transportedForm F p a (Equiv.swap a b (J u))
      ((fun i => bV (u i)) ∘ ⇑(Equiv.swap a b))
    rw [← e2]
    linear_combination e3

end B0117
