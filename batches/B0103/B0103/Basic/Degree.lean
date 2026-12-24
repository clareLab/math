module

public import B0103.Statements.Main
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section

namespace B0103

open Finset

def multiFwdDiff (p : ℕ) {n : ℕ} (e : Fin n → ℕ) {B : Type*} [AddCommGroup B] (α : Fin n → ℕ)
    (P : CyclicProduct p e → B) : CyclicProduct p e → B :=
  (List.finRange n).foldr (fun i f => (fwdDiff (Pi.single i 1 : CyclicProduct p e))^[α i] f) P

section General

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem fwdDiff_comm (a b : A) (f : A → B) :
    fwdDiff a (fwdDiff b f) = fwdDiff b (fwdDiff a f) := by
  funext x
  simp only [fwdDiff]
  rw [add_right_comm x a b]
  abel

theorem fwdDiff_commute (a b : A) :
    Function.Commute (fwdDiff a : (A → B) → A → B) (fwdDiff b) :=
  fun f => fwdDiff_comm a b f

theorem fwdDiff_add_fun (h : A) (f g : A → B) :
    fwdDiff h (f + g) = fwdDiff h f + fwdDiff h g := by
  funext x
  simp only [fwdDiff, Pi.add_apply]
  abel

theorem fwdDiff_zero_fun (h : A) : fwdDiff h (0 : A → B) = 0 := by
  funext x
  simp [fwdDiff]

theorem fwdDiff_zero_step (f : A → B) : fwdDiff 0 f = 0 := by
  funext x
  simp [fwdDiff]

theorem fwdDiff_add_step (a b : A) (f : A → B) :
    fwdDiff (a + b) f = fwdDiff a f + fwdDiff b f + fwdDiff a (fwdDiff b f) := by
  funext x
  simp only [fwdDiff, Pi.add_apply]
  rw [← add_assoc]
  abel

theorem iterate_fwdDiff_add (h : A) (m : ℕ) (f g : A → B) :
    (fwdDiff h)^[m] (f + g) = (fwdDiff h)^[m] f + (fwdDiff h)^[m] g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, fwdDiff_add_fun]

theorem iterate_fwdDiff_zero (h : A) (m : ℕ) : (fwdDiff h)^[m] (0 : A → B) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, fwdDiff_zero_fun]

def iteratedFwdDiff (l : List A) : (A → B) →+ (A → B) where
  toFun f := l.foldr fwdDiff f
  map_zero' := by
    induction l with
    | nil => rfl
    | cons h l ih => simp only [List.foldr_cons, ih, fwdDiff_zero_fun]
  map_add' f g := by
    induction l with
    | nil => rfl
    | cons h l ih => simp only [List.foldr_cons, ih, fwdDiff_add_fun]

theorem iteratedFwdDiff_apply (l : List A) (f : A → B) :
    iteratedFwdDiff l f = l.foldr fwdDiff f := rfl

theorem hasDegreeAtMost_iff_iterated (k : ℕ) (f : A → B) :
    HasDegreeAtMost k f ↔ ∀ h : Fin (k + 1) → A, iteratedFwdDiff (List.ofFn h) f = 0 := by
  constructor
  · intro hf h
    funext x
    exact hf h x
  · intro hf h x
    exact congrFun (hf h) x

theorem HasDegreeAtMost.add {k : ℕ} {f g : A → B} (hf : HasDegreeAtMost k f)
    (hg : HasDegreeAtMost k g) : HasDegreeAtMost k (f + g) := by
  rw [hasDegreeAtMost_iff_iterated] at *
  intro h
  rw [map_add, hf h, hg h, add_zero]

theorem HasDegreeAtMost.neg {k : ℕ} {f : A → B} (hf : HasDegreeAtMost k f) :
    HasDegreeAtMost k (-f) := by
  rw [hasDegreeAtMost_iff_iterated] at *
  intro h
  rw [map_neg, hf h, neg_zero]

theorem HasDegreeAtMost.sub {k : ℕ} {f g : A → B} (hf : HasDegreeAtMost k f)
    (hg : HasDegreeAtMost k g) : HasDegreeAtMost k (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem HasDegreeAtMost.zero (k : ℕ) : HasDegreeAtMost k (0 : A → B) := by
  rw [hasDegreeAtMost_iff_iterated]
  intro h
  exact map_zero _

theorem HasDegreeAtMost.nsmul {k : ℕ} {f : A → B} (hf : HasDegreeAtMost k f) (m : ℕ) :
    HasDegreeAtMost k (m • f) := by
  rw [hasDegreeAtMost_iff_iterated] at *
  intro h
  rw [map_nsmul, hf h, smul_zero]

theorem HasDegreeAtMost.zsmul {k : ℕ} {f : A → B} (hf : HasDegreeAtMost k f) (m : ℤ) :
    HasDegreeAtMost k (m • f) := by
  rw [hasDegreeAtMost_iff_iterated] at *
  intro h
  rw [map_zsmul, hf h, smul_zero]

theorem HasDegreeAtMost.sum {ι : Type*} {k : ℕ} (s : Finset ι) {f : ι → A → B}
    (hf : ∀ i ∈ s, HasDegreeAtMost k (f i)) : HasDegreeAtMost k (∑ i ∈ s, f i) := by
  rw [hasDegreeAtMost_iff_iterated]
  intro h
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => (hasDegreeAtMost_iff_iterated _ _).1 (hf i hi) h

theorem HasDegreeAtMost.const (k : ℕ) (c : B) : HasDegreeAtMost k (fun _ : A => c) := by
  intro h x
  rw [List.ofFn_succ, List.foldr_cons]
  have : (List.ofFn fun i : Fin k => h i.succ).foldr fwdDiff (fun _ : A => c) =
      fun _ => if k = 0 then c else 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.ofFn_succ, List.foldr_cons]
      rcases k with _ | k
      · simp
      · rw [ih (fun i => h i.succ)]
        simp
  rw [this]
  split_ifs <;> simp [fwdDiff]

theorem HasDegreeAtMost.mono {k l : ℕ} {f : A → B} (hf : HasDegreeAtMost k f) (hkl : k ≤ l) :
    HasDegreeAtMost l f := by
  induction hkl with
  | refl => exact hf
  | step _ ih =>
    rw [hasDegreeAtMost_iff_iterated] at *
    intro h
    rw [List.ofFn_succ, iteratedFwdDiff_apply, List.foldr_cons, ← iteratedFwdDiff_apply,
      ih fun i => h i.succ, fwdDiff_zero_fun]

theorem iteratedFwdDiff_comp {A' : Type*} [AddCommGroup A'] (φ : A' →+ A) (l : List A')
    (f : A → B) : iteratedFwdDiff l (f ∘ φ) = iteratedFwdDiff (l.map φ) f ∘ φ := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    simp only [iteratedFwdDiff_apply, List.foldr_cons, List.map_cons] at *
    rw [ih]
    funext x
    simp [fwdDiff, map_add]

theorem HasDegreeAtMost.comp {A' : Type*} [AddCommGroup A'] {k : ℕ} {f : A → B}
    (hf : HasDegreeAtMost k f) (φ : A' →+ A) : HasDegreeAtMost k (f ∘ φ) := by
  rw [hasDegreeAtMost_iff_iterated] at *
  intro h
  rw [iteratedFwdDiff_comp, List.map_ofFn, hf]
  rfl

end General

section Iterates

theorem foldr_iterate_commute {ι X : Type*} (g : ι → X → X) (a : ι → ℕ) (u : X → X)
    (hu : ∀ i, Function.Commute u (g i)) (l : List ι) (x : X) :
    u (l.foldr (fun i y => (g i)^[a i] y) x) = l.foldr (fun i y => (g i)^[a i] y) (u x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldr_cons]
    rw [((hu i).iterate_right (a i)) _, ih]

theorem foldr_iterate_add {ι X : Type*} (g : ι → X → X)
    (hg : ∀ i j, Function.Commute (g i) (g j)) (a b : ι → ℕ) (l : List ι) (x : X) :
    l.foldr (fun i y => (g i)^[a i + b i] y) x =
      l.foldr (fun i y => (g i)^[a i] y) (l.foldr (fun i y => (g i)^[b i] y) x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldr_cons]
    rw [ih, Function.iterate_add_apply,
      foldr_iterate_commute g a ((g i)^[b i]) (fun j => (hg i j).iterate_left (b i)) l]

theorem foldr_iterate_zero {ι X : Type*} (g : ι → X → X) (l : List ι) (x : X) :
    l.foldr (fun i y => (g i)^[(0 : ι → ℕ) i] y) x = x := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih]; rfl

theorem foldr_iterate_single {ι X : Type*} [DecidableEq ι] (g : ι → X → X) (i : ι) (m : ℕ)
    (l : List ι) (x : X) :
    l.foldr (fun j y => (g j)^[(Pi.single i m : ι → ℕ) j] y) x = (g i)^[m * l.count i] x := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldr_cons, ih, List.count_cons]
    by_cases h : j = i
    · subst h
      simp only [Pi.single_eq_same, beq_self_eq_true, ite_true]
      rw [← Function.iterate_add_apply]
      congr 1
      ring
    · simp [h]

end Iterates

section Cyclic

variable {p n : ℕ} {e : Fin n → ℕ} {B : Type*} [AddCommGroup B]

def generator (p : ℕ) (e : Fin n → ℕ) (i : Fin n) : CyclicProduct p e := Pi.single i 1

theorem multiFwdDiff_eq (α : Fin n → ℕ) (P : CyclicProduct p e → B) :
    multiFwdDiff p e α P =
      (List.finRange n).foldr (fun i f => (fwdDiff (generator p e i))^[α i] f) P := rfl

theorem multiFwdDiff_zero_index (P : CyclicProduct p e → B) : multiFwdDiff p e 0 P = P :=
  foldr_iterate_zero (fun i => fwdDiff (generator p e i)) _ P

theorem multiFwdDiff_add_index (α β : Fin n → ℕ) (P : CyclicProduct p e → B) :
    multiFwdDiff p e (α + β) P = multiFwdDiff p e α (multiFwdDiff p e β P) :=
  foldr_iterate_add (fun i => fwdDiff (generator p e i)) (fun _ _ => fwdDiff_commute _ _) α β _ P

theorem multiFwdDiff_single (i : Fin n) (P : CyclicProduct p e → B) :
    multiFwdDiff p e (Pi.single i 1) P = fwdDiff (generator p e i) P := by
  rw [multiFwdDiff_eq, foldr_iterate_single,
    List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i)]
  rfl

theorem fwdDiff_multiFwdDiff (h : CyclicProduct p e) (α : Fin n → ℕ) (P : CyclicProduct p e → B) :
    fwdDiff h (multiFwdDiff p e α P) = multiFwdDiff p e α (fwdDiff h P) :=
  foldr_iterate_commute _ α (fwdDiff h) (fun _ => fwdDiff_commute h _) _ P

def multiFwdDiffHom (p : ℕ) (e : Fin n → ℕ) (B : Type*) [AddCommGroup B] (α : Fin n → ℕ) :
    (CyclicProduct p e → B) →+ (CyclicProduct p e → B) where
  toFun := multiFwdDiff p e α
  map_zero' := by
    rw [multiFwdDiff_eq]
    induction (List.finRange n) with
    | nil => rfl
    | cons i l ih => simp only [List.foldr_cons, ih, iterate_fwdDiff_zero]
  map_add' f g := by
    simp only [multiFwdDiff_eq]
    induction (List.finRange n) with
    | nil => rfl
    | cons i l ih => simp only [List.foldr_cons, ih, iterate_fwdDiff_add]

theorem multiFwdDiffHom_apply (α : Fin n → ℕ) (P : CyclicProduct p e → B) :
    multiFwdDiffHom p e B α P = multiFwdDiff p e α P := rfl

def BasisDiffsVanish (p : ℕ) (e : Fin n → ℕ) (j : ℕ) (f : CyclicProduct p e → B) : Prop :=
  ∀ α : Fin n → ℕ, ∑ i, α i = j → multiFwdDiff p e α f = 0

theorem basisDiffsVanish_zero_iff (f : CyclicProduct p e → B) :
    BasisDiffsVanish p e 0 f ↔ f = 0 := by
  constructor
  · intro hf
    simpa [multiFwdDiff_zero_index] using hf 0 (by simp)
  · rintro rfl α _
    exact map_zero (multiFwdDiffHom p e B α)

theorem BasisDiffsVanish.add {j : ℕ} {f g : CyclicProduct p e → B}
    (hf : BasisDiffsVanish p e j f) (hg : BasisDiffsVanish p e j g) :
    BasisDiffsVanish p e j (f + g) := by
  intro α hα
  rw [← multiFwdDiffHom_apply, map_add, multiFwdDiffHom_apply, multiFwdDiffHom_apply, hf α hα,
    hg α hα, add_zero]

theorem BasisDiffsVanish.zero (j : ℕ) : BasisDiffsVanish p e j (0 : CyclicProduct p e → B) :=
  fun α _ => map_zero (multiFwdDiffHom p e B α)

theorem exists_single_add {α : Fin n → ℕ} {j : ℕ} (hα : ∑ i, α i = j + 1) :
    ∃ (i : Fin n) (β : Fin n → ℕ), α = Pi.single i 1 + β ∧ ∑ k, β k = j := by
  have : ∃ i, α i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    simp [h] at hα
  obtain ⟨i, hi⟩ := this
  refine ⟨i, α - Pi.single i 1, ?_, ?_⟩
  · funext k
    by_cases hk : k = i
    · subst hk
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      omega
    · simp [Pi.single_eq_of_ne hk]
  · have h1 : α = Pi.single i 1 + (α - Pi.single i 1) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [Pi.single_eq_of_ne hk]
    have h2 : ∑ k, α k =
        ∑ k, (Pi.single i 1 : Fin n → ℕ) k + ∑ k, (α - Pi.single i 1 : Fin n → ℕ) k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => congrFun h1 k
    rw [Finset.sum_pi_single'] at h2
    simp only [Finset.mem_univ, ite_true] at h2
    omega

theorem BasisDiffsVanish.succ {j : ℕ} {f : CyclicProduct p e → B}
    (hf : BasisDiffsVanish p e j f) : BasisDiffsVanish p e (j + 1) f := by
  intro α hα
  obtain ⟨i, β, rfl, hβ⟩ := exists_single_add hα
  rw [multiFwdDiff_add_index, hf β hβ, multiFwdDiff_single, fwdDiff_zero_fun]

theorem BasisDiffsVanish.mono {j l : ℕ} {f : CyclicProduct p e → B}
    (hf : BasisDiffsVanish p e j f) (hjl : j ≤ l) : BasisDiffsVanish p e l f := by
  induction hjl with
  | refl => exact hf
  | step _ ih => exact ih.succ

theorem BasisDiffsVanish.fwdDiff_generator {j : ℕ} {f : CyclicProduct p e → B}
    (hf : BasisDiffsVanish p e (j + 1) f) (i : Fin n) :
    BasisDiffsVanish p e j (fwdDiff (generator p e i) f) := by
  intro α hα
  rw [← multiFwdDiff_single, ← multiFwdDiff_add_index]
  apply hf
  simp only [Pi.add_apply]
  rw [Finset.sum_add_distrib, hα, Finset.sum_pi_single']
  simp

theorem eq_sum_generator (hp : p ≠ 0) (x : CyclicProduct p e) :
    x = ∑ i, (x i).val • generator p e i := by
  funext j
  have : NeZero (p ^ e j) := ⟨pow_ne_zero _ hp⟩
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [generator]
  · intro i _ hij
    simp [generator, Pi.single_eq_of_ne (Ne.symm hij)]
  · simp

theorem induction_generator (hp : p ≠ 0) (P : CyclicProduct p e → Prop) (h0 : P 0)
    (hgen : ∀ i, P (generator p e i)) (hadd : ∀ a b, P a → P b → P (a + b))
    (x : CyclicProduct p e) :
    P x := by
  rw [eq_sum_generator hp x]
  refine Finset.sum_induction _ P hadd h0 fun i _ => ?_
  induction (x i).val with
  | zero => simpa using h0
  | succ m ih => rw [succ_nsmul]; exact hadd _ _ ih (hgen i)

theorem BasisDiffsVanish.fwdDiff (hp : p ≠ 0) {j : ℕ} {f : CyclicProduct p e → B}
    (hf : BasisDiffsVanish p e (j + 1) f) (h : CyclicProduct p e) :
    BasisDiffsVanish p e j (fwdDiff h f) := by
  revert j f
  refine induction_generator hp
    (fun h => ∀ {j : ℕ} {f : CyclicProduct p e → B}, BasisDiffsVanish p e (j + 1) f →
      BasisDiffsVanish p e j (_root_.fwdDiff h f)) ?_ ?_ ?_ h
  · intro j f _
    rw [fwdDiff_zero_step]
    exact BasisDiffsVanish.zero j
  · intro i j f hf
    exact hf.fwdDiff_generator i
  · intro a b ha hb j f hf
    rw [fwdDiff_add_step]
    refine ((ha hf).add (hb hf)).add ?_
    rcases j with _ | j
    · rw [(basisDiffsVanish_zero_iff _).1 (hb hf), fwdDiff_zero_fun]
      exact BasisDiffsVanish.zero 0
    · exact (ha (hb hf)).succ

theorem BasisDiffsVanish.foldr (hp : p ≠ 0) (l : List (CyclicProduct p e)) :
    ∀ {j : ℕ} {f : CyclicProduct p e → B}, BasisDiffsVanish p e (j + l.length) f →
      BasisDiffsVanish p e j (l.foldr _root_.fwdDiff f) := by
  induction l with
  | nil => intro j f hf; simpa using hf
  | cons h l ih =>
    intro j f hf
    rw [List.foldr_cons]
    apply BasisDiffsVanish.fwdDiff hp
    apply ih
    simpa [List.length_cons, add_assoc, add_comm 1] using hf

theorem foldr_replicate_fwdDiff (h : CyclicProduct p e) (m : ℕ) (f : CyclicProduct p e → B) :
    (List.replicate m h).foldr _root_.fwdDiff f = (_root_.fwdDiff h)^[m] f := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ_apply']

theorem foldr_flatMap_fwdDiff (α : Fin n → ℕ) (l : List (Fin n)) (f : CyclicProduct p e → B) :
    (l.flatMap fun i => List.replicate (α i) (generator p e i)).foldr _root_.fwdDiff f =
      l.foldr (fun i g => (_root_.fwdDiff (generator p e i))^[α i] g) f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.foldr_append, ih, List.foldr_cons, foldr_replicate_fwdDiff]

theorem multiFwdDiff_eq_foldr (α : Fin n → ℕ) (f : CyclicProduct p e → B) :
    multiFwdDiff p e α f =
      ((List.finRange n).flatMap fun i => List.replicate (α i) (generator p e i)).foldr
        _root_.fwdDiff f := by
  rw [foldr_flatMap_fwdDiff]
  rfl

theorem length_flatMap_replicate (α : Fin n → ℕ) :
    ((List.finRange n).flatMap fun i => List.replicate (α i) (generator p e i)).length =
      ∑ i, α i := by
  rw [List.length_flatMap, Fin.sum_univ_def]
  simp [List.length_replicate]

theorem exists_ofFn_eq {X : Type*} (m : ℕ) (l : List X) (hl : l.length = m) :
    ∃ h : Fin m → X, List.ofFn h = l := by
  subst hl
  exact ⟨l.get, List.ofFn_get l⟩

theorem hasDegreeAtMost_iff_basisDiffsVanish (hp : p ≠ 0) (k : ℕ) (f : CyclicProduct p e → B) :
    HasDegreeAtMost k f ↔ BasisDiffsVanish p e (k + 1) f := by
  constructor
  · intro hf α hα
    obtain ⟨h, hh⟩ := exists_ofFn_eq (k + 1) _
      ((length_flatMap_replicate (p := p) (e := e) α).trans hα)
    rw [multiFwdDiff_eq_foldr, ← hh]
    funext x
    exact hf h x
  · intro hf h x
    have := BasisDiffsVanish.foldr hp (List.ofFn h) (j := 0) (f := f) (by simpa using hf)
    rw [basisDiffsVanish_zero_iff] at this
    exact congrFun this x

theorem basisDiffsVanish_of_diffs (hp : p ≠ 0) {j : ℕ} {f : CyclicProduct p e → B}
    (hf : ∀ α : Fin n → ℕ, j ≤ ∑ i, α i → multiFwdDiff p e α f 0 = 0) :
    BasisDiffsVanish p e j f := by
  intro α hα
  set g := multiFwdDiff p e α f
  have key : ∀ x y : CyclicProduct p e, (∀ β, multiFwdDiff p e β g y = 0) →
      ∀ β, multiFwdDiff p e β g (y + x) = 0 := by
    intro x
    refine induction_generator hp
      (fun x => ∀ y : CyclicProduct p e, (∀ β, multiFwdDiff p e β g y = 0) →
        ∀ β, multiFwdDiff p e β g (y + x) = 0) ?_ ?_ ?_ x
    · intro y hy β
      simpa using hy β
    · intro i y hy β
      have h1 := hy (Pi.single i 1 + β)
      rw [multiFwdDiff_add_index, multiFwdDiff_single] at h1
      have h2 : _root_.fwdDiff (generator p e i) (multiFwdDiff p e β g) y =
          multiFwdDiff p e β g (y + generator p e i) - multiFwdDiff p e β g y := rfl
      rw [h2, hy β, sub_zero] at h1
      exact h1
    · intro a b ha hb y hy β
      rw [← add_assoc]
      exact hb (y + a) (ha y hy) β
  have h0 : ∀ β, multiFwdDiff p e β g 0 = 0 := by
    intro β
    rw [← multiFwdDiff_add_index]
    apply hf
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib, hα]
    omega
  funext x
  have := key x 0 h0 0
  rw [zero_add, multiFwdDiff_zero_index] at this
  exact this

end Cyclic

end B0103
