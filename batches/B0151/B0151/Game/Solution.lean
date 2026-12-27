module

public import B0151.Statements.Main
public import B0151.Game.RootOfUnitySum
public import B0064.Basic.SolutionList

@[expose] public section

namespace B0151

open B0040 B0064

namespace Constraint

variable {m : ℕ}

theorem vars_length_pos (c : Constraint m) : 0 < c.vars.length := by
  cases c <;> simp [vars]

theorem sat_zero_iff {c : Constraint m} {x : ℕ} (hc : c = .zero x)
    (y : Fin c.vars.length → Fin m) :
    c.Sat y ↔ (y ⟨0, c.vars_length_pos⟩ : ℕ) = 0 := by
  subst hc
  rfl

theorem sat_tri_iff {c : Constraint m} {x y z : ℕ} {b : Fin m} (hc : c = .tri x y z b)
    (v : Fin c.vars.length → Fin m) :
    c.Sat v ↔ ((v ⟨0, by simp [hc, vars]⟩ : ℕ) + v ⟨1, by simp [hc, vars]⟩ +
      v ⟨2, by simp [hc, vars]⟩) % m = b := by
  subst hc
  rfl

theorem get_zero_of_eq_zero {c : Constraint m} {x : ℕ} (hc : c = .zero x) :
    c.vars.get ⟨0, c.vars_length_pos⟩ = x := by
  subst hc
  rfl

theorem get_of_eq_tri {c : Constraint m} {x y z : ℕ} {b : Fin m} (hc : c = .tri x y z b) :
    c.vars.get ⟨0, by simp [hc, vars]⟩ = x ∧ c.vars.get ⟨1, by simp [hc, vars]⟩ = y ∧
      c.vars.get ⟨2, by simp [hc, vars]⟩ = z := by
  subst hc
  exact ⟨rfl, rfl, rfl⟩

end Constraint

namespace Instance

variable {m : ℕ} (X : Instance m)

abbrev Position := Σ i : Fin X.length, Fin (X.get i).vars.length

def varAt (p : X.Position) : X.vars :=
  ⟨(X.get p.1).vars.get p.2,
    mem_vars (List.mem_iff_get.mpr ⟨p.1, rfl⟩) (List.mem_iff_get.mpr ⟨p.2, rfl⟩)⟩

theorem exists_position (x : X.vars) : ∃ p : X.Position, X.varAt p = x := by
  obtain ⟨x, hx⟩ := x
  simp only [vars, List.mem_toFinset, List.mem_flatMap] at hx
  obtain ⟨c, hc, hxc⟩ := hx
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hxc
  exact ⟨⟨i, p⟩, rfl⟩

noncomputable def position (x : X.vars) : X.Position := (X.exists_position x).choose

theorem varAt_position (x : X.vars) : X.varAt (X.position x) = x :=
  (X.exists_position x).choose_spec

theorem mem_toLin {c : LinCons X.vars m} (hc : c ∈ X.toLin.cons) :
    ∃ (c' : Constraint m) (h : c' ∈ X) (i : Fin X.length), X.get i = c' ∧
      c = X.toLinCons c' h := by
  have hc'' : c ∈ X.attach.map (fun c => X.toLinCons c.1 c.2) := hc
  obtain ⟨⟨c', hc'⟩, -, rfl⟩ := List.mem_map.mp hc''
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hc'
  exact ⟨c', hc', i, hi, rfl⟩

end Instance

structure AlgebraicStrategy {m : ℕ} (X : Instance m) (E : Type*) [AddCommGroup E]
    [Module ℂ E] where
  A : (i : Fin X.length) → (Fin (X.get i).vars.length → Fin m) → Module.End ℂ E
  B : X.vars → Fin m → Module.End ℂ E
  ψ : E
  sum_A : ∀ i, ∑ y, A i y = 1
  sum_B : ∀ x, ∑ a, B x a = 1
  comm : ∀ i y x a, Commute (A i y) (B x a)
  vanish : ∀ i y x a, (X.get i).Loses x.1 y a → A i y (B x a ψ) = 0

namespace AlgebraicStrategy

variable {m : ℕ} {X : Instance m} {E : Type*} [AddCommGroup E] [Module ℂ E]
  (S : AlgebraicStrategy X E)

def partialSum (i : Fin X.length) (s : Finset (Fin (X.get i).vars.length → Fin m)) :
    Module.End ℂ E :=
  ∑ y ∈ s, S.A i y

def marginal (p : X.Position) (a : Fin m) : Module.End ℂ E :=
  S.partialSum p.1 (Finset.univ.filter fun y => y p.2 = a)

def word (l : List (X.vars × Fin m)) : Module.End ℂ E := (l.map fun z => S.B z.1 z.2).prod

def span : Submodule ℂ E := Submodule.span ℂ (Set.range fun l => S.word l S.ψ)

theorem commute_word (i : Fin X.length) (y : Fin (X.get i).vars.length → Fin m)
    (l : List (X.vars × Fin m)) : Commute (S.A i y) (S.word l) := by
  refine Commute.list_prod_right _ _ fun b hb => ?_
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hb
  exact S.comm i y z.1 z.2

theorem commute_partialSum_word (i : Fin X.length)
    (s : Finset (Fin (X.get i).vars.length → Fin m)) (l : List (X.vars × Fin m)) :
    Commute (S.partialSum i s) (S.word l) :=
  Commute.sum_left _ _ _ fun y _ => S.commute_word i y l

theorem commute_partialSum_B (i : Fin X.length) (s : Finset (Fin (X.get i).vars.length → Fin m))
    (x : X.vars) (a : Fin m) : Commute (S.partialSum i s) (S.B x a) :=
  Commute.sum_left _ _ _ fun y _ => S.comm i y x a

theorem partialSum_word_apply (i : Fin X.length)
    (s : Finset (Fin (X.get i).vars.length → Fin m)) (l : List (X.vars × Fin m)) (v : E) :
    S.partialSum i s (S.word l v) = S.word l (S.partialSum i s v) := by
  rw [← mul_apply_eq_comp, (S.commute_partialSum_word i s l).eq,
    mul_apply_eq_comp]

theorem partialSum_B_apply (i : Fin X.length) (s : Finset (Fin (X.get i).vars.length → Fin m))
    (x : X.vars) (a : Fin m) (v : E) :
    S.partialSum i s (S.B x a v) = S.B x a (S.partialSum i s v) := by
  rw [← mul_apply_eq_comp, (S.commute_partialSum_B i s x a).eq,
    mul_apply_eq_comp]

theorem sum_B_apply (x : X.vars) (v : E) : ∑ a, S.B x a v = v := by
  rw [← LinearMap.sum_apply, S.sum_B, one_apply_eq_self]

theorem A_unsat {i : Fin X.length} {y : Fin (X.get i).vars.length → Fin m}
    (hy : ¬ (X.get i).Sat y) : S.A i y S.ψ = 0 := by
  rw [← S.sum_B_apply (X.varAt ⟨i, ⟨0, (X.get i).vars_length_pos⟩⟩) S.ψ, map_sum]
  exact Finset.sum_eq_zero fun a _ => S.vanish i y _ a (Or.inl hy)

theorem A_B (p : X.Position) (y : Fin (X.get p.1).vars.length → Fin m) (a : Fin m) :
    S.A p.1 y (S.B (X.varAt p) a S.ψ) = if y p.2 = a then S.A p.1 y S.ψ else 0 := by
  split_ifs with h
  · conv_rhs => rw [← S.sum_B_apply (X.varAt p) S.ψ, map_sum]
    rw [Finset.sum_eq_single a]
    · intro b _ hb
      exact S.vanish p.1 y _ b (Or.inr ⟨p.2, rfl, fun e => hb (e.symm.trans h)⟩)
    · intro h'
      exact absurd (Finset.mem_univ a) h'
  · exact S.vanish p.1 y _ a (Or.inr ⟨p.2, rfl, h⟩)

theorem partialSum_B (p : X.Position) (s : Finset (Fin (X.get p.1).vars.length → Fin m))
    (a : Fin m) :
    S.partialSum p.1 s (S.B (X.varAt p) a S.ψ) =
      S.partialSum p.1 (s.filter fun y => y p.2 = a) S.ψ := by
  simp only [partialSum, LinearMap.sum_apply, S.A_B, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> rfl

theorem partialSum_unsat (i : Fin X.length) (s : Finset (Fin (X.get i).vars.length → Fin m))
    (hs : ∀ y ∈ s, ¬ (X.get i).Sat y) : S.partialSum i s S.ψ = 0 := by
  simp only [partialSum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun y hy => S.A_unsat (hs y hy)

theorem marginal_ψ (p : X.Position) (a : Fin m) :
    S.marginal p a S.ψ = S.B (X.varAt p) a S.ψ := by
  rw [marginal, ← S.partialSum_B p Finset.univ a, partialSum, S.sum_A, one_apply_eq_self]

theorem sum_marginal (p : X.Position) : ∑ a, S.marginal p a = 1 := by
  simp only [marginal, partialSum]
  rw [Finset.sum_fiberwise, S.sum_A]

theorem word_append (l : List (X.vars × Fin m)) (x : X.vars) (a : Fin m) :
    S.word (l ++ [(x, a)]) = S.word l * S.B x a := by
  simp [word, List.prod_append]

theorem marginal_word (p : X.Position) (a : Fin m) (l : List (X.vars × Fin m)) :
    S.marginal p a (S.word l S.ψ) = S.word (l ++ [(X.varAt p, a)]) S.ψ := by
  rw [marginal, S.partialSum_word_apply, ← marginal, S.marginal_ψ, S.word_append,
    mul_apply_eq_comp]

theorem marginal_marginal_word (i : Fin X.length) (p q : Fin (X.get i).vars.length)
    (a b : Fin m) (l : List (X.vars × Fin m)) :
    S.marginal ⟨i, p⟩ a (S.marginal ⟨i, q⟩ b (S.word l S.ψ)) =
      S.word l (S.partialSum i (Finset.univ.filter fun y => y p = a ∧ y q = b) S.ψ) := by
  rw [S.marginal_word, S.word_append, mul_apply_eq_comp, marginal, S.partialSum_word_apply,
    S.partialSum_B ⟨i, q⟩, Finset.filter_filter]

theorem mem_span (l : List (X.vars × Fin m)) : S.word l S.ψ ∈ S.span :=
  Submodule.subset_span ⟨l, rfl⟩

theorem ψ_mem_span : S.ψ ∈ S.span := by
  simpa [word] using S.mem_span []

theorem marginal_mem (p : X.Position) (a : Fin m) : ∀ v ∈ S.span, S.marginal p a v ∈ S.span := by
  intro v hv
  refine Submodule.span_induction (fun w hw => ?_) (by simp) (fun u w _ _ hu hw => ?_)
    (fun c w _ hw => ?_) hv
  · obtain ⟨l, rfl⟩ := hw
    rw [S.marginal_word]
    exact S.mem_span _
  · rw [map_add]
    exact add_mem hu hw
  · rw [map_smul]
    exact Submodule.smul_mem _ c hw

theorem eqOn_span {f g : Module.End ℂ E} (h : ∀ l, f (S.word l S.ψ) = g (S.word l S.ψ)) :
    ∀ v ∈ S.span, f v = g v := fun v hv =>
  LinearMap.eqOn_span' (fun w hw => by obtain ⟨l, rfl⟩ := hw; exact h l) hv

theorem marginal_congr {p q : X.Position} (hpq : X.varAt p = X.varAt q) (a : Fin m) :
    ∀ v ∈ S.span, S.marginal p a v = S.marginal q a v :=
  S.eqOn_span fun l => by rw [S.marginal_word, S.marginal_word, hpq]

theorem marginal_marginal (p : X.Position) (a b : Fin m) :
    ∀ v ∈ S.span, S.marginal p a (S.marginal p b v) =
      if a = b then S.marginal p a v else 0 := by
  rcases p with ⟨i, p⟩
  intro v hv
  split_ifs with hab
  · subst hab
    refine S.eqOn_span (f := S.marginal ⟨i, p⟩ a * S.marginal ⟨i, p⟩ a)
      (g := S.marginal ⟨i, p⟩ a) (fun l => ?_) v hv
    rw [mul_apply_eq_comp, S.marginal_marginal_word]
    simp only [and_self]
    rw [marginal, S.partialSum_word_apply]
  · refine S.eqOn_span (f := S.marginal ⟨i, p⟩ a * S.marginal ⟨i, p⟩ b) (g := 0)
      (fun l => ?_) v hv
    rw [mul_apply_eq_comp, S.marginal_marginal_word, LinearMap.zero_apply,
      Finset.filter_false_of_mem (fun y _ h => hab (h.1.symm.trans h.2)), partialSum,
      Finset.sum_empty, LinearMap.zero_apply, map_zero]

theorem marginal_comm (i : Fin X.length) (p q : Fin (X.get i).vars.length) (a b : Fin m) :
    ∀ v ∈ S.span, S.marginal ⟨i, p⟩ a (S.marginal ⟨i, q⟩ b v) =
      S.marginal ⟨i, q⟩ b (S.marginal ⟨i, p⟩ a v) :=
  S.eqOn_span (f := S.marginal ⟨i, p⟩ a * S.marginal ⟨i, q⟩ b)
    (g := S.marginal ⟨i, q⟩ b * S.marginal ⟨i, p⟩ a) fun l => by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, S.marginal_marginal_word,
        S.marginal_marginal_word]
      simp only [and_comm]

theorem marginal_zero {i : Fin X.length} {x : ℕ} (hc : X.get i = .zero x) (a : Fin m)
    (ha : (a : ℕ) ≠ 0) :
    ∀ v ∈ S.span, S.marginal ⟨i, ⟨0, (X.get i).vars_length_pos⟩⟩ a v = 0 :=
  S.eqOn_span (g := 0) fun l => by
    rw [LinearMap.zero_apply, marginal, S.partialSum_word_apply,
      S.partialSum_unsat _ _ (fun y hy => ?_), map_zero]
    rw [Constraint.sat_zero_iff hc, (Finset.mem_filter.mp hy).2]
    exact ha

theorem marginal_tri {i : Fin X.length} {x y z : ℕ} {b : Fin m} (hc : X.get i = .tri x y z b)
    (a₀ a₁ a₂ : Fin m) (hs : ((a₀ : ℕ) + a₁ + a₂) % m ≠ b) :
    ∀ v ∈ S.span, S.marginal ⟨i, ⟨0, by rw [hc]; simp [Constraint.vars]⟩⟩ a₀
      (S.marginal ⟨i, ⟨1, by rw [hc]; simp [Constraint.vars]⟩⟩ a₁
        (S.marginal ⟨i, ⟨2, by rw [hc]; simp [Constraint.vars]⟩⟩ a₂ v)) = 0 :=
  S.eqOn_span (f := S.marginal ⟨i, ⟨0, by rw [hc]; simp [Constraint.vars]⟩⟩ a₀ *
      S.marginal ⟨i, ⟨1, by rw [hc]; simp [Constraint.vars]⟩⟩ a₁ *
      S.marginal ⟨i, ⟨2, by rw [hc]; simp [Constraint.vars]⟩⟩ a₂) (g := 0) fun l => by
    rw [LinearMap.zero_apply, mul_apply_eq_comp, mul_apply_eq_comp, S.marginal_word,
      S.marginal_marginal_word, S.word_append, mul_apply_eq_comp,
      ← S.partialSum_B_apply, S.partialSum_B ⟨i, _⟩, Finset.filter_filter,
      S.partialSum_unsat _ _ (fun v hv => ?_), map_zero]
    rw [Constraint.sat_tri_iff hc]
    obtain ⟨-, ⟨h0, h1⟩, h2⟩ := Finset.mem_filter.mp hv
    rw [h0, h1, h2]
    exact hs

noncomputable def restrictedMarginal (x : X.vars) (a : Fin m) : Module.End ℂ S.span :=
  (S.marginal (X.position x) a).restrict (S.marginal_mem (X.position x) a)

theorem restrictedMarginal_apply (p : X.Position) (a : Fin m) (v : S.span) :
    (S.restrictedMarginal (X.varAt p) a v : E) = S.marginal p a v := by
  rw [restrictedMarginal, LinearMap.coe_restrict_apply]
  exact S.marginal_congr (by rw [X.varAt_position]) a v v.2

theorem restrictedMarginal_mul (x : X.vars) (a b : Fin m) :
    S.restrictedMarginal x a * S.restrictedMarginal x b =
      if a = b then S.restrictedMarginal x a else 0 := by
  obtain ⟨p, rfl⟩ := X.exists_position x
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [mul_apply_eq_comp, S.restrictedMarginal_apply, S.restrictedMarginal_apply,
    S.marginal_marginal p a b v v.2]
  split_ifs
  · rw [S.restrictedMarginal_apply]
  · rfl

theorem sum_restrictedMarginal (x : X.vars) : ∑ a, S.restrictedMarginal x a = 1 := by
  obtain ⟨p, rfl⟩ := X.exists_position x
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [LinearMap.sum_apply, Submodule.coe_sum]
  simp only [S.restrictedMarginal_apply]
  rw [← LinearMap.sum_apply, S.sum_marginal, one_apply_eq_self, one_apply_eq_self]

theorem commute_restrictedMarginal (i : Fin X.length) (p q : Fin (X.get i).vars.length)
    (a b : Fin m) :
    Commute (S.restrictedMarginal (X.varAt ⟨i, p⟩) a)
      (S.restrictedMarginal (X.varAt ⟨i, q⟩) b) := by
  show _ * _ = _ * _
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, S.restrictedMarginal_apply,
    S.restrictedMarginal_apply, S.restrictedMarginal_apply, S.restrictedMarginal_apply,
    S.marginal_comm i p q a b v v.2]

theorem restrictedMarginal_zero {i : Fin X.length} {x : ℕ} (hc : X.get i = .zero x)
    (a : Fin m) (ha : (a : ℕ) ≠ 0) :
    S.restrictedMarginal (X.varAt ⟨i, ⟨0, (X.get i).vars_length_pos⟩⟩) a = 0 := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [S.restrictedMarginal_apply, S.marginal_zero hc a ha v v.2]
  rfl

theorem restrictedMarginal_tri {i : Fin X.length} {x y z : ℕ} {b : Fin m}
    (hc : X.get i = .tri x y z b) (a₀ a₁ a₂ : Fin m) (hs : ((a₀ : ℕ) + a₁ + a₂) % m ≠ b) :
    S.restrictedMarginal (X.varAt ⟨i, ⟨0, by rw [hc]; simp [Constraint.vars]⟩⟩) a₀ *
      S.restrictedMarginal (X.varAt ⟨i, ⟨1, by rw [hc]; simp [Constraint.vars]⟩⟩) a₁ *
      S.restrictedMarginal (X.varAt ⟨i, ⟨2, by rw [hc]; simp [Constraint.vars]⟩⟩) a₂ = 0 := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, S.restrictedMarginal_apply,
    S.restrictedMarginal_apply, S.restrictedMarginal_apply,
    S.marginal_tri hc a₀ a₁ a₂ hs v v.2]
  rfl

noncomputable def solution (hm : 0 < m) (x : X.vars) : (Module.End ℂ S.span)ˣ :=
  Units.ofPowEqOne (rootOfUnitySum m (S.restrictedMarginal x)) m
    (rootOfUnitySum_pow_self hm (S.restrictedMarginal_mul x) (S.sum_restrictedMarginal x)) hm.ne'

theorem val_solution (hm : 0 < m) (x : X.vars) :
    (S.solution hm x : Module.End ℂ S.span) = rootOfUnitySum m (S.restrictedMarginal x) :=
  Units.val_ofPowEqOne _ _ _ _

theorem units_commute {G : Type*} [Monoid G] {u v : Gˣ} (h : Commute (u : G) v) : Commute u v :=
  Units.ext (by rw [Units.val_mul, Units.val_mul]; exact h.eq)

theorem solution_pow (hm : 0 < m) (x : X.vars) : S.solution hm x ^ m = 1 := by
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, val_solution, Units.val_one]
  exact rootOfUnitySum_pow_self hm (S.restrictedMarginal_mul x) (S.sum_restrictedMarginal x)

theorem isSol (hm : 0 < m) :
    LinList.IsSol X.toLin (S.solution hm) (scalarUnit (Module.End ℂ S.span) m) := by
  refine ⟨fun x => S.solution_pow hm x, scalarUnit_pow_eq_one hm,
    fun x => Units.ext (Algebra.commutes (ω m) _).symm, fun c hc => ?_⟩
  obtain ⟨c', h, i, hi, rfl⟩ := X.mem_toLin hc
  have hU : ∀ (p q : Fin (X.get i).vars.length),
      Commute (S.solution hm (X.varAt ⟨i, p⟩)) (S.solution hm (X.varAt ⟨i, q⟩)) := by
    intro p q
    refine units_commute ?_
    rw [val_solution, val_solution]
    exact commute_rootOfUnitySum fun a b => S.commute_restrictedMarginal i p q a b
  cases c' with
  | zero x =>
    have hv : X.varAt ⟨i, ⟨0, (X.get i).vars_length_pos⟩⟩ = ⟨x, Instance.mem_vars h (by
        simp [Constraint.vars])⟩ :=
      Subtype.ext (Constraint.get_zero_of_eq_zero hi)
    show S.solution hm _ = 1
    rw [← hv]
    refine Units.ext ?_
    rw [val_solution, Units.val_one]
    exact rootOfUnitySum_eq_one (S.sum_restrictedMarginal _)
      fun a ha => S.restrictedMarginal_zero hi a ha
  | tri x y z b =>
    obtain ⟨g0, g1, g2⟩ := Constraint.get_of_eq_tri hi
    have h0 : X.varAt ⟨i, ⟨0, by rw [hi]; simp [Constraint.vars]⟩⟩ =
        ⟨x, Instance.mem_vars h (by simp [Constraint.vars])⟩ := Subtype.ext g0
    have h1 : X.varAt ⟨i, ⟨1, by rw [hi]; simp [Constraint.vars]⟩⟩ =
        ⟨y, Instance.mem_vars h (by simp [Constraint.vars])⟩ := Subtype.ext g1
    have h2 : X.varAt ⟨i, ⟨2, by rw [hi]; simp [Constraint.vars]⟩⟩ =
        ⟨z, Instance.mem_vars h (by simp [Constraint.vars])⟩ := Subtype.ext g2
    refine (LinCons.holds_tri _ _ _ _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [← h0, ← h1]
      exact hU _ _
    · rw [← h1, ← h2]
      exact hU _ _
    · rw [← h0, ← h2]
      exact hU _ _
    · rw [← h0, ← h1, ← h2]
      refine Units.ext ?_
      rw [Units.val_mul, Units.val_mul, val_solution, val_solution, val_solution,
        coe_scalarUnit_pow, ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt,
        Algebra.algebraMap_eq_smul_one]
      exact rootOfUnitySum_mul_mul hm (S.sum_restrictedMarginal _) (S.sum_restrictedMarginal _)
        (S.sum_restrictedMarginal _) b fun a₀ a₁ a₂ hs => S.restrictedMarginal_tri hi a₀ a₁ a₂ hs

end AlgebraicStrategy

end B0151
