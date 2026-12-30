module

public import B0192.Tree.Potential
public import B0192.Propositions

public section

namespace B0192

universe u

variable {G : Type u} [Group G] {U S : Type*} [Group U] [Ring S]
  (T : TreeAction G) (d : U →* G) (f : U →* Sˣ)

theorem exists_equivariant_edge_function (x y : T.V) (w : S)
    (hw : ∀ h, d h • x = x → d h • y = y → w * (f h : S) = (f h : S) * w) :
    ∃ B : T.V → T.V → S, B x y = w ∧
      (∀ a b, (¬ ∃ h, d h • x = a ∧ d h • y = b) → B a b = 0) ∧
      ∀ h a b, B (d h • a) (d h • b) * (f h : S) = (f h : S) * B a b := by
  classical
  let R (a b : T.V) (h : U) := d h • x = a ∧ d h • y = b
  let B (a b : T.V) : S := if h : ∃ t, R a b t then
    (f h.choose : S) * w * ((f h.choose)⁻¹ : Sˣ) else 0
  have he (a b : T.V) (h : U) (hh : R a b h) :
      B a b = (f h : S) * w * ((f h)⁻¹ : Sˣ) := by
    have ht : ∃ t, R a b t := ⟨h, hh⟩
    rw [show B a b = _ from dite_eq_left ht]
    let t := ht.choose
    have hr : R a b t := ht.choose_spec
    have hc := hw (t⁻¹ * h) (by rw [map_mul, map_inv, mul_smul, hh.1, ← hr.1, inv_smul_smul])
      (by rw [map_mul, map_inv, mul_smul, hh.2, ← hr.2, inv_smul_smul])
    have he := congrArg (fun z : S => (f t : S) * z * ((f h)⁻¹ : Sˣ)) hc
    rw [map_mul, map_inv, Units.val_mul] at he
    simpa only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] using he
  have hz (a b : T.V) (h : ¬ ∃ t, R a b t) : B a b = 0 := dite_eq_right h
  refine ⟨B, ?_, hz, fun h a b => ?_⟩
  · rw [he x y 1 (by simp [R])]
    simp
  by_cases ht : ∃ t, R a b t
  · obtain ⟨t, ht⟩ := ht
    have hh : R (d h • a) (d h • b) (h * t) := by
      unfold R
      rw [map_mul, mul_smul, mul_smul, ht.1, ht.2]
      exact ⟨rfl, rfl⟩
    rw [he _ _ _ hh, he _ _ _ ht, map_mul, Units.val_mul, mul_inv_rev, Units.val_mul]
    simp only [mul_assoc, Units.inv_mul, mul_one]
  · have hn : ¬ ∃ t, R (d h • a) (d h • b) t := by
      rintro ⟨t, ht'⟩
      exact ht ⟨h⁻¹ * t, by
        unfold R
        rw [map_mul, map_inv, mul_smul, mul_smul, ht'.1, ht'.2, inv_smul_smul, inv_smul_smul]
        exact ⟨rfl, rfl⟩⟩
    rw [hz _ _ hn, hz _ _ ht, mul_zero, zero_mul]

theorem exists_edge_potential {x y : T.V} (hxy : T.graph.Adj x y) (w : S)
    (hw : ∀ h, d h • x = x → d h • y = y → w * (f h : S) = (f h : S) * w) :
    ∃ p : T.V → S, p x - p y = w ∧
      (∀ a b, T.graph.Adj a b → (¬ ∃ h, d h • x = a ∧ d h • y = b) →
        (¬ ∃ h, d h • x = b ∧ d h • y = a) → p a = p b) ∧
      ∀ h a b, p (d h • a) * (f h : S) - (f h : S) * p a =
        p (d h • b) * (f h : S) - (f h : S) * p b := by
  obtain ⟨B, hb, hz, he⟩ := exists_equivariant_edge_function T d f x y w hw
  obtain ⟨p, hp⟩ := exists_potential_of_isTree T.isTree (fun a b => B b a - B a b)
    (fun a b _ => (neg_sub _ _).symm)
  refine ⟨p, ?_, ?_, ?_⟩
  · have hn : ¬ ∃ h, d h • x = y ∧ d h • y = x := by
      rintro ⟨h, h₁, h₂⟩
      exact T.no_inversion _ hxy h₁ h₂
    rw [hp y x hxy.symm, hb, hz _ _ hn, sub_zero]
  · intro a b hab h₁ h₂
    exact sub_eq_zero.mp (by rw [hp b a hab.symm, hz _ _ h₁, hz _ _ h₂, sub_zero])
  · intro h a b
    obtain ⟨q⟩ := T.isTree.connected.preconnected a b
    induction q with
    | nil => rfl
    | @cons a b c hab q ih =>
      refine Eq.trans ?_ ih
      have hh : (p (d h • b) - p (d h • a)) * (f h : S) = (f h : S) * (p b - p a) := by
        rw [hp _ _ (T.map_adj (d h) hab), hp _ _ hab, sub_mul, mul_sub, he, he]
      rw [sub_mul, mul_sub] at hh
      have e : p (d h • a) * (f h : S) - (f h : S) * p a =
          p (d h • b) * (f h : S) - (f h : S) * p b -
          (p (d h • b) * (f h : S) - p (d h • a) * (f h : S)) +
          ((f h : S) * p b - (f h : S) * p a) := by abel
      rw [e, hh, sub_add_cancel]

end B0192
