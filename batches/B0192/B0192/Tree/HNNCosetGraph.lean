module

public import B0192.Tree.HNN

@[expose] public section

namespace B0192.IsHNN

open SimpleGraph

universe u

variable {A G : Type u} [Group A] [Group G] {l : A →* G} {t : G}
  {R : A → A → Prop} (h : IsHNN l t R)

include h

theorem potential (c : G → ℤ) (hc : ∀ g a b, R a b → c (g * l a) = c g) :
    ∃ p : G ⧸ l.range → ℤ, ∀ g : G, p ↑(g * t) = p ↑g + c g := by
  let d (g) : ULift.{u} (Multiplicative ℤ) := ⟨Multiplicative.ofAdd (c g)⟩
  obtain ⟨s, _, hs, ht⟩ := h.exists_section (1 : A →* ULift.{u} (Multiplicative ℤ)) d
    (fun g a b hab => by simp [d, hc g a b hab])
  have he (g : G) : s (↑g : G ⧸ l.range).out = s g := by
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (s := l.range) g
    obtain ⟨x, hx⟩ := z.2
    rw [hz, ← hx, hs, MonoidHom.one_apply, mul_one]
  refine ⟨fun x => (s x.out).down.toAdd, fun g => ?_⟩
  dsimp only
  rw [he, he, ht]
  rfl

theorem height : ∃ p : G ⧸ l.range → ℤ, ∀ g : G, p ↑(g * t) = p ↑g + 1 :=
  h.potential (fun _ => 1) (by intros; rfl)

theorem ne (g : G) : (↑g : G ⧸ l.range) ≠ ↑(g * t) := by
  obtain ⟨p, hp⟩ := h.height
  intro he
  have hh := hp g
  rw [← he] at hh
  omega

def cosetGraph (h : IsHNN l t R) : SimpleGraph (G ⧸ l.range) where
  Adj x y := ∃ g : G, (x = ↑g ∧ y = ↑(g * t)) ∨ (x = ↑(g * t) ∧ y = ↑g)
  symm := by
    constructor
    rintro x y ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨g, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨g, Or.inl ⟨rfl, rfl⟩⟩
  loopless := by
    constructor
    rintro x ⟨g, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩
    · exact h.ne g he
    · exact h.ne g he.symm

theorem adj (g : G) : h.cosetGraph.Adj ↑g ↑(g * t) := ⟨g, Or.inl ⟨rfl, rfl⟩⟩

theorem connected : h.cosetGraph.Connected := by
  have hc (x : G ⧸ l.range) : h.cosetGraph.Reachable ↑(1 : G) x := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    induction g using h.induction with
    | _h1 => exact .refl _
    | _hl g x ih => rwa [QuotientGroup.mk_mul_of_mem g (show l x ∈ l.range from ⟨x, rfl⟩)]
    | _ht g ih => exact ih.trans (h.adj g).reachable
    | _hi g ih =>
      have he := (h.adj (g * t⁻¹)).symm.reachable
      rw [inv_mul_cancel_right] at he
      exact ih.trans he
  exact { preconnected := fun x y => (hc x).symm.trans (hc y)
          nonempty := ⟨↑(1 : G)⟩ }

theorem acyclic : h.cosetGraph.IsAcyclic := by
  classical
  let e (x : G) := s((↑x : G ⧸ l.range), ↑(x * t))
  have hb (g : G) : h.cosetGraph.IsBridge (e g) := by
    let c (x) : ℤ := if e x = e g then 1 else 0
    obtain ⟨p, hp⟩ := h.potential c (by
      intro x a b hab
      unfold c e
      rw [mul_assoc, h.eq a b hab, ← mul_assoc,
        QuotientGroup.mk_mul_of_mem x (show l a ∈ l.range from ⟨a, rfl⟩),
        QuotientGroup.mk_mul_of_mem (x * t) (show l b ∈ l.range from ⟨b, rfl⟩)])
    let Δ := h.cosetGraph.deleteEdges {e g}
    have hf {x y} (ha : Δ.Adj x y) : p x = p y := by
      obtain ⟨⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, hn⟩ := deleteEdges_adj.mp ha
      · rw [hp, show c a = 0 from ite_eq_right hn, add_zero]
      rw [Sym2.eq_swap] at hn
      rw [hp, show c a = 0 from ite_eq_right hn, add_zero]
    have he (x y) (q : Δ.Walk x y) : p x = p y := by
      induction q with
      | nil => rfl
      | cons ha q ih => exact (hf ha).trans ih
    unfold e
    rw [isBridge_iff]
    rintro ⟨q⟩
    have hh := he _ _ q
    rw [hp, show c g = 1 from ite_eq_left rfl] at hh
    omega
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  rintro x y ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hb g
  · rw [Sym2.eq_swap]; exact hb g

def treeAction (h : IsHNN l t R) : TreeAction G where
  V := G ⧸ l.range
  graph := h.cosetGraph
  isTree := { h.connected with isAcyclic := h.acyclic }
  action := inferInstance
  map_adj := by
    rintro g x y ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨g * a, Or.inl ⟨rfl, ?_⟩⟩
      rw [mul_assoc]; rfl
    · refine ⟨g * a, Or.inr ⟨?_, rfl⟩⟩
      rw [mul_assoc]; rfl
  no_inversion := by
    rintro g x y ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ h₁ h₂
    · obtain ⟨p, hp⟩ := h.height
      have hh := hp (g * a)
      rw [mul_assoc, show (↑(g * (a * t)) : G ⧸ l.range) = ↑a from h₂,
        show (↑(g * a) : G ⧸ l.range) = ↑(a * t) from h₁, hp] at hh
      omega
    obtain ⟨p, hp⟩ := h.height
    have hh := hp (g * a)
    rw [mul_assoc, show (↑(g * (a * t)) : G ⧸ l.range) = ↑a from h₁,
      show (↑(g * a) : G ⧸ l.range) = ↑(a * t) from h₂, hp] at hh
    omega

end B0192.IsHNN
