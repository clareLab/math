module

public import B0175.Entropy.EssentialFreeness
public import B0080.Embedding.Main

@[expose] public section

namespace B0175

open B0080

open MeasureTheory

theorem countable_of_fg {G : Type*} [Group G] [Group.FG G] : Countable G := by
  obtain ⟨α, _, φ, hφ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.1 ‹Group.FG G›
  exact hφ.countable

instance fg_coprod {M N : Type*} [Group M] [Group N] [Group.FG M] [Group.FG N] :
    Group.FG (Monoid.Coprod M N) := by
  have h : IsMulFG ((Monoid.Coprod.inl : M →* Monoid.Coprod M N).range ⊔
      (Monoid.Coprod.inr : N →* Monoid.Coprod M N).range :) := inferInstance
  rw [Monoid.Coprod.range_inl_sup_range_inr] at h
  exact Subgroup.isMulFG_top_iff.1 h

instance fg_baseGroup (S : Lueck.Setting) : Group.FG (BaseGroup S) :=
  inferInstanceAs (Group.FG S.G)

theorem haar_entropy_every_value (p : ℕ) (hp : p.Prime) :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ HasPropertyT G ∧ HasFullHaarEntropyRange p G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Γ, _, θ, hFG, hT, hθ, hchain⟩ :=
    kazhdan_embedding p hp (ExtendedGroup (Lueck.Setting.ofPrime p))
  have : Countable Γ := countable_of_fg
  obtain ⟨μ, hμ, hμX, hinv, hval⟩ := every_value_of_comap (Lueck.Setting.ofPrime p) hθ
    fun R hR hRp => hchain R hR hRp
  exact ⟨Γ, inferInstance, hFG, hT, limitSubshift _ hθ, μ, isClosed_limitSubshift _ hθ,
    fun g x hx => shift_mem_limitSubshift _ hθ g hx, hμ, hμX, hinv,
    fun g hg => essentially_free_of_embedding _ hθ hinv hg, hval⟩

end B0175
