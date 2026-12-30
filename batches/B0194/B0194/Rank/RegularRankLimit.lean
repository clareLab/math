module

public import B0194.Rank.RepresentationRank
public import B0194.Rank.RankLimit
public import B0194.Rank.RegularTwist

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open scoped Classical

universe u v w

variable {E Q G : Type*} [DivisionRing E] [Group Q] [Fintype Q] [Group G]

def regularRepresentation (E Q : Type*) [DivisionRing E] [Group Q] [Fintype Q] :
    MonoidAlgebra E Q →+* Matrix Q Q E where
  toFun x := fun a b => x.coeff (a * b⁻¹)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp; rfl
  map_one' := by
    ext a b
    simp [MonoidAlgebra.one_def, Finsupp.single_apply, Matrix.one_apply,
      eq_comm (a := (1 : Q)), mul_inv_eq_one]
  map_mul' x y := by
    ext a b
    change (x * y).coeff (a * b⁻¹) = ∑ c, x.coeff (a * c⁻¹) * y.coeff (c * b⁻¹)
    rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    exact Fintype.sum_equiv ((Equiv.inv Q).trans (Equiv.mulRight a)) _ _
      fun g => by simp [mul_assoc]

def finiteImageRank (E : Type*) [DivisionRing E] (q : G →* Q) :
    SylvesterRank (MonoidAlgebra E G) :=
  (representationRank (regularRepresentation E Q)).comap (mapDomainRingHom E q)

theorem finiteImageRank_eq (q : G →* Q) {m n : ℕ} (A : Mat (MonoidAlgebra E G) m n) :
    (finiteImageRank E q).rank A = regularRank (A.map (mapDomain q)) := rfl

variable {G I : Type u} [Group G] (P : FiniteQuotientFamily G I) (ω : Ultrafilter I)

theorem FiniteQuotientFamily.exists_rank_limit (E : Type v) [DivisionRing E] :
    ∃ r : SylvesterRank (MonoidAlgebra E G), ∀ m n (A : Mat (MonoidAlgebra E G) m n),
      Tendsto (fun i => regularRank (A.map (mapDomain (P.π i)))) ω (𝓝 (r.rank A)) :=
  SylvesterRank.exists_limit ω (fun i => finiteImageRank E (P.π i))

theorem FiniteQuotientFamily.exists_cyclic_rank_limit (E : Type v) [DivisionRing E]
    (h : P.Growing ω) :
    ∃ r : SylvesterRank (MonoidAlgebra E G),
      (∀ m n (A : Mat (MonoidAlgebra E G) m n),
        Tendsto (fun i => regularRank (A.map (mapDomain (P.π i)))) ω (𝓝 (r.rank A))) ∧
      ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
        ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧
          ∀ m n (A : Mat (MonoidAlgebra E H) m n)
            (C : I → Type w) [∀ i, Group (C i)] [∀ i, Fintype (C i)]
            (t : ∀ i, Multiplicative ℤ →* C i),
            Tendsto (fun i => regularRank
              (A.map (mapDomain (((P.π i).comp H.subtype).prod ((t i).comp χ))))) ω
                (𝓝 (r.rank (A.map (mapDomain H.subtype)))) := by
  obtain ⟨r, hr⟩ := P.exists_rank_limit ω E
  refine ⟨r, hr, fun H hn hg => ?_⟩
  obtain ⟨χ, hc, he⟩ := P.exists_height (ω := ω) H hg (h H hn hg)
  refine ⟨χ, hc, ?_⟩
  intro m n A C _ _ t
  let f := fun i => regularRank (A.map (mapDomain ((P.π i).comp H.subtype)))
  have ht : Tendsto f ω (𝓝 (r.rank (A.map (mapDomain H.subtype)))) := by
    refine (hr m n _).congr' (Eventually.of_forall fun i => congrArg regularRank ?_)
    apply Matrix.ext
    intro j k
    simp only [Matrix.map_apply]
    induction (A j k) using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [mapDomain_add, hx, hy]
    | single g a => simp only [mapDomain_single]; rfl
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / 2 / (n + 1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [he (inverseSupport A) δ hd, Metric.tendsto_nhds.mp ht _ (half_pos hε)]
    with i hi hi'
  refine (dist_triangle _ (f i) _).trans_lt ((add_lt_add ?_ hi').trans_le (add_halves ε).le)
  · rw [Real.dist_eq]
    refine (regularRank_twist_error A _ χ (t i) hd hi).trans_lt ?_
    have hδ : δ * (n + 1 : ℝ) = ε / 2 := div_mul_cancel₀ _ (by positivity)
    linarith

end B0194
