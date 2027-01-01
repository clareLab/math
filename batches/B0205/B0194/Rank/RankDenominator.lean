module

public import B0194.Rank.FiniteImages

@[expose] public noncomputable section

namespace B0194

open Filter

universe u

variable {F G H : Type*} [Group F] [Group G] [Group H]

theorem vnRank_map_le_of_ker_eq (q : F →* G) (p : F →* H) (hq : Function.Surjective q)
    (he : q.ker = p.ker) {m n : ℕ} (A : Mat (MonoidAlgebra ℂ F) m n) :
    vnRank (A.map (MonoidAlgebra.mapDomain q)) ≤ vnRank (A.map (MonoidAlgebra.mapDomain p)) := by
  have hc : MarkedConvergence (Q := fun _ : Unit => H) q (fun _ => p) (pure ()) := by
    intro g
    apply Eventually.of_forall
    intro _
    change g ∈ p.ker ↔ g ∈ q.ker
    rw [he]
  by_contra! h
  obtain ⟨_, hx⟩ := (hc.rank_lower_bound hq A h).exists
  exact lt_irrefl _ hx

theorem vnRank_map_eq_of_ker_eq (q : F →* G) (p : F →* H) (he : q.ker = p.ker)
    {m n : ℕ} (A : Mat (MonoidAlgebra ℂ F) m n) :
    vnRank (A.map (MonoidAlgebra.mapDomain q)) = vnRank (A.map (MonoidAlgebra.mapDomain p)) := by
  have hk : q.rangeRestrict.ker = p.rangeRestrict.ker := by
    ext x
    have e : q x = 1 ↔ p x = 1 := SetLike.ext_iff.mp he x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    exact ⟨fun h => Subtype.ext (e.mp (congrArg Subtype.val h)),
      fun h => Subtype.ext (e.mpr (congrArg Subtype.val h))⟩
  rw [← vnRank_rangeRestrict q, ← vnRank_rangeRestrict p]
  exact le_antisymm (vnRank_map_le_of_ker_eq _ _ q.rangeRestrict_surjective hk A)
    (vnRank_map_le_of_ker_eq _ _ p.rangeRestrict_surjective hk.symm A)

theorem vnRank_map_injective (q : F →* G) (hq : Function.Injective q)
    {m n : ℕ} (A : Mat (MonoidAlgebra ℂ F) m n) :
    vnRank (A.map (MonoidAlgebra.mapDomain q)) = vnRank A := by
  have he : q.ker = (MonoidHom.id F).ker := by
    ext g
    exact ⟨fun hg => hq ((show q g = 1 from hg).trans q.map_one.symm),
      fun hg => by rw [MonoidHom.mem_ker, show g = 1 from hg, map_one]⟩
  exact (vnRank_map_eq_of_ker_eq _ _ he A).trans (congrArg vnRank (mapDomain_id_matrix A))

def CommonMultiple (G : Type*) [Group G] (d : ℕ) : Prop :=
  0 < d ∧ ∀ H : Subgroup G, Finite H → Nat.card H ∣ d

def RankDenominator (G : Type*) [Group G] (d : ℕ) : Prop :=
  ∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n), ∃ z : ℤ, (d : ℝ) * vnRank A = z

variable {d : ℕ}

theorem CommonMultiple.comap (hd : CommonMultiple G d) (f : H →* G)
    (hf : Function.Injective f) : CommonMultiple H d := by
  refine ⟨hd.1, fun K hK => ?_⟩
  rw [← Subgroup.card_map_of_injective (K := K) hf]
  exact hd.2 _ ((Set.toFinite (K : Set H)).image f).to_subtype

theorem CommonMultiple.exists_lcm (hd : CommonMultiple G d) :
    ∃ c, IsLcmFiniteSubgroupOrders G c ∧ c ∣ d := by
  classical
  have ex : ∃ c, CommonMultiple G c := ⟨d, hd⟩
  let c := Nat.find ex
  have hc : CommonMultiple G c := Nat.find_spec ex
  have hl (e : ℕ) (he : ∀ H : Subgroup G, Finite H → Nat.card H ∣ e) : c ∣ e := by
    have hg : CommonMultiple G (Nat.gcd c e) :=
      ⟨Nat.gcd_pos_of_pos_left e hc.1, fun H hH => Nat.dvd_gcd (hc.2 H hH) (he H hH)⟩
    have eq : c = Nat.gcd c e :=
      le_antisymm (Nat.find_min' ex hg) (Nat.le_of_dvd hc.1 (Nat.gcd_dvd_left _ _))
    exact eq.dvd.trans (Nat.gcd_dvd_right c e)
  exact ⟨c, ⟨hc.1, hc.2, hl⟩, hl d hd.2⟩

theorem RankDenominator.of_dvd {c : ℕ} (h : RankDenominator G c) (he : c ∣ d) :
    RankDenominator G d := by
  obtain ⟨a, rfl⟩ := he
  intro m n A
  obtain ⟨z, hz⟩ := h m n A
  refine ⟨z * a, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← hz]
  ring

theorem rankDenominator_isoClosed (d : ℕ) :
    IsoClosed.{u} (fun G _ => RankDenominator G d) := by
  intro G H _ _ e h m n A
  rw [← vnRank_map_injective e.symm.toMonoidHom e.symm.injective A]
  exact h _ _ _

theorem rankDenominator_unionClosed (d : ℕ) :
    UnionClosed.{u} (fun G _ => RankDenominator G d) := by
  intro G _ S hs hc hp m n A
  obtain ⟨H, hH, B, rfl⟩ := exists_subgroup_matrix (fun H => RankDenominator H d)
    (local_of_union S hs hc hp) A
  rw [vnRank_map_subtype]
  exact hH _ _ _

theorem rankDenominator_finite [Finite G] (hd : CommonMultiple G d) : RankDenominator G d := by
  let := Fintype.ofFinite G
  have h := hd.2 ⊤ inferInstance
  rw [Subgroup.card_top, Nat.card_eq_fintype_card] at h
  refine RankDenominator.of_dvd ?_ h
  intro m n A
  refine ⟨(regularMatrix A).rank, ?_⟩
  classical
  rw [Int.cast_natCast, vnRank]
  exact card_mul_sum_norm_sq A

end B0194
