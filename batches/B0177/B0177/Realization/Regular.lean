module

public import B0177.Realization.OneInverse
public import B0177.Realization.Ultraproduct
public import B0177.Rank.NullQuotient
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public noncomputable section

namespace B0177

open Matrix Filter

universe u

structure RankedAlgebra (K : Type u) [Field K] where
  carrier : Type u
  [ring : Ring carrier]
  [algebra : Algebra K carrier]
  rank : SylvesterRank carrier

attribute [instance] RankedAlgebra.ring RankedAlgebra.algebra

namespace RankedAlgebra

variable {K : Type u} [Field K]

theorem inducedBy_comp {R S T : Type u} [Ring R] [Ring S] [Ring T] {r : SylvesterRank R}
    {s : SylvesterRank S} {t : SylvesterRank T} {f : R →+* S} {g : S →+* T}
    (hf : r.InducedBy f s) (hg : s.InducedBy g t) : r.InducedBy (g.comp f) t := by
  intro m n X
  rw [← hf X, ← hg (X.map f), Matrix.map_map]
  rfl

theorem exists_step (R : RankedAlgebra K) (x : R.carrier) :
    ∃ (S : RankedAlgebra K) (φ : R.carrier →ₐ[K] S.carrier),
      R.rank.InducedBy φ.toRingHom S.rank ∧ ∃ b, φ x * b * φ x = φ x := by
  obtain ⟨B, _, _, s, φ, hφ, b, hb⟩ := exists_extension_inner_inverse (K := K) R.rank x
  exact ⟨⟨B, s⟩, φ, hφ, b, hb⟩

theorem exists_list (R : RankedAlgebra K) (l : List R.carrier) :
    ∃ (S : RankedAlgebra K) (φ : R.carrier →ₐ[K] S.carrier),
      R.rank.InducedBy φ.toRingHom S.rank ∧ ∀ a ∈ l, ∃ b, φ a * b * φ a = φ a := by
  induction l with
  | nil => exact ⟨R, AlgHom.id K _, fun X => by rw [AlgHom.toRingHom_eq_coe]; rfl,
      fun a h => absurd h List.not_mem_nil⟩
  | cons a l ih =>
    obtain ⟨S, φ, hφ, hl⟩ := ih
    obtain ⟨S', ψ, hψ, b, hb⟩ := exists_step S (φ a)
    refine ⟨S', ψ.comp φ, inducedBy_comp hφ hψ, fun a' ha' => ?_⟩
    rcases List.mem_cons.1 ha' with rfl | h
    · exact ⟨b, hb⟩
    · obtain ⟨b', hb'⟩ := hl a' h
      exact ⟨ψ b', by
        show ψ (φ a') * ψ b' * ψ (φ a') = ψ (φ a')
        rw [← map_mul, ← map_mul, hb']⟩

theorem exists_all (R : RankedAlgebra K) :
    ∃ (S : RankedAlgebra K) (φ : R.carrier →ₐ[K] S.carrier),
      R.rank.InducedBy φ.toRingHom S.rank ∧ S.rank.IsFaithful ∧
        ∀ a, ∃ b, φ a * b * φ a = φ a := by
  choose E φ hφ hinv using fun F : Finset R.carrier => exists_list R F.toList
  let 𝒰 : Ultrafilter (Finset R.carrier) := Ultrafilter.of atTop
  let P := ∀ F : Finset R.carrier, (E F).carrier
  let sP : SylvesterRank P := ultraRank 𝒰 (fun F => (E F).rank)
  let Φ : R.carrier →ₐ[K] P := AlgHom.pi φ
  have hΦ : R.rank.InducedBy Φ.toRingHom sP := by
    intro m n X
    refine ultraRank_rank_eq_of_eventually 𝒰 _ _ (Filter.Eventually.of_forall fun F => ?_)
    rw [Matrix.map_map]
    exact hφ F X
  have hmem : ∀ a : R.carrier, {F : Finset R.carrier | a ∈ F} ∈ (𝒰 : Filter _) := by
    intro a
    refine Ultrafilter.of_le (atTop : Filter (Finset R.carrier)) ?_
    exact Filter.mem_atTop_sets.2 ⟨{a}, fun F hF => hF (Finset.mem_singleton_self a)⟩
  have hb : ∀ a : R.carrier, ∃ b : P, sP.rankOf (Φ a * b * Φ a - Φ a) = 0 := by
    intro a
    classical
    let b : P := fun F => if h : a ∈ F then Classical.choose (hinv F a (Finset.mem_toList.2 h))
      else 0
    refine ⟨b, ?_⟩
    refine ultraRank_rank_eq_of_eventually 𝒰 _ _ (Filter.mem_of_superset (hmem a) fun F hF => ?_)
    have hF : a ∈ F := hF
    have h := Classical.choose_spec (hinv F a (Finset.mem_toList.2 hF))
    have hbF : b F = Classical.choose (hinv F a (Finset.mem_toList.2 hF)) := by
      simp only [b, hF, ↓reduceDIte]
    have e : (Matrix.of fun _ _ => Φ a * b * Φ a - Φ a : RM P 1 1).map (Pi.evalRingHom _ F) =
        0 := by
      ext i j
      show φ F a * b F * φ F a - φ F a = 0
      rw [hbF]
      exact sub_eq_zero.2 h
    show (E F).rank.rank ((Matrix.of fun _ _ => Φ a * b * Φ a - Φ a : RM P 1 1).map
      (Pi.evalRingHom _ F)) = 0
    rw [e, (E F).rank.rank_zero]
  refine ⟨⟨NullQuotient sP, nullRank sP⟩, (RingCon.mkₐ K (nullCon sP)).comp Φ,
    inducedBy_comp hΦ (nullRank_inducedBy sP), nullRank_isFaithful sP, fun a => ?_⟩
  obtain ⟨b, hb⟩ := hb a
  exact ⟨(nullCon sP).mk' b, mk_inner_inverse sP hb⟩

def next (R : RankedAlgebra K) : RankedAlgebra K := Classical.choose (exists_all R)

def nextHom (R : RankedAlgebra K) : R.carrier →ₐ[K] (next R).carrier :=
  Classical.choose (Classical.choose_spec (exists_all R))

theorem nextHom_spec (R : RankedAlgebra K) :
    R.rank.InducedBy (nextHom R).toRingHom (next R).rank ∧ (next R).rank.IsFaithful ∧
      ∀ a, ∃ b, nextHom R a * b * nextHom R a = nextHom R a :=
  Classical.choose_spec (Classical.choose_spec (exists_all R))

def tower (R : RankedAlgebra K) : ℕ → RankedAlgebra K
  | 0 => R
  | n + 1 => next (tower R n)

def towerHom (R : RankedAlgebra K) (n : ℕ) :
    (tower R n).carrier →ₐ[K] (tower R (n + 1)).carrier :=
  nextHom (tower R n)

def towerBase (R : RankedAlgebra K) : ∀ n, R.carrier →ₐ[K] (tower R n).carrier
  | 0 => AlgHom.id K _
  | n + 1 => (towerHom R n).comp (towerBase R n)

theorem towerBase_inducedBy (R : RankedAlgebra K) (n : ℕ) :
    R.rank.InducedBy (towerBase R n).toRingHom (tower R n).rank := by
  induction n with
  | zero => exact fun X => by rw [AlgHom.toRingHom_eq_coe]; rfl
  | succ n ih => exact inducedBy_comp ih (nextHom_spec (tower R n)).1

def compatible (R : RankedAlgebra K) : Subalgebra K (∀ n, (tower R n).carrier) where
  carrier := {x | ∃ N, ∀ n, N ≤ n → x (n + 1) = towerHom R n (x n)}
  mul_mem' := by
    rintro x y ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun n hn => by
      show x (n + 1) * y (n + 1) = towerHom R n (x n * y n)
      rw [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn), map_mul]⟩
  add_mem' := by
    rintro x y ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun n hn => by
      show x (n + 1) + y (n + 1) = towerHom R n (x n + y n)
      rw [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn), map_add]⟩
  algebraMap_mem' c := ⟨0, fun n _ => by
    show algebraMap K (tower R (n + 1)).carrier c = towerHom R n (algebraMap K _ c)
    rw [AlgHom.commutes]⟩

def limitRank (R : RankedAlgebra K) : SylvesterRank (compatible R) :=
  (ultraRank (Ultrafilter.of (atTop : Filter ℕ)) (fun n => (tower R n).rank)).comap
    (compatible R).val.toRingHom

def limitHom (R : RankedAlgebra K) : R.carrier →ₐ[K] compatible R :=
  (AlgHom.pi (towerBase R)).codRestrict (compatible R) fun _ => ⟨0, fun _ _ => rfl⟩

theorem limitHom_inducedBy (R : RankedAlgebra K) :
    R.rank.InducedBy (limitHom R).toRingHom (limitRank R) := by
  intro m n X
  refine ultraRank_rank_eq_of_eventually _ _ _ (Filter.Eventually.of_forall fun k => ?_)
  rw [Matrix.map_map, Matrix.map_map]
  exact towerBase_inducedBy R k X

theorem limit_inner_inverse (R : RankedAlgebra K) (x : compatible R) :
    ∃ y : compatible R, (limitRank R).rankOf (x * y * x - x) = 0 := by
  obtain ⟨N, hN⟩ := x.2
  obtain ⟨b', hb'⟩ := (nextHom_spec (tower R N)).2.2 (x.1 N)
  let y : ∀ n, (tower R n).carrier := fun n => Nat.rec (motive := fun n => (tower R n).carrier)
    0 (fun k yk => if h : k = N then cast (congrArg (fun j => (tower R (j + 1)).carrier) h.symm) b'
      else towerHom R k yk) n
  have hyN : y (N + 1) = b' := by
    show (if h : N = N then cast (congrArg (fun j => (tower R (j + 1)).carrier) h.symm) b'
      else towerHom R N (y N)) = b'
    simp only [↓reduceDIte]
    rfl
  have hy : ∀ k, N + 1 ≤ k → y (k + 1) = towerHom R k (y k) := by
    intro k hk
    show (if h : k = N then cast (congrArg (fun j => (tower R (j + 1)).carrier) h.symm) b'
      else towerHom R k (y k)) = towerHom R k (y k)
    have hkN : ¬ k = N := by omega
    simp only [hkN, ↓reduceDIte]
  have hxy : ∀ j, x.1 (N + 1 + j) * y (N + 1 + j) * x.1 (N + 1 + j) = x.1 (N + 1 + j) := by
    intro j
    induction j with
    | zero =>
      rw [Nat.add_zero, hyN, hN N le_rfl]
      exact hb'
    | succ j ih =>
      rw [show N + 1 + (j + 1) = (N + 1 + j) + 1 by omega, hy _ (by omega),
        hN _ (by omega), ← map_mul, ← map_mul, ih]
  have hyC : y ∈ compatible R := ⟨N + 1, hy⟩
  refine ⟨⟨y, hyC⟩, ?_⟩
  refine ultraRank_rank_eq_of_eventually _ _ _ ?_
  refine Filter.mem_of_superset (Ultrafilter.of_le (atTop : Filter ℕ)
    (Filter.mem_atTop (N + 1))) fun k hk => ?_
  have hk : N + 1 ≤ k := hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e : ((Matrix.of fun _ _ => x * ⟨y, hyC⟩ * x - x : RM (compatible R) 1 1).map
      (compatible R).val.toRingHom).map (Pi.evalRingHom _ (N + 1 + j)) = 0 := by
    ext a b
    show x.1 (N + 1 + j) * y (N + 1 + j) * x.1 (N + 1 + j) - x.1 (N + 1 + j) = 0
    rw [hxy j, sub_self]
  show (tower R (N + 1 + j)).rank.rank (((Matrix.of fun _ _ => x * ⟨y, hyC⟩ * x - x :
    RM (compatible R) 1 1).map (compatible R).val.toRingHom).map
      (Pi.evalRingHom _ (N + 1 + j))) = 0
  rw [e, (tower R (N + 1 + j)).rank.rank_zero]

end RankedAlgebra
open RankedAlgebra

theorem exists_regular_realization_algebra (K : Type u) [Field K] (A : Type u) [Ring A]
    [Algebra K A] (r : SylvesterRank A) :
    ∃ (U : Type u) (_ : Ring U) (_ : Algebra K U) (s : SylvesterRank U) (f : A →ₐ[K] U),
      IsVonNeumannRegular U ∧ s.IsFaithful ∧ r.InducedBy f.toRingHom s := by
  let R : RankedAlgebra K := ⟨A, r⟩
  refine ⟨NullQuotient (limitRank R), inferInstance, inferInstance, nullRank (limitRank R),
    (RingCon.mkₐ K (nullCon (limitRank R))).comp (limitHom R), ?_, nullRank_isFaithful _,
    inducedBy_comp (limitHom_inducedBy R) (nullRank_inducedBy _)⟩
  intro q
  obtain ⟨x, rfl⟩ := RingCon.mkₐ_surjective (α := K) (nullCon (limitRank R)) q
  obtain ⟨y, hy⟩ := limit_inner_inverse R x
  exact ⟨(nullCon (limitRank R)).mk' y, mk_inner_inverse _ hy⟩

end B0177
