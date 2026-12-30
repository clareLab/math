module

public import B0192.Hughes.OrbitRank
public import B0192.GraphRing.Characters

public section

namespace B0192.CrossedProduct

universe u

open MulAction

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {L N : Subgroup G} {D : DivRep (X.sub L)}

theorem isPowerIndependent_of_linnell_restriction {B : DivRep (X.sub N)}
    (hn : N ≤ L) (hb : X.IsLinnell N B) (e : B.D →+* D.D)
    (he : ∀ s : X.sub N, ∀ t : X.sub L, (s : X.R) = t → e (B.map s) = D.map t)
    {P : Subgroup L} (hp : P ≤ N.subgroupOf L) (β : P →* Multiplicative ℤ) :
    IsPowerIndependent (X.degree L) (X.unitHom D) β := by
  intro t ht hβ S c hc hz j hj
  let M := (kernelSubgroup β).map L.subtype
  have hm : M ≤ N := by
    rintro _ ⟨x, hx, rfl⟩
    exact hp (kernelSubgroup_le β hx)
  have hk : kernelSubgroup β ≤ M.subgroupOf L := fun x hx => ⟨x, hx, rfl⟩
  let r (a : ℤ) := X.degree L (t ^ a)
  have hr (a : ℤ) : r a ∈ P := by unfold r; rw [map_zpow]; exact P.zpow_mem ht _
  let g (a : ℤ) : N := ⟨r a, hp (hr a)⟩
  have hg (a b : ℤ) (hab : (g a : G) * (g b : G)⁻¹ ∈ M) : a = b := by
    obtain ⟨y, hy, heq⟩ := hab
    have hy' : y = X.degree L t ^ (a - b) := by
      rw [zpow_sub, ← map_zpow, ← map_zpow]
      exact Subtype.ext heq
    rw [hy'] at hy
    exact sub_eq_zero.mp ((zpow_mem_kernelSubgroup_iff β ht hβ _).mp hy)
  let v (a : ℤ) := X.lift L (r a)
  let d (a : ℤ) := (X.unitHom D (t ^ a * (v a)⁻¹) : D.D)
  have hd (a : ℤ) : c a * d a ∈ X.coefficientField D M := by
    refine mul_mem (X.unitClosure_le_coefficientField D M
      (unitClosure_mono _ _ hk (hc a))) (X.unitHom_mul_inv_mem D ?_)
    rw [show X.degree L (v a) = X.degree L (t ^ a) from X.degree_lift L _, mul_inv_cancel]
    exact M.one_mem
  have hh := X.sum_eq_zero_of_isLinnell hm hn hb e he S g (fun a _ b _ => hg a b)
    (fun a => c a * d a) hd (by
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hz
      change c a * (X.unitHom D (t ^ a * (v a)⁻¹) : D.D) * (X.unitHom D (v a) : D.D) = _
      rw [mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel_right]) j hj
  exact (mul_eq_zero.mp hh).resolve_right (Units.ne_zero _)

variable {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  (U : DivRep (X.treeRing T i))

theorem isPowerIndependent_vertex (v : T.V) (hi : X.IsLinnell _ (i v))
    {P : Subgroup (⊤ : Subgroup G)} (hp : P ≤ stabilizer (⊤ : Subgroup G) v)
    (β : P →* Multiplicative ℤ) :
    IsPowerIndependent (X.degree ⊤) (X.unitHom (X.treeRep T i U)) β := by
  refine X.isPowerIndependent_of_linnell_restriction le_top hi
    (U.map.comp (X.vertexMap T i v)) ?_ hp β
  intro s t h
  change U.map (X.vertexMap T i v ((i v).map s)) = U.map (X.treeRingOf T i t)
  rw [X.vertexMap_apply, h]

theorem columnRank_eq_of_vertex_twists (hi : ∀ v, X.IsHughesFree _ (i v))
    {J : Subgroup (⊤ : Subgroup G)} {ψ : J →* Multiplicative ℤ}
    {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ι → T.V} {c : κ → T.V}
    {A : Matrix ι κ U.D} {B : Matrix ι κ (CentralLaurentSeries U.D)}
    (h : ∀ a b, TwistRelation (X.degree ⊤) (X.unitHom (X.treeRep T i U)) ψ
      (r a) (c b) (A a b) (B a b)) : columnRank A = columnRank B :=
  columnRank_eq_of_stabilizer_twists h (X.degree_surjective ⊤) fun v _ hp β _ =>
    X.isPowerIndependent_vertex U v (X.isLinnell_of_isHughesFree (hi v)) hp β

end B0192.CrossedProduct
