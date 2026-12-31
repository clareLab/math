module

public import B0198.RamifiedCharacters.Arithmetic.PermutationSeparation

public section

namespace B0198.RamifiedCharacters

theorem schreier_bound : Statements.SchreierBound := by
  classical
  intro G Q _ _ _ _ _ _ _ _ _ π T hp sur con ht hf H
  obtain ⟨D, hd, sep⟩ := permutation_separation G T hf
  choose r hr using sur
  let t (g : G) (i : Q) : π.ker :=
    ⟨(r (π g * i))⁻¹ * g * r i, by simp [MonoidHom.mem_ker, hr, mul_assoc]⟩
  have product (g h : G) (i : Q) : t (g * h) i = t g (π h * i) * t h i := by
    apply Subtype.ext
    simp [t, mul_assoc]
  let A := (Q → Binary) × H
  let c (a : A) (g : G) (i : Q) :=
    a.2.val (t g i) + (a.1 (π g * i) - a.1 i)
  have hc (a : A) : Continuous (c a) := by
    refine continuous_pi fun i => ?_
    have hi : Continuous (fun g => π g * i) :=
      (show Continuous (fun q : Q => q * i) from continuous_of_discreteTopology).comp con
    have hr' : Continuous r := continuous_of_discreteTopology
    have hi' : Continuous (fun g => t g i) :=
      (((hr'.comp hi).inv.mul continuous_id).mul continuous_const).subtype_mk _
    have ha : Continuous a.1 := continuous_of_discreteTopology
    exact (a.2.property.1.comp hi').add ((ha.comp hi).sub continuous_const)
  have cross (a : A) (g h : G) (i : Q) : c a (g * h) i = c a g (π h * i) + c a h i := by
    unfold c
    rw [product, a.2.property.2.1, map_mul, mul_assoc]
    abel
  have zero (a : A) (g : G) (hg : g ∈ T) : c a g = 0 := by
    have e : π g = 1 := ht hg
    funext i
    have mem : (t g i).val ∈ conjugates T :=
      ⟨(r i)⁻¹, g, hg, by simp [t, e]⟩
    simp [c, a.2.property.2.2 _ mem, e]
  let code (a : A) : Binary × (D → Q → Binary) := (a.1 1, fun g => c a g)
  have inj : Function.Injective code := by
    intro a b eq
    have d : c a - c b = 0 := by
      refine sep Q π hp (fun i => ⟨r i, hr i⟩) _ ((hc a).sub (hc b)) ?_ ?_ ?_
      · intro g h i
        simp only [Pi.sub_apply, cross]
        abel
      · intro g hg
        simp [zero a g hg, zero b g hg]
      · intro g hg
        exact sub_eq_zero.mpr (congrFun (congrArg Prod.snd eq) ⟨g, hg⟩)
    have h := sub_eq_zero.mp d
    have same : a.2 = b.2 := by
      apply Subtype.ext
      funext k
      let g := r 1 * k.val * (r 1)⁻¹
      have eg : π g = 1 := by simp [g, hr, show π k.val = 1 from k.property]
      have et : t g 1 = k := by
        apply Subtype.ext
        simp [t, g, hr, show π k.val = 1 from k.property, mul_assoc]
      simpa [c, eg, et] using congrFun (congrFun h g) 1
    refine Prod.ext ?_ same
    funext i
    have e1 : a.1 1 = b.1 1 := congrArg Prod.fst eq
    simpa [c, hr, same, e1] using congrFun (congrFun h (r i)) 1
  have hc' : Finite A := Finite.of_injective code inj
  have fin : Finite H := Finite.of_injective (fun z : H => ((0, z) : A))
    (fun _ _ h => congrArg Prod.snd h)
  refine ⟨fin, ?_⟩
  have card : Nat.card Binary = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have dom : Nat.card D = D.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have le := Nat.card_le_card_of_injective code inj
  dsimp only [A] at le
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun,
    card, dom, ← pow_mul, Nat.mul_comm (Nat.card Q), pow_mul] at le
  exact le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _))

end B0198.RamifiedCharacters
