module

public import B0198.RamifiedCharacters.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

public section

namespace B0198.RamifiedCharacters

variable {n : ℕ} [NeZero n]

def binaryValue (x : ZMod n) : Binary := if x = 0 then 0 else 1

theorem val_double (x : ZMod n) (hx : (2 : ℕ) • x = 0) (hn : x ≠ 0) :
    2 * x.val = n := by
  have hlt := x.val_lt
  have hne : x.val ≠ 0 := by
    intro e
    apply hn
    rw [← ZMod.natCast_zmod_val x, e, Nat.cast_zero]
  have dvd : n ∣ 2 * x.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
    exact hx
  obtain ⟨k, hk⟩ := dvd
  rcases k with _ | _ | k
  · rw [Nat.mul_zero] at hk
    omega
  · simpa using hk
  · rw [Nat.mul_succ, Nat.mul_succ] at hk
    omega

theorem binaryValue_injective (x y : ZMod n) (hx : (2 : ℕ) • x = 0)
    (hy : (2 : ℕ) • y = 0) (e : binaryValue x = binaryValue y) : x = y := by
  by_cases a : x = 0
  · by_cases b : y = 0
    · exact a.trans b.symm
    · simp [binaryValue, a, b] at e
  by_cases b : y = 0
  · simp [binaryValue, a, b] at e
  have h := val_double x hx a
  have k := val_double y hy b
  have he : x.val = y.val := by omega
  rw [← ZMod.natCast_zmod_val x, he, ZMod.natCast_zmod_val]

theorem binaryValue_add (x y : ZMod n) (hx : (2 : ℕ) • x = 0)
    (hy : (2 : ℕ) • y = 0) : binaryValue (x + y) = binaryValue x + binaryValue y := by
  by_cases a : x = 0
  · simp [a, binaryValue]
  by_cases b : y = 0
  · simp [b, binaryValue]
  have he := binaryValue_injective x y hx hy (by simp [binaryValue, a, b])
  subst y
  rw [two_smul] at hx
  rw [hx]
  simp only [binaryValue, a, ↓reduceIte]
  decide

theorem character_bound : Statements.CharacterBound := by
  classical
  intro G B _ _ _ j _ _ _ _ _ ρ T K S hk hs H hf
  let A := binaryCocycles ρ T
  have kill (z : A) (g : G) (i : B) : (2 : ℕ) • z.val g i = 0 :=
    congrFun (z.property.2.2.1 g) i
  let res (z : A) (i : B) : H :=
    ⟨fun k => binaryValue (z.val k i),
      (show Continuous (binaryValue (n := 2 ^ j)) from continuous_of_discreteTopology).comp
        ((continuous_apply i).comp (z.property.1.comp continuous_subtype_val)),
      by
        intro k l
        change binaryValue (z.val (k.val * l.val) i) = _
        rw [z.property.2.1, hk, Pi.add_apply]
        exact binaryValue_add _ _ (kill z k i) (kill z l i),
      by
        intro k h
        dsimp only
        rw [z.property.2.2.2 k h]
        simp [binaryValue]⟩
  let f : A → B → (S → Binary) × H :=
    fun z i => (fun r => binaryValue (z.val r i), res z i)
  have inj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext g
    obtain ⟨r, hr, k, rfl⟩ := hs g
    have eq1 : x.val r = y.val r := by
      funext i
      exact binaryValue_injective _ _ (kill x r i) (kill y r i)
        (congrFun (congrArg Prod.fst (congrFun he i)) ⟨r, hr⟩)
    have eq2 : x.val k = y.val k := by
      funext i
      exact binaryValue_injective _ _ (kill x k i) (kill y k i)
        (congrFun (congrArg (fun p : (S → Binary) × H => p.2.val) (congrFun he i)) k)
    rw [x.property.2.1, y.property.2.1, eq1, eq2]
  refine ⟨Finite.of_injective f inj, ?_⟩
  have hb : Nat.card Binary = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  simpa [Nat.card_prod, Nat.card_fun, hb] using Nat.card_le_card_of_injective f inj

end B0198.RamifiedCharacters
