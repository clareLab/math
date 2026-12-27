module

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce

@[expose] public section

namespace B0151

open Nat.Partrec

theorem manyOneReducible_halting {α : Type} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    ManyOneReducible p (fun c : Code => (Code.eval c 0).Dom) := by
  classical
  let F : ℕ →. ℕ := fun n => (Part.ofOption (Encodable.decode (α := α) n.unpair.1)).bind
    fun a => (Part.assert (p a) fun _ => Part.some ()).map fun _ => 0
  have hF : Partrec F := by
    have h1 : Computable fun n : ℕ => Encodable.decode (α := α) n.unpair.1 :=
      Computable.decode.comp (Computable.fst.comp Computable.unpair)
    refine Partrec.bind (Computable.ofOption h1) ?_
    exact ((hp.comp Computable.snd).map ((Computable.const 0).comp Computable.snd).to₂).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hF)
  refine ⟨fun a => Code.curry c (Encodable.encode a), ?_, fun a => ?_⟩
  · exact Code.primrec₂_curry.to_comp.comp (Computable.const c) Computable.encode
  · simp only [Code.eval_curry, hc, F, Nat.unpair_pair, Encodable.encodek, Part.coe_some,
      Part.bind_some, Part.map_Dom]
    simp [Part.dom_iff_mem, Part.mem_assert_iff]

theorem not_computablePred_of_manyOneReducible_halting {α : Type} [Primcodable α] {p : α → Prop}
    (h : ManyOneReducible (fun c : Code => (Code.eval c 0).Dom) p) : ¬ ComputablePred p :=
  fun hp => ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible h hp)

end B0151
