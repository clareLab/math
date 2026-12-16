import B0002.Pigeonhole.Cook
import B0002.Pigeonhole.Unsat
import B0002.Resolution.Dag
import B0002.Resolution.Extension
import B0002.Statements.Cook
import B0002.Statements.Resolution

namespace B0002

theorem R0008 : Statements.CookPHP :=
  B0002.cookPHP

#print axioms R0008

theorem DagSound_holds : Statements.DagSound :=
  B0002.dagSound

#print axioms DagSound_holds

theorem PhpUnsat_holds : Statements.PhpUnsat :=
  B0002.phpUnsat

#print axioms PhpUnsat_holds

theorem ExtendAllEquisat_holds : Statements.ExtendAllEquisat :=
  B0002.extendAllEquisat

#print axioms ExtendAllEquisat_holds

theorem ExtendAllRefutes_holds : Statements.ExtendAllRefutes :=
  B0002.extendAllRefutes

#print axioms ExtendAllRefutes_holds

theorem ExtendEquisat_holds : Statements.ExtendEquisat :=
  B0002.extendEquisat

#print axioms ExtendEquisat_holds

theorem ResolutionSound_holds : Statements.ResolutionSound :=
  B0002.resolutionSound

#print axioms ResolutionSound_holds

theorem ExtendRefutes_holds : Statements.ExtendRefutes :=
  B0002.extendRefutes

#print axioms ExtendRefutes_holds

end B0002
