module

public import B0192.Tree.TranslatedRelations

public section

namespace B0192

universe u

theorem translatedRelatorSubgroups : TranslatedRelatorSubgroups.{u} := by
  intro G _ S r hg hn hr hf
  exact normalClosure_translated_relations hg r S hn hr hf


end B0192
