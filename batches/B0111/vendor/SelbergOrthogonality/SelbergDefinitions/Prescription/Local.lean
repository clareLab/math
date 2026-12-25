module

public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section
namespace Selberg

def constructionVarpi : ℝ := 1 / 1000

def constructionEps (d : ℕ) : ℝ := tau d / 100

end Selberg
