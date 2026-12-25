module

public import SelbergDefinitions.Prescription.Local
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section

namespace Selberg

def constructionEll (d : ℕ) : ℝ := d * (1 / 2 - constructionVarpi)

end Selberg
