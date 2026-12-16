module
public import P.VojtaSharpForm.JacobianHeightDescent.ArithmeticCondition
import P.VojtaSharpForm.GermDepthBounds.HliftLog
import P.VojtaSharpForm.GermDepthBounds.HfindHbasis
import P.VojtaSharpForm.GermDepthBounds.HbasisUnfold
import P.VojtaSharpForm.GermDepthBounds.GermCondition3

namespace Arithmetic.V.SharpForm

public theorem hfindHbasisHbasisUnfold : ArithmeticCondition_128 := fun hC hB hR hL hD hI logHeightInProof_20 hW =>
  germCondition_3 (hliftLog hC hR hL hD logHeightInProof_20) (hfindHbasis hC hB hR hL hD hI hW)
    (hbasisUnfold hC hB hR hL hD hW)

end Arithmetic.V.SharpForm
