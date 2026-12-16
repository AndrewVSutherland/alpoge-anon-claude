import P.TranscendenceValuations.TaylorEmbeddings.ArtinLSeries
import P.TranscendenceValuations.TaylorEmbeddings.MulLePow
set_option autoImplicit false

namespace UniformBounds.OneLeOfLtExistsFinTheory

theorem ptsLeDetIdentity : UniformBounds.SubmoduleTrdegCondition := fun _ _ _ _ _ _ U d h hd => ⟨finrankLePow_3 U d h hd, fun _ => (finrankLePow_3 U d h hd).elim fun _ w => mulLePow_47 w⟩

end UniformBounds.OneLeOfLtExistsFinTheory
