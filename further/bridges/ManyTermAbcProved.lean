import Statements.ManyTermAbc
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.CCComputable

namespace ManyTermAbcProof

theorem infiniteNorm_agree : @ManyTermAbc.infiniteNorm = @Arithmetic.Roth.Subspace.infiniteNorm := rfl
theorem finiteNorm_agree : @ManyTermAbc.finiteNorm = @Arithmetic.Roth.Subspace.finiteNorm := rfl
theorem relativeLogHeight_agree :
    @ManyTermAbc.relativeLogHeight = @Arithmetic.Roth.Subspace.relativeLogHeight := rfl
theorem affineHeight_agree : @ManyTermAbc.affineHeight = @Arithmetic.Roth.Subspace.affineHeight := rfl
theorem logRadical_agree : @ManyTermAbc.logRadical = @Arithmetic.Roth.Subspace.logRadical := rfl
theorem noVanishingSubsum_agree :
    @ManyTermAbc.NoVanishingSubsum = @Arithmetic.Roth.Subspace.NoVanishingSubsum := rfl
theorem manyTermAbcBound_agree :
    @ManyTermAbc.ManyTermAbcBound = @Arithmetic.Roth.Subspace.ManyTermAbcBound := rfl
theorem manyTermAbcWith_agree : @ManyTermAbc.ManyTermAbcWith = @Arithmetic.Roth.Subspace.ManyTermAbcWith := rfl
theorem manyTermAbcComputable_agree :
    ManyTermAbc.ManyTermAbcComputable = Arithmetic.Roth.Subspace.ManyTermAbcComputable := rfl

theorem theoremProved : ManyTermAbc.Statement :=
  manyTermAbcComputable_agree.mpr ExplicitBounds.SubspaceTheorem.manyTermAbc_computable

end ManyTermAbcProof
