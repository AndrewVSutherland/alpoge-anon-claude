import Statements.EllipticTorsionPolynomialBound
import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveLine

namespace EllipticTorsionPolynomialBoundProof

theorem const_agree : @EllipticTorsionPolynomialBound.const = @ProjectiveLineBounds.const := rfl

theorem EllipticTorsionPolyBound_agree :
    EllipticTorsionPolynomialBound.EllipticTorsionPolyBound = ProjectiveLineBounds.EllipticTorsionPolyBound := by
  unfold EllipticTorsionPolynomialBound.EllipticTorsionPolyBound ProjectiveLineBounds.EllipticTorsionPolyBound
  rw [const_agree]

theorem theoremProved : EllipticTorsionPolynomialBound.Statement :=
  EllipticTorsionPolyBound_agree.mpr ProjectiveLineBounds.ellipticTorsionPolyBound

end EllipticTorsionPolynomialBoundProof
