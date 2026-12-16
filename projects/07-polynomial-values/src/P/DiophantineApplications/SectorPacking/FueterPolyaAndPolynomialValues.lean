import P.DiophantineApplications.BinaryPolynomialValues.SzpiroCount
import P.DiophantineApplications.SectorPacking.Range

namespace Arithmetic.Deduction.BinaryValues

theorem notOntoNat : NotOntoNat := (szpiroCount arithmeticEqMvPolynomial rangeInProof_3).1

theorem fewIfBelow : FewIfBelow := (szpiroCount arithmeticEqMvPolynomial rangeInProof_3).2.1

theorem pairingUnique : PairingUnique := (szpiroCount arithmeticEqMvPolynomial rangeInProof_3).2.2.1

theorem noIntPairing : NoIntPairing := (szpiroCount arithmeticEqMvPolynomial rangeInProof_3).2.2.2

end Arithmetic.Deduction.BinaryValues
