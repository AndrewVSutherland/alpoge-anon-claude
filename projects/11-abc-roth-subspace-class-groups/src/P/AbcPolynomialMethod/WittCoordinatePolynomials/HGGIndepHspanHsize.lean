import P.AbcPolynomialMethod.WittCoordinatePolynomials.DenMemSubmoduleDep2
import P.AbcPolynomialMethod.WittCoordinatePolynomials.DenSubmoduleDep2
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PrimeCharP
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PrimeCharP2
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInr
import P.AbcPolynomialMethod.WittCoordinatePolynomials.Clear

namespace ExplicitBounds.WittVectorCharPTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem posBound (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
    [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) : SharpInequalityReduction.CharZeroIsAlgClosedCondition_16 p K n den num := by
  intro c t hn ht hden hnum hEqInProof_34
  exact ⟨depLinearMap p K n den num t, fun N A => denEqPreimage den num t N A,
    denIdentity_9 den num hn ht,
    fun τ t₀ γ A h0 hτ hA => denMemSubmoduleDep den num hn hden hnum h0 hτ hA,
    fun b A hb hA hV => denSubmoduleDep_2 den num hn ht hden hnum hEqInProof_34 hb hA hV⟩

theorem hGGIndepHspanHsize : SharpInequalityReduction.PrimeCharPCondition_47 := fun p _ K _ _ n =>
  ⟨fun α β _ _ den num => posBound p K n α β den num, primeCharP_9 p K n, primeCharP_8 p K n,
    primeCharP_2 p K n, clear p K n⟩

end ExplicitBounds.WittVectorCharPTheory
