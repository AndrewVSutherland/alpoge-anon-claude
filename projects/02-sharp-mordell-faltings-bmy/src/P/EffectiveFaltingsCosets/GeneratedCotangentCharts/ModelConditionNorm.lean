module
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

namespace Arithmetic.V.EffectiveForm.SizeCalculus
variable {G : ℕ → ℕ}

namespace ModelCondition
variable (h : ModelCondition G)
include h

theorem algOfSizeNatAbs : SizeCalculus.AlgOfSizeNatAbsCondition G := h.1

theorem mvPolynomialDistinct : SizeCalculus.AlgOfSizeQuotOfSizeCondition G := h.2.1

theorem dependent : SizeCalculus.InrInlCarrier G := h.2.2.1

theorem tendstoBound : SizeCalculus.DerivationFamCondition G := h.2.2.2.2.2.2.2.1

theorem norm : SizeCalculus.MvPolynomialAlgOfSizeCondition G := h.2.2.2.2.2.2.2.2.1

theorem t2SpaceEqSource : SizeCalculus.CharZeroMvPolynomialCondition_2 G := h.2.2.2.2.2.2.2.2.2.1

theorem valuationLeMul : SizeCalculus.Integral G := h.2.2.2.2.2.2.2.2.2.2.1

end ModelCondition

namespace AlgOfSizeNatAbsCondition
variable (h : SizeCalculus.AlgOfSizeNatAbsCondition G) {E : FieldCharZeroCharZeroQuotData} {g : ℕ} {a : E.K}
include h

theorem fderivIdentity (ha : AlgOfSize g E.y a) : AlgOfSize (G g) E.y a⁻¹ :=
  (h E g a a ha ha).2.2.2.1

theorem natAbsMvPolynomial (ha : AlgOfSize g E.y a) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    AlgOfSize (G g) E.y (m : E.K) :=
  (h E g a a ha ha).2.2.2.2.2 m hm

end AlgOfSizeNatAbsCondition

end Arithmetic.V.EffectiveForm.SizeCalculus
