import P.BombieriLangHeights.ExplicitHeights.ComputableLiftArithmeticCondition
import P.EffectiveVojtaInequality.TangentFormHeights.EffectiveFormSubalgebra

namespace Arithmetic.ExplicitHeights

open TangentFormHeights.ComputableValuationIdentityCondition

theorem computableInProof_60 : Computable ackValuationIdentity :=
  (computable₂_ack.comp (Computable.const 12)
    (computableGt_6 Computable.id (Computable.const 5))).of_eq fun _ => rfl

theorem computableGtAdd_23 : Computable₂ fun g d : ℕ => ackValuationIdentity (g + d) :=
  (computableInProof_60.comp
    (Primrec.nat_add.to_comp : Computable₂ fun a b : ℕ => a + b)).of_eq fun _ => rfl

theorem computableInProof_31 : Computable valuationIdentityLift :=
  (computableGt_5 Computable.id (computableValuationIdentity computableInProof_60)).of_eq fun _ => rfl

theorem computableLiftArithmetic : Computable₂ liftArithmetic :=
  (computableGt_5 Computable.fst
    ((computableLift computableInProof_60 computableGtAdd_23).comp
      Computable.fst Computable.snd)).of_eq fun _ => rfl

end Arithmetic.ExplicitHeights
