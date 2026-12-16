import Statements.ZilberPinkConjectureDefinitions
import P.ZilberPink.Assembly.ZilberPink
import P.ZilberPink.Assembly.EffectiveBounds

theorem ZilberPinkConjectureProofC.theoremProved : ZilberPinkConjecture.Statement :=
  AtypFiniteAtypicalTheory.iff.mpr ⟨Unconditional.PureShimura.zilberPink, Unconditional.MixedShimura.zilberPink, Unconditional.PureShimuraBoundsProof.effectiveBound, Unconditional.MixedShimuraBounds.J.effectiveBound⟩
