module
public import P.EffectiveHeightBounds.KappaConstants.SqrtDiscr
public import P.EffectiveHeightBounds.KappaConstants.Ideal
public import P.EffectiveHeightBounds.KappaConstants.HsmulHbasic

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace

def kappa28 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa23 kappa25 kappa26 kappa27

def ComputableCondition_39 : Prop :=
  Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => kappa28 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

end Arithmetic.Roth.Subspace
