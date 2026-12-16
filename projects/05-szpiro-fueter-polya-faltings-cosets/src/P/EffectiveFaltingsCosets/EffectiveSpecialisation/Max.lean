module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Specialise
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

namespace Corollaries.GeneratedCotangent.EffectiveFormImpl

def maxInProof_54 (m m' : ℕ) : ℕ := max m ((m' + 1) ^ (m' + 1))

def maxInProof_17 (w : ℕ → ℕ) (m : ℕ) : ℕ := maxInProof_54 m (w m)

end Corollaries.GeneratedCotangent.EffectiveFormImpl
