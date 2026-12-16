module
public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds WeierstrassCurve

private lemma powIdentity_203 (A B : ℤ) : (shortWeierstrass A B).Δ = -16 * (negCubicDiscr A B : ℚ) := by
  simp only [shortWeierstrass, negCubicDiscr, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  push_cast
  ring

private lemma conductorIdentity (hinv : VariableChangeWeierstrassCurve)
    {E E' : WeierstrassCurve ℚ} (h : overField E = overField E') :
    conductor E = conductor E' := by
  obtain ⟨C, hC⟩ := Quotient.exact h
  rw [← hC, hinv]

theorem huniqWeierstrassCurve : CorollariesConductorCountCondition_14 := by
  intro hex huniq hinv hfac X
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, B⟩ ⟨hred, hD, hX⟩
    refine ⟨shortWeierstrass A B, rfl, ?_, ?_⟩
    · rw [powIdentity_203]
      exact mul_ne_zero (by norm_num) (by exact_mod_cast hD)
    · rwa [hfac A B hred hD]
  · rintro ⟨A, B⟩ ⟨hred, -, -⟩ ⟨A', B'⟩ ⟨primeCondition_25, -, -⟩ h
    obtain ⟨rfl, rfl⟩ := huniq A B A' B' hred primeCondition_25 h
    rfl
  · rintro _ ⟨E, rfl, hE, hX⟩
    obtain ⟨A, B, hred, hD, hclImpl⟩ := hex E hE
    refine ⟨(A, B), ⟨hred, hD, ?_⟩, hclImpl⟩
    rwa [← hfac A B hred hD, conductorIdentity hinv hclImpl]

end Corollaries.ConductorCount
