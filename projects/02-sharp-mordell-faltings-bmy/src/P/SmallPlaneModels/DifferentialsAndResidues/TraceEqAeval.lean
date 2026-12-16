module
public import P.SmallPlaneModels.DifferentialsAndResidues.MinpolyDivMinpoly
public import P.SmallPlaneModels.ChartEquations.Isomorphic2

@[expose] public section

noncomputable section

open FunctionFieldDifferentials Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {t y : F} {G : k[X][Y]} (hG : TranscendentalTranscendentalMonic t y G) (ht : CoeffSubfieldCondition k t)
include hG ht

theorem TranscendentalTranscendentalMonic.traceEqMinpoly_2 (A : k[X][Y]) (j : ℕ) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A * aevalAeval t y (divXInProof G j) /
      aevalAeval t y (derivative G)) = aeval (AdjoinSimple.gen k t) ((A %ₘ G).coeff j) := by
  have := hG.instFiniteDimensionalFractionRing
  have := ht.2
  have h := _root_.Arithmetic.CurveReduction.traceEqMinpoly_2 hG.topIdentity_35
    (A.map (aeval (AdjoinSimple.gen k t) : k[X] →ₐ[k] k⟮t⟯).toRingHom) j
  rw [hG.minpolyEqAeval, divXIdentity, derivative_map, ← map_modByMonic _ hG.monic, coeff_map,
    aevalEqAevalAeval, aevalEqAevalAeval, aevalEqAevalAeval] at h
  exact h

theorem TranscendentalTranscendentalMonic.traceEqMinpoly (A : k[X][Y]) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A / aevalAeval t y (derivative G)) =
      aeval (AdjoinSimple.gen k t) ((A %ₘ G).coeff (G.natDegree - 1)) := by
  have := hG.traceEqMinpoly_2 ht A (G.natDegree - 1)
  rwa [divXEqOne hG.monic hG.natDegreePos, map_one, mul_one] at this

theorem TranscendentalTranscendentalMonic.traceEqAeval_8 (A : k[X][Y]) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A) =
      aeval (AdjoinSimple.gen k t) (((A * derivative G) %ₘ G).coeff (G.natDegree - 1)) := by
  rw [← hG.traceEqMinpoly ht, map_mul, mul_div_assoc,
    div_self (hG.aevalAevalIff.2 ht), mul_one]

end Arithmetic.CurveReduction
