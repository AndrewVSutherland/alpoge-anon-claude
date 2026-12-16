import P.EffectiveAbelianVarieties.ThetaValueHeights.ActionCover

namespace ExplicitAbelianVarieties.ThetaHeights.RealCondition_3

open ThetaCharacteristics.K ChartsAndUniformization GaloisIsCommMonObjOfIsProperOfTheory

abbrev ElimCarrier (g m : ℕ) : Type := ((Fin 4 → Fin m) × (Fin 4 → Fin m)) ⊕ toLexInProof (Fin g) 4

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {m g k : ℕ} {c : MatrixLinearIndependentCondition A.X (Fin m)}
  {u : (Fin g → ℂ) →+ Pt A (e.comp (algebraMap K AlgebraicNumbers))}

noncomputable def valuationLtOne_7 (Z : MatrixLinearCoverActionData c u k) (a : V (Fin g)) : ElimCarrier g m → ℂ :=
  Sum.elim (fun p => Z.infinitePlaceEqZero p.1 a * Z.infinitePlaceEqZero p.2 a ^ 63) (inlIdentity 4 Z.Ω (4 • a))

end ExplicitAbelianVarieties.ThetaHeights.RealCondition_3
