import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.EffectiveVarietyCounts.TransApplyEqReprBasisLeft

set_option autoImplicit false

namespace ProjectiveVarieties.B
theorem cardValuationSubringMap : RingsProductRootAdaptData → CharZeroIsAlgClosureCondition_2 := by
  intro _ K Ω R _ _ _ _ _ _ _ _ _ T 𝓕 smImpl f _ h u
  obtain ⟨M, _, hM⟩ := smImpl Ω T (Nat.card (R ≃ₐ[Ω] R)) f
  exact LieCastCondition.logLeFinrank (fun W m => LieCastCondition.ex (h W m).2.1 (h W m).2.2) (I := fun σ => ∃ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) ∧ SmoothHypersurfaces.ValuationCondition_2 O σ)
    (fun W m W' m' σ α β ⟨O, a, b⟩ l l' => u W m W' m' O σ α β a b (fun c => ⟨l.1 c, l'.1 c⟩) l.2 l'.2) M fun y d v => hM y d fun O a σ b => v σ ⟨O, a, b⟩
end ProjectiveVarieties.B
