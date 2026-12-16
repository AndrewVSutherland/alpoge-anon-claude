import P.ShafarevichVarieties.EffectiveVarietyCounts.GaugeEffectiveData
import P.ShafarevichVarieties.EffectiveVarietyCounts.TransApplyEqReprBasisLeft
import P.ShafarevichVarieties.EffectiveVarietyCounts.TransApplyENat
set_option autoImplicit false

namespace ProjectiveVarieties.C
open ProjectiveVarieties.B

theorem finAlgebraMapMap : ConductorGenConditionEffectiveData → CharZeroIsAlgClosureCondition := by
  intro _ K Ω R _ _ _ _ _ _ _ _ _ T 𝓕 c 𝓛 hL hc h u
  obtain ⟨_, hc⟩ := IndepMatrixCondition.fin hc
  have ex := fun W m => LieCastCondition.ex (h W m).2.1 (h W m).2.2
  exact IndepMatrixCondition.logLeFinrank (V := fun σ α => ∀ a, α (algebraMap Ω R a) = algebraMap Ω R (σ a)) (fun σ τ α β p q a => (congrArg β (p a)).trans (q _))
    (fun W m => (ex W m).1.elim fun κ p => p.elim fun B b => ⟨κ, B, b, fun σ α l => LieCastCondition.co B b l⟩) (fun W m => (ex W m).2) (fun W W' σ α β l l' => LieCastCondition.differentiableOnGtEval (W := W) (W' := W') l l')
    (I := fun σ => ∃ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) ∧ SmoothHypersurfaces.ValuationCondition_2 O σ)
    (fun W m W' m' σ α β ⟨O, a, b⟩ l l' => u W m W' m' O σ α β a b (fun c => ⟨l.1 c, l'.1 c⟩) l.2 l'.2) hc fun L d v => hL L d fun y n O a σ b => v y n σ ⟨O, a, b⟩
end ProjectiveVarieties.C
