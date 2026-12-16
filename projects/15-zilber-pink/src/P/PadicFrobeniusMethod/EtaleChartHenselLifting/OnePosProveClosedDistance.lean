import P.PadicFrobeniusMethod.EtaleChartHenselLifting.ProveClosedDistanceConstraints
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialTopCondition7
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.MatrixDetCondition
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A Dt MvPolynomial
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank DisjointRenamingCondition submoduleInProof_49 MvPolynomialSubringCondition)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L M N d k : ℕ} {a a' : MvPolynomialTotalDegreeCondition e L}
  {P B K : Type} [CommRing P] [CommRing B] {𝓗 : Set (FlipCondition D.n ℚ)} {ι : a.R →+* B} {ι' : a'.R →+* B} {ω : B} {ζ : e.w.V} {c : FlipCondition e.s.N B}
  {α : FlipCondition D.n ℚ} {y : MatrixMvPolynomialCondition D.n ℝ} {E E' : subringInProof_4 e} {κ : FlipCondition D.n (expAevalIdentity p)}
section
variable {j : e.W →+* P} {u : a.R → P} {u' : a'.R → P} {G Γ : FlipCondition e.s.N P} (T : submoduleInProof_49 a a' 𝓗 B ι ι' ω ζ k c)
include T
end
section
variable (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : FlipCondition e.s.N P)
end
variable {a a' : MvPolynomialTotalDegreeCondition e (3 * M)} (countableMvPolynomial : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _)
include countableMvPolynomial m m'
omit countableMvPolynomial m m' in
theorem onePosProveClosedDistance : MvPolynomialTopCondition_59 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ countableMvPolynomial _ m _ m' _ _ => ⟨fun _ _ _ => ⟨fun h =>
    let ⟨α, y, _, t⟩ := proveClosedDistanceConstraints countableMvPolynomial m m' False fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim; ⟨α, y, t⟩, fun h =>
    let ⟨α, y, v, t⟩ := proveClosedDistanceConstraints countableMvPolynomial m m' True fun f u => h f fun α y ζ ζ' Γ' v => u α y ζ ζ' Γ' fun _ => v; ⟨α, y, v trivial, t⟩⟩,
    vanishingIdealIff countableMvPolynomial m m'⟩⟩
end PureShimura.PadicEtaleCharts.MatrixDetCondition
