import P.PadicFrobeniusMethod.FrobeniusDeformations.AtTopMemSubMembership
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusDeformations.ToLocPowerSeries
import P.PadicFrobeniusMethod.FrobeniusDeformations.ExponentiationThreshold
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.X
open Matrix Dt K FrobeniusMatrices MvPolynomial
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates Over)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L L' N d : ℕ} {a a' : EtaleCoordinates e.w 𝒞 e.s L}
  {b b' : EtaleCoordinates e.w 𝒞 e.s L'} {κ κ' : FlipCondition D.n (expAevalIdentity p)} {A B : Type} [CommRing A] [CommRing B] {j : e.W →+* A} {x : a.R →+* A}
  {x' : a'.R →+* A} {Γ : FlipCondition e.s.N A} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
  {α α' : FlipCondition D.n ℚ}
variable (h3 : 3 < p) (m : κ ∈ existsSingle D p 3) (m' : κ' ∈ existsSingle D p 3) (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (expLeNorm : 3 ∣ L') (h : DenEqvCondition D D d α)
  (h' : DenEqvCondition D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α') (t : κ' * matrixInProof_10 p α = matrixInProof_10 p α' * κ)
include h3 m m' c l expLeNorm h h' o o' t
omit h3 m m' c l expLeNorm h h' o o' t
theorem monoInProof_21 : MvPolynomialTopCondition_15 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( mvPolynomialTop_13.mono fun _ h3 _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ β => ⟨bindEqAlgebraMap_2 β, mapZeroMapPow β, fun s r h i f t =>
  powDvdA s r i _ (unfoldSearchProcedureGt β f ▸ h i f t)⟩, fun h => ⟨fun _ _ β => algebraMapEqCastRingHom β h, fun P => ⟨dvdZeroMatrixIff P h, matrixIffEval_2 (dvdZeroMatrixIff P h)⟩,
    fun _ c => matrixInProof_333 c h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ m' c l expLeNorm m k k' o o' t => zModValuationSubring_2 h3 m m' c l expLeNorm k k' o o' t h⟩⟩)
end PureShimura.PadicFrobenius.X
