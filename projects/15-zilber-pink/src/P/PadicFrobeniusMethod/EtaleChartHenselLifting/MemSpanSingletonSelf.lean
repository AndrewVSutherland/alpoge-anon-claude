import P.PadicFrobeniusMethod.EtaleChartHenselLifting.SubmoduleSubmonoidEnd
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FormalEtaleness.MvPowerSeriesConstantCoeff
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.InstMaxElim
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.IsOpenConvexCondition
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices
open PureShimura.FrobeniusLifts (PadEtaleLamValuationBoundLeData valuationBound_17 elimMono_2 flatInProof_2 spanInProof_3 atomBound spanInProof_2 flatStarIdentity Et cEqZero)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ Λ' : ChevalleyGroups.LtImpl l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : HasDerivAtCondition n m R} {b : HasDerivAtCondition n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : FlipCondition n A}
  {Z Z' : MatrixMvPolynomialCondition n A}
theorem matrixSubring (s : ChevalleyGroups.Std H) : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 n).depGt ((PureShimuraBounds.Y.subringInProof_5 l).depGt (PureShimuraBounds.Y.subringInProof_5 H))) (PureShimuraBounds.Y.mvPolynomialInProof_3 3) PureShimuraBounds.Y.subringInProof_5 fun c => 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → submoduleSubmonoidEnd p H μ := by
  obtain ⟨c, c0, h⟩ := matrixSubring_2 s
  obtain ⟨c1, -, h1⟩ := PureShimura.FrobeniusLifts.instMaxValuationBound _ _ H s
  obtain ⟨c2, -, h2⟩ := PureShimura.FrobeniusLifts.instMaxElim _ _ H s
  refine ⟨c + c1 + c2, by omega, fun p μ hp u w => ?_⟩
  obtain ⟨o, E⟩ := h p μ hp (by omega) w
  refine ⟨hp, by omega, fun P => E _ _ P.2 (mem_span_singleton_self _), fun {A _ Λ g} P h => ?_, fun ok P natDegreeEqQ f =>
    (((h1 _ p μ hp (by omega) w _ _ _ ok _ _ _ P natDegreeEqQ).2 _ f).imp_right And.left), fun ok P z x =>
    (h2 _ p μ hp (by omega) w _ _ _ ok _ _ _ x (spanInProof_2 hp (by omega) P)).1 _ z⟩
  have E := E _ _ P.2 (mem_span_singleton_self _)
  have powEqDet : IsUnit (2 * 3 : A) := by convert E.powEqDet using 1; norm_num
  have γ : ChevalleyGroups.TwoFamGenSymData H A := ⟨isUnit_of_mul_isUnit_left powEqDet, isUnit_of_mul_isUnit_right powEqDet, E.k, fun i hi => by
    have := congrArg (Int.castRingHom A).mapMatrix (s.expIdentity i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from ChevalleyGroups.derivativeEqCoeff i] at this
    rw [ChevalleyGroups.derivativeEqCoeff]; exact this⟩
  obtain ⟨g', -, e⟩ := ChevalleyGroups.Decompositions.mulEqOne γ h
  exact ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse e), ChevalleyGroups.Decompositions.logBoundDiagonal γ h⟩, fun i j z => by_contra fun c =>
    z (ChevalleyGroups.Decompositions.gMemSubmodule h i j c)⟩
theorem mvPolynomialTop_5 {Q : ∀ (_ : ℕ) {n l : ℕ}, SingleSubmoduleSpanCoprimeData n l → (Fin l → ℤ) → ChevalleyGroups.LtImpl l → ℕ → Prop}
    (h : ∀ p n l (H : SingleSubmoduleSpanCoprimeData n l) μ Λ c, submoduleSubmonoidEnd p H μ → Q p H μ Λ c) : SubalgebraPrimeCondition (naturalInProof_36 := (Nat.mul 30 (PureShimuraBounds.Y.mvPolynomialInProof_3 4))) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) Q :=
  fun n l H s => (matrixSubring s).instMaxInProof fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c (a.2 p μ hp b w)⟩
namespace submoduleSubmonoidEnd
variable (K : submoduleSubmonoidEnd p H μ) (ok : a.SubringLamCondition p H μ Λ) (P : IsRegularIsAdicCompleteCondition p A)
include K ok P
end submoduleSubmonoidEnd
theorem memSpanSingletonSelf : MvPolynomialTopCondition_70 := PureShimura.PadicFrobenius.XCondition.up ( mvPolynomialTop_5 fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ _ _ _ _ _ _ _ _ amInProof fl f c _ _ _ _ P _ => K.isRegularInProof_2 ok P amInProof fl f c)
end PureShimura.PadicEtaleCharts.IsOpenConvexCondition
