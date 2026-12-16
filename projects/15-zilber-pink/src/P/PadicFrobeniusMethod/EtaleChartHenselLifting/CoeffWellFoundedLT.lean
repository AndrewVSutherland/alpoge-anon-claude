import P.PadicFrobeniusMethod.EtaleChartHenselLifting.MvPowerSeriesCoeffMul
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.MemSpanSingletonSelf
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
open MvPowerSeries
variable {ι : Type}
theorem coeffWellFoundedLT : MvPolynomialTopCondition_149 := PureShimura.PadicFrobenius.XCondition.up ( mvPolynomialTop_5 fun p n _ H μ Λ _ K _ R _ a ok A _ _ ι _ _ _ _ b N x y Γ Γ' P e f e1 e2 => by
  have : ∀ s, (∀ r, coeff s (y true r - y false r) = 0) ∧ ∀ i j, coeff s ((Γ true - Γ false) i j) = 0 := fun s => by
    induction s using WellFoundedLT.induction with
    | ind s ih =>
      obtain rfl | s0 := eq_or_ne s 0
      · exact ⟨fun r => (map_sub constantCoeff _ _).trans (sub_eq_zero.2 (RingHom.congr_fun e1 r)), fun i j =>
          (map_sub constantCoeff _ _).trans (sub_eq_zero.2 (congrFun (congrFun e2 i) j))⟩
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 s0
      obtain ⟨d, hd⟩ := euImpl (A := A) i
      have := P.2
      obtain ⟨w, hw⟩ := PureShimura.FrobeniusLifts.factorizationIdentity K.hp (mem_span_singleton_self (p : A)) hi
      have modularFormDiscriminant_2 : ∀ c, d (C c) = 0 := fun c => MvPowerSeries.ext fun t => by
        classical
        rw [hd, coeff_C]; split_ifs with q <;> simp [q]
      exact polynomialIdentity_2 (K.valuationLtOne P) ok P constantCoeff (idealMvPowerSeries_7 s) (coeff s).toAddMonoidHom coeffEqConstantCoeff_3 d (hw ▸ (P.1.pow _).mul w.isRegular)
        (fun u => (hd u 0).trans (by simp)) (hd · s) (fun u q t l => by rw [hd, q t l, mul_zero]) (f _).1 (f _).1 ((f _).2 d modularFormDiscriminant_2)
        ((f _).2 d modularFormDiscriminant_2) (isRegularDet_2 (g' := Γ'.map constantCoeff) (P.1.pow N) (by
          rw [← Matrix.map_mul, e]; ext i j; simp [one_apply, apply_ite constantCoeff])) e1 (fun r t l => (ih t l).1 r)
        fun i j t l => (ih t l).2 i j
  exact ⟨RingHom.ext fun r => sub_eq_zero.1 (MvPowerSeries.ext fun s => (this s).1 r),
    sub_eq_zero.1 (Matrix.ext fun i j => MvPowerSeries.ext fun s => (this s).2 i j)⟩)
end PureShimura.PadicEtaleCharts.IsOpenConvexCondition
