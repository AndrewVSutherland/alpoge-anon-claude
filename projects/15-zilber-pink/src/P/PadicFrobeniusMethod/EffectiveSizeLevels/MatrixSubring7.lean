import P.PadicFrobeniusMethod.FormalEtaleness.Core
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring3
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SubalgebraAut
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.sourceInProof_2
open Matrix PureShimura.L PureShimura.ChevalleyGroups
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
open Decompositions (StdIsUnitSepKaData MemToSubringFacToSubringData)
open PadicFrobenius (IsRegularIsAdicCompleteCondition Lift derivationSubmodule)
open PadicEtaleCharts (idealValuationSubring affineHeightIdeal PeriodPairMatrixPrimData EvalCondition_2 sumSubDistribSubEqAddNegGt)
variable {n l p N : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {μ : Fin l → ℤ} {σ : W →+* W}
theorem matrixSubring_9 (elimBound : PadicFrobenius.SubringCountableCondition) (s : PadicFrobenius.submoduleInProof_7) (c₁ : ℕ) : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 s).depGt (PureShimuraBounds.Y.subringInProof_5 c₁)) (PureShimuraBounds.Y.mvPolynomialInProof_3 2) PureShimuraBounds.Y.subringInProof_5 fun c => 0 < c ∧ ∀ p (e : PadicFrobenius.Loc p), e.tosubmoduleInProof_7 = s → c < p → c₁ < p ∧ p.Prime ∧ IsRegularIsAdicCompleteCondition p e.W ∧
    (idealValuationSubring p e.W).IsMaximal ∧ Lift p e.toRingHomSubtype ∧ (∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1) ∧ Core p e.H e.μ e.toRingHomSubtype ∧ ∃ c₀, valuationSubringArithmeticAction e.H c₀ ∧
    ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → StdIsUnitSepData e.H R ∧ StdIsUnitSepKaData e.H R ∧ IsUnit (c₀.factorial : R) := by
  obtain ⟨a, a0, ha⟩ := s.hH.1.matrixSubring_3
  obtain ⟨b, -, hb⟩ := subalgebraAut _ _ s.H s.hH.1
  refine ⟨a + b + c₁, by omega, ?_⟩
  rintro p e rfl h
  have hp := e.v.hp.1
  obtain ⟨d, P, -, L, -⟩ := elimBound.2 p e
  have auImpl : valuationSubringArithmeticAction e.H b := (hb ⊤).imp fun _ x => x.2
  have q : ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → StdIsUnitSepData e.H R ∧ StdIsUnitSepKaData e.H R ∧ IsUnit (b.factorial : R) :=
    fun R _ _ u => and_assoc.1 ⟨ha a le_rfl R (isUnitFactorial_2 hp u (by omega)), isUnitFactorial_2 hp u (by omega)⟩
  have M : (idealValuationSubring p e.W).IsMaximal := by
    obtain ⟨-, x, y⟩ := d
    rw [show (⟨e.ϖ.1, x⟩ : e.W) = p from Subtype.ext e.hϖ] at y
    rw [idealValuationSubring, ← y]
    exact IsLocalRing.maximalIdeal.isMaximal e.W
  have hμ : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega
  have U := Decompositions.isUnitMemMaximalIdeal d
  let c := Rat.castHom e.K
  let ϖ : ℚˣ := .mk0 p (Nat.cast_ne_zero.2 hp.ne_zero)
  have e1 : Units.map c ϖ = e.ϖ := Units.ext ((map_natCast c p).trans e.hϖ.symm)
  let ι : (e.W.comap c).toSubring →+* e.W := (c.comp (Subring.subtype _)).codRestrict e.W fun a => a.2
  have : IsLocalRing (e.W.comap c).toSubring := inferInstanceAs (IsLocalRing (e.W.comap c))
  have q1Impl := q (e.W.comap c).toSubring fun u => isUnitIffEval M (map_natCast ι p ▸ u.map ι)
  refine ⟨by omega, hp, P, M, L, hμ, sMemEval (ϖ := ϖ) rfl ⟨natCast_mem _ p, fun r => ?_, fun x => ?_⟩ ι
    (fun x => Subtype.ext (map_ratCast e.σ x.1)) q1Impl.2.1 q1Impl.2.2 auImpl hμ hp, b, auImpl, q⟩
  · rw [← U.pow r, ← e1, ← map_zpow]; rfl
  · obtain ⟨r, ε, h1, h2⟩ := U.fac (Units.map c x)
    rw [← e1, ← map_zpow, ← inv_mul_eq_iff_eq_mul, ← map_inv, ← map_mul] at h2
    exact ⟨r, (ϖ ^ r)⁻¹ * x, by subst h2; exact h1, (mul_inv_cancel_left _ _).symm⟩
end PureShimura.sourceInProof_2
