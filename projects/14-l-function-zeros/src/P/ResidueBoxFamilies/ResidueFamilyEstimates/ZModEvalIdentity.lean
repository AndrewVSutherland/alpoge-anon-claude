module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ZModLePow
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ActComapSubmodule
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ZModGt
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ZModGt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q q Q' q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (Q' α)] [∀ α, NeZero (q' α)]

theorem zModEvalIdentity {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (v : SpecAlgebraicClosureCarrier) (hvImpl : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (ξ : FamImpl w (∀ α, ZMod (Q α))) (Y : FamImpl w (∀ α, ZMod (q α))) {δ S Λ e : ℝ}
    (h : Le zMod_2 ξ Y δ) (hξ : distLeAdd ξ S Λ e) (hS : Real.log (∏ α, (Q α : ℝ)) ≤ S)
    (hQ' : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α)
    (hq : ∀ α β, 3 ^ r * (r + 1) * (q' β : ℝ) * sc.T ^ 4 ≤ q α)
    (differentiableOnEqExp : Real.log (∏ α, (Q' α : ℝ)) + Real.log (∏ α, (Q α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le zMod_2 (evalIdentity_2 Q' v ρ₀ ξ) (evalIdentity_2 q' v ρ₀ Y)
      (δ + e + Λ * toFunToLex (sc.T ^ (-3 : ℝ)) S + ResidueFamilyEstimates.oneInProof sc 5) := by
  classical
  have hbij : ∀ {a b : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (a α)] (d : ∀ α, ZMod (b α)),
      Function.Bijective fun x : (∀ α, ZMod (a α)) => zMod_2 x d := by
    intro a b _ d
    refine ⟨fun x y hxy => ?_, fun z => ⟨fun α => z α - ((d α).val : ZMod (a α)), ?_⟩⟩
    · funext α
      have h1 := congrFun hxy α
      simpa [zMod_2] using h1
    · funext α
      simp [zMod_2]
  have hBijectiveGtAct : ∀ d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)),
      Function.Bijective fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => (zMod_2 p.1 d.1, zMod_2 p.2 d.2) :=
    fun d => (hbij d.1).prodMap (hbij d.2)
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
    exact h1.trans hscImpl.1
  have hτ1 : sc.T ^ (-3 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
  have hA := NeZeroMeasureTheoryTheory_3.actComapSubmodule_3 h hξ (τ := sc.T ^ (-3 : ℝ)) (by positivity) hτ1
    (fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => zMod_23 p.2 (polynomialIdentityGt_2 v (lift p.1)))
    (NeZeroMeasureTheoryTheory_3.zModGt_60 v)
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zMod_23 p.2 (polynomialIdentityGt_2 v (lift p.1)))
    (NeZeroMeasureTheoryTheory_3.zModGt_60 v) hBijectiveGtAct
    (fun P R hPR => NeZeroMeasureTheoryTheory_3.zModGt_51 v P R hPR)
    (fun P R hPR => NeZeroMeasureTheoryTheory_3.zModLePow_11 hscImpl v hvImpl hQ' hq hnm P R hPR)
  have hB := NeZeroMeasureTheoryTheory_3.zModGt_65 (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') v ρ₀
  have hAB := eNNRealBound hA hB
  have hE : Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)))
        (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => (zMod_2 p.1 d.1, zMod_2 p.2 d.2))
      (famZMod_10 (q' := Q') v ρ₀ ξ) (famZMod_10 (q' := q') v ρ₀ Y)
      (δ + e + Λ * toFunToLex (sc.T ^ (-3 : ℝ)) S + 0) := by
    refine ⟨hAB.1, fun A X modInProof => ?_⟩
    have h2 := hAB.2 A X modInProof
    simpa only [add, FamImpl.famInProof_4, comapSubmodule, FamImpl.comapSubmodule, aevalIff, famZMod_10, zModLift, RadialMetricAction.xIdentity] using h2
  have hP := pushInProof_4 (hbij (a := Q') (b := q')) (fun _ _ => rfl) hE
  have hErrBound : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  exact actInProof hP (by linarith)

end ArtinLSeries.ShiftedCoefficientFamilies
