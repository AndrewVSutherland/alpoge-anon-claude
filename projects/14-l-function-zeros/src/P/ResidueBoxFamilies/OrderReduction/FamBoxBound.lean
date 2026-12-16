module

public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.ResidueBoxFamilies.FamilyClosenessBounds.SmulIdentity
public import P.ResidueBoxFamilies.OrderReduction.ArtinLSeries3
public import P.ResidueGeometry.ResidueFamilies.CompletionIdentity

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.PiEquivPiSubtypeProdSqrtMulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

variable {σ Pl rInProof_4 : Type}

theorem injectiveGt_15 (e : InjectiveElimCondition Pl rInProof_4 σ) {q' : σ → ℕ} :
    Function.Injective fun B : Box q' => (e.boxInProof_4 B, e.mvPowerSeries_5 B) := by
  intro B B' h
  funext α
  have h1 := congrFun (congrArg Prod.fst h) α
  have h2 := congrFun (congrArg Prod.snd h) α
  simp only [InjectiveElimCondition.boxInProof_4, InjectiveElimCondition.mvPowerSeries_5] at h1 h2
  by_cases hα : e.BoxCondition_3 α
  · simpa [hα] using h2
  · simpa [hα] using h1

theorem indepGt_25 [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ) {q' : σ → ℕ}
    [∀ α, NeZero (q' α)]
    (X : MixedSampleSpace → Box q') (hX : IsUniformLocal X) :
    Indep (fun o => e.boxInProof_4 (X o)) (fun o => e.mvPowerSeries_5 (X o)) := by
  classical
  let f := Equiv.piEquivPiSubtypeProd (fun α => ¬ e.BoxCondition_3 α) (fun α => ZMod (q' α))
  have hU : IsUniformLocal fun o => f (X o) := ExportDependsOnTheory.submoduleIndep hX f
  have hI : Indep (fun o => (f (X o)).1) (fun o => (f (X o)).2) := (indepIff.mp hU).2.2
  refine hI.mono ?_ ?_
  · intro o o' h
    funext α
    simp only [InjectiveElimCondition.boxInProof_4]
    split_ifs with hα
    · rfl
    · exact congrFun h ⟨α, hα⟩
  · intro o o' h
    funext α
    simp only [InjectiveElimCondition.mvPowerSeries_5]
    split_ifs with hα
    · exact congrFun h ⟨α, not_not.mpr hα⟩
    · rfl



theorem famBoxBound {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : InjectiveElimCondition Pl rInProof_4 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q) (ha2Impl : a ≤ 2) {wi : ℤ} {Hn J ϖ : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (expInProof_149 : 1 ≤ Hn) (hJImpl : 4 ≤ J) (hMatrixBound : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π))
    (hϖ : ϖ ^ 2 = 10 * Real.log J / J) (hValueNeZero_16 : 0 ≤ ϖ) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (t : ℝ≥0) (R : ℕ) (y : FamImpl w (Box q)) (X : MixedSampleSpace → Box (e.matrixInProof_10 a q)) (hX : IsUniformLocal X) :
    radius ((e.famBox_7 hν wi t R ha y).Y X) ≤
      radius ((aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.famBox_2 (ν v) y).Y fun o => e.ex a wi (X o)) +
        Real.sqrt (2 * Fintype.card Pl) * ϖ := by
  have h1 := submoduleMatrixFixLe (w := w) 1 e.boxInProof_4 e.mvPowerSeries_5 (injectiveGt_15 e)
    (distDistBound 1 (e.boxInProof_6 a wi) (comapSubmodule (e.ex a wi) (e.bijectiveBijectiveIffInjectiveAnd ha wi)
      (aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.famBox_2 (ν v) y))) X hX
    (indepGt_25 e X hX)
  have hF : radius (entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_6 a wi (X o)) ≤
      Real.sqrt (2 * Fintype.card Pl) * ϖ := by
    have hL : Loc (fun o => e.boxInProof_6 a wi (X o)) := hX.1.comp (e.boxInProof_6 a wi)
    have hsq := radius_sq_entropyFiltration_eq_entropy (W := w.A.toGaussianGeometry) hL
    have hH := e.cardBound_168 ha ha2Impl hw hwH expInProof_149 hJImpl X hX hMatrixBound
    rw [← hϖ] at hH
    have h0 : 0 ≤ radius (entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_6 a wi (X o)) := valueNonneg _
    have hP : (0 : ℝ) ≤ Fintype.card Pl := Nat.cast_nonneg _
    rw [← Real.sqrt_sq h0, ← Real.sqrt_sq hValueNeZero_16, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg ϖ]
  refine h1.trans ?_
  change radius ((aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.famBox_2 (ν v) y).Y
      (fun o => e.ex a wi (X o)) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_6 a wi (X o)) ≤ _
  refine (InjInjectivePadicValNatData.spanLeCard _ _).trans ?_
  rw [valuationIdentity_3]
  simp only [NNReal.coe_one, one_mul]
  linarith

end ArtinLSeries.BoxShearEstimates.PiEquivPiSubtypeProdSqrtMulTheory
