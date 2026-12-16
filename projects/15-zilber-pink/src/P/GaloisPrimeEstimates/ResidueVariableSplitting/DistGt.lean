module
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistGt2
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ZModBound
public import P.ResidueConePoints.ProfileSpans.SumLeMatrix
public import P.ResidueConePoints.TransvectionCones.AppIncGt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData}

theorem propextGt {Γ : Type} [Fintype Γ] {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) : IsUniformLocal (fun ω (_ : Unit) => E ω) := by
  obtain ⟨⟨I, hI⟩, hpr⟩ := hE
  refine ⟨⟨I, ?_⟩, fun c => ?_⟩
  · intro x y h
    funext u
    exact hI h
  · have hsetImpl : (fun ω => (fun _ : Unit => E ω) = c) = fun ω => E ω = c () := by
      funext ω
      apply propext
      constructor
      · intro h; exact congrFun h ()
      · intro h; funext u; cases u; exact h
    rw [hsetImpl, hpr, Fintype.card_fun, Fintype.card_unit, pow_one]

theorem PairMemDomUpperData.coneLeMatrix (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) (B : FamElimInrDepNilData) :
    -ZeroFreeHalfPlane.Cone.eNNRealLeMetric P n a ≤ conePairing (w.coneImpl P n a E) (B.existsCharZeroIsAlgClosed (w.A.res P)) := by
  unfold PairMemDomUpperData.coneImpl
  rw [dif_pos hP]
  have hneg : B.existsCharZeroIsAlgClosed (w.A.res P) = (w.core P).evalEqZero_2 (B.existsCharZeroIsAlgClosed (w.core P).W') := by
    unfold FamElimInrDepNilData.existsCharZeroIsAlgClosed
    rw [(w.core P).submoduleLocEq, submoduleIdentity_10 (w.core P)]
  rw [hneg, ((w.core P).isometryDistEqEq_2 _ _).1]
  have h := ZeroFreeHalfPlane.Cone.sumLeMatrix (w.sys P hP) (σ := Unit) (A := fun _ => a) (F := fun ω _ => E ω)
    (fun _ => ha) (propextGt hE) B
  simpa [ZeroFreeHalfPlane.Cone.lNeCard, boxSum] using h

theorem PairMemDomUpperData.AtTopMeasureCondition.distGt_3 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a)
    {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) (B : FamElimInrDepNilData) :
    sc.ω.EvalGtNcardCondition sc.e fun P => dist (w.A.reduceFiltration P (J.Y X)) (w.A.reduceFiltration P (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)) ≤
      sc.e + √((radius (J.Y X) + sc.e) ^ 2 + radius (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) ^ 2 + 2 * rangeIoi_2 sc.n a) := by
  have hN : sc.ω.EvalGtNcardCondition sc.e _ := J.names X hX
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hN le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨E, hE⟩ := J.existsSubmoduleZMod_4 w hX hP
  have h1 := hQ E hE
  have hred : w.A.reduceFiltration P (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) = B.existsCharZeroIsAlgClosed (w.A.res P) := by
    unfold FamElimInrDepNilData.existsCharZeroIsAlgClosed
    rw [resIdentity_7, resIdentity_14]
  have hnB : radius (B.existsCharZeroIsAlgClosed (w.A.res P)) = radius (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := by
    rw [← hred]; exact ArithmeticGaussianGeometry.resIdentity_3 P _
  rw [hred]
  have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
  have hpos := w.coneLeMatrix P h7 J.of_applyInProof hE.valuationIdentity_2 B
  have hENNRealGt : ZeroFreeHalfPlane.Cone.eNNRealLeMetric P sc.n a = rangeIoi_2 sc.n a :=
    coneEqRangeIoi w.fueterPolyaConjectureStatement P J.of_applyInProof.1 J.supp (sc.existsComputableEffectiveCase P hP).1
  rw [hENNRealGt] at hpos
  have hnc : radius (w.coneImpl P sc.n a E) ≤ radius (J.Y X) + sc.e := by
    have htriImpl := dist_triangle (w.coneImpl P sc.n a E) (w.A.reduceFiltration P (J.Y X)) 0
    have h1Impl : dist (w.coneImpl P sc.n a E) (w.A.reduceFiltration P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : radius (w.coneImpl P sc.n a E) = dist (w.coneImpl P sc.n a E) 0 := rfl
    have hr0 : radius (w.A.reduceFiltration P (J.Y X)) = dist (w.A.reduceFiltration P (J.Y X)) 0 := rfl
    have hr : radius (w.A.reduceFiltration P (J.Y X)) = radius (J.Y X) := ArithmeticGaussianGeometry.resIdentity_3 P _
    linarith
  have hdc : dist (w.coneImpl P sc.n a E) (B.existsCharZeroIsAlgClosed (w.A.res P)) ≤
      √((radius (J.Y X) + sc.e) ^ 2 + radius (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) ^ 2 + 2 * rangeIoi_2 sc.n a) := by
    apply Real.le_sqrt_of_sq_le
    rw [integrableOnEqIoi, hnB]
    have h0 := valueNonneg (w.coneImpl P sc.n a E)
    nlinarith
  calc dist (w.A.reduceFiltration P (J.Y X)) (B.existsCharZeroIsAlgClosed (w.A.res P))
      ≤ dist (w.A.reduceFiltration P (J.Y X)) (w.coneImpl P sc.n a E) + dist (w.coneImpl P sc.n a E) (B.existsCharZeroIsAlgClosed (w.A.res P)) :=
        dist_triangle _ _ _
    _ ≤ sc.e + √((radius (J.Y X) + sc.e) ^ 2 + radius (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) ^ 2 + 2 * rangeIoi_2 sc.n a) :=
        add_le_add h1 hdc

end ZeroFreeHalfPlane
