module

public import P.WittLinearExtension.TeichmullerFibres.FibSubfieldOnePointTeichmullerData
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.WittLinearExtension.TeichmullerFibres.MatrixZMod
public import P.WittLinearExtension.TeichmullerFibres.GamSum
public import P.LogMeasureWeights.ConePointApproximation.SpanRangeElim

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory.SmulInftyEqSelfIffMapNoneTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms Matrix ArtinLSeries.ProjectiveLineCones

section Curves
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K} [DecidableEq K]

theorem submonoidEndIdentity_31 (γ : GL (Fin 2) K) (z : M.F) : (submonoidEnd.coeffEqSupport Λ z).algebraMapInProof_7 γ = submonoidEnd.coeffEqSupport Λ z := by
  apply L2Filtration.ext
  funext a
  simp only [submonoidEnd.algebraMapInProof_7, submonoidEnd.coeffEqSupport, L2Filtration.stepIdentity_2]
  exact submonoidEnd_2.ext fun s => rfl

theorem matrixIdentity_1348 (γ : GL (Fin 2) K) (z : M.F) (ξ : submonoidEnd Λ M) :
    conePairing (submonoidEnd.coeffEqSupport Λ z) (ξ.algebraMapInProof_7 γ) = conePairing (submonoidEnd.coeffEqSupport Λ z) ξ := by
  have h := (submonoidEnd.matrixIdentity_137 (submonoidEnd.coeffEqSupport Λ z) ξ OnePoint.infty z γ).1
  rwa [submonoidEndIdentity_31] at h

theorem algebraMapEqPow_12 (γ : GL (Fin 2) K) (ξ : submonoidEnd Λ M) : radius (ξ.algebraMapInProof_7 γ) ^ 2 = radius ξ ^ 2 := by
  rw [← RadialMetricAction.matrixEqPow, ← RadialMetricAction.matrixEqPow]
  exact (submonoidEnd.matrixIdentity_137 ξ ξ OnePoint.infty 0 γ).1

theorem algebraMapEqMatrix_5 (γ : GL (Fin 2) K) (ξ : submonoidEnd Λ M) : (ξ.algebraMapInProof_7 γ).matrixInProof_16 = ξ.matrixInProof_16 :=
  (submonoidEnd.matrixIdentity_137 ξ ξ OnePoint.infty 0 γ).2.1

theorem algebraMapIdentity_34 (γ : GL (Fin 2) K) (ξ : submonoidEnd Λ M) (s : OnePoint K) (z : M.F) :
    submonoidEnd.isIntegralToSubring s z (ξ.algebraMapInProof_7 γ) = submonoidEnd.isIntegralToSubring (γ • s) z ξ :=
  (submonoidEnd.matrixIdentity_137 ξ ξ s z γ).2.2

end Curves

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n r : ℕ}

theorem subfieldIdentity_34 (w : ℤ) : SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some w) = ((w : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  simp [SpecAlgebraicClosureCarrier.mvPolynomialEqAeval, SpecAlgebraicClosureCarrier.idealInclusion, onePointEmbedding]

theorem onePointIdentity_34 : SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p none = (OnePoint.infty : OnePoint (PrimeFieldClosure p)) := by
  simp [SpecAlgebraicClosureCarrier.mvPolynomialEqAeval, SpecAlgebraicClosureCarrier.idealInclusion, onePointEmbedding]

theorem subfieldIdentity_53 (v : PrimeFieldClosure p) :
    ((subfieldInProof_39 v : GL (Fin 2) (PrimeFieldClosure p)) : Matrix (Fin 2) (Fin 2) (PrimeFieldClosure p)) = !![1, v; 0, 1] := rfl

open Classical in
theorem onePointIdentity_51 (v : PrimeFieldClosure p) : subfieldInProof_39 v • (OnePoint.infty : OnePoint (PrimeFieldClosure p)) = OnePoint.infty := by
  rw [OnePoint.smul_infty_eq_self_iff, subfieldIdentity_53]
  simp

open Classical in
theorem subfieldEqSub_2 (v₀ w : ℤ) :
    subfieldInProof_39 (-(v₀ : PrimeFieldClosure p)) • SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some w) = SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some (w - v₀)) := by
  rw [subfieldIdentity_34, subfieldIdentity_34, OnePoint.smul_some_eq_ite, subfieldIdentity_53]
  simp [sub_eq_add_neg]

open Classical in
theorem subfieldEqSub (v₀ : ℤ) (v : SpecAlgebraicClosureCarrier) :
    subfieldInProof_39 (-(v₀ : PrimeFieldClosure p)) • SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p v = SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (v.map (· - v₀)) := by
  cases v with
  | none => simp only [Option.map_none]; rw [onePointIdentity_34]; exact onePointIdentity_51 _
  | some w => exact subfieldEqSub_2 v₀ w

theorem aevalIdentityIdentity_120 (a : FinSignTypeAttributeData r) (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) (v₀ w : ℤ) :
    coneAevalIdentity S n a (fun ω => aevalIdentity_6 (v₀ : ZMod (p ^ n)) (Z ω)) (w - v₀) = coneAevalIdentity S n a Z w := by
  unfold coneAevalIdentity
  congr 1
  funext ω
  simp only [aevalIdentity_6, Matrix.mulVec_mulVec, matrixIdentity_46]
  congr 2
  push_cast
  ring

theorem coneRevIdentity_17 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hfaImpl : UnivFilterCondition_2 p a) {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal Z) (s : ZMod (p ^ n)) : coneRev_2 S n a (fun ω => aevalIdentity_6 s (Z ω)) = coneRev_2 S n a Z := by
  unfold coneRev_2
  exact coneIdentity_22 S (fun i => ha (Fin.rev i)) (PrimeCharPCondition_5.revInProof_4 hfaImpl) (matrixEqOne_33 r s).1
    (fun i => by rw [(matrixEqOne_33 r s).2 i]; exact isUnit_one) hZImpl

theorem coneRevIdentity_13 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hfaImpl : UnivFilterCondition_2 p a) {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal Z) (v₀ : ℤ) (v : SpecAlgebraicClosureCarrier) :
    coneRev S n a Z v = coneRev S n a (fun ω => aevalIdentity_6 (v₀ : ZMod (p ^ n)) (Z ω)) (v.map (· - v₀)) := by
  cases v with
  | none => exact (coneRevIdentity_17 S ha hfaImpl hZImpl _).symm
  | some w => exact (aevalIdentityIdentity_120 S a Z v₀ w).symm

omit [Fact p.Prime] [W.IsDense] in
theorem measurableCondition_38 {a : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (k : ℕ) : ZeroFreeHalfPlane.MeasurableCondition n (k • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨k • B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa [Pi.smul_apply] using (hm m).const_smul k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hB m μ) k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hd m μ) k
  · simp [hz m hm']

theorem coneGam (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ windowRange p) :
    MeasurableConditionCondition n (coneInProof_6 r n (gam U)) := fun _ =>
  measurableCondition_38 (ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory.measurableConditionGam_2 hW hUo.measurableSet hUI le_rfl) _

omit [Fact p.Prime] [W.IsDense] in
theorem coneInProof_36 (γ : ℝ → ℝ≥0) : UnivFilterCondition_2 p (coneInProof_6 r n γ) := by
  intro i j μ _
  simp only [coneInProof_6, Pi.smul_apply]
  exact nsmul_le_nsmul_left zero_le (by simp; omega)

end ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory.SmulInftyEqSelfIffMapNoneTheory

namespace ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms Matrix ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n r : ℕ}

open Classical in
theorem submonoidEndAlgebraMap (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ windowRange p)
    {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) {v₀ : ℤ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : AntitoneCondition n c)
    {η : MonotoneCharZeroCondition p W.M} (hη : SubmoduleZModFixOnePointData S n U (fun ω => aevalIdentity_6 (v₀ : ZMod (p ^ n)) (Z ω)) 0 c η) :
    SubmoduleZModFixOnePointData S n U Z v₀ c (submonoidEnd.algebraMapInProof_7 (subfieldInProof_39 (-(v₀ : PrimeFieldClosure p))) η) := by
  have hcTImpl : ∀ y : Fin (r + 1) → ℕ → ℝ≥0, AntitoneCondition n y → MeasurableConditionCondition n (gam_2 y U) := fun y hy => MeasureTheoryBigOperatorsTheory.gam_7 hy hU.measurableSet hUI
  have hUT : MeasurableConditionCondition n (coneInProof_6 r n (gam U)) := SmulInftyEqSelfIffMapNoneTheory.coneGam hW hU hUI
  refine
    { transNeENNReal := ?_, fix := ?_, pos := ?_, neg := ?_, powEqFinrank := ?_, con := ?_, fib := ?_, dg := ?_,
      hXBound_2 := ?_, hSubmonoidEndEqMatrix := ?_, gen := ?_, hConeRevIdentity := ?_, gamAntitoneCondition := ?_ }
  · unfold submonoidEnd.MatrixSubmonoidEndCondition
    rw [SmulInftyEqSelfIffMapNoneTheory.algebraMapEqMatrix_5]
    exact hη.transNeENNReal
  · intro s g hg
    rw [submonoidEnd.algebraMapEqAdd]
    refine hη.fix _ g ?_
    change (fun ω => aevalIdentity_6 (v₀ : ZMod (p ^ n)) (moveVar g Z ω)) = _
    rw [hg]
  · intro u hu
    rw [SmulInftyEqSelfIffMapNoneTheory.matrixIdentity_1348]
    exact hη.pos u hu
  · intro B
    rw [SmulInftyEqSelfIffMapNoneTheory.matrixIdentity_1348]
    exact hη.neg B
  · rw [SmulInftyEqSelfIffMapNoneTheory.algebraMapEqPow_12]
    exact hη.powEqFinrank
  · intro y hy hg
    rw [SmulInftyEqSelfIffMapNoneTheory.algebraMapIdentity_34, SmulInftyEqSelfIffMapNoneTheory.subfieldEqSub_2, ← SmulInftyEqSelfIffMapNoneTheory.aevalIdentityIdentity_120 S (gam_2 y U) Z v₀ v₀, sub_self]
    exact hη.con y hy hg
  · intro hg
    rw [submonoidEnd.algebraMapEqAdd, SmulInftyEqSelfIffMapNoneTheory.subfieldEqSub_2, ← SmulInftyEqSelfIffMapNoneTheory.aevalIdentityIdentity_120 S (gam_2 c U) Z v₀ v₀, sub_self]
    exact hη.fib hg
  · intro hf
    unfold submonoidEnd.ringHomEqSupport
    rw [SmulInftyEqSelfIffMapNoneTheory.algebraMapEqMatrix_5]
    exact hη.dg hf
  · intro hf x hx
    rw [SmulInftyEqSelfIffMapNoneTheory.algebraMapIdentity_34, SmulInftyEqSelfIffMapNoneTheory.onePointIdentity_51,
      ← SmulInftyEqSelfIffMapNoneTheory.coneRevIdentity_17 S hUT (SmulInftyEqSelfIffMapNoneTheory.coneInProof_36 _) hZImpl (v₀ : ZMod (p ^ n))]
    exact hη.hXBound_2 hf x hx
  · intro hf y hy hfy hg
    rw [SmulInftyEqSelfIffMapNoneTheory.algebraMapIdentity_34, SmulInftyEqSelfIffMapNoneTheory.onePointIdentity_51,
      ← SmulInftyEqSelfIffMapNoneTheory.coneRevIdentity_17 S (hcTImpl y hy) hfy hZImpl (v₀ : ZMod (p ^ n))]
    exact hη.hSubmonoidEndEqMatrix hf y hy hfy hg
  · intro hf y hy hfy v
    rw [SmulInftyEqSelfIffMapNoneTheory.matrixIdentity_1348, SmulInftyEqSelfIffMapNoneTheory.coneRevIdentity_13 S (hcTImpl y hy) hfy hZImpl v₀ v]
    exact hη.gen hf y hy hfy _
  · intro hi v
    rw [submonoidEnd.algebraMapEqAdd, SmulInftyEqSelfIffMapNoneTheory.subfieldEqSub, SmulInftyEqSelfIffMapNoneTheory.coneRevIdentity_13 S (hcTImpl c hc) hi.1 hZImpl v₀ v]
    exact hη.hConeRevIdentity hi _
  · intro hi w y hy hg
    rw [SmulInftyEqSelfIffMapNoneTheory.algebraMapIdentity_34, SmulInftyEqSelfIffMapNoneTheory.subfieldEqSub_2, ← SmulInftyEqSelfIffMapNoneTheory.aevalIdentityIdentity_120 S (gam_2 y U) Z v₀ w]
    exact hη.gamAntitoneCondition hi _ y hy hg

end ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory

