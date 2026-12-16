module

public import P.GaloisReductionEstimates.LiftingModels.LiftingModelLift
public import P.GaloisReductionEstimates.LiftingModels.NegZeroBoxCondition

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (distMeasureLeDist distMeasureNonneg distMeasureBound)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

namespace ConjMetricSpaceTheory
variable [W.IsDense] {ϱ realInProof_38 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ')
  {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L)
include hγ hL
theorem starIdentity_5 (c : ℝ≥0) : liftDigitFiltration D η l j (c * ϱ) (c • γ) L = c • liftDigitFiltration D η l j ϱ γ L := by
  have e : liftDigitWeight η l j (c * ϱ) (c • γ) = c • liftDigitWeight η l j ϱ γ := by
    funext i μ; simp only [Pi.smul_apply, liftDigitWeight]; split_ifs <;> simp [mul_add] <;> ring
  rw [liftDigitFiltration, liftDigitFiltration, e]; exact (spanRangeIdentity (exactsConst hγ) (fun _ => IsBoundedWeight.const 0) c hL).2.1
include hγ'
theorem totalDegreeLeA : liftDigitFiltration D η l j (ϱ + realInProof_38) (γ + γ') L = liftDigitFiltration D η l j ϱ γ L ⊞₂ liftDigitFiltration D η l j realInProof_38 γ' L := by
  have e : liftDigitWeight η l j (ϱ + realInProof_38) (γ + γ') = liftDigitWeight η l j ϱ γ + liftDigitWeight η l j realInProof_38 γ' := by
    funext i μ; simp only [Pi.add_apply, liftDigitWeight]; split_ifs <;> simp [add_mul] <;> ring
  rw [liftDigitFiltration, liftDigitFiltration, liftDigitFiltration, e]; exact (spanRangeIdentity (exactsConst hγ) (exactsConst hγ') 0 hL).1
theorem distEqMeasure (h : IsAdmissibleWindow p η l) :
    dist (liftDigitFiltration D η l j ϱ γ L) (liftDigitFiltration D η l j ϱ γ' L) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂logMeasure p := by
  rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, matrixEqMeasure h hγ hγ hL, matrixEqMeasure h hγ' hγ' hL, matrixEqMeasure h hγ hγ' hL,
    ← (D.m_B evenEmbedding).trans (D.measureIdentity_2 (by have := h.seven_le; omega)), IsBoundedWeight.sSupIdentity
        (D.B evenEmbedding).icoEqZero hγ hγ']
  ring
end ConjMetricSpaceTheory

private theorem integralEqZero_5 {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} (e : γ =ᵐ[m] γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m = 0 := by
  exact integral_eq_zero_of_ae (e.mono fun μ hμ => by simp [hμ])
section Limits
variable {X : Type} [MetricSpace X] {x y : ℕ → X} {a b : X}
private theorem tendstoAtTop_12 {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hx : ∀ n, dist
    (x n) a ^ 2 = r n) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]; simpa [← hx] using hr.sqrt
variable [RadialMetricAction X]
private theorem tendstoGtLim (hx : Tendsto x atTop (𝓝 a)) (b : X) :
    Tendsto (fun n => conePairing (x n) b) atTop (𝓝 (conePairing a b)) := by
  exact (((RadialMetricAction.continuousGtMatrix (X := X)).comp
      (continuous_id.prodMk continuous_const)).tendsto a).comp hx
private theorem tendstoGeDist [IsCompleteCAT0 X] (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop
    (𝓝 b)) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (a ⊞₂ b)) := by
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => RadialMetricAction.distBound _ _ _ _)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)))
private theorem leAntisymmGeOfTendsto {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {Ξ a b : M.F} {x y : ℕ → M.F}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (h : ∀ n, IsAsymptotic Ξ (x n)
        (y n)) : IsAsymptotic Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (by
    simpa using ((tendsto_const_nhds (x := a)).dist hx).add (hy.dist (tendsto_const_nhds (x := b))))
    fun n => ?_) (distMeasureNonneg _ _ _)
  linarith [distMeasureBound Ξ a (x n) b, distMeasureBound Ξ (x n) (y n) b, distMeasureLeDist Ξ a (x n), distMeasureLeDist Ξ
      (y n) b,
    show asymptoticDist Ξ (x n) (y n) = 0 from h n]
end Limits

section Helpers
variable [W.IsDense] {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L)
private theorem finsuppNeZero_2 : (Finsupp.single 0 1 : FpSpace p) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
include hL
private theorem matrixCondition_58 (h : IsAdmissibleWindow p η l) {ϱ γ} (hγ : IsBoundedWeight p γ) {x : W.M.F}
    (hx : IsAsymptotic (truncEntropySum W (j + 1) L) x (liftDigitFiltration D η l j ϱ γ L)) : IsPolarToInvariants x := by
  have := (IsAsymptotic.zMod_3 hL (by have := h.seven_le; omega) (exactsConst hγ) hx).1 0
  rwa [RadialMetricAction.zero_smul', boxEqTop] at this
end Helpers

namespace LiftingModel
open _root_.ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsDenseAtTopTheory hiding starIdentity_5
open ConjMetricSpaceTheory
variable [W.IsDense] (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
include h hG
theorem liftInProof_2 : O.Lift 1 0 (G.up (j + 1)) := by
  exact ⟨IsBoundedWeight.const 0, (hG.matrixGtIndicatorBase h j.le_succ).1, by simpa using (hG.matrixGtIndicatorBase h j.le_succ).2.2.1,
    fun L hL => by simp [matrixEqMul_25 h hG hL], by rw [O.Z.valueEqZero_25 finsuppNeZero_2, boxEqTop, one_smul],
    fun L hL => (hG.matrixInProof_207 h hL).2⟩
theorem liftInProof_5 : O.Lift 1 1 (lowDigitExtension G) := by
  exact ⟨IsBoundedWeight.const 1, hG.eqvReflInd h, by simpa using hG.eqvReflEqv h,
      fun L hL => by simp [(hG.matrixIdentity_57 h hL).1],
    by rw [O.xLeExp h hG (zModNeZero_2 0), zModEqFinsupp, one_smul], fun L hL => (hG.matrixInProof_207 h hL).1⟩
variable {O} {ϱ realInProof_38 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : PrimePowerFiltrationRule W (j + 1)}
theorem Lift.submoduleZModEqZMod (hq : O.Lift ϱ γ q) {a : VectorModPow p j} (ha : reduceModP a ≠ 0) :
    O.embed (q (evenForm a)) = ϱ • O.G' a ⊞₂ O.Z.F γ (reduceModP a) := by
  obtain ⟨g, rfl⟩ := finrankIdentityEqA ha
  have e := fun {x : PrimePowerFiltrationRule W (j + 1)} (hx : Eqv x) => ((O.T.stepEq g _).trans (congrArg O.T.embed.mapFiltration
    ((subgroupZModEqMatrixZMod g _).trans (hx.matrixZModEqSubmoduleZMod g (zModNeZero_2 0))))).symm
  exact (e hq.isCenteredEquivariant.eqv).trans ((congrArg _ hq.embed_eq).trans ((coneIdentity _ _ _ _).trans (congrArg₂
      (· ⊞₂ ·) ((coneIdentity_2 _ _ _ _).trans
    (congrArg _ (e (hG.matrixGtIndicatorBase h j.le_succ).1.eqv).symm))
    (by rw [← zModEqFinsupp (j := j) 0]; exact O.actEqMove h hG hq.isBoundedWeight g (zModNeZero_2 0)))))
theorem Lift.finsuppSingle_2 (hq : O.Lift ϱ γ q) (g : stableGLModPow p j) (i : ℕ) : AtTopMatrixCondition G g (Finsupp.single i ϱ) (q (evenForm
    (column g i))) := by
  exact finsuppSingle_4 h hG g i hq.isCenteredEquivariant.eqv hq.le hq.conePairing_up_eq
private theorem Lift.zModIff (hq : O.Lift ϱ γ q) : q (evenForm (basisVec 0)) ∈ subInProof_15 G 1 := by
  simpa only [finrankLeTotalDegree] using (hq.finsuppSingle_2 h hG 1 0).zModIff
theorem Lift.lowIdentity (hq : O.Lift ϱ γ q) (hq' : O.Lift realInProof_38 γ' q') {L} (hL : IsUniformLocal L) :
    conePairing (q L) (q' L) = ϱ * realInProof_38 * (j * windowMass η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂logMeasure p := by
  have pl := O.matrixIdentity_230 h hG (O.subgroupZModEvalIff h hG 1 hq.isBoundedWeight finsuppNeZero_2) (O.subgroupZModEvalIff h hG 1 hq'.isBoundedWeight finsuppNeZero_2) ϱ realInProof_38
  simp only [finrankLeTotalDegree] at pl
  rw [Eqv.lowIdentity hq.isCenteredEquivariant.eqv hq'.isCenteredEquivariant.eqv (submoduleZModSubmoduleSubfield 0) hL, ← O.matrixIdentity_227 h hG (hq.zModIff h hG) (hq'.zModIff h hG),
    hq.embed_eq, hq'.embed_eq, pl.1, O.Z.matrixEqIntegral hq.isBoundedWeight hq'.isBoundedWeight finsuppNeZero_2, O.castGtNeSec h hG]
theorem Lift.distIdentity_11 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') {L} (hL : IsUniformLocal L) :
    dist (q L) (q' L) = dist (liftDigitFiltration D η l j ϱ γ L) (liftDigitFiltration D η l j ϱ γ' L) := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero]
  simp only [integrableOnEqIoi, ← matrixEqPow, hq.lowIdentity h hG hq hL, hq'.lowIdentity h hG hq' hL,
      hq.lowIdentity h hG hq' hL,
    matrixEqMeasure h hq.isBoundedWeight hq.isBoundedWeight hL, matrixEqMeasure h hq'.isBoundedWeight hq'.isBoundedWeight hL, matrixEqMeasure h hq.isBoundedWeight hq'.isBoundedWeight hL]
theorem Lift.isomorphicImpl (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (e : γ =ᵐ[logMeasure p] γ') {L}
    (hL : IsUniformLocal L) :
    q L = q' L := by
  rw [← dist_eq_zero, hq.distIdentity_11 h hG hq' hL, ← pow_eq_zero_iff two_ne_zero,
    distEqMeasure hq.isBoundedWeight hq'.isBoundedWeight hL h, integralEqZero_5 e]
theorem Lift.mvPolynomialIdentity (hq : O.Lift ϱ γ q) (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : IsUniformLocal L) :
    q (fun ω => β * L ω) = q L := by
  have hd : digitAt p 0 (β : ZMod (p ^ (j + 1))) ≠ 0 := by
    rw [zModIdentity_8]; exact (β.isUnit.map (ZMod.castHom _ (ZMod p))).ne_zero
  set a : VectorModPow p j := (β : ZMod (p ^ (j + 1))) • basisVec 0 with singleIdentity
  have ha : reduceModP a ≠ 0 := by rw [singleIdentity, zModIdentity_11, zModEqFinsupp]; exact smul_ne_zero hd finsuppNeZero_2
  have fa : evenForm a = fun ω => β * evenForm (basisVec 0 : VectorModPow p j) ω := by rw [singleIdentity]; exact mulEqMvPolynomial (ι := evenEmbedding) _ _
  obtain ⟨g, hg⟩ := finrankIdentityEqA ha
  have measureInProof_2 : q (evenForm a) ∈ subInProof_15 G 1 := hg ▸ (AtTopMatrixCondition.congr h hG (hq.finsuppSingle_2 h hG g 0) (by
    rw [heightLeConstantSizeC, heightLeConstantSizeC, hg, finrankLeTotalDegree, fa, leAntisymmSetoidBoundEq (fun _ _ e => congrArg (β.1 * ·) e)
      fun _ _ e => (Units.mul_right_inj β).1 e] : _ = AddSubmonoidIsFormCondition W evenEmbedding 1 (Finsupp.single 0 ϱ))).zModIff
  obtain ⟨σ, rfl⟩ := IsUniformLocal.conj (submoduleZModSubmoduleSubfield (j := j) 0) hL
  rw [← hq.isCenteredEquivariant.eqv σ _ (submoduleZModSubmoduleSubfield 0), show (fun ω => β.1 * moveVar σ (evenForm (basisVec 0 : VectorModPow p j)) ω) = moveVar σ
      (evenForm a) by
    rw [fa]; rfl, ← hq.isCenteredEquivariant.eqv σ _ (submoduleZMod_15 ha), O.uIdentity_3 h hG measureInProof_2 (hq.zModIff h hG) (by
    rw [hq.submoduleZModEqZMod h hG ha, hq.embed_eq, LiftingModel.G', LiftingModel.G', fa,
      (hG.matrixGtIndicatorBase h j.le_succ).2.2.2.1 β _ (submoduleZModSubmoduleSubfield 0), singleIdentity, zModIdentity_11, zModEqFinsupp,
          O.Z.smulEqSmulEq hq.isBoundedWeight hd])]
set_option linter.unusedSectionVars false in
theorem Lift.smul (hq : O.Lift ϱ γ q) (c : ℝ≥0) : O.Lift (c * ϱ) (c • γ) fun E => c • q E := by
  exact ⟨hq.isBoundedWeight.smul c, ⟨hq.isCenteredEquivariant.eqv.smul c, fun E hE u hu =>
      (matrixIdentity_4 c _ _).trans_le (mul_nonpos_of_nonneg_of_nonpos c.2 (hq.isCenteredEquivariant.isCentered E hE u hu))⟩,
    by simpa only [smul_smul] using hq.le.smul c,
    fun L hL => by rw [matrixIdentity_4, hq.conePairing_up_eq L hL]; push_cast; ring,
    by beta_reduce; rw [O.huMatrixEq c, hq.embed_eq, boxIdentity, smul_smul, O.Z.smulEq hq.isBoundedWeight c finsuppNeZero_2],
    fun L hL => by
      rw [starIdentity_5 hq.isBoundedWeight hL c]
      exact (distMeasureIdentity _ _ _ c).trans (by rw [(hq.isAsymptotic_digitFiltration L hL : asymptoticDist _ _ _ = 0), mul_zero])⟩
private theorem Lift.matrixInProof_149 (hq : O.Lift ϱ γ q) (hq' : O.Lift realInProof_38 γ' q') {L} (hL : IsUniformLocal L) :
    IsAsymptotic (truncEntropySum W (j + 1) L) (q L ⊞₂ q' L) (liftDigitFiltration D η l j (ϱ + realInProof_38) (γ + γ') L) := by
  obtain ⟨_, hB⟩ := hL.existsIndRangeIdentity
  have k := matrixSpanRange (D := D) hL hB
  rw [totalDegreeLeA hq.isBoundedWeight hq'.isBoundedWeight hL]
  exact (matrixInProof_107 k.1 (k.2.2.2.1 _ (exactsConst hq.isBoundedWeight)) (k.2.2.2.1 _
      (exactsConst hq'.isBoundedWeight))
    (hq.isAsymptotic_digitFiltration L hL) (hq'.isAsymptotic_digitFiltration L hL)).2 ((matrixEqMeasure h hq.isBoundedWeight hq'.isBoundedWeight hL).trans
        (hq.lowIdentity h hG hq' hL).symm).le
theorem Lift.box (hq : O.Lift ϱ γ q) (hq' : O.Lift realInProof_38 γ' q') : O.Lift (ϱ + realInProof_38)
    (γ + γ') fun E => q E ⊞₂ q' E := by
  have hN : ∀ L, IsUniformLocal L → IsPolarToInvariants (q L ⊞₂ q' L) := fun L hL =>
    matrixCondition_58 hL h (hq.isBoundedWeight.add hq'.isBoundedWeight) (hq.matrixInProof_149 h hG hq' hL)
  have pl := O.matrixIdentity_230 h hG (O.subgroupZModEvalIff h hG 1 hq.isBoundedWeight finsuppNeZero_2) (O.subgroupZModEvalIff h hG 1 hq'.isBoundedWeight finsuppNeZero_2) ϱ realInProof_38
  simp only [finrankLeTotalDegree] at pl
  refine ⟨hq.isBoundedWeight.add hq'.isBoundedWeight, ⟨hq.isCenteredEquivariant.eqv.box hq'.isCenteredEquivariant.eqv, hN⟩, fun E E' hE => ?_, fun L hL => ?_,
    ?_, fun L hL => hq.matrixInProof_149 h hG hq' hL⟩
  · have hS : IsUniformLocal (pairVariables (fun ω => E ω + E' ω) E') := hE.addGt id
    have pr := fun {Z} (hZImpl : IsUniformLocal (pairVariables Z E')) => distIdentity_2 hZImpl.pEqZero (hq.isCenteredEquivariant.isCentered _ hZImpl.computableGt)
      (hq'.isCenteredEquivariant.isCentered _ hZImpl.computableGt) (hN _ hZImpl.computableGt) (hq.isCenteredEquivariant.eqv.aevalEqU hZImpl.computableGt) (hq'.isCenteredEquivariant.eqv.aevalEqU hZImpl.computableGt)
      ((eqvSubmodule.smul ϱ).aevalEqU hE.snd) ((eqvSubmodule.smul realInProof_38).aevalEqU hE.snd)
    beta_reduce
    rw [← addIdentity_5, ← (pr hS).2.2, ← (pr hE).2.2, hq.le E E' hE, hq'.le E E' hE]
  · obtain ⟨_, hB⟩ := hL.existsIndRangeIdentity
    have k := matrixSpanRange (D := D) hL hB
    have u := (matrixInProof_107 k.1 (k.2.2.2.1 _ (exactsConst (hq.isBoundedWeight.add hq'.isBoundedWeight)))
      (k.2.2.2.1 _ (exactsConst (ϱ := 1) (IsBoundedWeight.const 0)))
      (hq.matrixInProof_149 h hG hq' hL) (hG.matrixInProof_207 h hL).2).1.trans_eq
      (matrixEqMeasure (γ' := 0) h (hq.isBoundedWeight.add hq'.isBoundedWeight) (IsBoundedWeight.const 0) hL)
    have lo := matrixBound (G.up (j + 1) L) (q L) (q' L)
    rw [matrixIdentity (G.up _ L) (q L), matrixIdentity (G.up _ L) (q' L), matrixIdentity (G.up _ L), hq.conePairing_up_eq L hL,
      hq'.conePairing_up_eq L hL] at lo
    simp at u; push_cast; ring_nf at u lo ⊢; linarith
  · beta_reduce
    rw [O.huMatrixEq_2 h hG (hq.zModIff h hG) (hq'.zModIff h hG), hq.embed_eq, hq'.embed_eq, pl.2,
        O.Z.addIdentity_13 hq.isBoundedWeight hq'.isBoundedWeight finsuppNeZero_2]
theorem existsLift_2 {hZeroGe_2 : ℕ → ℝ → ℝ≥0} {qs : ℕ → PrimePowerFiltrationRule W (j + 1)} (hq : ∀ n, O.Lift ϱ (hZeroGe_2 n)
    (qs n))
    (hγ : IsBoundedWeight p γ) (e : Tendsto (fun n => ∫ μ, ((hZeroGe_2 n μ : ℝ) - γ μ) ^ 2 ∂logMeasure p) atTop (𝓝 0)) :
    ∃ q, O.Lift ϱ γ q := by
  have dl := fun {L} (hL : IsUniformLocal L) => tendstoAtTop_12 e fun n => distEqMeasure (D := D) (ϱ := ϱ)
      (j := j) (hq n).isBoundedWeight hγ hL h
  have ql := fun {L} (hL : IsUniformLocal L) => tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff.2 fun ε hε => (Metric.cauchySeq_iff.1 (dl hL).cauchySeq ε hε).imp
      fun _ hN m hm n hn => ((hq m).distIdentity_11 h hG (hq n) hL).trans_lt (hN m hm n hn)))
  have finrankEqProd := fun {L} (hL : IsUniformLocal L) => leAntisymmGeOfTendsto (ql hL) (dl hL) fun n => (hq n).isAsymptotic_digitFiltration _ hL
  refine ⟨fun L => limUnder atTop (qs · L), hγ, ⟨fun g E hE => ?_, fun E hE => matrixCondition_58 hE h hγ
      (finrankEqProd hE)⟩,
    fun E E' hE => ?_, fun L hL => ?_, ?_, fun L hL => finrankEqProd hL⟩
  · exact ((((isometry_smul _ g).continuous.tendsto _).comp (ql hE)).congr
      fun n => (hq n).isCenteredEquivariant.eqv g E hE).limUnder_eq.symm
  · exact tendsto_nhds_unique (tendstoGeDist (ql (hE.addGt id).computableGt) tendsto_const_nhds)
      ((tendstoGeDist (ql hE.computableGt) tendsto_const_nhds).congr fun n => ((hq n).le E E' hE).symm)
  · exact tendsto_nhds_unique (tendstoGtLim (ql hL) _)
      (tendsto_const_nhds.congr fun n => ((hq n).conePairing_up_eq L hL).symm)
  · exact tendsto_nhds_unique (O.T.embed.lipschitzWithInProof_2.continuous.tendsto _ |>.comp (ql (submoduleZModSubmoduleSubfield 0)))
      ((tendstoGeDist tendsto_const_nhds (tendstoAtTop_12 e fun n => by
        rw [O.Z.distEqIntegral_3 (hq n).isBoundedWeight hγ finsuppNeZero_2, O.castGtNeSec h hG])).congr fun n => (hq n).embed_eq.symm)
theorem Lift.eNNRealLeMetric (hq : O.Lift ϱ γ q) {L} (hL : IsUniformLocal L) :
    conePairing (entropyFiltration W L) (q L) = ϱ * (j * windowMass η) + ∫ μ, (γ μ : ℝ) ∂logMeasure p := by
  have top := (submoduleZModFinrankIdentity_2 (p := p) (j := j) 1 0).top (W := W)
  have addMembership := (finsuppGeSubmoduleZMod_2 h hG 1 0).zModIff
  have subsetAdjoinInlMem := (monoOffPar h hG 1 (Finsupp.single 0 (-1))).zModIff
  have mG := (finsuppGeSubmoduleZMod h hG 1 0).zModIff
  have finsuppAntidiagIffDegree := O.matrixIdentity_7 h hG hq.isBoundedWeight 0 0
  rw [finsuppIdentity_8] at subsetAdjoinInlMem
  simp only [finrankLeTotalDegree] at top addMembership mG
  rw [← top] at addMembership
  have o := O.huMatrixEq_2 h hG subsetAdjoinInlMem addMembership
  rw [spanRangeEqZero] at o
  rw [Eqv.lowIdentity eqvSubmodule hq.isCenteredEquivariant.eqv (submoduleZModSubmoduleSubfield 0) hL, ← top, ← O.matrixIdentity_227 h hG addMembership (hq.zModIff h hG), hq.embed_eq,
    RadialMetricAction.IdealIndRenameBindData.matrixIdentity_15 ((boxMidIdentityEq _ _).trans (o.symm.trans O.T.embed.valueEqZero_66))
        (RadialMetricAction.IdealIndRenameBindData.smul ?_ ϱ) ?_, matrixIdentity_2,
    O.matrixIdentity_227 h hG addMembership mG, finsuppAntidiagIffDegree.1, if_pos rfl, top, (hG.matrixGtIndicatorBase h j.le_succ).2.2.2.2.1 _ (submoduleZModSubmoduleSubfield 0),
        O.castGtNeSec h hG]
  · rw [RadialMetricAction.IdealIndRenameBindData, O.matrixIdentity_227 h hG mG addMembership, O.matrixIdentity_227 h hG mG subsetAdjoinInlMem, add_comm]
    exact topInProof_9 (((hG.matrixGtIndicatorBase h j.le_succ).1.eqv.aevalEqU (submoduleZModSubmoduleSubfield 0)).on (le_of_eq
        (submoduleZModFinrankIdentity_2 1 0).symm))
  · rw [RadialMetricAction.IdealIndRenameBindData, matrixIdentity, matrixIdentity _ (O.embed _), finsuppAntidiagIffDegree.1, finsuppAntidiagIffDegree.2, add_neg_cancel]
end LiftingModel

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
