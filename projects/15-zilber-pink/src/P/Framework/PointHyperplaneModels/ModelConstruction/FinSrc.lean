module

public import P.Framework.PointHyperplaneModels.ModelConstruction.TgtSrc
public import P.Framework.PointHyperplaneModels.CellDecompositions.ElimInrLeMatrix
public import P.Framework.PointHyperplaneModels.ModelConstruction.FinrankBound
import P.Framework.PointHyperplaneModels.ModelConstruction.CNonpos
import P.Framework.PointHyperplaneModels.ModelConstruction.IcoIsAlgClosed

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open PointHyperplaneModel PerfectRingSigTheory PerfectRingInfiniteTheory
private theorem tendstoGtHyperfilter_4 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
theorem valuationConditionLeMatrix (S : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) {X : PointHyperplaneModel S.src.a} {X' : PointHyperplaneModel S.tgt.a}
    (hX : S.d.NullCondition X X')
    (z : S.tgt.M.F) (hz : L2Filtration.PairingsCancelOnSteps X'.V X'.V' z) :
    ∃ (T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) (E : Ext S T) (Φ : ZModTailDistSigData (X.topNullCondition E.i) 0) (Ψ : ZModTailDistSigData (X.topNullCondition E.i).evalIdentity_3 0),
      Φ.ValuationCondition E.i ∧ conePairing (T.d.linearMapIff (T.src.a.smul (subgroupZMod_5 p 0 1) Ψ.sig)) (E.i'.linearMapIff z) ≤
        conePairing (T.d.linearMapIff Φ.sig) (E.i'.linearMapIff z) := by
  choose Φ Ψ pos var _ _ le using fun n : ℕ =>
    elimInrLeMatrix S.src.one S.d hX z hz (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := existsDiagAct (hyperfilter ℕ) S
  obtain ⟨Φ', -, ⟨hIdealIdentityIdentity, hΦ⟩, -, hpos, hvar⟩ := ZModTailDistSigData.existsLimSig E tendstoGtHyperfilter_4 Φ
  obtain ⟨toAffinePoint_50, -, ⟨hFinrankBoundEvalIdentity, hΨ⟩, -⟩ := ZModTailDistSigData.existsLimSig (E.finrankBound (rankLeMinpoly p)) tendstoGtHyperfilter_4 Ψ
  refine ⟨T, E.toExt, Φ', ?_⟩
  rw [← evalIdentityIdentity_18]
  refine ⟨toAffinePoint_50, ⟨fun Z => hpos Z (pos · Z), fun Y => hvar Y (var · Y)⟩, ?_⟩
  have mapDomainEqDegree : valuationPrimes (hyperfilter ℕ) fun n => S.src.a.smul (subgroupZMod_5 p 0 1) (Ψ n).sig :=
    hFinrankBoundEvalIdentity.valuationToNNRealCoe fun n => FiniteMassSubmoduleSystem.coneIdentity_3 _ _ _
  have lim : ∀ {x : ℕ → S.src.M.F}, valuationPrimes (hyperfilter ℕ) x →
      Tendsto (fun n => conePairing (S.d.linearMapIff (x n)) z) (hyperfilter ℕ)
        (𝓝 (conePairing (T.d.linearMapIff (E.U.lim x)) (E.i'.linearMapIff z))) :=
    fun hx => by
      rw [E.limIdentity_5 hx, E.limIdentity_4]
      exact E.U'.tendstoGtLim (fun _ => S.tgt.one) (hx.valuationToNNRealCoe fun n => matrixAntisymmEq_2 _ _) (valuationPrimes.const z)
  have L := (lim mapDomainEqDegree).sub tendstoGtHyperfilter_4
  rw [sub_zero, ← E.srcEqLim _ hFinrankBoundEvalIdentity] at L
  erw [hΦ, hΨ]
  exact le_of_tendsto_of_tendsto' L (lim hIdealIdentityIdentity) le
namespace SubringGenEvalCanData
variable (σ : SubringGenEvalCanData K p)
theorem powIdentity_51 {Y γ} (h : σ.SrcCompatAevalIffTgtData Y γ) : Y.S ^ 2 = γ.measureLogbPrime σ.B.m := by
  have hc : ∀ i k, Compatible (![Y, σ.X] i) (![Y, σ.X] k) := by
    simp [Fin.forall_fin_two, h.compat, h.compat.symm, PointHyperplaneModel.topConstSmul]
  choose Φ _ _ comapBoundZeroLeOneLe _ using fun n : ℕ =>
    matrixBound_54 σ.S.src.one ![Y, σ.X] hc 0 (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := existsDiagAct (hyperfilter ℕ) σ.S
  obtain ⟨Φ', -, -, hK, -⟩ := ZModTailDistSigData.existsLimSig E tendstoGtHyperfilter_4 Φ
  have sq := (σ.push E.toExt).tendstoAtTop_4 (h.push E.toExt) Φ' (hK σ.X (comapBoundZeroLeOneLe · 1) 2 le_rfl)
  rwa [starIdentityConeIdentityEq σ.S.src.one, SpectralRepresentation.evalIdentityEq] at sq
private theorem subMembershipIdentity_20 {l : ℝ≥0} (hl : LogbPrimePrimeCondition p σ.B.m l) (Φ : ZModTailDistSigData (l • σ.X) 0)
    (Ψ : ZModTailDistSigData (l • σ.evalIdentity_3.X) 0)
    (h : conePairing (σ.S.d.linearMapIff (σ.S.src.a.smul (subgroupZMod_5 p 0 1) Ψ.sig))
        (σ.B.subMembership (BoundedWeight.const l).smulLogbPrime (BoundedWeight.const l).logbPrimeSmul 0) ≤
      conePairing (σ.S.d.linearMapIff Φ.sig) (σ.B.subMembership (BoundedWeight.const l).smulLogbPrime (BoundedWeight.const l).logbPrimeSmul 0)) :
    σ.S.d.linearMapIff Φ.fromBlocksIdentity = σ.B.subMembership (BoundedWeight.const l).smulLogbPrime (BoundedWeight.const l).logbPrimeSmul 0 := by
  obtain ⟨n1, -, -, hsigImpl, matrixInProof_78⟩ := σ.evalRingHomIdentity hl Φ
  obtain ⟨-, -, -, hSrc_4, hEvalIdentity_88⟩ := σ.evalIdentity_3.evalRingHomIdentity (by simpa using hl) Ψ
  set γ := BoundedWeight.const (p := p) l
  have finrankEqSubmodule := subMembership_13 σ.B γ.smulLogbPrime γ.logbPrimeSmul zero_ne_one
  have mvPolynomialInProof_20 : σ.evalIdentity_3.B.subMembership γ.logbPrimeSmul γ.smulLogbPrime 1 = σ.B.subMembership γ.smulLogbPrime γ.logbPrimeSmul 1 := by
    simp only [SpectralRepresentation.subMembership, SpectralRepresentation.evalIdentityIdentity_9, evalIdentityIdentity, evalIdentityIdentity_3]
    exact boxMidIdentityEq _ _
  have e1 := (σ.B.subMembership_7 γ.logbPrimeSmul γ.smulLogbPrime 1).matrixBound (NegZeroBoxCondition.subMembership (fun δ => matrixInProof_78 δ 1 le_rfl) _ _).1
    (finrankEqSubmodule.subMembership _ _).1
  rw [← hsigImpl, (finrankEqSubmodule.subMembership _ _).2, add_zero] at e1
  rw [ZModSubAppLeComapData.zModEq] at h
  change conePairing (σ.S.tgt.a.smul _ (σ.evalIdentity_3.S.d.linearMapIff Ψ.sig)) _ ≤ _ at h
  rw [hSrc_4, mvPolynomialInProof_20, coneIdentityActIdentityEq, existsReflToRingEquiv] at h
  refine xEqY (le_of_eq ?_) ?_
  · rw [ZModSubAppLeComapData.linearMapIff, matrixIdentityLipschitzWithEq, n1, σ.powIdentity_51 (σ.constInProof_3 l), ← σ.B.subMembershipIdentity_10 σ.S.tgt.one γ 0,
      SpectralRepresentation.subMembershipEqIntegral, SpectralRepresentation.subMembershipEqIntegral]
    congr 1
    ext
    ring
  · rw [matrixIdentity, ← e1, matrixIdentity]
    refine le_trans ?_ h
    rw [matrixIdentity]
    refine le_trans (le_of_eq ?_) (matrixBound _ _ _)
    rw [matrixEqPow, ← sub_eq_iff_eq_add, sub_self, eq_comm, ← existsReflToRingEquiv, matrixIdentity_104, matrixIdentity, ← mvPolynomialInProof_20]
    exact (NegZeroBoxCondition.subMembership (B := σ.evalIdentity_3.B) (fun δ => hEvalIdentity_88 δ 1 le_rfl) _ _).2
theorem valuationConditionEqPush {l : ℝ≥0} (hl : LogbPrimePrimeCondition p σ.B.m l) :
    ∃ (T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) (E : Ext σ.S T) (Φ : ZModTailDistSigData ((l • σ.X).topNullCondition E.i) 0), Φ.ValuationCondition E.i ∧
      T.d.linearMapIff Φ.fromBlocksIdentity = (σ.push E).B.subMembership (BoundedWeight.const l).smulLogbPrime (BoundedWeight.const l).logbPrimeSmul 0 := by
  set γ := BoundedWeight.const (p := p) l
  have hc := fun δ => (σ.B.topBoxCondition δ γ).congr ⟨rfl, rfl⟩ (σ.B.constEqv l)
  obtain ⟨T, E, Φ, Ψ, good, le⟩ := valuationConditionLeMatrix σ.S (σ.aevalIff_3.smul l) (σ.B.subMembership γ.smulLogbPrime γ.logbPrimeSmul 0)
    ((l • σ.X').zeroNeOneSub.stepInProof
      (by simpa [pointVector, PointHyperplaneModel.f] using ((hc γ.smulLogbPrime).setoidInProof_5 (0 : ZMod p)).2.1)
      ((hc γ.logbPrimeSmul).setoidInProof_5 OnePoint.infty).2.2)
  obtain ⟨Φ₁, s₁, b₁⟩ := sigIdentity_3 (evalIdentityFinrankBoundEq_2 E.i l σ.X) Φ
  obtain ⟨Ψ₁, s₂, -⟩ :=
    sigIdentity_3 ((congrArg PointHyperplaneModel.evalIdentity_3 (evalIdentityFinrankBoundEq_2 E.i l σ.X)).trans (evalIdentityIdentity_6 l _)) Ψ
  have subMembership : (σ.push E).B.subMembership γ.smulLogbPrime γ.logbPrimeSmul 0 = E.i'.linearMapIff (σ.B.subMembership γ.smulLogbPrime γ.logbPrimeSmul 0) := by
    rw [SpectralRepresentation.subMembership, SpectralRepresentation.subMembership, SpectralRepresentation.evalIdentityFinrankBoundEq, SpectralRepresentation.evalIdentityFinrankBoundEq]
    exact (coneIdentity _ _ _ _).symm
  refine ⟨T, E, Φ, good, ?_⟩
  rw [← b₁]
  exact (σ.push E).subMembershipIdentity_20 (by simpa using hl) Φ₁ Ψ₁ (by rw [s₁, s₂, subMembership]; exact le)
private theorem genEqAeval {l : ℝ≥0} (hl : 0 < l) {G γ} (h : σ.SrcCompatAevalIffTgtData G γ) {C : ℝ≥0}
    (hG : Le G (C • σ.X)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ∃ Y₁ Y₂, IsBoxSum (l • σ.X) (ε • G) Y₁ ∧ IsBoxSum (ε • G) Y₂ (l • σ.X) ∧
      σ.SrcCompatAevalIffTgtData Y₁ ((BoundedWeight.const l).add (γ.smul ε)) ∧ σ.SrcCompatAevalIffTgtData Y₂ ((BoundedWeight.const l).logbPrime (γ.smul ε)) := by
  obtain ⟨R, hR⟩ := PerfectRingOnePointTheory.ptsLeEval γ
  filter_upwards [nhdsWithin_le_nhds
    (((show Continuous fun ε : ℝ≥0 => ε * (C + R) by fun_prop).tendsto' 0 0 (zero_mul _)).eventually
      (gt_mem_nhds hl))] with ε hε
  have hX := (σ.constInProof_3 l).compat.symm
  have hG' : Compatible (ε • G) σ.X := by simpa only [PointHyperplaneModel.xIdentity_5] using h.compat.symm.smul ε 1
  have hc := h.compat.smul l ε
  have cG : σ.S.d.NullCondition (ε • G) (σ.B.ofWeight (γ.smul ε)) := by
    have e := σ.B.smul ε γ (γ.smul ε) fun _ => rfl
    exact (h.aevalIff_3.smul ε).congr ⟨rfl, rfl⟩ ⟨e.1.symm, e.2.symm⟩
  have polynomialInProof_120 := (mul_le_mul_of_nonneg_left le_self_add zero_le').trans hε.le
  obtain ⟨Y₂, hPowBound_84⟩ :=
    (hG.smul ε).trans (by rw [PointHyperplaneModel.mulIdentity_29]; exact PointHyperplaneModel.actSmul σ.X polynomialInProof_120) hc.symm
  refine ⟨_, Y₂, boxConditionBox hc, hPowBound_84, ⟨((boxConditionBox hc).topBoxCondition hX hG').symm, ?_⟩,
    ⟨(hPowBound_84.topBoxCondition_2 hG' hX).symm, ?_⟩⟩
  · exact (σ.constInProof_3 l).aevalIff_3.mprInProof cG (boxConditionBox hc) (σ.B.add _ _ _ fun _ => rfl)
  · exact cG.differentiableGtEval (σ.constInProof_3 l).aevalIff_3 hPowBound_84 (σ.B.boxCondition_5 fun μ hμ => (add_tsub_cancel_of_le
    ((mul_le_mul_of_nonneg_left ((hR μ hμ).trans le_add_self) zero_le').trans hε.le)).symm)
theorem finSrc {l : ℝ≥0} (hl : LogbPrimePrimeCondition p σ.B.m l) {G γ} (h : σ.SrcCompatAevalIffTgtData G γ) {C : ℝ≥0}
    (hG : Le G (C • σ.X)) {N : FiniteMassSubmoduleSystem.{0} K} {a' : Action (eventuallyFixingGL p) N} (i : SubAppZModLeComapData σ.S.src.a a')
    (Φ : ZModTailDistSigData ((l • σ.X).topNullCondition i) 0) (hΦ : Φ.ValuationCondition i) :
    Φ.AtTopCondition_3 (G.topNullCondition i) 0 := by
  have hN : N.mass = 1 := (subAppEq_2 i.valueNonnegPolynomialLe.toLaxHom).trans σ.S.src.one
  have hc : Compatible (G.topNullCondition i) ((l • σ.X).topNullCondition i) :=
    (iffSetoidMatrix i).2 (by simpa only [PointHyperplaneModel.xIdentity_5] using h.compat.symm.smul 1 l)
  have := σ.B.fin
  have c0 : 2 * ((p : ℝ) + 1) * polynomialMvPolynomial_2 ((G.topNullCondition i).f 0) ((G.topNullCondition i).h 0) Φ.H₀ ≤ 0 := by
    refine cNonpos (D := 4 * ((p + 1) * radius ((G.topNullCondition i).f 0)) ^ 2)
      (tendstoConst σ.B.m σ.B.supp hl γ) ?_
    filter_upwards [σ.genEqAeval hl.1 h hG] with ε ⟨Y₁, Y₂, s₁, s₂, h₁, h₂⟩
    have b := powBoundInProof_319 hN (boxCondition_10 s₁ i) (boxCondition_10 s₂ i) (hΦ.2 Y₁) (hΦ.2 Y₂)
    rw [starIdentityConeIdentityEq σ.S.src.one, starIdentityConeIdentityEq σ.S.src.one, starIdentityConeIdentityEq σ.S.src.one, σ.powIdentity_51 h₁, σ.powIdentity_51 h₂,
      σ.powIdentity_51 (σ.constInProof_3 l), evalIdentityFinrankBoundEq_2 i ε G, polynomialMvPolynomial_2, PointHyperplaneModel.f, PointHyperplaneModel.h, nullConditionEq, smulEqEq,
      matrixIdentity_2, matrixIdentity_2, valuationIdentity_3] at b
    rw [polynomialMvPolynomial_2, PointHyperplaneModel.f, PointHyperplaneModel.h]
    nlinarith [b]
  have zero := nonpos_of_mul_nonpos_right c0 (by positivity)
  have h2 := sumMatrixInl hc (hΦ.1 (G.f 2)) (hΦ.1 (G.h 2))
  have hV := sumMatrixStep hc (by rw [(nullConditionEq_4 G i).1]; exact hΦ.1 G.V)
    (by rw [(nullConditionEq_4 G i).2]; exact hΦ.1 G.V')
  have o := eqOrNeElim (G.topNullCondition i) 0
  have h1 :=
    matrixBoundMatrix ((o.sEqStep _).2 (le_antisymm (o.matrixNonpos _) (by rw [polynomialMvPolynomial_2] at zero; linarith))) hV
  intro j hj
  interval_cases j
  · exact zero
  · exact valueNonpos_11 h1
  · exact valueNonpos_11 h2
end SubringGenEvalCanData

end ArithmeticProofFramework.ResidueGeometry
