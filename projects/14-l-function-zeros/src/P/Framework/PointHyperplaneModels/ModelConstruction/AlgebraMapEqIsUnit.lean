module

public import P.Framework.PointHyperplaneModels.CellDecompositions.ElimInrLeMatrix
public import P.Framework.PointHyperplaneModels.ModelConstruction.FinrankBound
public import P.Framework.PointHyperplaneModels.ModelConstruction.MatrixLeMul
public import P.Framework.PointHyperplaneModels.ModelConstruction.ExistsNullCondition2
public import P.Framework.PointHyperplaneModels.ModelConstruction.LeAntisymmSqLeSq
import P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero
import P.Framework.PointHyperplaneModels.ModelConstruction.PerfectRingEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open PointHyperplaneModel
private theorem powLeNorm {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ u w : X}
    (hu : radius u ^ 2 ≤ conePairing σ u) (hw : radius w ^ 2 ≤ conePairing σ w) (h : conePairing u w ≤ 0) :
    radius u ^ 2 + radius w ^ 2 ≤ radius σ ^ 2 := by
  nlinarith [matrixBound σ u w, powEqMatrix u w, (le_abs_self _).trans (matrixLeMul σ (u ⊞₂ w)),
    sq_nonneg (radius σ - radius (u ⊞₂ w)), valueNonneg σ, valueNonneg (u ⊞₂ w)]

open IsometryPerfectRingTheory in
theorem powBoundInProof_565 {valuationSubringRatFunc_4 O₁ : FamIsClosedIInterData K (eventuallyFixingGL p)} (j : SubAppZModLeComapData valuationSubringRatFunc_4.a O₁.a) (hc : SublatticeMemMemIsComplData valuationSubringRatFunc_4.a)
    {ι : Type} [Fintype ι] (𝒢 : ι → PointHyperplaneModel valuationSubringRatFunc_4.a) (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : FamIsClosedIInterData K (eventuallyFixingGL p)) (i : SubAppZModLeComapData O₁.a O₂.a) (Φ : ZModTailDistSigData (((𝒢 i₀).topNullCondition j).topNullCondition i) 0),
      (∀ k, Φ.AtTopCondition_3 (((𝒢 k).topNullCondition j).topNullCondition i) 0) ∧
      radius Φ.fromBlocksIdentity ^ 2 ≤ (((𝒢 i₀).topNullCondition j).topNullCondition i).S ^ 2 / 2 := by
  obtain ⟨T, ⟨E⟩⟩ := existsDiagAct (hyperfilter ℕ) O₁.dataAt
  choose Φ Ψ hst hLeadDistinct hCutEqMin using fun n : ℕ =>
    matrixBound_54 valuationSubringRatFunc_4.one 𝒢 h i₀ (Nat.one_div_pos_of_nat (n := n))
  have t0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨Φ', ⟨submoduleInProof_36, hu⟩, ⟨existsSubalgebraIsAlgebraic, hs⟩, hk, -⟩ :=
    ZModTailDistSigData.existsLimSig E t0 fun n => (Φ n).map valuationSubringRatFunc_4.one j
  obtain ⟨toAffinePoint_50, ⟨fderivEqAdd, hvImpl⟩, ⟨mapDomainEqDegree, hw⟩, -⟩ :=
    ZModTailDistSigData.existsLimSig (E.finrankBound (rankLeMinpoly p)) t0 fun n => (Ψ n).map valuationSubringRatFunc_4.one (j.finrankBound (rankLeMinpoly p))
  refine ⟨T.src, E.i, Φ', fun k => hk _ fun n => (Φ n).valuationConditionElimInr valuationSubringRatFunc_4.one j (hLeadDistinct n k), ?_⟩
  set g := subgroupZMod_5 p 0 1
  have tg : valuationPrimes (hyperfilter ℕ) fun n => O₁.a.smul g ((Ψ n).map valuationSubringRatFunc_4.one (j.finrankBound (rankLeMinpoly p))).fromBlocksIdentity :=
    valuationPrimes.valuationToNNRealCoe fderivEqAdd fun n => FiniteMassSubmoduleSystem.coneIdentity_3 _ _ _
  have hSrcEqLim : T.src.a.smul g toAffinePoint_50.fromBlocksIdentity = E.U.lim _ := hvImpl ▸ E.srcEqLim g fderivEqAdd
  have pr : ∀ n, conePairing ((Φ n).map valuationSubringRatFunc_4.one j).fromBlocksIdentity (O₁.a.smul g ((Ψ n).map valuationSubringRatFunc_4.one (j.finrankBound (rankLeMinpoly p))).fromBlocksIdentity) =
      conePairing (Φ n).fromBlocksIdentity (valuationSubringRatFunc_4.a.smul g (Ψ n).fromBlocksIdentity) := fun n => by
    rw [ZModTailDistSigData.sigEqSigEq, ZModTailDistSigData.sigEqSigEq]
    exact (congrArg _ (j.zModEq g _).symm).trans (matrixIdentity_146 j _ _)
  have hip : conePairing Φ'.fromBlocksIdentity (T.src.a.smul g toAffinePoint_50.fromBlocksIdentity) ≤ 0 := by
    refine le_of_tendsto_of_tendsto' (hu ▸ hSrcEqLim ▸ E.U.tendstoGtLim (fun _ => O₁.one) submoduleInProof_36 tg)
      (by have := t0.mul (E.U.tendstoGtLam (fun _ => O₁.one) fderivEqAdd); rwa [zero_mul] at this) fun n => ?_
    rw [pr, ZModTailDistSigData.sigEqSigEq, coneIdentityDistEqEq_2]
    exact (Φ n).matrixLeMul_5 valuationSubringRatFunc_4.one hc (hst n) (Ψ n)
  have hMulMemAdjoin : radius (T.src.a.smul g toAffinePoint_50.fromBlocksIdentity) ^ 2 ≤ conePairing Φ'.sig (T.src.a.smul g toAffinePoint_50.fromBlocksIdentity) := by
    rw [PerfectRingInfiniteTheory.coneIdentityActIdentityEq_2, ← toAffinePoint_50.matrixEqPow_9]
    refine le_of_tendsto_of_tendsto'
      (by have := (hw ▸ hvImpl ▸ E.U.tendstoGtLim (fun _ => O₁.one) mapDomainEqDegree fderivEqAdd).sub t0; rwa [sub_zero] at this)
      (hs ▸ hSrcEqLim ▸ E.U.tendstoGtLim (fun _ => O₁.one) existsSubalgebraIsAlgebraic tg) fun n => ?_
    simp only [ZModTailDistSigData.sigIdentity, ZModTailDistSigData.sigEqSigEq]
    change conePairing (j.linearMapIff _) (j.linearMapIff _) - _ ≤ conePairing (j.linearMapIff _) (O₁.a.smul g (j.linearMapIff _))
    rw [← j.zModEq, matrixIdentity_146, matrixIdentity_146]
    exact hCutEqMin n
  have key := powLeNorm (le_of_eq (Φ'.matrixEqPow_9).symm) hMulMemAdjoin hip
  have hΨ := toAffinePoint_50.powBoundInProof_176 T.src.one
  simp only [Φ'.sigEqPow T.src.one, PerfectRingInfiniteTheory.coneIdentityActIdentityEq_2, starIdentityConeIdentityEq O₁.one, starIdentityConeIdentityEq valuationSubringRatFunc_4.one,
    evalIdentityIdentity_16 valuationSubringRatFunc_4.one] at hΨ key ⊢
  linarith

theorem algebraMapEqIsUnit (O : FamIsClosedIInterData K (eventuallyFixingGL p)) {ι : Type} [Fintype ι] (𝒢 : ι → PointHyperplaneModel O.a)
    (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O' : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O'.a) (𝒢' : ι → PointHyperplaneModel O'.a) (P : PointHyperplaneModel O'.a),
      (∀ i, d.NullCondition (𝒢 i) (𝒢' i)) ∧ (∀ i, Compatible (𝒢' i) P) ∧ ExpSymCondition (𝒢' i₀) P := by
  obtain ⟨O₁, valuationSubringRatFunc_4, d, j, germInProof_17, hc, hd⟩ := existsNullCondition_5 O 𝒢 h
  obtain ⟨O₂, i, Φ, hk, hb⟩ := powBoundInProof_565 j hc germInProof_17
    (fun i k => (iffSetoidMatrix j).1 ((hd i).topBoxCondition (hd k) (h i k)).1) i₀
  obtain ⟨T, ⟨σ⟩⟩ := logBound_8 succSuccInjective O₂.dataAt
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ Φ₁, Φ₁ = Φ.map O₂.one σ.E.i := ⟨_, rfl⟩
  obtain ⟨hHbFinrankBound, c, b', hg, hb'⟩ := existsZModFix (T.src.finrankBound (valuationEqOne_7 p succSuccInjective)) Φ₁.b Φ₁.filterUpwardsIsAlgClosedEq
  obtain ⟨Q, hQ, signIdentity, hs, hdist, hLogIdentity_18⟩ :=
    Φ₁.appBound T.src.one
      (by rw [hΦ₁, ZModTailDistSigData.sigEqSigEq, IsometryPerfectRingTheory.coneIdentityDistEqEq_2, starIdentityConeIdentityEq O₂.one]; exact hb) c hg hb'
  obtain ⟨O', d', P, hP, coreInProof⟩ := SubDegLowFlagData.existsNullCondition_3 hHbFinrankBound Q signIdentity
  have step : ∀ k, ∃ G : PointHyperplaneModel O'.a,
      ((((d.trans i.valueNonnegPolynomialLe).trans σ.E'.i.valueNonnegPolynomialLe).trans c).trans d').NullCondition (𝒢 k) G ∧ Compatible G P ∧
      G.f 0 = d'.linearMapIff (c.linearMapIff (((((germInProof_17 k).topNullCondition j).topNullCondition i).topNullCondition σ.E.i).f 1)) ∧
      ((((germInProof_17 k).topNullCondition j).topNullCondition i).topNullCondition σ.E.i).S ≤ G.S := fun k => by
    obtain ⟨G', hc', hQ'⟩ := hLogIdentity_18 _ (hΦ₁ ▸ Φ.valuationConditionElimInr O₂.one σ.E.i (hk k))
    obtain ⟨G, hd', hP'⟩ := coreInProof G' hQ'
    have c3Impl := ((((hd k).trans (nullCondition_7 i _)).trans ((nullCondition_7 σ.E'.i _).congr ⟨rfl, rfl⟩
      (σ.comapAlgebraMap_2 _))).trans hc').trans hd'
    exact ⟨G, c3Impl, hP', by rw [hd'.1, hc'.1, coeffIdentity_10, addIdentity_72],
      ((finrankBoundIdentity_9 T.src.one _ succSuccInjective).symm.le.trans (matrixIdentitySetoidLe T.src.one hc')).trans
        (matrixIdentitySetoidLe hHbFinrankBound.one hd')⟩
  choose 𝒢' hcar hcomp hi₀ using step
  refine ⟨O', _, 𝒢', P, hcar, hcomp, leAntisymmSqLeSq O'.one (hcomp i₀)
    (x := ((((germInProof_17 i₀).topNullCondition j).topNullCondition i).topNullCondition σ.E.i).S ^ 2)
    (pow_le_pow_left₀ (valueNonneg _) (hi₀ i₀).2 2) ?_ ?_⟩
  · have hPv : ∀ s, P.F (pointVector s) = d'.linearMapIff (Q.F (pointVector s)) := fun s => hP _ (valueNeZero_5 s)
    have hR := matrixBound_16 hHbFinrankBound.one d'.toLaxHom fun s => Q.F (pointVector s)
    change _ ≤ matrixInProof_54 (fun s => P.F (pointVector s)) ^ 2
    rw [funext hPv, show P.f 0 = d'.linearMapIff (Q.F (e p 0)) from hP _ (valueNeZero_3 0), ZModSubAppLeComapData.linearMapIff,
      matrixIdentityLipschitzWithEq]
    exact hs.trans (pow_le_pow_left₀ (valueNonneg _) hR 2)
  · rw [(hi₀ i₀).1, show P.f 0 = d'.linearMapIff (Q.F (e p 0)) from hP _ (valueNeZero_3 0), ZModSubAppLeComapData.linearMapIff,
      ZModSubAppLeComapData.linearMapIff, ← matrixEq, ← hdist]
    exact pow_le_pow_left₀ dist_nonneg (by simpa using (lipschitzWithInProof_3 d'.toLaxHom).dist_le_mul _ _) 2

end ArithmeticProofFramework.ResidueGeometry
