module

public import P.Framework.PointHyperplaneModels.ModelConstruction.SigTail
import P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero
import P.Framework.PointHyperplaneModels.ModelConstruction.PerfectRingEq
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.LeCoeToNNRealMeasurableFst

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {I : Type} {𝒰 : Ultrafilter I}
open PointHyperplaneModel
def UltrafilterExtSrcClsData.finrankBound {G G' : Type} [Group G] [Group G'] {S T : MetricSpaceCountablePolynomialDep K G} (E : UltrafilterExtSrcClsData 𝒰 S T) (ρ : G' →* G) :
    UltrafilterExtSrcClsData 𝒰 (S.finrankBound ρ) (T.finrankBound ρ) :=
  { toExt := E.toExt.finrankBound ρ, U := E.U, U' := E.U', hAppEqCls := E.hAppEqCls, hAppEqCls_2 := E.hAppEqCls_2, grImpl := E.grImpl
    act := fun g => E.act (ρ g), act' := fun g => E.act' (ρ g) }
section Ultra
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem valuationPrimes.inlConditionLeDist {N : I → FiniteMassSubmoduleSystem.{0} K} (x : ∀ i, (N i).F) (A : ℝ≥0) :
    valuationPrimes 𝒰 fun i => (x i).truncate A :=
  AemeasurableMeasurableFstTheory.FilterDistCondition.lowLeRfl (.of_forall fun i => L2Filtration.lowIteEqLeft (x i) A)
theorem LieFinrankCondition.tendstoGtLam {N : I → FiniteMassSubmoduleSystem.{0} K} {Ω} (U : LieFinrankCondition 𝒰 N Ω) (h : ∀ i, (N i).mass = 1) {x}
    (hx : valuationPrimes 𝒰 x) : Tendsto (fun i => radius (x i)) 𝒰 (𝓝 (radius (U.lim x))) := by
  have hsq := (U.tendstoGtLim h hx hx).sqrt
  simpa only [matrixEqPow, Real.sqrt_sq (dist_nonneg : (0 : ℝ) ≤ dist _ _), radius] using hsq
namespace UltrafilterExtSrcClsData
variable {G : Type} [Group G] {S T : MetricSpaceCountablePolynomialDep K G} (E : UltrafilterExtSrcClsData 𝒰 S T) {x : I → S.src.M.F}
  (hx : valuationPrimes 𝒰 x)
include hx
theorem tendstoGtMatrix_17 (y : S.src.M.F) :
    Tendsto (fun n => conePairing (x n) y) 𝒰 (𝓝 (conePairing (E.U.lim x) (E.i.linearMapIff y))) := by
  rw [E.limIdentity_6]
  exact E.U.tendstoGtLim (fun _ => S.src.one) hx (valuationPrimes.const y)
theorem valuationPrimesEqLim_3 (y : S.src.M.F) :
    valuationPrimes 𝒰 (fun n => x n ⊞₂ y) ∧ E.U.lim (fun n => x n ⊞₂ y) = E.U.lim x ⊞₂ E.i.linearMapIff y := by
  rw [E.limIdentity_6]
  exact ⟨valuationPrimes.box (fun _ => S.src.one) hx (valuationPrimes.const y),
    E.U.limIdentity (fun _ => S.src.one) hx (valuationPrimes.const y)⟩
theorem tendstoGtLim_3 (y y' : S.src.M.F) :
    Tendsto (fun n => polynomialMvPolynomial_2 y y' (x n)) 𝒰 (𝓝 (polynomialMvPolynomial_2 (E.i.linearMapIff y) (E.i.linearMapIff y') (E.U.lim x))) :=
  ((E.tendstoGtMatrix_17 hx y).add (E.tendstoGtMatrix_17 hx y')).neg
theorem tendstoGtDist_3 (A : ℝ≥0) :
    Tendsto (fun n => dist (x n) ((x n).truncate A)) 𝒰 (𝓝 (dist (E.U.lim x) ((E.U.lim x).truncate A))) := by
  rw [← E.U.limIdentity_7 (fun _ => S.src.one) A hx]
  exact E.U.tendstoGtDist (fun _ => S.src.one) hx (valuationPrimes.inlConditionLeDist x A)
end UltrafilterExtSrcClsData
end Ultra
variable [IsAlgClosed K]
theorem tendstoGtMatrix_25 {N : I → FiniteMassSubmoduleSystem.{0} K} {Ω} (U : LieFinrankCondition 𝒰 N Ω) (h : ∀ i, (N i).mass = 1)
    (z : OnePoint (ZMod p) → ∀ i, (N i).F) (hz : ∀ s, valuationPrimes 𝒰 (z s)) :
    Tendsto (fun i => matrixInProof_54 fun s => z s i) 𝒰 (𝓝 (matrixInProof_54 fun s => U.lim (z s))) := by
  obtain ⟨V, -, hV⟩ := U.limIdentity_8 h
  have hy : ∀ v ∈ Finset.univ.map (onePointEmbedding (K := K) p), BinaryForms.FilterDistCondition 𝒰 (z (Function.invFun (onePointEmbedding p) v)) :=
    fun _ _ => hz _
  have ht := filterBoundCardGt p _ OnePoint.infty (fun i => (h i).le) _ hy
  have e := ultraUltrafilterGt p _ OnePoint.infty V (fun i => (h i).le) _ hy
  simp only [fun s => hV _ (hz s), hV _ ht] at e
  simpa only [matrixInProof_54, frobeniusLimitFp, e] using U.tendstoGtLam h ht
variable {S T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)} (E : UltrafilterExtSrcClsData 𝒰 S T) {X : PointHyperplaneModel S.src.a} {ε : I → ℝ}
open IsometryPerfectRingTheory
omit [IsAlgClosed K] in
private theorem ZModTailDistSigData.isAlgClosedTendstoEq {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} {η : ℝ} (Φ : ZModTailDistSigData X η)
    {j} (hj : j ≠ 0) : (Φ.H j).rankMeasure = Φ.H₀.rankMeasure := by
  obtain ⟨g, rfl⟩ := PerfectRingInfiniteTheory.zModIdentity_3 hj
  rw [← Φ.hToLinearMapIdentity g _ (valueNeZero_3 0)]
  exact FiniteMassSubmoduleSystem.coneIdentity_3 _ _ _
omit [IsAlgClosed K] in
private theorem valuationPrimesGt (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, ZModTailDistSigData X (ε n)) {j} (hj : j ≠ 0) :
    valuationPrimes 𝒰 fun n => (Φ n).H j := by
  refine valuationPrimes.valuationToNNRealCoe (x := fun n => (Φ n).H₀) (fun δ hδ => ?_) fun n => ZModTailDistSigData.isAlgClosedTendstoEq (Φ n) hj
  refine (valuationPrimes.const (𝒰 := 𝒰) X.onePointInfty_3 (δ / 2) (half_pos hδ)).imp fun A hA => ?_
  filter_upwards [hA, hε.eventually (eventually_le_nhds (half_pos hδ))] with n h₁ h₂
  linarith [(Φ n).tail A]
private theorem ZModTailDistSigData.limIdentity_14 (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, ZModTailDistSigData X (ε n)) :
    ∃ Φ' : ZModTailDistSigData (X.topNullCondition E.i) 0, ∀ j, Φ'.H j = E.U.lim fun n => (Φ n).H j := by
  have one : ∀ _ : I, S.src.M.mass = 1 := fun _ => S.src.one
  have t₀ := valuationPrimesGt hε Φ (valueNeZero_3 (p := p) 0)
  have hz := fun s =>
    E.valuationPrimesEqLim_3 (valuationPrimesGt hε Φ (valueNeZero_5 s)) (((p : ℝ≥0) / (p + 1)) • X.h 0)
  refine ⟨{
    H j := E.U.lim fun n => (Φ n).H j
    hToLinearMapIdentity g j hj := by
      rw [E.srcEqLim _ (valuationPrimesGt hε Φ hj)]
      exact congrArg E.U.lim (funext fun n => (Φ n).hToLinearMapIdentity g j hj)
    smulTopEq c j hc := congrArg E.U.lim (funext fun n => (Φ n).smulTopEq c j hc)
    tail A := by
      rw [aevalIdentityInfiniteEq, distIdentity_56, add_zero]
      exact le_of_tendsto_of_tendsto' (E.tendstoGtDist_3 t₀ A)
        (by simpa using tendsto_const_nhds.add hε) fun n => (Φ n).tail A
    norm := by
      rw [aevalIdentityInfiniteEq, coneIdentityDistEqEq_2]
      exact le_of_tendsto_of_tendsto' (((E.U.tendstoGtLam one t₀).sub_const _).abs) hε
        fun n => (Φ n).norm
    mean := le_of_tendsto_of_tendsto' (E.U.tendstoGtLim_2 one t₀).abs hε fun n => (Φ n).mean
    comapBoundZeroLeOneLe i hi := le_of_tendsto_of_tendsto' (E.tendstoGtLim_3 t₀ (X.f i) (X.h i)) hε
      fun n => (Φ n).comapBoundZeroLeOneLe i hi
    hMatrixBound_5 := by
      have := (((E.tendstoGtMatrix_17 t₀ (X.f 0)).add (E.tendstoGtMatrix_17 t₀ (X.f 1))).sub_const
        ((p + 1) * radius (X.f 0) ^ 2)).abs
      rw [show (X.topNullCondition E.i).f 0 = E.i.linearMapIff (X.f 0) from rfl, coneIdentityDistEqEq_2]
      exact le_of_tendsto_of_tendsto' this hε fun n => (Φ n).hMatrixBound_5
    finsuppEqAdd := by
      have key := le_of_tendsto_of_tendsto' tendsto_const_nhds
        (((tendstoGtMatrix_25 E.U one _ fun s => (hz s).1).pow 2).add hε) fun n => (Φ n).finsuppEqAdd
      simp only [fun s => (hz s).2, mvPolynomialIdentity_2] at key
      rw [aevalIdentityIdentity_25]
      simpa only [PointHyperplaneModel.f, PointHyperplaneModel.h, nullConditionEq_3, nullConditionEq_2, coneIdentityDistEqEq_2] using key }, fun _ => rfl⟩
theorem ZModTailDistSigData.existsLimSig (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, ZModTailDistSigData X (ε n)) :
    ∃ Φ' : ZModTailDistSigData (X.topNullCondition E.i) 0,
      (valuationPrimes 𝒰 (fun n => (Φ n).fromBlocksIdentity) ∧ Φ'.fromBlocksIdentity = E.U.lim fun n => (Φ n).fromBlocksIdentity) ∧
      (valuationPrimes 𝒰 (fun n => (Φ n).sig) ∧ Φ'.sig = E.U.lim fun n => (Φ n).sig) ∧
      (∀ G, (∀ n, (Φ n).AtTopCondition_3 G (ε n)) → Φ'.AtTopCondition_3 (G.topNullCondition E.i) 0) ∧
      (∀ Z, (∀ n, (Φ n).ElimInrCondition_2 (ε n) Z) → Φ'.ElimInrCondition_2 0 (E.i.linearMapIff Z)) ∧
      ∀ Y, (∀ n, (Φ n).elimInr (ε n) Y) → Φ'.elimInr 0 (Y.topNullCondition E.i) := by
  obtain ⟨Φ', latticeInProof_18⟩ := ZModTailDistSigData.limIdentity_14 E hε Φ
  have t₀ := valuationPrimesGt hε Φ (valueNeZero_3 (p := p) 0)
  have memSpanPair : Φ'.H₀ = E.U.lim fun n => (Φ n).H₀ := latticeInProof_18 _
  have tb := E.U.valuationPrimesEqLim (fun _ => S.src.one) (x := fun k n => (Φ n).H (e p k)) t₀
    (fun n => (Φ n).elimNeZero)
    (fun k n => ZModTailDistSigData.isAlgClosedTendstoEq (Φ n) (valueNeZero_3 k)) (by simp only [← latticeInProof_18]; exact Φ'.elimNeZero)
  have hb := E.valuationPrimesEqLim_3 tb.1 ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  have hs := E.valuationPrimesEqLim_3 t₀ ((((p : ℝ≥0) + 1) / 2) • X.V')
  refine ⟨Φ', ⟨hb.1, ?_⟩, ⟨hs.1, ?_⟩, fun G hG i hi => ?_, fun Z hZImpl hk => ?_, fun Y hY hk => ?_⟩
  · simp only [← latticeInProof_18] at tb
    simp only [ZModTailDistSigData.fromBlocksIdentity, ZModTailDistSigData.b]
    rw [hb.2, tb.2, mvPolynomialIdentity_2]
    rfl
  · simp only [ZModTailDistSigData.sig, hs.2, mvPolynomialIdentity_2, perfectRingEq, memSpanPair]
  · rw [memSpanPair]
    exact le_of_tendsto_of_tendsto' (E.tendstoGtLim_3 t₀ _ _) hε fun n => hG n i hi
  · have hk' : X.IsBalancedAt 0 Z := (coneInProof_4 E.i.hom (E.i.logLeNatAbs Unit)).1 hk
    simp only [nullConditionEq_3, matrixIdentity_146, coneIdentityDistEqEq_2, memSpanPair]
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (hε.mul_const _))
      (E.tendstoGtMatrix_17 t₀ Z) fun n => hZImpl n hk'
  · have hk' : X.IsBalancedAt 0 (Y.f 0) := (coneInProof_4 E.i.hom (E.i.logLeNatAbs Unit)).1 hk
    simp only [aevalIdentityIdentity_25, PointHyperplaneModel.f, PointHyperplaneModel.h, nullConditionEq_3, nullConditionEq_2, ← coneIdentityDistEqEq, coneIdentityDistEqEq_2, memSpanPair]
    refine le_of_tendsto_of_tendsto' (tendsto_const_nhds (f := (𝒰 : Filter I))) ?_ fun n => hY n hk'
    exact ((tendsto_const_nhds.add ((E.tendstoGtMatrix_17 t₀ _).const_mul _)).add
      tendsto_const_nhds).add (hε.mul_const _)
end ArithmeticProofFramework.ResidueGeometry
