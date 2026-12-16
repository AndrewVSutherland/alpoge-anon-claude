module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.OnePointInfty

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
open RadialMetricAction IsCompleteCAT0 BinaryForms PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {G B L Z : PointHyperplaneModel a} {w η : MonotoneCharZeroCondition p M}
structure ArithmeticAllDegreesFormCondition_28 (L G : PointHyperplaneModel a) (η : MonotoneCharZeroCondition p M) : Prop where
  fin : η.MatrixSubmonoidEndCondition
  powEqFinrank : radius η ^ 2 = pairing G G / 2
  full : ∀ s, submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (G.pointFiltration s) η = pairing G G / 2
  con : ∀ s, submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (L.pointFiltration s) η = pairing L G / 2
  dg : η.ringHomEqSupport = pairing L G
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem injectiveFieldIdentity {s t : OnePoint (ZMod p)} (h : s ≠ t) : onePointEmbedding (K := K) p s ≠ onePointEmbedding p t :=
  (onePointEmbedding p).injective.ne h
namespace ArithmeticAllDegreesFormCondition_28
theorem fieldIdentity (h : ArithmeticAllDegreesFormCondition_28 L G η) {s t u} (hst : s ≠ t) (hsuImpl : s ≠ u) (htu : t ≠ u) :
    Frame η (onePointEmbedding p s) (onePointEmbedding p t) (onePointEmbedding p u) (L.pointFiltration s) (L.pointFiltration t) (G.pointFiltration u) :=
  ⟨injectiveFieldIdentity hst, injectiveFieldIdentity hsuImpl, injectiveFieldIdentity htu, L.setoidInProof_4 hst, h.fin, by linarith [h.con s, h.con t, h.dg],
    by linarith [setoidEqPow G u, h.powEqFinrank, h.full u]⟩
theorem ringHomBound (h : ArithmeticAllDegreesFormCondition_28 L G η) (s) : η.ringHomBound (onePointEmbedding p s) = G.pointFiltration s :=
  zIdentity_19 (by linarith [setoidEqPow G s, h.powEqFinrank, h.full s])
theorem subIdentity_13 (h : ArithmeticAllDegreesFormCondition_28 L G η) (hZImpl : Compatible Z L) (s) :
    submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (Z.pointFiltration s) η = pairing L G / 2 - submonoidInProof_7 Z L G := by
  obtain ⟨t, u, hst, hsuImpl, htu⟩ := encodeIff s
  rw [(h.fieldIdentity hst hsuImpl htu).subIdentity_13 (setoidInProof_6 hZImpl hst), h.con, submonoidEqMatrix Z L G hst hsuImpl htu]
  ring
theorem finsuppIdentity_4 (h : ArithmeticAllDegreesFormCondition_28 L G η) (hZImpl : Compatible Z L) :
    asIdealEqP Z η = (p - 1) * pairing L G / 2 - (p + 1) * submonoidInProof_7 Z L G := by
  rw [CosSinDistCondition.finsuppIdentity_4, Finset.sum_congr rfl fun s _ => h.subIdentity_13 hZImpl s, coeffEqRange, h.dg]
  ring
end ArithmeticAllDegreesFormCondition_28
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem mulIdentity_709 {x : OnePoint (ZMod p) → ℝ} {n D : ℝ} (hx : ∀ s, x s ≤ n)
    (hD : ∀ s t, s ≠ t → x s + x t ≤ D)
    (h : (p - 1) * n ≤ ∑ s, x s - D) : (∀ s, x s = n) ∧ D = 2 * n := by
  classical
  have hallImpl : ∀ r, x r = n := fun r => by
    obtain ⟨s, t, hrs, hrtImpl, hst⟩ := encodeIff r
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {r, s, t})
      fun v _ _ => sub_nonneg.2 (hx v)
    rw [Finset.sum_insert (by simp [hrs, hrtImpl]), Finset.sum_pair hst, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, onePointIdentity, nsmul_eq_mul] at this
    push_cast at this
    linarith [hD s t hst, hx r]
  obtain ⟨s, t, -, -, hst⟩ := encodeIff (OnePoint.infty : OnePoint (ZMod p))
  rw [Finset.sum_congr rfl fun s _ => hallImpl s, coeffEqRange] at h
  exact ⟨hallImpl, by linarith [hD s t hst, hallImpl s, hallImpl t]⟩
theorem polynomialEqZero_2 (hL : L.IsStarExtremal) :
    ∃ w : MonotoneCharZeroCondition p M, ArithmeticAllDegreesFormCondition_28 L L w ∧ ((p : ℝ≥0) - 1) • w = aevalEqAlgebraMap L := by
  have hc : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by
    rw [NNReal.coe_sub (by exact_mod_cast (Fact.out : p.Prime).one_le), NNReal.coe_natCast,
      NNReal.coe_one]
  have hc0 : (p : ℝ≥0) - 1 ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hc]
    exact ne_of_gt (by linarith [pBound (p := p)])
  set w := ((p : ℝ≥0) - 1)⁻¹ • aevalEqAlgebraMap L
  have hU := (setoidIff_3 L).1 hL
  have hfin : w.MatrixSubmonoidEndCondition := (univLab L).fin.smul _
  have hLe_49 : radius w ^ 2 = pairing L L / 2 := by
    rw [valuationIdentity_3, powEqCard, hU, ← mul_assoc, NNReal.coe_inv, hc,
      inv_mul_cancel₀ (by linarith [pBound (p := p)]), one_mul, setoidEqPow]
  have hd : w.ringHomEqSupport = (((p : ℝ≥0) - 1)⁻¹ : ℝ≥0) * (aevalEqAlgebraMap L).ringHomEqSupport := by
    simp only [w, submonoidEnd.ringHomEqSupport, submonoidEnd.matrixIdentity_64, ENNReal.toReal_mul, ENNReal.coe_toReal]
  have hdegImpl := powIdentity_55 L
  rw [finsuppIdentity_4, hU, mul_pow, setoidEqPow] at hdegImpl
  have hx : ∀ s, submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (L.pointFiltration s) w ≤ pairing L L / 2 := fun s => by
    linarith [submonoidEndLePow (onePointEmbedding p s) (L.pointFiltration s) w, setoidEqPow L s]
  obtain ⟨hallImpl, hD⟩ := mulIdentity_709 hx
    (fun s t hst => submonoidEndBound_10 (injectiveFieldIdentity hst) (L.setoidInProof_4 hst) hfin) (by
    simp only [w, submonoidEnd.mulIdentity_37, ← Finset.mul_sum, hd, ← mul_sub, hdegImpl, NNReal.coe_inv, hc]
    field_simp
    rfl)
  refine ⟨w, ⟨hfin, hLe_49, hallImpl, hallImpl, by rw [hD]; ring⟩, ?_⟩
  rw [_root_.smul_smul, mul_inv_cancel₀ hc0, _root_.one_smul]
section
variable (hw : ArithmeticAllDegreesFormCondition_28 L L w) (h : IsBoxSum G B L)
include h
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem addIdentity_383 :
    pairing L G = pairing G G + pairing B G ∧ pairing L B = pairing B G + pairing B B ∧ pairing L L = pairing L G + pairing L B := by
  have logMax_19 : Compatible G L := Le.topBoxCondition ⟨B, h⟩
  have hAlgebraMapIdentity_8 : Compatible B L := Le.topBoxCondition ⟨G, h.symm⟩
  refine ⟨h.tendstoGtAtTop_4 G.topConstSmul h.1.symm, ?_, ?_⟩
  · rw [h.tendstoGtAtTop_4 h.1 B.topConstSmul, matrixIdentityEq_4 G B]
  · rw [h.tendstoGtAtTop_4 logMax_19 hAlgebraMapIdentity_8, matrixIdentityEq_4 G L, matrixIdentityEq_4 B L]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem setoidIdentity_24 {c e} (hce : c ≠ e) : G.pointFiltration c = L.pointFiltration c ⊞₂ B.pointFiltration e := by
  obtain ⟨h₁, h₂, h₃⟩ := addIdentity_383 h
  have hsq : radius (L.pointFiltration c ⊞₂ B.pointFiltration e) ^ 2 = pairing G G / 2 := by
    rw [powEqMatrix, setoidEqPow, setoidEqPow, matrixIdentity_161 (Le.topBoxCondition ⟨G, h.symm⟩).symm hce]
    linarith
  refine wIdentity (le_of_eq ((sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).1
    (by rw [hsq, setoidEqPow]))) ?_
  rw [hsq, matrixIdentity_193 (Le.topBoxCondition ⟨B, h⟩), matrixIdentity_161 h.1 hce, matrixIdentityEq_4 G L, matrixIdentityEq_4 G B]
  linarith
include hw
theorem fieldIdentityEq (e) : conePairing w (submonoidEnd.coeffEqSupport _ (B.pointFiltration e)) = -pairing L B / 2 := by
  obtain ⟨t, u, het, heuImpl, htu⟩ := encodeIff e
  rw [(hw.fieldIdentity het heuImpl htu).matrixIdentity_67 (setoidInProof_6 (Le.topBoxCondition ⟨G, h.symm⟩) het),
    matrixIdentity_161 (Le.topBoxCondition ⟨G, h.symm⟩).symm heuImpl.symm]
theorem submonoidEndIdentity_18 (e) : radius (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e)) ^ 2 = pairing G G / 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := addIdentity_383 h
  rw [powEqMatrix, ← matrixEqPow (submonoidEnd.coeffEqSupport _ _), submonoidEnd.matrixIdentity_67, matrixEqPow, fieldIdentityEq hw h, hw.powEqFinrank,
    setoidEqPow]
  linarith
theorem frameInProof_74 {s e c} (constantZeroNumberField : s ≠ e) (hscImpl : s ≠ c) (qIdentity : e ≠ c) :
    Frame (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e)) (onePointEmbedding p s) (onePointEmbedding p e) (onePointEmbedding p c) (L.pointFiltration s) (L.pointFiltration e)
      (G.pointFiltration c) := by
  obtain ⟨h₁, h₂, h₃⟩ := addIdentity_383 h
  have hlowerEq := (Le.topBoxCondition ⟨G, h.symm⟩).symm
  have branchInProof_26 := matrixIdentityEq_4 G B
  have hfin := hw.fin.box (submonoidEndValuationBound (B.pointFiltration e))
  have key := submonoidEndBound_6 (injectiveFieldIdentity constantZeroNumberField) (injectiveFieldIdentity hscImpl) (injectiveFieldIdentity qIdentity) (L.pointFiltration s) (L.pointFiltration e) (G.pointFiltration c)
    (B.pointFiltration e) hw.fin
  have hc := submonoidEnd.addBound_8 w (onePointEmbedding p c) (L.pointFiltration c) (B.pointFiltration e)
  rw [← setoidIdentity_24 h qIdentity.symm, hw.con, matrixIdentity, fieldIdentityEq hw h] at hc
  rw [hw.con, hw.con, hw.dg, matrixIdentity_161 hlowerEq constantZeroNumberField, matrixIdentity_193 hlowerEq, matrixIdentity_161 h.1 qIdentity.symm] at key
  have two := submonoidEndBound_10 (injectiveFieldIdentity constantZeroNumberField) (L.setoidInProof_4 constantZeroNumberField) hfin
  have up := submonoidEndLePow (onePointEmbedding p c) (G.pointFiltration c) (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e))
  rw [setoidEqPow, submonoidEndIdentity_18 hw h] at up
  refine ⟨injectiveFieldIdentity constantZeroNumberField, injectiveFieldIdentity hscImpl, injectiveFieldIdentity qIdentity, L.setoidInProof_4 constantZeroNumberField, hfin, by linarith, ?_⟩
  rw [setoidEqPow, submonoidEndIdentity_18 hw h]
  linarith
theorem matrixBound_220 (e) : pairing L G / 2 ≤ conePairing w (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e)) := by
  obtain ⟨h₁, h₂, h₃⟩ := addIdentity_383 h
  linarith [matrixBound w w (submonoidEnd.coeffEqSupport _ (B.pointFiltration e)), matrixEqPow w, hw.powEqFinrank, fieldIdentityEq hw h e]
theorem frameEq (s e) : w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration s) = w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e) := by
  rcases eq_or_ne s e with rfl | constantZeroNumberField
  · rfl
  obtain ⟨c, hscImpl, qIdentity⟩ := sDistinct_4 s e
  have hcst := (frameInProof_74 hw h constantZeroNumberField hscImpl qIdentity).matrixIdentity_67 (setoidInProof_6 (Le.topBoxCondition ⟨G, h.symm⟩) constantZeroNumberField)
  rw [matrixIdentity_161 h.1 hscImpl.symm] at hcst
  have := matrixBound (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e)) w (submonoidEnd.coeffEqSupport _ (B.pointFiltration s))
  refine xEqY ?_
  rw [submonoidEndIdentity_18 hw h, submonoidEndIdentity_18 hw h, matrixIdentity]
  linarith [matrixBound_220 hw h e, matrixIdentity w (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e)), (addIdentity_383 h).1,
    matrixIdentityEq_4 G B]
theorem finBox (e) : ArithmeticAllDegreesFormCondition_28 L G (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e)) := by
  set ξ := w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e)
  have fr : ∀ {s t u}, s ≠ t → s ≠ u → t ≠ u →
      Frame ξ (onePointEmbedding p s) (onePointEmbedding p t) (onePointEmbedding p u) (L.pointFiltration s) (L.pointFiltration t) (G.pointFiltration u) :=
    fun hst hsuImpl htu => by have := frameInProof_74 hw h hst hsuImpl htu; rwa [frameEq hw h _ e] at this
  have full : ∀ s, submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (G.pointFiltration s) ξ = pairing G G / 2 := fun s => by
    obtain ⟨t, u, hst, hsuImpl, htu⟩ := encodeIff s
    have := (fr htu hst.symm hsuImpl.symm).full
    have up := submonoidEndLePow (onePointEmbedding p s) (G.pointFiltration s) ξ
    rw [setoidEqPow, submonoidEndIdentity_18 hw h] at this up
    linarith
  have con : ∀ s, submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (L.pointFiltration s) ξ = pairing L G / 2 := fun s => by
    obtain ⟨t, u, hst, hsuImpl, htu⟩ := encodeIff s
    have := (fr hst hsuImpl htu).subIdentity_13 (setoidInProof_6 (Le.topBoxCondition ⟨B, h⟩) hst)
    rw [full, ← neg_neg (conePairing _ _), ← submonoidEqMatrix G L G hst hsuImpl htu, submonoidIdentity, submonoidIdentity_2 h h.1.symm] at this
    linarith [(addIdentity_383 h).1]
  obtain ⟨t, u, hst, hsuImpl, htu⟩ := encodeIff (OnePoint.infty : OnePoint (ZMod p))
  have := (fr hst hsuImpl htu).dg
  have two := submonoidEndBound_10 (injectiveFieldIdentity hst) (L.setoidInProof_4 hst) (fr hst hsuImpl htu).fin
  exact ⟨(fr hst hsuImpl htu).fin, submonoidEndIdentity_18 hw h e, full, con, by linarith [con OnePoint.infty, con t]⟩
end
end ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
