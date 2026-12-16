import P.CanonicalClassInequality.NodeLengthInequality.ArithmeticFixedDegreeCondition
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves Parshin.NodalReduction
open scoped NNReal Matrix

namespace SubmoduleConditionMatrixCondition_2

variable {Ω : Type} [Field Ω] {r s : ℕ}

theorem basisFunEqA (a : Fin s → Ω) : ∑ i, a i • Pi.basisFun Ω (Fin s) i = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem univGt_13 (b : Valuation Ω ℝ≥0) :
    UnivSupCondition b (fun w : Fin s → Ω => Finset.univ.sup fun a => b (w a)) (Pi.basisFun Ω (Fin s)) := by
  intro a
  simp only [basisFunEqA]

theorem detLeOne (b : Valuation Ω ℝ≥0) (M : Matrix (Fin r) (Fin r) Ω) (hM : ∀ i j, b (M i j) ≤ 1) :
    b M.det ≤ 1 := by
  let M' : Matrix (Fin r) (Fin r) b.integer := fun i j => ⟨M i j, hM i j⟩
  have hM' : M = b.integer.subtype.mapMatrix M' := by
    ext i j
    rfl
  rw [hM', ← RingHom.map_det]
  exact M'.det.2

section NumberFieldFinrankCondition_13

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem univGt_14 : SubmoduleSpanCondition_2 (fun (b : FieldPointAbsoluteValueStrictData L t) (w : Fin s → Ω) => Finset.univ.sup fun a => b.1 (w a)) ⊤ := by
  refine ⟨fun b => ⟨s, Pi.basisFun Ω (Fin s), (Pi.basisFun Ω (Fin s)).span_eq, univGt_13 b.1⟩,
    GenElimCondition.numberFieldEqOne, s, Pi.basisFun Ω (Fin s), (Pi.basisFun Ω (Fin s)).span_eq, ?_,
    1, one_ne_zero, fun b _ => univGt_13 b.1⟩
  intro γ b b' algebraMapInProof_147 a
  simp only [basisFunEqA]
  exact Finset.sup_congr rfl fun i _ => algebraMapInProof_147 (a i)

theorem univGt_18 (k : NormValuationMeanVData) (h : ElimInrCondition L t) {ν : FieldPointAbsoluteValueStrictData L t → (Fin r → Ω) → ℝ≥0}
    (hν : SubmoduleSpanCondition_2 ν ⊤) (Ξ : Matrix (Fin s) (Fin r) Ω) :
    SubmoduleSpanCondition_2 (fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) ⊤ := by
  let g : (Fin r → Ω) →ₗ[Ω] (Fin r → Ω) × (Fin s → Ω) := LinearMap.prod LinearMap.id Ξ.mulVecLin
  have hP := ((k.degree L Ω t h (Fin r → Ω) (Fin s → Ω) (Fin r → Ω)).prod ν _ ⊤ ⊤ hν univGt_14).1
  have hG := (k.degree L Ω t h ((Fin r → Ω) × (Fin s → Ω)) (Fin r → Ω) (Fin r → Ω)).sub _ _
    (LinearMap.range g) hP (by rw [Submodule.prod_top]; exact le_top)
  have hQ := ((k.degree L Ω t h ((Fin r → Ω) × (Fin s → Ω)) (Fin r → Ω) (Fin r → Ω)).parEqShift _
    (LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω)) _ hG).1
  have hmapImpl : (LinearMap.range g).map (LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω)) = ⊤ := by
    rw [← LinearMap.range_comp]
    simp [g]
  rw [hmapImpl] at hQ
  refine hQ.congr fun b v _ => ?_
  unfold adjoinRootMaximalIdeal
  have hsetImpl : {x | ∃ w ∈ LinearMap.range g, LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω) w = v ∧
      (ν b w.1 ⊔ Finset.univ.sup fun a => b.1 (w.2 a)) = x} =
      {ν b v ⊔ Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)} := by
    ext x
    constructor
    · rintro ⟨w, ⟨z, rfl⟩, hz, rfl⟩
      simp only [g, LinearMap.fst_apply, LinearMap.prod_apply] at hz
      subst hz
      rfl
    · rintro rfl
      exact ⟨g v, ⟨v, rfl⟩, rfl, rfl⟩
  rw [hsetImpl, csInf_singleton]
  rfl

end NumberFieldFinrankCondition_13

theorem maxLeRange_4 (b : Valuation Ω ℝ≥0) (hN : ContinuousEtaleCoordinatesCondition Ω (Fin r → Ω) (Fin r → Ω) b)
    {n n' : (Fin r → Ω) → ℝ≥0} (hl : PeriodPairMatrixPrimData b n ⊤) (hl' : PeriodPairMatrixPrimData b n' ⊤) {m m' : Matrix (Fin r) (Fin r) Ω}
    (hm : ∀ v, n v ≤ 1 → v ∈ Submodule.span b.integer (Set.range m)) (hm' : ∀ j, n' (m' j) ≤ 1)
    (hdetImpl : m'.det ≠ 0) : drop n n' (⊤ : Submodule Ω (Fin r → Ω)) ≤ logLeNatAbs (b m'.det) - logLeNatAbs (b m.det) := by
  obtain ⟨r', e, c, hs, he, hce, hdrop⟩ := hN.common n n' ⊤ hl hl'
  have hr : r' = r := by
    have := PeriodPairMatrixPrimData.finrankIdentity_3 he hs
    rw [finrank_top, Module.finrank_fin_fun] at this
    exact this.symm
  subst hr
  rw [hdrop]
  have hc : ∀ k, c k ≠ 0 := by
    intro k hk
    have h1 : n' (c k • e k) = 1 := hce.apply k
    rw [hk, zero_smul, hce.toFunEqZero] at h1
    exact zero_ne_one h1
  have hx : ∀ j, ∃ x : Fin r' → Ω, ∑ k, x k • e k = m' j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (hs ▸ Submodule.mem_top)
  choose X hX using hx
  have hy : ∀ k, ∃ y : Fin r' → b.integer, ∑ l, y l • m l = e k := fun k =>
    (Submodule.mem_span_range_iff_exists_fun _).1 (hm _ (he.apply k).le)
  choose Y hY using hy
  let G : Matrix (Fin r') (Fin r') Ω := fun j k => X j k / c k
  let H : Matrix (Fin r') (Fin r') Ω := fun k l => (Y k l : Ω)
  have hG : ∀ j k, b (G j k) ≤ 1 := by
    intro j k
    have h1 := hce fun i => X j i / c i
    have h2 : ∑ i, (X j i / c i) • (c i • e i) = m' j := by
      rw [← hX j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, div_mul_cancel₀ _ (hc i)]
    rw [h2] at h1
    exact (Finset.le_sup (f := fun i => b (X j i / c i)) (Finset.mem_univ k)).trans (h1 ▸ hm' j)
  have hX' : Matrix.of X = G * Matrix.diagonal c := by
    ext j k
    rw [Matrix.of_apply, Matrix.mul_diagonal]
    exact (div_mul_cancel₀ _ (hc k)).symm
  have heImpl : Matrix.of e = H * m := by
    ext k l
    rw [Matrix.of_apply, ← hY k]
    simp only [Finset.sum_apply, Pi.smul_apply, Subring.smul_def, smul_eq_mul]
    rfl
  have hMatrixIdentity_179 : m' = Matrix.of X * Matrix.of e := by
    ext j l
    rw [← hX j]
    simp [Matrix.mul_apply]
  have hprodImpl : m'.det = G.det * (∏ k, c k) * H.det * m.det := by
    rw [hMatrixIdentity_179, Matrix.det_mul, hX', heImpl, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    ring
  have hDetNeHprod : m.det ≠ 0 := fun h0 => hdetImpl (by rw [hprodImpl, h0, mul_zero])
  have hle : b m'.det ≤ (∏ k, b (c k)) * b m.det := by
    rw [hprodImpl, map_mul, map_mul, map_mul, map_prod]
    have h1 := detLeOne b G hG
    have h2 := detLeOne b H fun k l => (Y k l).2
    calc b G.det * (∏ k, b (c k)) * b H.det * b m.det
        ≤ 1 * (∏ k, b (c k)) * 1 * b m.det := by gcongr
      _ = (∏ k, b (c k)) * b m.det := by ring
  have hpos : 0 < b m'.det := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff b).2 hdetImpl
  have hcneImpl : ∀ k ∈ Finset.univ, b (c k) ≠ 0 := fun k _ => (Valuation.ne_zero_iff b).2 (hc k)
  have hmneImpl : b m.det ≠ 0 := (Valuation.ne_zero_iff b).2 hDetNeHprod
  have h3 := negLeNegIffLogLeLogLe hpos hle
  rw [mulBoundInProof_5 (Finset.prod_ne_zero_iff.2 hcneImpl) hmneImpl, prodEqSum _ _ hcneImpl] at h3
  linarith

end SubmoduleConditionMatrixCondition_2

theorem spanRangeDegree : OpensConditionArithmeticCondition := by
  intro k L Ω _ _ _ t h r ν hν s Ξ
  have hA := SubmoduleConditionMatrixCondition_2.univGt_18 k.spanRange_3 h hν Ξ
  refine ⟨hA, ((k.spanRange_3.degree L Ω t h (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)).drop_eq _ _ _ hν hA).1, ?_⟩
  intro b m m' hm hm' hdetImpl
  exact SubmoduleConditionMatrixCondition_2.maxLeRange_4 b.1 (k.spanRange_3.norm Ω (Fin r → Ω) (Fin r → Ω) b.1) (hν.1 b) (hA.1 b) hm
    (fun j => sup_le (hm' j).1 (Finset.sup_le fun a _ => (hm' j).2 a)) hdetImpl

end Arithmetic.Parshin.CanonicalClassInequality
