module

public import P.Framework.PointHyperplaneModels.ModelConstruction.LeComapMapLe
public import P.Framework.PointHyperplaneModels.SpectralRepresentations.StarEqLogb

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} (B : SpectralRepresentation X)
def setoidInProof_18 : Set (M.F × M.F) :=
  {g | ∃ δ : BoundedWeight (p := p), (∃ s t, s ≠ t ∧ g = ((B.ofWeight δ).pointFiltration s, (B.ofWeight δ).pointFiltration t)) ∨
    (∃ s, g = ((B.ofWeight δ).F (evalEqZero_13 s), (B.ofWeight δ).H (pointCovector s))) ∨
      g = ((B.ofWeight δ).V, (B.ofWeight δ).V')}
theorem setoidMembership_4 (δ) {s t} (h : s ≠ t) : ((B.ofWeight δ).pointFiltration s, (B.ofWeight δ).pointFiltration t) ∈ setoidInProof_18 B :=
  ⟨δ, .inl ⟨s, t, h, rfl⟩⟩
theorem setoidMembership_5 (δ s) : ((B.ofWeight δ).F (evalEqZero_13 s), (B.ofWeight δ).H (pointCovector s)) ∈ setoidInProof_18 B :=
  ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩
theorem topExactsInlMem (δ) : ((B.ofWeight δ).V, (B.ofWeight δ).V') ∈ setoidInProof_18 B := ⟨δ, .inr (.inr rfl)⟩
theorem setoidInProof_15 : ∀ g ∈ setoidInProof_18 B, L2Filtration.IsOpposite g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (B.ofWeight δ).setoidInProof_4 h
  · exact (B.ofWeight δ).valueEqZero_32 (linearMapZeroApply s) (valueNeZero_113 s)
  · exact (B.ofWeight δ).zeroNeOneSub
theorem inlSetoid (δ ψ s) :
    L2Filtration.PairingsCancelOnSteps ((B.ofWeight δ).F (evalEqZero_13 s)) ((B.ofWeight δ).H (pointCovector s)) ((B.ofWeight ψ).F (pointVector s)) :=
  (B.topBoxCondition ψ δ).impTopSmulEq (linearMapZeroApply s) (valueNeZero_113 s) (valueNeZero_5 s)
    (.inl (valueEqZero_139 s))
theorem setoidInProof_16 (ψ) : ∀ g ∈ setoidInProof_18 B, L2Filtration.PairingsCancelOnSteps g.1 g.2 (B.ofWeight ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · have k := (B.topBoxCondition δ ψ).setoidInProof_5
    have o : L2Filtration.IsOpposite ((B.ofWeight δ).pointFiltration s) ((B.ofWeight δ).pointFiltration t) := (B.ofWeight δ).setoidInProof_4 h
    refine (o.sEqStep _).2 (le_antisymm (o.matrixNonpos _) ?_)
    linarith [o.matrixNonpos (B.ofWeight ψ).V', ((B.ofWeight ψ).zeroNeOneSub.sEqStep _).1 (k s).1,
      ((B.ofWeight ψ).zeroNeOneSub.sEqStep _).1 (k t).1, matrixIdentity ((B.ofWeight δ).pointFiltration s) (B.ofWeight ψ).V,
      matrixIdentity ((B.ofWeight δ).pointFiltration s) (B.ofWeight ψ).V', matrixIdentity ((B.ofWeight δ).pointFiltration t) (B.ofWeight ψ).V,
      matrixIdentity ((B.ofWeight δ).pointFiltration t) (B.ofWeight ψ).V']
  · rw [PerfectRingOnePointTheory.submoduleIdentityEqvEq _ s]
    exact ((B.ofWeight δ).valueEqZero_32 (linearMapZeroApply s) (valueNeZero_113 s)).stepInProof
      (inlSetoid B δ ψ s)
      ((B.topBoxCondition ψ δ).impTopSmulEq (linearMapZeroApply s) (valueNeZero_113 s) (valueNeZero_135 s)
        (.inr ⟨1, (one_smul _ _).symm⟩))
  · have k := (B.topBoxCondition ψ δ).setoidInProof_5
    exact (B.ofWeight δ).zeroNeOneSub.stepInProof (by simpa only [zModIdentity_16] using (k (0 : ZMod p)).2.1)
      (k OnePoint.infty).2.1
def OnePointZModCondition (z : OnePoint (ZMod p) → M.F) : Prop :=
  ∀ δ s, conePairing (z s) ((B.ofWeight δ).F (evalEqZero_13 s)) = 0 ∧ conePairing (z s) ((B.ofWeight δ).H (pointCovector s)) = 0
variable {B} {z : OnePoint (ZMod p) → M.F}
theorem OnePointZModCondition.comapBound (hz : OnePointZModCondition B z) (δ s) :
    L2Filtration.PairingsCancelOnSteps ((B.ofWeight δ).F (evalEqZero_13 s)) ((B.ofWeight δ).H (pointCovector s)) (z s) :=
  (((B.ofWeight δ).valueEqZero_32 (linearMapZeroApply s) (valueNeZero_113 s)).sEqStep _).2
    (by rw [(hz δ s).1, (hz δ s).2, add_zero])
private theorem OnePointZModCondition.matrixIdentity_1291 (hz : OnePointZModCondition B z) (σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B)) (δ s) :
    conePairing (σ.d.mapFiltration (z s)) (σ.d.mapFiltration ((B.ofWeight δ).F (evalEqZero_13 s))) = 0 ∧
      conePairing (σ.d.mapFiltration (z s)) (σ.d.mapFiltration ((B.ofWeight δ).H (pointCovector s))) = 0 := by
  obtain ⟨-, h₁, h₂⟩ := matrixIdentity_36 σ.d (σ.topInProof (_, _) (setoidMembership_5 B δ s)) (hz.comapBound δ s)
  exact ⟨h₁.trans (hz δ s).1, h₂.trans (hz δ s).2⟩
theorem OnePointZModCondition.topSetoidMembershipEq (hz : OnePointZModCondition B z) (σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B)) (ψ s) :
    conePairing (σ.d.mapFiltration (z s)) (σ.d.mapFiltration (B.ofWeight ψ).V) =
      conePairing (σ.d.mapFiltration (z s)) (σ.d.mapFiltration ((B.ofWeight ψ).F (pointVector s))) := by
  have hg := setoidMembership_5 B ψ s
  have o : L2Filtration.IsOpposite (σ.d.mapFiltration ((B.ofWeight ψ).F (evalEqZero_13 s))) (σ.d.mapFiltration ((B.ofWeight ψ).H (pointCovector s))) :=
    σ.topInProof (_, _) hg
  rw [PerfectRingOnePointTheory.submoduleIdentityEqvEq _ s, (σ.continuousContinuousEq hg (inlSetoid B ψ ψ s)).1,
    IdealIndRenameBindData.matrixBound o ((o.sEqStep _).1 (matrixIdentity_36 σ.d o (inlSetoid B ψ ψ s)).1)
      ((o.sEqStep _).1 (matrixIdentity_36 σ.d o (hz.comapBound ψ s)).1), (hz.matrixIdentity_1291 σ ψ s).1, add_zero]
theorem OnePointZModCondition.setoidBound_6 (hz : OnePointZModCondition B z) (σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B)) (ψ s) :
    conePairing (σ.d.mapFiltration (z s)) (σ.d.mapFiltration (B.ofWeight ψ).V) / 2 ≤
      conePairing (σ.d.mapFiltration (z s)) (σ.d.mapFiltration ((B.ofWeight ψ).pointFiltration s)) := by
  have hg := setoidMembership_5 B ψ s
  have o : L2Filtration.IsOpposite (σ.d.mapFiltration ((B.ofWeight ψ).F (evalEqZero_13 s))) (σ.d.mapFiltration ((B.ofWeight ψ).H (pointCovector s))) :=
    σ.topInProof (_, _) hg
  have cardBound_4 := (o.sEqStep _).1 (matrixIdentity_36 σ.d o (inlSetoid B ψ ψ s)).1
  have mulLeCast := (o.sEqStep _).1 (matrixIdentity_36 σ.d o (hz.comapBound ψ s)).1
  have e := IdealIndRenameBindData.matrixBound (x := σ.d.mapFiltration ((B.ofWeight ψ).F (pointVector s))) (z := σ.d.mapFiltration (z s)) o.symm
    (by unfold IdealIndRenameBindData; linarith) (by unfold IdealIndRenameBindData; linarith)
  rw [hz.topSetoidMembershipEq σ ψ s, PointHyperplaneModel.pointFiltration, matrixEq, matrixIdentity_2,
    (σ.continuousContinuousEq hg (inlSetoid B ψ ψ s)).2, e, (hz.matrixIdentity_1291 σ ψ s).2]
  push_cast; linarith
def cardOnePoint (z : OnePoint (ZMod p) → M.F) (σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B)) (ψ : BoundedWeight (p := p)) : ℝ :=
  ∑ s, conePairing (σ.d.mapFiltration (z s)) (σ.d.mapFiltration (B.ofWeight ψ).V)
theorem onePointIdentity : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
  exact_mod_cast Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
theorem setoidEqZero_2 [IsAlgClosed K] (hM : M.mass = 1) (σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B)) {u}
    (hu : (B.ofWeight u).IsStarExtremal) :
    matrixInProof_54 (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.mapFiltration ((B.ofWeight u).pointFiltration s)) = 0 := by
  refine matrixEqZero_60 ((subAppEq_2 σ.d).trans hM) (fun s => σ.d.mapFiltration ((B.ofWeight u).pointFiltration s))
    (fun s t h => σ.topInProof (_, _) (setoidMembership_4 B u h)) (n := radius ((B.ofWeight u).pointFiltration OnePoint.infty))
    (fun s => by
      rw [matrixIdentityLipschitzWithEq, ← sq_eq_sq₀ (valueNonneg _) (valueNonneg _), setoidEqPow, setoidEqPow]) ?_
  have hS : (B.ofWeight u).S = (p - 1) * radius ((B.ofWeight u).pointFiltration OnePoint.infty) := hu
  rw [← hS, matrixIdentity_178]
  exact matrixBound_16 hM σ.d _
theorem OnePointZModCondition.powLeSum [IsAlgClosed K] (hM : M.mass = 1) (hz : OnePointZModCondition B z) (σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B))
    {u} (hu : (B.ofWeight u).IsStarExtremal) :
    matrixInProof_54 z ^ 2 ≤ (p + 1) * ∑ s, radius (z s) ^ 2 - 2 * cardOnePoint z σ u + 2 * radius ((B.ofWeight u).f 0) ^ 2 := by
  have h₂ := matrixBound_82 ((subAppEq_2 σ.d).trans hM) (fun s => σ.d.mapFiltration (z s))
    (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.mapFiltration ((B.ofWeight u).pointFiltration s))
  rw [setoidEqZero_2 hM σ hu, zero_add] at h₂
  set c : ℝ≥0 := 2 / ((p : ℝ≥0) + 1) with hc
  have hk : ((p : ℝ) + 1) * c = 2 := by rw [hc]; push_cast; field_simp
  have hd (s) : dist (σ.d.mapFiltration (z s)) (c • σ.d.mapFiltration ((B.ofWeight u).pointFiltration s)) ^ 2 ≤ radius (z s) ^ 2 +
      c ^ 2 * (radius ((B.ofWeight u).f 0) ^ 2 / 2) - c * conePairing (σ.d.mapFiltration (z s)) (σ.d.mapFiltration (B.ofWeight u).V) := by
    rw [integrableOnEqIoi, valuationIdentity_3, matrixIdentityLipschitzWithEq, matrixIdentityLipschitzWithEq, matrixIdentity_2, mul_pow, setoidEqPow]
    linarith [mul_le_mul_of_nonneg_left (hz.setoidBound_6 σ u s) c.coe_nonneg]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun s => dist (σ.d.mapFiltration (z s)) (c • σ.d.mapFiltration ((B.ofWeight u).pointFiltration s)))
  rw [Finset.card_univ, onePointIdentity] at hcs
  calc matrixInProof_54 z ^ 2 ≤ (∑ s, dist (σ.d.mapFiltration (z s)) (c • σ.d.mapFiltration ((B.ofWeight u).pointFiltration s))) ^ 2 :=
        pow_le_pow_left₀ (valueNonneg _) ((matrixBound_16 hM σ.d z).trans h₂) 2
    _ ≤ (p + 1) * ∑ s, (radius (z s) ^ 2 + c ^ 2 * (radius ((B.ofWeight u).f 0) ^ 2 / 2) -
        c * conePairing (σ.d.mapFiltration (z s)) (σ.d.mapFiltration (B.ofWeight u).V)) :=
      hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hd s) (by positivity))
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, onePointIdentity, ← Finset.mul_sum, cardOnePoint]
      linear_combination (radius ((B.ofWeight u).f 0) ^ 2 / 2 * ((p + 1) * c + 2) -
        ∑ s, conePairing (σ.d.mapFiltration (z s)) (σ.d.mapFiltration (B.ofWeight u).V)) * hk
def setoidSmul (z : OnePoint (ZMod p) → M.F) (c : BoundedWeight (p := p)) (σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B))
    (ψ : BoundedWeight (p := p)) : ℝ :=
  cardOnePoint z σ ψ - (p + 1) * pairing (B.ofWeight ψ) (B.ofWeight c)
variable {c : BoundedWeight (p := p)}
theorem setoidSmulIdentity (σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B)) (t : ℝ≥0) (ψ) : setoidSmul z c σ (ψ.smul t) = t * setoidSmul z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ => rfl
  have hV : (B.ofWeight (ψ.smul t)).V = t • (B.ofWeight ψ).V := (boxIdentityBoxConditionEq h).trans (flatMemEq t _)
  have hf : (B.ofWeight (ψ.smul t)).f 0 = t • (B.ofWeight ψ).f 0 := h.1
  simp only [setoidSmul, cardOnePoint, PointHyperplaneModel.pairing, hV, hf, matrixEq, matrixIdentity_2, matrixIdentity_4, ← Finset.mul_sum]
  ring
def evalBoundInProof (B : SpectralRepresentation X) (z : OnePoint (ZMod p) → M.F) (c : BoundedWeight (p := p)) : ℝ :=
  2 * ∑ s, radius (z s) + (p + 1) * radius ((B.ofWeight c).f 0)
theorem evalBoundNonneg : 0 ≤ evalBoundInProof B z c :=
  add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun s _ => valueNonneg _))
    (mul_nonneg (by positivity) (valueNonneg _))
theorem setoidSmulBound (σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B)) (ψ ψ') :
    setoidSmul z c σ ψ ≤ setoidSmul z c σ ψ' + evalBoundInProof B z c * dist ((B.ofWeight ψ).f 0) ((B.ofWeight ψ').f 0) := by
  have hV := distLeReal_2 (B.topBoxCondition ψ ψ')
  have hs : cardOnePoint z σ ψ ≤
      cardOnePoint z σ ψ' + 2 * (∑ s, radius (z s)) * dist ((B.ofWeight ψ).f 0) ((B.ofWeight ψ').f 0) := by
    rw [Finset.mul_sum, Finset.sum_mul, cardOnePoint, cardOnePoint, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have h₁ := matrixLeDist_2 (σ.d.mapFiltration (z s)) (σ.d.mapFiltration (B.ofWeight ψ).V) (σ.d.mapFiltration (B.ofWeight ψ').V)
    have h₂ : dist (σ.d.mapFiltration (B.ofWeight ψ).V) (σ.d.mapFiltration (B.ofWeight ψ').V) ≤
        dist (B.ofWeight ψ).V (B.ofWeight ψ').V := by
      simpa using (lipschitzWithInProof_3 σ.d).dist_le_mul (B.ofWeight ψ).V (B.ofWeight ψ').V
    rw [matrixIdentityLipschitzWithEq] at h₁
    linarith [(abs_le.1 h₁).2, mul_le_mul_of_nonneg_left (h₂.trans hV) (valueNonneg (z s))]
  have hc := matrixLeDist_2 ((B.ofWeight c).f 0) ((B.ofWeight ψ).f 0) ((B.ofWeight ψ').f 0)
  simp only [setoidSmul, evalBoundInProof, PointHyperplaneModel.pairing]
  rw [matrixIdentity ((B.ofWeight ψ).f 0), matrixIdentity ((B.ofWeight ψ').f 0)]
  linarith [mul_le_mul_of_nonneg_left (abs_le.1 hc).1 (by positivity : (0 : ℝ) ≤ p + 1)]
def NumberFieldFinrankCondition_5 (B : SpectralRepresentation X) (z : OnePoint (ZMod p) → M.F) (c ψ : BoundedWeight (p := p)) (C : ℝ) : Prop :=
  ∀ σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B), setoidSmul z c σ ψ ≤ C
theorem NumberFieldFinrankCondition_5.eNNRealBound {matrixInProof_953 ψ₁ ψ C} (h : NumberFieldFinrankCondition_5 B z c matrixInProof_953 C)
    (hs : IsBoxSum (B.ofWeight matrixInProof_953) (B.ofWeight ψ₁) (B.ofWeight ψ)) (σ : MvPolynomialSmallAevalIsLeftData (setoidInProof_18 B)) :
    setoidSmul z c σ ψ ≤ C + setoidSmul z c σ ψ₁ := by
  obtain ⟨τ, hle, hV, hsplit⟩ := σ.matrixIdentity_320 (setoidInProof_16 B ψ₁)
  have hg := topExactsInlMem B ψ₁
  have prodMulDistribHprod := (τ.continuousContinuousEq hg (setoidInProof_16 B matrixInProof_953 (_, _) hg)).1
  have hN : cardOnePoint z σ ψ ≤ cardOnePoint z τ matrixInProof_953 + cardOnePoint z σ ψ₁ := by
    rw [cardOnePoint, cardOnePoint, cardOnePoint, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← hV (z s), ← hsplit (z s) (B.ofWeight matrixInProof_953).V, ← prodMulDistribHprod, ← PerfectRingOnePointTheory.topParEq hs]
    exact hle _ _
  have h₀ := h τ
  simp only [setoidSmul, hs.tendstoGtAtTop_4 (B.topBoxCondition matrixInProof_953 c) (B.topBoxCondition ψ₁ c)] at h₀ ⊢
  linarith
theorem NumberFieldFinrankCondition_5.add {matrixInProof_953 ψ₁ ψ C₀ C₁} (h₀ : NumberFieldFinrankCondition_5 B z c matrixInProof_953 C₀) (h₁ : NumberFieldFinrankCondition_5 B z c ψ₁ C₁)
    (hs : IsBoxSum (B.ofWeight matrixInProof_953) (B.ofWeight ψ₁) (B.ofWeight ψ)) : NumberFieldFinrankCondition_5 B z c ψ (C₀ + C₁) := fun σ =>
  (h₀.eNNRealBound hs σ).trans (by linarith [h₁ σ])
theorem NumberFieldFinrankCondition_5.evalBoundInProof_4 {ψ ψ' C ρ} (h : NumberFieldFinrankCondition_5 B z c ψ' C)
    (hρ : dist ((B.ofWeight ψ).f 0) ((B.ofWeight ψ').f 0) ≤ ρ) :
    NumberFieldFinrankCondition_5 B z c ψ (C + evalBoundInProof B z c * ρ) := fun σ =>
  (setoidSmulBound σ ψ ψ').trans (add_le_add (h σ) (mul_le_mul_of_nonneg_left hρ evalBoundNonneg))

end ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory
