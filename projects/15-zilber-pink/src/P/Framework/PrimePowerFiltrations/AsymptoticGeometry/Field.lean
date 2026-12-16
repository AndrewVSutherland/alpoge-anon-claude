module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OnePointForallMemMap

import P.Framework.PointHyperplaneModels.SpectralRepresentations.StepBoundOnePoint

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M)

section flatInProof_16

variable {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') {d : FpSpace p} (hd : d ≠ 0)

omit [Fact p.Prime] in
theorem aevalMemAdjoin_2 {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) :=
  (ae_iff (p := fun μ => μ ∈ Set.Ico 1 (p : ℝ))).2 h

include hγ

omit [Fact p.Prime] in
theorem integrableGt_3 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  exact IsFiniteMeasureLogbTheory.integrableInProof_3 h hγ.1.coe_nnreal_real C fun μ hμ => by
    rw [NNReal.abs_eq]; exact_mod_cast hC ⟨μ, hμ, rfl⟩

include hγ' in
theorem integrableGtGaussianReal {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  obtain ⟨C', hC'⟩ := hγ'.2
  exact IsFiniteMeasureLogbTheory.integrableInProof_3 h (hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real) (C * C')
    fun μ hμ => by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast mul_le_mul' (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)

include hd

include hγ' in
theorem monoIcoEq (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = γ' μ) : B.F γ d = B.F γ' d :=
  WeightedProjectiveModel.monoIcoEq B hγ hγ' ((aevalMemAdjoin_2 (WeightedProjectiveModel.icoEqZero B)).mono fun μ hμ => h μ hμ) hd

theorem valueEqZero_121 (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0) : B.F γ d = 0 := by
  rw [monoIcoEq B hγ (hγ.smul 0) hd fun μ hμ => by simp [h μ hμ], WeightedProjectiveModel.smulEq B hγ 0 hd,
    RadialMetricAction.valueEqZero_3]

include hγ' in
theorem distLeReal {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (B.F γ d) (B.F γ' d) ≤ ε * √(B.m.real Set.univ) := by
  have supp := WeightedProjectiveModel.icoEqZero B
  have i₁ := integrableGtGaussianReal hγ hγ supp
  have i₂ := integrableGtGaussianReal hγ' hγ' supp
  have i₃ := integrableGtGaussianReal hγ hγ' supp
  have e : (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) =
      fun μ => (γ μ : ℝ) * γ μ + (γ' μ : ℝ) * γ' μ - 2 * ((γ μ : ℝ) * γ' μ) := by funext μ; ring
  have sq : dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
    rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, WeightedProjectiveModel.matrixEqIntegral B hγ hγ hd, WeightedProjectiveModel.matrixEqIntegral B hγ' hγ' hd,
      WeightedProjectiveModel.matrixEqIntegral B hγ hγ' hd, e, integral_sub, integral_add i₁ i₂, integral_const_mul]
    exacts [i₁.add i₂, i₃.const_mul 2]
  have le : ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m ≤ ∫ _, ε ^ 2 ∂B.m := by
    refine integral_mono_ae (e ▸ (i₁.add i₂).sub (i₃.const_mul 2)) (integrable_const _) ?_
    filter_upwards [aevalMemAdjoin_2 supp] with μ hμ
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h μ hμ) 2
  rw [integral_const, smul_eq_mul] at le
  rw [← pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero, mul_pow,
    Real.sq_sqrt measureReal_nonneg]
  linarith

end flatInProof_16

section Frame

variable {s t : OnePoint (ZMod p)} {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ')

theorem existsFinDual (h : s ≠ t) :
    ∃ 𝒦 : Set M.F, SmulBoxMatrixInfixlData 𝒦 ∧ ∀ γ, IsBoundedWeight p γ → natDegreeNeEval B γ s ∈ 𝒦 ∧ natDegreeNeEval B γ t ∈ 𝒦 := by
  have smImpl : ∀ {c : ZMod p} {φ : FpDual p}, c ≠ 0 → IsNonzeroFinitelySupported p φ → IsNonzeroFinitelySupported p (c • φ) := fun hc hφ =>
    ⟨smul_ne_zero hc hφ.1, hφ.2.mono fun n hn => by simp [hn]⟩
  have n₁ := valueNeZero_72 h.symm
  have n₂ := valueNeZero_72 h
  obtain ⟨𝒦, flat, mem, -⟩ := WeightedProjectiveModel.flatIdentity B ![pointVector s, pointVector t]
    ![(pointCovector t (pointVector s))⁻¹ • pointCovector t, (pointCovector s (pointVector t))⁻¹ • pointCovector s]
    (Fin.forall_fin_two.2 ⟨smImpl (inv_ne_zero n₁) (ArithmeticProofFramework.ResidueGeometry.linearMapZeroApply t),
      smImpl (inv_ne_zero n₂) (ArithmeticProofFramework.ResidueGeometry.linearMapZeroApply s)⟩)
    (by
      intro α β
      fin_cases α <;> fin_cases β <;>
        simp [valueEqZero_139, inv_mul_cancel₀ n₁, inv_mul_cancel₀ n₂])
  exact ⟨𝒦, flat, fun γ hγ => ⟨(mem γ 0 hγ).1, (mem γ 1 hγ).1⟩⟩

def onePointZMod_15 (t : OnePoint (ZMod p)) : OnePoint (ZMod p) := t.elim (0 : ZMod p) fun _ => OnePoint.infty

theorem tDistinct (t : OnePoint (ZMod p)) : onePointZMod_15 t ≠ t := by
  induction t using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty 0
  | coe x => exact OnePoint.infty_ne_coe x

private theorem onePointIdentity_49 (B : WeightedProjectiveModel p M) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) :
    V B γ = natDegreeNeEval B γ (onePointZMod_15 OnePoint.infty) ⊞₂ natDegreeNeEval B γ OnePoint.infty ∧
      V' B γ = hyp B γ (onePointZMod_15 OnePoint.infty) ⊞₂ hyp B γ OnePoint.infty :=
  OnePointMeasurableRealToNNRealTheory.setoidMembershipSetoidEq B hγ (tDistinct _)

private theorem smulApplyAddApplyEq (B : WeightedProjectiveModel p M) {γ : ℝ → ℝ≥0}
    (hγ : IsBoundedWeight p γ) (c : ℝ≥0) (t : OnePoint (ZMod p)) : natDegreeNeEval B (c • γ) t = c • natDegreeNeEval B γ t :=
  WeightedProjectiveModel.smulEq B hγ c (valueNeZero_5 t)

private theorem addEqBox (B : WeightedProjectiveModel p M) {γ γ' : ℝ → ℝ≥0}
    (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') (t : OnePoint (ZMod p)) :
    natDegreeNeEval B (γ + γ') t = natDegreeNeEval B γ t ⊞₂ natDegreeNeEval B γ' t :=
  WeightedProjectiveModel.addIdentity_13 B hγ hγ' (valueNeZero_5 t)

private theorem integralIdentity_55 (m : Measure ℝ) (γ γ' : ℝ → ℝ≥0) :
    ∫ μ, (γ μ : ℝ) * γ' μ ∂m = ∫ μ, (γ' μ : ℝ) * γ μ ∂m :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

private theorem valueEqZero_983 (B : WeightedProjectiveModel p M) {γ : ℝ → ℝ≥0}
    (hγ : IsBoundedWeight p γ) {s t : OnePoint (ZMod p)} (h : s ≠ t) : natDegreeNeEval B γ s ⊞₂ hyp B γ t = 0 :=
  WeightedProjectiveModel.topInProof B hγ (linearMapZeroApply t) (OnePointMeasurableRealToNNRealTheory.valueNeZero_72 h.symm)

include hγ

theorem flatMemEq (c : ℝ≥0) : V B (c • γ) = c • V B γ := by
  rw [(onePointIdentity_49 B (hγ.smul c)).1, (onePointIdentity_49 B hγ).1,
    smulApplyAddApplyEq B hγ, smulApplyAddApplyEq B hγ, boxIdentity]

include hγ'

theorem addIdentity_254 {β β'} (hβ : IsBoundedWeight p β) (hβ' : IsBoundedWeight p β') (h : s ≠ t) :
    natDegreeNeEval B γ s ⊞₂ natDegreeNeEval B γ' t ⊞₂ (natDegreeNeEval B β s ⊞₂ natDegreeNeEval B β' t) =
      natDegreeNeEval B (γ + β) s ⊞₂ natDegreeNeEval B (γ' + β') t := by
  obtain ⟨𝒦, flat, mem⟩ := existsFinDual B h
  rw [addEqBox B hγ hβ, addEqBox B hγ' hβ']
  exact flat.elimBoxEq_2 (mem γ hγ).1 (mem γ' hγ').2 (mem β hβ).1 (mem β' hβ').2

theorem addIdentity_312 : V B (γ + γ') = V B γ ⊞₂ V B γ' := by
  rw [(onePointIdentity_49 B (hγ.add hγ')).1, (onePointIdentity_49 B hγ).1,
    (onePointIdentity_49 B hγ').1, addIdentity_254 B hγ hγ hγ' hγ' (tDistinct _)]

theorem integralIdentity_24 (t) : conePairing (natDegreeNeEval B γ t) (V B γ') = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have h := (tDistinct t).symm
  obtain ⟨𝒦, flat, mem⟩ := existsFinDual B h
  rw [(OnePointMeasurableRealToNNRealTheory.setoidMembershipSetoidEq B hγ' h).1, flat.add _ (mem γ' hγ').1 _ (mem γ' hγ').2 _ (mem γ hγ).1,
    OnePointMeasurableRealToNNRealTheory.matrixEqIntegral_4 B hγ hγ' t t, OnePointMeasurableRealToNNRealTheory.matrixEqIntegral_4 B hγ hγ' t (onePointZMod_15 t)]
  simp only [h, ↓reduceIte, add_zero]

theorem distLeReal_2 {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (V B γ) (V B γ') ≤ 2 * (ε * √(B.m.real Set.univ)) := by
  rw [(onePointIdentity_49 B hγ).1, (onePointIdentity_49 B hγ').1, two_mul]
  exact (RadialMetricAction.distBound _ _ _ _).trans (add_le_add (distLeReal B hγ hγ' (valueNeZero_5 _) hε h)
    (distLeReal B hγ hγ' (valueNeZero_5 _) hε h))

end Frame

private theorem zModOnePointGe (B : WeightedProjectiveModel p M) {a a' : ℝ → ℝ≥0} (ha : IsBoundedWeight p a)
    (ha' : IsBoundedWeight p a') : IdealIndRenameBindData (V B a') (V' B a') (V B a) ∧ IdealIndRenameBindData (V B a') (V' B a') (V' B a) := by
  have par := fun s => OnePointMeasurableRealToNNRealTheory.setoidInProof_7 B ha' ha s
  rw [(onePointIdentity_49 B ha).1, (onePointIdentity_49 B ha).2]
  exact ⟨IdealIndRenameBindData.box (OnePointMeasurableRealToNNRealTheory.zeroNeOneSub B ha') (par _).2.1 (par _).2.1,
    IdealIndRenameBindData.box (OnePointMeasurableRealToNNRealTheory.zeroNeOneSub B ha') (par _).2.2 (par _).2.2⟩

private theorem boxMatrix_4
    (B : WeightedProjectiveModel p M) {a b : ℝ → ℝ≥0} (ha : IsBoundedWeight p a) (hb : IsBoundedWeight p b) (t : OnePoint (ZMod p)) :
    IdealIndRenameBindData (natDegreeNeEval B b t) (hyp B b (onePointZMod_15 t)) (V B a) ∧ IdealIndRenameBindData (natDegreeNeEval B b t) (hyp B b (onePointZMod_15 t)) (V' B a) := by
  have h := (tDistinct t).symm
  rw [(OnePointMeasurableRealToNNRealTheory.setoidMembershipSetoidEq B ha h).1, (OnePointMeasurableRealToNNRealTheory.setoidMembershipSetoidEq B ha h).2]
  refine ⟨IdealIndRenameBindData.box (valueEqZero_983 B hb h) ?_ ?_, IdealIndRenameBindData.box (valueEqZero_983 B hb h) ?_ ?_⟩ <;>
    show conePairing _ _ + conePairing _ _ = 0 <;>
    simp only [matrixIdentity (hyp B a _) (natDegreeNeEval B b _), OnePointMeasurableRealToNNRealTheory.matrixEqIntegral_4 B ha hb,
      OnePointMeasurableRealToNNRealTheory.matrixEqIntegral_6 B ha hb, OnePointMeasurableRealToNNRealTheory.matrixEqIntegral_6 B hb ha,
      OnePointMeasurableRealToNNRealTheory.matrixEqIntegral_5 B ha hb, integralIdentity_55 B.m b a, h, h.symm, ↓reduceIte] <;> ring

private theorem matrixMatrixIdentity_9 (B : WeightedProjectiveModel p M) {σ : ℝ → OnePoint (ZMod p)} {b b' : ℝ → ℝ≥0}
    {t t' : OnePoint (ZMod p)} (hb : IsBoundedWeight p b) (hTIdentity_2 : ∀ μ, b μ ≠ 0 → σ μ = t) (hb' : IsBoundedWeight p b')
    (hNeInProof_18 : ∀ μ, b' μ ≠ 0 → σ μ = t') :
    IdealIndRenameBindData (natDegreeNeEval B b' t') (hyp B b' (onePointZMod_15 t')) (natDegreeNeEval B b t) ∧
      IdealIndRenameBindData (natDegreeNeEval B b' t') (hyp B b' (onePointZMod_15 t')) (hyp B b (onePointZMod_15 t)) := by
  by_cases e : t = t'
  · subst e
    have h := (tDistinct t).symm
    constructor <;> show conePairing _ _ + conePairing _ _ = 0 <;>
      simp only [matrixIdentity (hyp B b _) (natDegreeNeEval B b' _), OnePointMeasurableRealToNNRealTheory.matrixEqIntegral_4 B hb hb',
        OnePointMeasurableRealToNNRealTheory.matrixEqIntegral_6 B hb hb', OnePointMeasurableRealToNNRealTheory.matrixEqIntegral_6 B hb' hb,
        OnePointMeasurableRealToNNRealTheory.matrixEqIntegral_5 B hb hb', integralIdentity_55 B.m b' b, h, ↓reduceIte] <;>
      ring
  · have d : ∀ μ, b μ * b' μ = 0 := fun μ => by
      by_contra hNeInProof
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hNeInProof
      exact e ((hTIdentity_2 μ h₁).symm.trans (hNeInProof_18 μ h₂))
    have d' : ∀ μ, b' μ * b μ = 0 := fun μ => by rw [mul_comm]; exact d μ
    constructor
    · show conePairing _ _ + conePairing _ _ = 0
      rw [(OnePointMeasurableRealToNNRealTheory.matrixIdentity_327 B hb hb' d t t').1,
        (OnePointMeasurableRealToNNRealTheory.matrixIdentity_327 B hb hb' d t (onePointZMod_15 t')).2.1, add_zero]
    · show conePairing _ _ + conePairing _ _ = 0
      rw [matrixIdentity, (OnePointMeasurableRealToNNRealTheory.matrixIdentity_327 B hb' hb d' t' (onePointZMod_15 t)).2.1,
        (OnePointMeasurableRealToNNRealTheory.matrixIdentity_327 B hb hb' d (onePointZMod_15 t) (onePointZMod_15 t')).2.2, add_zero]
def onePointZMod_30 (σ : ℝ → OnePoint (ZMod p)) : Set (M.F × M.F) :=
  {q | ∃ a, IsBoundedWeight p a ∧ q = (V B a, V' B a)} ∪
    {q | ∃ b t, IsBoundedWeight p b ∧ (∀ μ, b μ ≠ 0 → σ μ = t) ∧ q = (natDegreeNeEval B b t, hyp B b (onePointZMod_15 t))}

theorem topExacts (σ : ℝ → OnePoint (ZMod p)) : CommuteMvPolynomialCondition (onePointZMod_30 B σ) where
  topInProof := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    · exact OnePointMeasurableRealToNNRealTheory.zeroNeOneSub B ha
    · exact valueEqZero_983 B hb (tDistinct t).symm
  comapBound := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, hTIdentity_2, rfl⟩) <;> constructor <;>
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', hNeInProof_18, rfl⟩)
    exacts [(zModOnePointGe B ha ha').1, (boxMatrix_4 B ha hb' t').1, (zModOnePointGe B ha ha').2,
      (boxMatrix_4 B ha hb' t').2, (OnePointMeasurableRealToNNRealTheory.setoidInProof_7 B ha' hb t).2.1,
      (matrixMatrixIdentity_9 B hb hTIdentity_2 hb' hNeInProof_18).1, (OnePointMeasurableRealToNNRealTheory.setoidInProof_7 B ha' hb (onePointZMod_15 t)).2.2,
      (matrixMatrixIdentity_9 B hb hTIdentity_2 hb' hNeInProof_18).2]

theorem exactsInProof_2 {B : WeightedProjectiveModel p M} {y : M.F} (h : B.SuccCondition y) (σ) :
    AtTopCondition_3 (onePointZMod_30 B σ) y := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
  · exact OnePointMeasurableRealToNNRealTheory.ElimInrCondition_2.setoidInProof_7 ha (OnePointMeasurableRealToNNRealTheory.matrixIdentityBox ha h)
  · exact OnePointMeasurableRealToNNRealTheory.ElimInrCondition_2.topSetoid hb (OnePointMeasurableRealToNNRealTheory.matrixIdentityBox hb h) (tDistinct t)

def field (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : M.F :=
  V B a ⊞₂ boxSum Finset.univ fun t => natDegreeNeEval B (b t) t

def onePointZMod_23 (a : ℝ≥0) (b : OnePoint (ZMod p) → ℝ≥0) : ℝ :=
  2 * (a * a) + ∑ t, (2 * (b t * a) + b t * b t : ℝ)

structure SignIdentityWittVectorCondition (σ : ℝ → OnePoint (ZMod p)) (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    Prop where
  base : IsBoundedWeight p a
  completionIdentity : ∀ t, IsBoundedWeight p (b t)
  supp : ∀ t μ, b t μ ≠ 0 → σ μ = t

private theorem matrixEqZero_138 {B : WeightedProjectiveModel p M} {y : M.F}
    (hy : B.SuccCondition y) {a : ℝ → ℝ≥0} (ha : IsBoundedWeight p a) : conePairing y (V B a) = 0 := by
  obtain ⟨hF, hH, -⟩ := WeightedProjectiveModel.SuccCondition.coneAckMembershipNe hy ha
  have hV : 0 ≤ conePairing y (V B a) := by
    rw [(onePointIdentity_49 B ha).1]
    exact matrixNonneg_5 (hF _ (valueNeZero_5 _)).ge (hF _ (valueNeZero_5 _)).ge
  have hV' : 0 ≤ conePairing y (V' B a) := by
    rw [(onePointIdentity_49 B ha).2]
    exact matrixNonneg_5 (hH _ (linearMapZeroApply _)).ge (hH _ (linearMapZeroApply _)).ge
  linarith [matrixNonpos_2 (OnePointMeasurableRealToNNRealTheory.zeroNeOneSub B ha) y]

namespace SignIdentityWittVectorCondition

variable {σ : ℝ → OnePoint (ZMod p)} {a a' : ℝ → ℝ≥0} {b b' : OnePoint (ZMod p) → ℝ → ℝ≥0}
  (h : SignIdentityWittVectorCondition σ a b)
  {s t : OnePoint (ZMod p)}

include h

theorem topExactsInlMem : V B a ∈ AlgebraMapCondition_3 (onePointZMod_30 B σ) :=
  (topExacts B σ).zModIff (Or.inl ⟨a, h.base, rfl⟩)

theorem addMemLifts (t) : natDegreeNeEval B (b t) t ∈ AlgebraMapCondition_3 (onePointZMod_30 B σ) :=
  (topExacts B σ).zModIff (Or.inr ⟨b t, t, h.completionIdentity t, h.supp t, rfl⟩)

theorem zModIff : field B a b ∈ AlgebraMapCondition_3 (onePointZMod_30 B σ) :=
  have flat := (topExacts B σ).evalIffSmul_5
  flat.box _ (topExactsInlMem B h) _ (flat.spanMembership fun t _ => addMemLifts B h t)

theorem fieldIdentity_5 (h' : SignIdentityWittVectorCondition σ a' b') :
    field B (a + a') (b + b') = field B a b ⊞₂ field B a' b' := by
  have flat := (topExacts B σ).evalIffSmul_5
  have hL := addMemLifts B h
  have hL' := addMemLifts B h'
  show V B (a + a') ⊞₂ boxSum Finset.univ (fun t => natDegreeNeEval B ((b + b') t) t) =
    (V B a ⊞₂ boxSum Finset.univ fun t => natDegreeNeEval B (b t) t) ⊞₂
      (V B a' ⊞₂ boxSum Finset.univ fun t => natDegreeNeEval B (b' t) t)
  rw [addIdentity_312 B h.base h'.base, spanIdentity (u := fun t => natDegreeNeEval B ((b + b') t) t)
    (v := fun t => natDegreeNeEval B (b t) t ⊞₂ natDegreeNeEval B (b' t) t) fun t _ => addEqBox B (h.completionIdentity t) (h'.completionIdentity t) t,
    flat.spanIdentity_5 (fun t _ => hL t) fun t _ => hL' t]
  exact flat.elimBoxEq_2 (topExactsInlMem B h) (topExactsInlMem B h')
    (flat.spanMembership fun t _ => hL t) (flat.spanMembership fun t _ => hL' t)

theorem fieldEqZero {y : M.F} (hy : B.SuccCondition y) : conePairing y (field B a b) = 0 := by
  have comm := topExacts B σ
  have flat := comm.evalIffSmul_5.elimCone (comm.matrixIdentity_363 (exactsInProof_2 hy σ)) fun _ hx => hx.1
  have hV : V B a ∈ {x | x ∈ AlgebraMapCondition_3 (onePointZMod_30 B σ) ∧ conePairing y x = 0} :=
    ⟨topExactsInlMem B h, matrixEqZero_138 hy h.base⟩
  have hL : ∀ t, natDegreeNeEval B (b t) t ∈ {x | x ∈ AlgebraMapCondition_3 (onePointZMod_30 B σ) ∧ conePairing y x = 0} := fun t =>
    ⟨addMemLifts B h t, (WeightedProjectiveModel.SuccCondition.coneAckMembershipNe hy (h.completionIdentity t)).1 _ (valueNeZero_5 t)⟩
  exact (flat.box _ hV _ (flat.spanMembership fun t _ => hL t)).2

open Classical in
theorem fieldEqSpan (hst : s ≠ t) : field B a b = natDegreeNeEval B (a + b s) s ⊞₂ natDegreeNeEval B (a + b t) t ⊞₂
    boxSum ((Finset.univ.erase s).erase t) fun u => natDegreeNeEval B (b u) u := by
  have flat := (topExacts B σ).evalIffSmul_5
  have hL := addMemLifts B h
  show V B a ⊞₂ boxSum Finset.univ (fun u => natDegreeNeEval B (b u) u) = _
  rw [flat.spanIdentity_6 hst hL, ← flat.elimInProof (topExactsInlMem B h) (flat.box _ (hL s) _ (hL t))
    (flat.spanMembership fun u _ => hL u), (OnePointMeasurableRealToNNRealTheory.setoidMembershipSetoidEq B h.base hst).1,
    addIdentity_254 B h.base h.base (h.completionIdentity s) (h.completionIdentity t) hst]

theorem fieldEqAdd (hst : s ≠ t) (h0 : ∀ u, u ≠ s → u ≠ t → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = natDegreeNeEval B (a + b s) s ⊞₂ natDegreeNeEval B (a + b t) t := by
  classical
  rw [fieldEqSpan B h hst, spanEqZero_3 fun u hu => ?_, boxEqTop]
  obtain ⟨ht, hu⟩ := Finset.mem_erase.1 hu
  exact valueEqZero_121 B (h.completionIdentity u) (valueNeZero_5 u) (h0 u (Finset.mem_erase.1 hu).1 ht)

theorem fieldIdentity_8 (h0 : ∀ u, u ≠ s → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = V B a ⊞₂ natDegreeNeEval B (b s) s := by
  have flat := (topExacts B σ).evalIffSmul_5
  show V B a ⊞₂ boxSum Finset.univ (fun u => natDegreeNeEval B (b u) u) = _
  rw [flat.spanIdentity_9 (u := fun u => natDegreeNeEval B (b u) u) (Finset.mem_univ s) (addMemLifts B h s)
    fun u _ hu => valueEqZero_121 B (h.completionIdentity u) (valueNeZero_5 u) (h0 u hu)]

theorem distLeCard_13 {σ'} (h' : SignIdentityWittVectorCondition σ' a' b') {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(a μ : ℝ) - a' μ| ≤ ε)
    (hb : ∀ t, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(b t μ : ℝ) - b' t μ| ≤ ε) :
    dist (field B a b) (field B a' b') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (ε * √(B.m.real Set.univ)) := by
  have hL : ∑ t, dist (natDegreeNeEval B (b t) t) (natDegreeNeEval B (b' t) t) ≤
      ∑ _t : OnePoint (ZMod p), ε * √(B.m.real Set.univ) :=
    Finset.sum_le_sum fun t _ => distLeReal B (h.completionIdentity t) (h'.completionIdentity t) (valueNeZero_5 t) hε (hb t)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hL
  refine (RadialMetricAction.distBound _ _ _ _).trans ?_
  have := distLeReal_2 B h.base h'.base hε ha
  have := distBound_7 Finset.univ (fun t => natDegreeNeEval B (b t) t) fun t => natDegreeNeEval B (b' t) t
  nlinarith

theorem integrableGt_4 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => onePointZMod_23 (a μ) fun t => b t μ) m :=
  ((integrableGtGaussianReal h.base h.base hm).const_mul 2).add (integrable_finsetSum _ fun t _ =>
    ((integrableGtGaussianReal (h.completionIdentity t) h.base hm).const_mul 2).add (integrableGtGaussianReal (h.completionIdentity t) (h.completionIdentity t) hm))

theorem fieldEqIntegral : radius (field B a b) ^ 2 = ∫ μ, onePointZMod_23 (a μ) (fun t => b t μ) ∂B.m := by
  have flat := (topExacts B σ).evalIffSmul_5
  have hV := topExactsInlMem B h
  have hL := addMemLifts B h
  have hS := flat.spanMembership fun t (_ : t ∈ Finset.univ) => hL t
  have supp := WeightedProjectiveModel.icoEqZero B
  have hBaseIdentity_8 := integrableGtGaussianReal h.base h.base supp
  have hOfApplyIdentity_7 := fun t => integrableGtGaussianReal (h.completionIdentity t) h.base supp
  have hOfApplyIdentity := fun t => integrableGtGaussianReal (h.completionIdentity t) (h.completionIdentity t) supp
  have normBoundInProof_87 : ∀ t, Integrable (fun μ => 2 * ((b t μ : ℝ) * a μ) + (b t μ : ℝ) * b t μ) B.m :=
    fun t =>
    ((hOfApplyIdentity_7 t).const_mul 2).add (hOfApplyIdentity t)
  have hMatrixEqIntegral : conePairing (V B a) (V B a) = 2 * ∫ μ, (a μ : ℝ) * a μ ∂B.m := by
    have hn := tDistinct (OnePoint.infty : OnePoint (ZMod p))
    obtain ⟨𝒦, fl, mem⟩ := existsFinDual B hn
    have hVLeK : V B a ∈ 𝒦 := by
      rw [(onePointIdentity_49 B h.base).1]
      exact fl.box _ (mem a h.base).1 _ (mem a h.base).2
    nth_rw 2 [(onePointIdentity_49 B h.base).1]
    rw [fl.add _ (mem a h.base).1 _ (mem a h.base).2 _ hVLeK, matrixIdentity, integralIdentity_24 B h.base h.base,
      matrixIdentity, integralIdentity_24 B h.base h.base]
    ring
  have hMatrixEqSum_4 : ∑ t, conePairing (V B a) (natDegreeNeEval B (b t) t) = ∑ t, ∫ μ, (b t μ : ℝ) * a μ ∂B.m :=
    Finset.sum_congr rfl fun t _ => by rw [matrixIdentity, integralIdentity_24 B (h.completionIdentity t) h.base]
  have hMatrixEqSum_3 : ∑ t, ∑ u, conePairing (natDegreeNeEval B (b t) t) (natDegreeNeEval B (b u) u) = ∑ t, ∫ μ, (b t μ : ℝ) * b t μ ∂B.m := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [OnePointMeasurableRealToNNRealTheory.matrixEqIntegral_4 B (h.completionIdentity t) (h.completionIdentity _)]
    rw [Finset.sum_eq_single t (fun u _ hu => by simp only [hu.symm, ↓reduceIte])
      fun h => absurd (Finset.mem_univ t) h]
    simp only [↓reduceIte]
  have rhs : ∫ μ, onePointZMod_23 (a μ) (fun t => b t μ) ∂B.m = 2 * ∫ μ, (a μ : ℝ) * a μ ∂B.m +
      (2 * ∑ t, ∫ μ, (b t μ : ℝ) * a μ ∂B.m + ∑ t, ∫ μ, (b t μ : ℝ) * b t μ ∂B.m) := by
    show ∫ μ, (2 * ((a μ : ℝ) * a μ) +
      ∑ t, (2 * ((b t μ : ℝ) * a μ) + (b t μ : ℝ) * b t μ)) ∂B.m = _
    rw [integral_add (hBaseIdentity_8.const_mul 2) (integrable_finsetSum _ fun t _ => normBoundInProof_87 t),
      integral_const_mul, integral_finsetSum _ fun t _ => normBoundInProof_87 t, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by
      rw [integral_add ((hOfApplyIdentity_7 t).const_mul 2) (hOfApplyIdentity t), integral_const_mul]
  have hMatrixIdentity_149 :
      conePairing (boxSum Finset.univ fun t => natDegreeNeEval B (b t) t) (boxSum Finset.univ fun t => natDegreeNeEval B (b t) t) =
      ∑ t, ∑ u, conePairing (natDegreeNeEval B (b t) t) (natDegreeNeEval B (b u) u) := by
    rw [flat.matrixBound_2 hS fun t _ => hL t]
    exact Finset.sum_congr rfl fun t _ => by rw [matrixIdentity, flat.matrixBound_2 (hL t) fun u _ => hL u]
  show radius (V B a ⊞₂ boxSum Finset.univ fun t => natDegreeNeEval B (b t) t) ^ 2 = _
  rw [← matrixEqPow, flat.add _ hV _ hS _ (flat.box _ hV _ hS), matrixIdentity _ (V B a), matrixIdentity _ (boxSum _ _),
    flat.add _ hV _ hS _ hV, flat.add _ hV _ hS _ hS, matrixIdentity (boxSum _ _) (V B a),
    flat.matrixBound_2 hV fun t _ => hL t, hMatrixIdentity_149, hMatrixEqIntegral, hMatrixEqSum_4, hMatrixEqSum_3, rhs]
  ring

end SignIdentityWittVectorCondition

end ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory
