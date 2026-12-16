module
public import P.GaussianGeometryEstimates.Ultralimits.ProjectiveVarietiesRealConditionData
public import P.GaussianGeometryEstimates.Ultralimits.TrivMain
import P.GaussianGeometryEstimates.Ultralimits.LamBound

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R}

def rangeBound (k : ℕ) : Fin (k + 1) → ℤ := fun v => -((v : ℕ) : ℤ)
theorem injectiveGtZMod_2 (k : ℕ) : Function.Injective (rangeBound k) := fun v w h => by
  simp only [rangeBound, neg_inj, Nat.cast_inj] at h
  exact Fin.ext h

def den : valuationSubringInProof → uniformOnInProof
  | .fin _ => 1
  | .inf u => coeffEqSupport u
theorem evalIdentity_11 (𝔭 : valuationSubringInProof) (X Y : submoduleProjectiveVarieties) : 𝔭.natDegreeIdentity X Y = den 𝔭 • X + 𝔭.finInf • Y := by
  cases 𝔭 <;> simp [valuationSubringInProof.natDegreeIdentity, valuationSubringInProof.finInf, den]
theorem finInfDen {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) : R.FilterExpCondition_2 𝔭.finInf ∧ R.FilterExpCondition_2 (den 𝔭) := by
  cases 𝔭 with
  | fin u => exact ⟨h.2.1, UltrafilterFilterAtTopUniformOnData.cGt 1⟩
  | inf u => exact ⟨UltrafilterFilterAtTopUniformOnData.cGt 1, h.2.1⟩
theorem denNeIsCoprime {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    den 𝔭 i ≠ 0 ∧ IsCoprime (𝔭.finInf i) (den 𝔭 i) ∧ ∀ v, 𝔭.finInf i ≠ rangeBound k v * den 𝔭 i := by
  filter_upwards [h.1] with i hi
  cases 𝔭 with
  | fin u =>
    refine ⟨one_ne_zero, isCoprime_one_right, fun v hvImpl => ?_⟩
    simp only [valuationSubringInProof.finInf, den, rangeBound, coeffEqSupport, valuationSubringInProof.u, Pi.one_apply, mul_one] at hvImpl hi
    omega
  | inf u =>
    refine ⟨?_, isCoprime_one_left, fun v hvImpl => ?_⟩
    · simp only [den, coeffEqSupport, valuationSubringInProof.u] at hi ⊢
      omega
    · simp only [valuationSubringInProof.finInf, den, rangeBound, coeffEqSupport, valuationSubringInProof.u, Pi.one_apply] at hvImpl hi
      nlinarith

theorem tendstoGtLog {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) ∧ 0 ≤ 𝔭.depth R :=
  h.2.1.filterGtLog

theorem powLeG_3 {x c : S.X} {y z : ℕ → S.A.M.F} (hy : S.InlCondition y x.1) (hz : S.InlCondition z c.1) {L G e : ℕ → ℝ} {l g : ℝ}
    (hL : Tendsto (fun i => L i / R.J i) (R.U : Filter ℕ) (𝓝 l))
    (hG : Tendsto (fun i => G i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 g))
    (he : Tendsto (fun i => e i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0)) (k : ℝ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), L i * RadialMetricAction.radius (y i).shiftByNegFirstMoment ^ 2 -
      k * (L i * RadialMetricAction.radius (z i).shiftByNegFirstMoment * RadialMetricAction.radius (y i).shiftByNegFirstMoment) + S.d.D (y i) - (k + 1) * S.d.D (z i) - (k + 1) * e i ≤
        G i) :
    l * idealEqLog x ^ 2 - k * (l * idealEqLog c * idealEqLog x) + S.ht y - (k + 1) * S.ht z ≤ g := by
  have ny := (IndepCondition.InlCondition.tendstoGtLam hy).2.1
  have nz := (IndepCondition.InlCondition.tendstoGtLam hz).2.1
  have lim := ((((hL.mul (ny.pow 2)).sub (((hL.mul nz).mul ny).const_mul k)).add (IndepCondition.IntegralIdentityLogCondition.tendstoBound_3 hy.1).1).sub
    ((IndepCondition.IntegralIdentityLogCondition.tendstoBound_3 hz.1).1.const_mul (k + 1))).sub (he.const_mul (k + 1))
  rw [mul_zero, sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim hG ?_
  filter_upwards [h, lamStrictBound S, UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_gt_atTop 0] with i hi hl hj
  have hs : 0 < (S.lam i : ℝ) ^ 2 * R.J i := by positivity
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hi hs.le)
  field_simp

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.ProjectiveVarietiesRealConditionData Z α γ w (k + 1) (rangeBound k) a)

abbrev mulMemLinearMap (S : IndepCondition R) (a : ℝ≥0) (i : ℕ) : ℕ := ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊

private theorem isometryDistEqEq_3 {A : ArithmeticGaussianGeometry} (g : subgroupEquiv) (y : A.M.F) :
    RadialMetricAction.radius (A.toGaussianGeometry.actFiltration g y).shiftByNegFirstMoment = RadialMetricAction.radius y.shiftByNegFirstMoment := by
  have e : ∀ z, RadialMetricAction.radius (A.toGaussianGeometry.actFiltration g z) = RadialMetricAction.radius z := fun z => by
    rw [RadialMetricAction.radius, RadialMetricAction.radius]
    conv_lhs => rw [← A.toGaussianGeometry.existsFilter g]
    exact (A.toGaussianGeometry.isometryInProof_2 g).dist_eq _ _
  simp only [L2Filtration.shiftByNegFirstMoment]
  rw [GaussianGeometry.subgroupEquivMatrixEq, ← GaussianGeometry.natAbsIdentity_3, e]

theorem mvPolynomialInProof_448 (i : ℕ) : RangeHeightNormTrivData S.d (F.E i) (mulMemLinearMap S a i) (S.d.D (F.mvPolynomialInProof_7 i)) (RadialMetricAction.radius (F.mvPolynomialInProof_7 i).shiftByNegFirstMoment) where
  existsIsUnitFactorial v := by simp [F.existsIsUnitFactorial, rangeBound]
  range := F.range i
  height v := by
    rw [F.z]
    exact S.d.actNatAbsEq _ (F.rep.1.fin i)
  norm v := by
    rw [F.z]
    exact isometryDistEqEq_3 _ _

theorem mvPolynomialIdentity_187 (i : ℕ) : (F.E i).z 0 = F.mvPolynomialInProof_7 i := by
  rw [F.z, F.oneBound_33 0 (by simp [rangeBound])]
  exact one_smul _ _

theorem tendstoGtLam_7 : Tendsto (fun i => logInProof_7 S.c₀ (k + 1) (mulMemLinearMap S a i) (F.E i).H / ((S.lam i : ℝ) ^ 2 * R.J i))
    (R.U : Filter ℕ) (𝓝 0) := by
  simp only [F.diteEqLeftConstEq]
  exact tendstoGtLam_16 _ _ _ (lamBound_12 S (2 * a))

variable {x : S.X} {y : ℕ → S.A.M.F}

theorem valuationSubringBound_6 {u : ℕ → ℕ} (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hy : S.InlCondition y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).ringHomBound (atTopElim (u i, 1))) :
    (valuationSubringInProof.fin u).depth R * idealEqLog x ^ 2 - k * ((valuationSubringInProof.fin u).depth R * idealEqLog (S.inlConditionLeDist a (S.K Z w)) * idealEqLog x) + S.ht y -
      (k + 1) * S.ht F.mvPolynomialInProof_7 ≤ (valuationSubringInProof.fin u).depth R * (S.surjectiveIffValuation _).limUnderAtTop x ((S.surjectiveIffValuation (.fin u)).ν (S.inlConditionLeDist a (S.K Z w))) := by
  have key := powLeG_3 hy F.rep (tendstoGtLog hu).1 (S.tendstoGtMvPolynomial_2 (v := u) hu.2.1 hy F.rep) (tendstoGtLam_7 F) k (by
    filter_upwards [e, hu.1] with i condInr hi
    simpa only [condInr, mvPolynomialIdentity_187, valuationSubringInProof.u] using (mvPolynomialInProof_448 F i).fin S.hA.clsInProof_3 hi)
  have one : (valuationSubringInProof.fin fun _ => 1).depth R = 0 := UltrafilterFilterAtTopUniformOnData.limsupENNRealIdentity (by simp [valuationSubringInProof.u])
  rwa [S.valuationSubringIdentity_4 u (fun _ => 1) u 1 x _ (fun i => by simp) hu one (by exact UltrafilterFilterAtTopUniformOnData.cGt 1)
    (.of_forall fun _ => one_ne_zero), Nat.cast_one, one_smul] at key

theorem valuationSubringBound_4 {u : ℕ → ℕ} (hu : (valuationSubringInProof.inf u).SubringLamCondition R) (hy : S.InlCondition y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).ringHomBound (atTopElim (1, u i)) ∧ BinaryForms.IsIntegerStepWithin (y i) (F.E i).sumR) :
    (valuationSubringInProof.inf u).depth R * idealEqLog x ^ 2 - k * ((valuationSubringInProof.inf u).depth R * idealEqLog (S.inlConditionLeDist a (S.K Z w)) * idealEqLog x) + S.ht y -
      (k + 1) * S.ht F.mvPolynomialInProof_7 ≤ (valuationSubringInProof.inf u).depth R * (S.surjectiveIffValuation _).limUnderAtTop x ((S.surjectiveIffValuation (.inf u)).ν (S.inlConditionLeDist a (S.K Z w))) := by
  have hac : ∀ i, 0 < (fun _ => 1 : ℕ → ℕ) i ∧ (fun _ => 1 : ℕ → ℕ) i ≤ max (u i) 1 :=
    fun i => ⟨one_pos, le_max_right _ _⟩
  have hc : R.FilterExpCondition_2 (coeffEqSupport fun i => max (u i) 1) := by
    refine hu.2.1.elim fun C hC => ⟨C, ?_⟩
    filter_upwards [hC, hu.1] with i hi h2
    simpa [coeffEqSupport, valuationSubringInProof.u, max_eq_left (show 1 ≤ u i by simp only [valuationSubringInProof.u] at h2; omega)] using hi
  have statement_eq_proof_type : ∀ᶠ i in (R.U : Filter ℕ), max (u i) 1 = u i :=
    hu.1.mono fun i hi => max_eq_left (by simp only [valuationSubringInProof.u] at hi; omega)
  have size := lamBound_12 S (2 * a)
  have hρ : ∀ᶠ i in (R.U : Filter ℕ), BinaryForms.IsIntegerStepWithin (y i) ((k + 1) * mulMemLinearMap S a i) ∧ BinaryForms.IsIntegerStepWithin (F.mvPolynomialInProof_7 i) (mulMemLinearMap S a i) ∧
      (((k + 1) * mulMemLinearMap S a i : ℕ) : ℝ) ≤ ((k + 1) * ((2 * a : ℝ≥0) + 1) : ℝ) * S.lam i ∧
      (mulMemLinearMap S a i : ℝ) ≤ ((k + 1) * ((2 * a : ℝ≥0) + 1) : ℝ) * S.lam i := by
    filter_upwards [e, size] with i condInr hi
    have hR : (F.E i).sumR = (k + 1) * mulMemLinearMap S a i := by
      simp only [BinaryForms.Data.sumR, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hz := (F.E i).int 0
    rw [mvPolynomialIdentity_187, F.range] at hz
    refine ⟨hR ▸ condInr.2, hz, ?_, ?_⟩
    · push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    · exact hi.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_left (Nat.cast_nonneg k))) (Nat.cast_nonneg _))
  have key := powLeG_3 hy F.rep (tendstoGtLog hu).1 (S.tendstoGtLam_15 hac hc hy F.rep hρ) (tendstoGtLam_7 F) k (by
    filter_upwards [e, hu.1, statement_eq_proof_type] with i condInr hi hs
    simpa only [condInr.1, hs, Nat.cast_one, div_one, mvPolynomialIdentity_187, valuationSubringInProof.u] using (mvPolynomialInProof_448 F i).degreeOfLeN S.hA.clsInProof_3 hi)
  have hξ : R.logHeightLeFinrank_2 (fun i => Real.log ((max (u i) 1 : ℕ) / ((fun _ => 1 : ℕ → ℕ) i : ℕ))) =
      1 * (valuationSubringInProof.inf u).depth R := by
    rw [one_mul]
    refine UltrafilterFilterAtTopUniformOnData.limsupENNRealIdentity ((tendstoGtLog hu).1.congr' (statement_eq_proof_type.mono fun i hi => ?_))
    simp [hi, valuationSubringInProof.u]
  rwa [S.valuationSubringIdentity_3 hac hc u 1 x _ hu hξ, one_smul] at key

theorem depthBound_3 {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (hy : S.InlCondition y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).ringHomBound (atTopElim (𝔭.finInf i, den 𝔭 i)) ∧ BinaryForms.IsIntegerStepWithin (y i) (F.E i).sumR) :
    𝔭.depth R * idealEqLog x ^ 2 - k * (𝔭.depth R * idealEqLog (S.K Z w) * idealEqLog x) + S.D x - (k + 1) * S.D (S.K Z w) ≤
      𝔭.depth R * (S.surjectiveIffValuation 𝔭).limUnderAtTop x ((S.surjectiveIffValuation 𝔭).ν (S.inlConditionLeDist a (S.K Z w))) := by
  have base : 𝔭.depth R * idealEqLog x ^ 2 - k * (𝔭.depth R * idealEqLog (S.inlConditionLeDist a (S.K Z w)) * idealEqLog x) + S.ht y -
      (k + 1) * S.ht F.mvPolynomialInProof_7 ≤ 𝔭.depth R * (S.surjectiveIffValuation 𝔭).limUnderAtTop x ((S.surjectiveIffValuation 𝔭).ν (S.inlConditionLeDist a (S.K Z w))) := by
    cases 𝔭 with
    | fin u => exact valuationSubringBound_6 F h hy (e.mono fun i hi => by simpa [valuationSubringInProof.finInf, den] using hi.1)
    | inf u => exact valuationSubringBound_4 F h hy (e.mono fun i hi => by simpa [valuationSubringInProof.finInf, den] using hi)
  have d0 := (tendstoGtLog h).2
  have n0 : 0 ≤ idealEqLog x := dist_nonneg
  have hc : k * (𝔭.depth R * idealEqLog (S.inlConditionLeDist a (S.K Z w)) * idealEqLog x) ≤ k * (𝔭.depth R * idealEqLog (S.K Z w) * idealEqLog x) := by
    gcongr
    exact S.shortLipschitzWithLe a _
  have hz : (k + 1) * S.ht F.mvPolynomialInProof_7 ≤ (k + 1) * S.D (S.K Z w) := by
    gcongr
    exact F.ht
  linarith [S.csInfLeInlConditionLe hy]

end ArithmeticProofFramework.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
