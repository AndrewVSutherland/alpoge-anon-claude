module

public import P.Framework.PointHyperplaneModels.CellDecompositions.AddIdentity
public import P.Framework.PointHyperplaneModels.CellDecompositions.AdjoinIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
open PointHyperplaneModel
namespace PerfectRingInftyTheory
def arithmeticAllDegreesForm_2 (X : PointHyperplaneModel a) (j : ℕ) (c : TopIntSmulSubData M) (v : FpSpace p) : M.F :=
  (univInvFun_2 fun s => X.F (onePointZMod_17 v s)).subInProof_12 j (0 : K) c
structure AtTopMeasureCondition (X : PointHyperplaneModel a) (j : ℕ) (c : TopIntSmulSubData M) (η : ℝ) : Prop where
  inv : ∀ g, a.smul (valuationEqOne_7 p succSuccInjective g) c.z = c.z ∧ a.smul (valuationEqOne_7 p succSuccInjective g) c.z' = c.z'
  comapBound : ∀ x, X.IsBalancedAt 0 x → L2Filtration.PairingsCancelOnSteps c.z c.z' x
  isOpenMemTarget : dist (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) (X.f 0) ≤ η
  valuationIff_2 : dist (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z') (X.h 0) ≤ η
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem supportMonomialIdentity_3 {n n' m m' : M.F} (h : L2Filtration.IsOpposite n n') (h' : L2Filtration.IsOpposite m m') (e : n = m)
    (e' : n' = m') (j θ ϱ) : supportMonomial_3 p h j θ ϱ = supportMonomial_3 p h' j θ ϱ := by subst e e'; rfl
omit [Infinite K] [Algebra (ZMod p) K] in
theorem supportMonomialTop (hM : M.mass = 1) (X : PointHyperplaneModel a) (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (ϱ : ℕ) : AtTopMeasureCondition X j (supportMonomial_3 p X.antipodal j θ ϱ) (dist (X.f 0) ((X.f 0).truncate ϱ) + 2 / p ^ j) := by
  have hQ : (Frobenius.ofPerfectRing K p).Q j = (p : ℝ≥0) ^ j := Nat.cast_pow p j
  have hd := distBound_129 (p := p) X.antipodal j θ ϱ hM hθ
  refine ⟨fun g => ?_, fun x => supportMonomial_5 X.antipodal j θ ϱ, hQ ▸ hd.1, hQ ▸ hd.2⟩
  have h' := (coneInProof_5 (a.hom (valuationEqOne_7 p succSuccInjective g)) (a.rank_hom_app _ Unit)).2 X.antipodal
  have hc := appSupportMonomial (p := p) X.antipodal j θ ϱ _ _ h'
  rw [supportMonomialIdentity_3 h' X.antipodal (equivSwapEq X g) (equivSwapEq_2 X g)] at hc
  exact ⟨hc.1.symm, hc.2.symm⟩
variable (X : PointHyperplaneModel a) (j : ℕ) (c : TopIntSmulSubData M)
theorem matrixZModGt : arithmeticAllDegreesForm_2 X j c (e p 0) = (univInvFun_2 fun s => X.F (pointVector s)).subInProof_12 j (0 : K) c := by
  rw [arithmeticAllDegreesForm_2, repIdentityZModEq]
theorem matrixIdentity_427 : radius X.onePointInfty_3 = matrixInProof_54 fun s => X.F (pointVector s) := rfl
theorem mulZeroEq {r : ZMod p} (hr : r ≠ 0) (v : FpSpace p) : arithmeticAllDegreesForm_2 X j c (r • v) = arithmeticAllDegreesForm_2 X j c v := by
  obtain ⟨γ, h₁, h₂⟩ := onePointIdentity_14 hr
  rw [arithmeticAllDegreesForm_2, arithmeticAllDegreesForm_2, funext (inftyRootEq X hr h₁ h₂ v), ← zModEqOnePoint (K := K) (p := p),
    subAppGt (fun s => X.F (onePointZMod_17 v s)), h₂, mul_zero]
theorem matrixIdentitySumIdentityEq_2 : (arithmeticAllDegreesForm_2 X j c (e p 0)).rankMeasure = X.onePointInfty_3.rankMeasure := by
  rw [matrixZModGt, onePointIdentity_16]; rfl
theorem matrixIdentitySumIdentityEq : radius (arithmeticAllDegreesForm_2 X j c (e p 0)) = radius X.onePointInfty_3 := by
  rw [matrixZModGt, matrixIdentity_211]; rfl
theorem valueEqZero_307 : (arithmeticAllDegreesForm_2 X j c (e p 0)).firstMoment = 0 := by
  have hs : X.onePointInfty_3.firstMoment = 0 := by
    change (frobeniusLimitFp (fun s => X.F (pointVector s)) OnePoint.infty).firstMoment = 0
    rw [sumIdentity_174]
    exact Finset.sum_eq_zero fun s _ => X.normIdentity (valueNeZero_5 s)
  rw [← hs]; simp only [L2Filtration.firstMoment, matrixIdentitySumIdentityEq_2]
theorem distIdentity_79 (A : ℝ≥0) : dist (arithmeticAllDegreesForm_2 X j c (e p 0)) ((arithmeticAllDegreesForm_2 X j c (e p 0)).truncate A) =
    dist X.onePointInfty_3 (X.onePointInfty_3.truncate A) := by
  have h₁ := L2Filtration.distEqMax A (arithmeticAllDegreesForm_2 X j c (e p 0))
  have h₂ := L2Filtration.distEqMax A X.onePointInfty_3
  rw [matrixIdentitySumIdentityEq_2] at h₁
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp (h₁.trans h₂.symm)
theorem appCone_5 (θ : ℝ) (ϱ : ℕ) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) {n n' : N.F}
    (hn : L2Filtration.IsOpposite n n')
    (hk : ∀ x, L2Filtration.PairingsCancelOnSteps n n' (FiniteMassSubmoduleSystem.mapFiltration φ hφ x)) : ∑ s, conePairing (FiniteMassSubmoduleSystem.mapFiltration φ hφ (X.F (pointVector s))) n ≤
      conePairing (FiniteMassSubmoduleSystem.mapFiltration φ hφ (arithmeticAllDegreesForm_2 X j (supportMonomial_3 p X.antipodal j θ ϱ) (e p 0))) n := by
  obtain ⟨c', hz, hz'⟩ := appTopInProof (supportMonomial_3 p X.antipodal j θ ϱ) φ hφ
  have hc := (matrixNonposMatrixIdentity c'.topInProof hn (hz ▸ hk _) (hz' ▸ hk _)).1
  rw [matrixZModGt, appHz_2 _ j _ _ φ hφ c' hz hz']
  exact matrixBound_81 _ j _ hc
namespace AtTopMeasureCondition
variable {X j c} {η : ℝ} (h : AtTopMeasureCondition X j c η)
include h
theorem appHzAIdentityEq (g : eventuallyFixingGL p) {v : FpSpace p} (hvImpl : v ≠ 0) :
    a.smul (valuationEqOne_7 p succSuccInjective g) (arithmeticAllDegreesForm_2 X j c v) = arithmeticAllDegreesForm_2 X j c (g.1 v) := by
  rw [arithmeticAllDegreesForm_2, arithmeticAllDegreesForm_2, Action.smul, appHz_2 _ j _ c _ _ c (h.inv g).1.symm (h.inv g).2.symm]
  congr 2
  funext s
  rw [← inftyEq_2]
  exact X.smul_F _ _ (valueNeZero_146 hvImpl s)
theorem aIdentity {Z : M.F} (hZImpl : X.IsBalancedAt 0 Z) :
    ∑ s, conePairing (X.F (pointVector s)) Z ≤ conePairing (arithmeticAllDegreesForm_2 X j c (e p 0)) Z := by
  rw [matrixZModGt]; exact matrixBound_81 _ j _ (h.comapBound Z hZImpl)
theorem topSetoidMembershipEq : conePairing (arithmeticAllDegreesForm_2 X j c (e p 0)) X.V = (p + 1) * radius (X.f 0) ^ 2 ∧
    IdealIndRenameBindData X.V X.V' (arithmeticAllDegreesForm_2 X j c (e p 0)) := by
  have hk := matrixIdentity_323 (z := fun s => X.F (pointVector s)) j (0 : K) X.zeroNeOneSub
    (zModOnePoint_3 X) (h.comapBound _ (topBox_2 X)) (h.comapBound _ (topBox X))
  rw [matrixZModGt]
  exact ⟨by rw [hk.1, Finset.sum_congr rfl fun s _ => matrixEqPow_10 X s, onePointEqAdd], hk.2.2⟩
omit [Infinite K] [Algebra (ZMod p) K] in
theorem distLeMul_8 {y : M.F} (hy : L2Filtration.PairingsCancelOnSteps c.z c.z' y) :
    polynomialMvPolynomial_2 (X.f 0) (X.h 0) y ≤ 2 * η * radius y := by
  set q := ((Frobenius.ofPerfectRing K p).Q j)⁻¹
  have hq : conePairing y (q • c.z) + conePairing y (q • c.z') = 0 := by
    rw [matrixIdentity_2, matrixIdentity_2, ← mul_add, (c.topInProof.sEqStep y).1 hy, mul_zero]
  have d₁ := (le_abs_self _).trans ((matrixLeDist_2 y (q • c.z) (X.f 0)).trans
    (mul_le_mul_of_nonneg_left h.isOpenMemTarget (valueNonneg y)))
  have d₂ := (le_abs_self _).trans ((matrixLeDist_2 y (q • c.z') (X.h 0)).trans
    (mul_le_mul_of_nonneg_left h.valuationIff_2 (valueNonneg y)))
  change -(conePairing y (X.f 0) + conePairing y (X.h 0)) ≤ 2 * η * radius y
  linarith
theorem mulBoundInProof_66 : polynomialMvPolynomial_2 (X.f 0) (X.h 0) (arithmeticAllDegreesForm_2 X j c (e p 0)) ≤ 2 * η * radius X.onePointInfty_3 := by
  rw [← matrixIdentitySumIdentityEq X j c]
  exact h.distLeMul_8 (by rw [matrixZModGt]; exact submonoidEnd.submonoidEndComapBound (univInvFun_2 fun s => X.F (pointVector s)) j _ c)
theorem matrixIdentity_201 : conePairing (arithmeticAllDegreesForm_2 X j c (e p 0)) (X.f 1) =
    conePairing (arithmeticAllDegreesForm_2 X j c (e p 0)) (X.h 0) + (p + 1) * radius (X.f 0) ^ 2 := by
  rw [topTopBoxEq X, IdealIndRenameBindData.matrixBound X.zeroNeOneSub (onePointInfty_8 X) h.topSetoidMembershipEq.2, h.topSetoidMembershipEq.1]
theorem parMatrixIdentityEq : polynomialMvPolynomial_2 (X.f 1) (X.h 1) (arithmeticAllDegreesForm_2 X j c (e p 0)) =
    polynomialMvPolynomial_2 (X.f 0) (X.h 0) (arithmeticAllDegreesForm_2 X j c (e p 0)) := by
  have hV := h.topSetoidMembershipEq.2
  change -(_ + _) = -(_ + _)
  rw [topTopBoxEq X, topTopBoxEq_2 X, IdealIndRenameBindData.matrixBound X.zeroNeOneSub (onePointInfty_8 X) hV,
    IdealIndRenameBindData.matrixBound ((boxMidIdentityEq _ _).trans X.zeroNeOneSub) (zModOnePoint_4 X).symm hV.symm]
  unfold IdealIndRenameBindData at hV
  linarith
theorem valueNonpos_4 : polynomialMvPolynomial_2 (X.f 2) (X.h 2) (arithmeticAllDegreesForm_2 X j c (e p 0)) ≤ 0 := by
  have hn : L2Filtration.IsOpposite (X.f 2) (X.h 2) := X.valueEqZero_32 (eventuallyGtAtTopMono 2) (by simp)
  have hk := matrixIdentity_323 (z := fun s => X.F (pointVector s)) j (0 : K) hn
    (fun s => (hn.sEqStep _).2 (by rw [matrixEqZero_61, matrixEqZero_49, add_zero]))
    (h.comapBound _ (eqOrNeInr_2 X 2)) (h.comapBound _ (eqOrNeInr X 2))
  rw [matrixZModGt]; change -(_ + _) ≤ 0; rw [hk.2.2, neg_zero]
omit [Infinite K] [Algebra (ZMod p) K] in
theorem valueNonneg_3 : 0 ≤ η := dist_nonneg.trans h.isOpenMemTarget
theorem comapBoundZeroLeOneLe (i : ℕ) (hi : i ≤ 2) :
    polynomialMvPolynomial_2 (X.f i) (X.h i) (arithmeticAllDegreesForm_2 X j c (e p 0)) ≤ 2 * η * radius X.onePointInfty_3 := by
  interval_cases i
  · exact h.mulBoundInProof_66
  · exact h.parMatrixIdentityEq.le.trans h.mulBoundInProof_66
  · exact h.valueNonpos_4.trans (mul_nonneg (mul_nonneg zero_le_two h.valueNonneg_3) (valueNonneg _))
theorem powLeMul_7 :
    |conePairing (arithmeticAllDegreesForm_2 X j c (e p 0)) (X.f 0) + conePairing (arithmeticAllDegreesForm_2 X j c (e p 0)) (X.f 1) -
      (p + 1) * radius (X.f 0) ^ 2| ≤ 2 * η * radius X.onePointInfty_3 := by
  have d₀ := h.mulBoundInProof_66
  unfold polynomialMvPolynomial_2 at d₀
  have hle := X.antipodal.matrixNonpos (arithmeticAllDegreesForm_2 X j c (e p 0))
  rw [h.matrixIdentity_201, abs_le]; constructor <;> linarith
end AtTopMeasureCondition
theorem submonoidEndIdentity_12 (Y : PointHyperplaneModel a) (s : OnePoint (ZMod p)) :
    submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (Y.F (pointVector s)) (univInvFun_2 fun s => X.F (pointVector s)) =
      submonoidEnd.isIntegralToSubring (0 : K) (Y.f 0) (univInvFun_2 fun s => X.F (pointVector s)) := by
  classical
  obtain ⟨g, γ, hγ, algebraMapInProof_147⟩ := zModIdentity_3 (a := a) s
  have hY := algebraMapInProof_147 Y ((0 : ZMod p) : OnePoint (ZMod p))
  rw [zModIdentity_16, hγ] at hY
  have hPolynomialMembership : (univInvFun_2 fun t => X.F (pointVector t)).hom (a.hom g) (a.rank_hom_app g Unit) =
      (univInvFun_2 fun t => X.F (pointVector t)).algebraMapInProof_7 (γ.map (algebraMap (ZMod p) K)) := by
    rw [← appZMod, ← algebraMapIdentity_101]
    exact congrArg univInvFun_2 (funext fun t => algebraMapInProof_147 X t)
  rw [← hY, Action.smul, ← hγ, rationalPointSmul, ← (submonoidEnd.matrixIdentity_137 _
    (univInvFun_2 fun t => X.F (pointVector t)) _ _ _).2.2, ← hPolynomialMembership, submonoidEnd.monotoneZeroLeOneEq, zModEqOnePoint]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem distIdentity_121 {Y : PointHyperplaneModel a} (hY : X.IsBalancedAt 0 (Y.f 0)) (s : OnePoint (ZMod p)) :
    dist (X.F (pointVector s)) (Y.F (pointVector s)) = radius (Y.f 0 ⊞₂ X.h 0) := by
  obtain ⟨g, γ, hγ, algebraMapInProof_147⟩ := zModIdentity_3 (a := a) s
  rw [← hγ, ← algebraMapInProof_147, ← algebraMapInProof_147, zModIdentity_16, Action.smul, Action.smul, (isometryCone_2 _ _).dist_eq]
  have e := IdealIndRenameBindData.distBound ((boxMidIdentityEq _ _).trans X.antipodal) (IdealIndRenameBindData.symm ((X.antipodal.sEqStep _).1 hY))
    (matrixIdentitySmul X.antipodal).symm
  rw [show X.f 0 ⊞₂ X.h 0 = 0 from X.antipodal] at e
  rw [dist_comm, ← e]; rfl
variable {X j c} in
theorem AtTopMeasureCondition.existsArithmeticAbelianHeights {η : ℝ} (h : AtTopMeasureCondition X j c η) {Y : PointHyperplaneModel a} (hY : X.IsBalancedAt 0 (Y.f 0)) :
    Y.aevalIdentity_4 ≤ X.aevalIdentity_4 + 2 * (p + 1) * conePairing (arithmeticAllDegreesForm_2 X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) +
      2 * ((p + 1) * radius (Y.f 0 ⊞₂ X.h 0)) ^ 2 + 4 * (p + 1) * η * radius X.onePointInfty_3 := by
  have env := ((matrixSumIdentity fun s => X.F (pointVector s)).powLeDist_2 (matrixSumIdentity fun s => Y.F (pointVector s))).2
  simp only [submonoidEnd.TotalDegreeTopCondition, sumIdentity_77, leftInverseInvFunInjective, submonoidEndIdentity_12, distIdentity_121 X hY, onePointEqAdd, matrixIdentity_188,
    ← matrixIdentity_427] at env
  have g₁ := submonoidEnd.subLeMatrix_2 (ξ := univInvFun_2 fun s => X.F (pointVector s)) (j := j)
    (s := (0 : K)) (c := c) (Y.f 0)
  rw [yIdentity_11 c (h.comapBound _ hY), ← matrixZModGt, matrixIdentity] at g₁
  have g₂ := (submonoidEnd.subLeDist (univInvFun_2 fun s => X.F (pointVector s)) (0 : K)
    (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) (X.f 0)).trans (mul_le_mul_of_nonneg_right h.isOpenMemTarget (valueNonneg _))
  rw [matrixIdentity_188, ← matrixIdentity_427] at g₂
  have g₃ := (le_abs_self _).trans ((matrixLeDist_2 (arithmeticAllDegreesForm_2 X j c (e p 0))
    (Y.f 0 ⊞₂ ((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z') (Y.f 0 ⊞₂ X.h 0)).trans
    (mul_le_mul_of_nonneg_left ((distBound _ _ _ _).trans (by simpa using h.valuationIff_2))
      (valueNonneg _)))
  rw [matrixIdentitySumIdentityEq] at g₃
  have hp : (0 : ℝ) ≤ p + 1 := by positivity
  change radius Y.onePointInfty_3 ^ 2 ≤ radius X.onePointInfty_3 ^ 2 + _ + _ + _
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add g₁ g₂) g₃) hp]
end PerfectRingInftyTheory
end ArithmeticProofFramework.ResidueGeometry
