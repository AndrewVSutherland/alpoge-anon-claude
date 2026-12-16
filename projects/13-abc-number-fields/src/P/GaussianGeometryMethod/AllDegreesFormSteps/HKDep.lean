import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2
import P.GaussianGeometryEstimates.IndependenceAndRenaming.SubmoduleCondition
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

namespace DepPrimesCondition_2

theorem isUnitZMod_3 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have hNeInProof : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 hNeInProof)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

end DepPrimesCondition_2

theorem varArithmeticDep_4 : DepConditionCondition_6 := by
  intro parInProof_21 hDepIdentity_6 coeUnitOfCoprime shiftInProof_6 A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨hDep_7, -, -, -, hDep_8, -, -, -, -, -, -, -, -, -, -, -, -, resInProof_22, hVarArithmeticVar,
    -, -, -, -, submoduleCondition_68, -, varArithmeticVar_2, -⟩ := arithmeticElimInr
  have hFilterIdentity_6 : UnivFilterCondition.NeZeroSubmoduleCondition_3 := UnivFilterCondition.filterInProof.FilterPrimesPrimesCondition.existsDisjointRenaming_2 arithmeticElimInr
  have pderivGt := hDepIdentity_6 K dep τ hN hS
  have sl := coeUnitOfCoprime K dep τ hN hS
  have hπ : 0 < K.π := hN.arithmeticOrder.1
  let e₀ : matrixInProof_2 dep × K.C ↪ toLexInProof K dep × K.C :=
    Function.Embedding.inr.prodMap (Function.Embedding.refl _)
  have elimInProof_171 : LocMeasureCondition (R.Z ∘ e₀) (K.filterInProof_4 (logHeightLeFinrank_2 K dep ∘ Sum.inr)) 0 :=
    hDep_7 R.Z (K.filterInProof_4 (logHeightLeFinrank_2 K dep)) 0 R.hElimGt e₀
  have hfam := ((shiftInProof_6 K hN).2 (R.Z ∘ e₀) (logHeightLeFinrank_2 K dep ∘ Sum.inr) elimInProof_171 pderivGt.card.2.2).1
    (fun α => (pderivGt.size (.inr α)).2) 1 le_rfl
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : matrixInProof_2 dep × K.C → submoduleInProof_16 := fun β ω => eNNRealIdentity (powNeZero (depInProof_8 K dep τ u)) R.Z (algebraMapIdentity K dep τ β.1, β.2) ω
  have hDepGt : subalgebraMvPolynomial L (submoduleInProof_21 g R.F) (K.π / 4) :=
    submoduleCondition_68 _ _ _ (hDep_8 _ _ _ hoff fun (β : matrixInProof_2 dep × K.C) v => v (algebraMapIdentity K dep τ β.1, β.2))
  change K.S.EvalGtNcardCondition 1 _
  refine (parInProof_21 K.S).mono ((parInProof_21 K.S).ne q) le_rfl fun P hP realInProof_31 => ?_
  obtain ⟨E₀, distInProof_12⟩ := hfam P hP
  obtain ⟨E, hE, hind⟩ :=
    hFilterIdentity_6 _ (R.Z ∘ e₀) R.I R.I' E₀ _ (fun α => R.dependsOnInr α.1 α.2) R.disjointSpan distInProof_12
  have hq : IsUnit (((q : ℕ) : ZMod ((P.1 : ℕ) ^ n))) :=
    DepPrimesCondition_2.isUnitZMod_3 realInProof_31 n
  let U : (ZMod ((P.1 : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : FamElimInrDepNilData dep → (DepMatrixCarrier K dep → ℤ) → ℤ := fun β => (sl.hDepIdentity_3 u β).choose
  let Y : ResidueGeometry.ExportDependsOnTheory.SizeCarrier_2 R.I → K.C → DepMatrixCarrier K dep → ℤ :=
    fun c I x => R.Z (.inl x, I) (extendByZero R.I c)
  let w : matrixInProof_2 dep × K.C → (ZMod ((P.1 : ℕ) ^ n))ˣ := fun α =>
    if α.1.2 then 1 else U ^ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity α.1.1)
  let s : ResidueGeometry.ExportDependsOnTheory.SizeCarrier_2 R.I → matrixInProof_2 dep × K.C → ZMod ((P.1 : ℕ) ^ n) := fun c α =>
    if α.1.2 then 0 else ((fs α.1.1 (Y c α.2) : ℤ) : ZMod ((P.1 : ℕ) ^ n))
  let e : ResidueGeometry.ExportDependsOnTheory.SizeCarrier_2 R.I →
      (matrixInProof_2 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) ≃ (matrixInProof_2 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P.1 : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := ResidueGeometry.Indep.mvPolynomialDvdAeval hE.1 hind e
  let E₁ : matrixInProof_2 dep × K.C → MixedSampleSpace → ZMod ((P.1 : ℕ) ^ n) := fun α ω =>
    e (ResidueGeometry.submoduleSize R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (e₀ α) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨⟨β, b⟩, I⟩ := β
    cases b
    · have hl := (sl.hDepIdentity_3 u β).choose_spec (fun α => R.Z (α, I) ω)
      have hY : Y (ResidueGeometry.submoduleSize R.I ω) I = (fun α => R.Z (α, I) ω) ∘ Sum.inl :=
        funext fun x => ResidueGeometry.ExportDependsOnTheory.submoduleSizeIdentity (R.dependsOnInl x I) ω
      have hw : ((w ((β, false), I) : (ZMod ((P.1 : ℕ) ^ n))ˣ) : ZMod ((P.1 : ℕ) ^ n)) =
          ((u ^ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [w, U, u, Bool.false_eq_true, ite_false, Units.val_pow_eq_pow_val,
          IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (ResidueGeometry.submoduleSize R.I ω) ((β, false), I) =
          ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, ite_false, hY]
      calc E₁ ((β, false), I) ω = s (ResidueGeometry.submoduleSize R.I ω) ((β, false), I) +
            (w ((β, false), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, false), I) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) +
            ((u ^ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          rw [hs, hw, h ((β, false), I)]
          rfl
        _ = ((L ((β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          change _ = ((depInProof_8 K dep τ u (fun α => R.Z (α, I) ω) (algebraMapIdentity K dep τ (β, false)) : ℤ) :
            ZMod ((P.1 : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ ((β, true), I) ω = s (ResidueGeometry.submoduleSize R.I ω) ((β, true), I) +
            (w ((β, true), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, true), I) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          simp only [s, w, ite_true, Units.val_one, one_mul, zero_add, h ((β, true), I)]
          rfl
        _ = _ := rfl
  have hCoeffMemExpBound : ZModCondition ((P.1 : ℕ) ^ n) L E₁ ((1 : ℕ) * K.π) := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have monicInProof_35 : ZModCondition ((P.1 : ℕ) ^ n) (submoduleInProof_21 g R.F) E₁ ((1 : ℕ) * K.π + K.π / 4) :=
    resInProof_22 _ _ _ E₁ _ (K.π / 4) hCoeffMemExpBound hDepGt
  have hloc : ∀ β, Loc (submoduleInProof_21 g R.F β) := fun β => (R.hElimGt.1 (algebraMapIdentity K dep τ β.1, β.2)).locInProof g
  have hMonoIdentity := hVarArithmeticVar _ (submoduleInProof_21 g R.F) E₁ _ monicInProof_35 hloc g⁻¹
  have hback : submoduleInProof_21 g⁻¹ (submoduleInProof_21 g R.F) = R.F := by
    funext β
    change moveVar (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [hback] at hMonoIdentity
  refine ⟨fun α => moveVar g⁻¹ (E₁ α), varArithmeticVar_2 _ _ _ _ _ hMonoIdentity (by push_cast; linarith), ?_⟩
  have hfix : (fun ω α => moveVar g ((fun α => moveVar g⁻¹ (E₁ α)) α) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change moveVar (g * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [mul_inv_cancel]
    rfl
  rw [hfix]
  exact hI

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0

namespace ExplicitInequalitiesCondition
variable {A : SubmoduleMaskElimMaskData} {q : Nat.Primes}
theorem mulBoundInProof_265 (midpoint : PlaceMatrixCondition) {c : ℝ} (mapDomainEqDegree : PrimesSubgroupEquivPolynomialData A c) {U T : A.M.F} {h : subgroupEquiv}
    {R N : ℕ} {μ : ℝ≥0}
    {B θ η ε : ℝ} (fin : A.RangeStepCondition U) (lab : BinaryForms.IsIntegerStepWithin U R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hN : (N : ℝ) * θ ^ 4 = 1)
    (hB : μ * radius U.shiftByNegFirstMoment ≤ B) (hη : μ * η ≤ B ^ 2 * θ ^ 4 / 2)
    (c₁ : A.B.scalarColumnImage q ((N : ℝ≥0) • U) (h • U) ≤ η)
    (c₂ : A.B.scalarColumnImage q ((N : ℝ≥0) • h • U) U ≤ η) (hT : dist T (h • T) ≤ ε) :
    (A.natDegreeNeEval_2 q).b T ((A.natDegreeNeEval_2 q).isUnitIffEval (μ • U)) - ε * B - 2 * θ * B * radius T.shiftByNegFirstMoment ≤
      (A.natDegreeNeEval_2 q).b T ((A.natDegreeNeEval_2 q).isUnitIffEval ((2⁻¹ * μ) • (U ⊞₂ h • U))) := by
  have inlInr_2 : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have s0 : 0 ≤ μ * radius U.shiftByNegFirstMoment := mul_nonneg μ.2 (valueNonneg _)
  have constantZeroImpl : 0 ≤ B := s0.trans hB
  have existsMatrixFull : ∀ y z : A.M.F, (A.natDegreeNeEval_2 q).isUnitIffEval (h • y) = h • (A.natDegreeNeEval_2 q).isUnitIffEval y ∧
      (A.natDegreeNeEval_2 q).b (h • z) (h • (A.natDegreeNeEval_2 q).isUnitIffEval y) = (A.natDegreeNeEval_2 q).b z ((A.natDegreeNeEval_2 q).isUnitIffEval y) :=
          fun y z => A.placeEq q h y z _
  have norm : radius (h • U).shiftByNegFirstMoment = radius U.shiftByNegFirstMoment := by
    rw [← (A.natDegreeNeEval_2 q).distIdentity_5, ← (A.natDegreeNeEval_2 q).distIdentity_5, (existsMatrixFull U U).1,
        ← _root_.dist_smul h ((A.natDegreeNeEval_2 q).isUnitIffEval U),
      (A.integralIdentityIdentity_3 q h L2Point.o).2]
  have cross : ∀ w Θ : A.M.F, A.RangeStepCondition w → A.RangeStepCondition Θ → BinaryForms.IsIntegerStepWithin w R → BinaryForms.IsIntegerStepWithin Θ R → radius Θ.shiftByNegFirstMoment =
      radius U.shiftByNegFirstMoment →
      A.B.scalarColumnImage q ((N : ℝ≥0) • w) Θ ≤ η → A.B.matrixSupportMonomial q (μ • Θ) (μ • w) ≤ B ^ 2 * θ ^ 4 :=
          fun w Θ f f' l l' e hc => by
    refine (mapDomainEqDegree.cross q w Θ R N μ f f' l l' inlInr_2).trans ?_
    have inv : (2 * N : ℝ)⁻¹ = θ ^ 4 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hc μ.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 hB 2) (pow_pos hθ 4).le
    rw [e, div_eq_mul_inv, inv]
    linarith
  have main := midpoint (A.natDegreeNeEval_2 q) (μ • U) (μ • h • U) T _
    (cross U (h • U) fin (fin.valuationStrictBound h) lab (TransIsBigOCeilLtAddOneTheory.mapTopMapBot lab h) norm c₁)
    (cross (h • U) U (fin.valuationStrictBound h) fin (TransIsBigOCeilLtAddOneTheory.mapTopMapBot lab h) lab rfl c₂)
  have err : √(2 * (B ^ 2 * θ ^ 4) + radius (μ • U).shiftByNegFirstMoment * √(B ^ 2 * θ ^ 4)) ≤ 2 * θ * B := by
    rw [show B ^ 2 * θ ^ 4 = (B * θ ^ 2) ^ 2 by
        ring, Real.sqrt_sq (by positivity), L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * θ ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁ (n := 2))
        (show 0 ≤ (θ * B) ^ 2 by positivity)
    nlinarith [sq_nonneg (θ * B)]
  have swap : (μ • h • U : A.M.F) = h • μ • U := (A.toMassActSubmoduleSystemChainData.subgroupEquivNatAbsEq h μ U).symm
  have evalBoundInProof := (abs_le.1 (((A.natDegreeNeEval_2 q).integralIdentityIdentity T (h • T)).2.2.2.2 ((A.natDegreeNeEval_2 q).isUnitIffEval (μ • h • U)) L2Point.o
    ((A.natDegreeNeEval_2 q).integralIdentityIdentity _ T).2.1 (A.natDegreeNeEval_2 q).integralIdentityEqZero)).1
  rw [(A.natDegreeNeEval_2 q).valueEqZero_16, (A.natDegreeNeEval_2 q).valueEqZero_16, (A.natDegreeNeEval_2 q).distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3, norm] at evalBoundInProof
  have statement_eq_proof_type : (A.natDegreeNeEval_2 q).b (h • T) ((A.natDegreeNeEval_2 q).isUnitIffEval (μ • h • U)) =
      (A.natDegreeNeEval_2 q).b T ((A.natDegreeNeEval_2 q).isUnitIffEval (μ • U)) := by
    rw [swap, (existsMatrixFull (μ • U) T).1, (existsMatrixFull (μ • U) T).2]
  have prod := mul_le_mul ((L2Filtration.distBound_2 (L := A.M.Sub Unit) A.eNNRealLeMetric T (h • T)).trans hT) hB s0
      (dist_nonneg.trans hT)
  have e0 := mul_nonneg (dist_nonneg.trans hT) constantZeroImpl
  have := mul_le_mul_of_nonneg_left err (valueNonneg T.shiftByNegFirstMoment)
  rw [mul_smul, boxIdentity μ]
  linarith
end ExplicitInequalitiesCondition

theorem midpointGram : DepConditionCondition_28 := by
  intro midpoint gram A n ι _ _ K dep τ hN hS R q m hG T ε ε0 hT
  obtain ⟨u₀, succ, isRelPrimeBind⟩ := R.existsMatrixDiagonal
  have all := (gram K dep τ hN hS).all
  have g0Impl : 0 ≤ valuationLtOne K.S (aevalEqCoeff K dep τ) 0 := Real.sqrt_nonneg _
  generalize valuationLtOne K.S (aevalEqCoeff K dep τ) 0 = g at isRelPrimeBind all g0Impl
  have LatticeSubmoduleCondition := hN.starPos
  have valueNeZero_21 := hN.lamStrictBound
  have hValuePosIdentity_7 := hN.valuePos_4 60
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.pos
  have hg : g ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_mul_le_mul_left (all.trans_eq ?_) hN.valuePos_8
    rw [← hN.powIdentity_14]
    ring
  have torsionPoints_2 : 100 * K.erImpl 60 ≤ K.lam := (hN.mulBoundInProof_6 (by norm_num)).trans_eq RealDepData.LamLowDepData.lamIdentity_3
  have hLamEqLeMulOfOneLeLeft : K.lam ≤ (K.Q : ℝ) ^ 21 * K.lam := le_mul_of_one_le_left valueNeZero_21.le (hN.oneLeLam 21)
  have root : ∀ l : ℕ, (1 : ℝ) ≤ √2 ^ l ∧ √2 ^ l * √2 ^ l = 2 ^ l := fun l =>
    ⟨one_le_pow₀ (Real.one_le_sqrt.2 one_le_two), by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]⟩
  have size : ∀ l ≤ K.j₀, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * radius (R.U l).shiftByNegFirstMoment ≤
      m * (g / √2 ^ l + 2 * K.erImpl 60) := fun l hl => by
    have s0 := one_pos.trans_le (root l).1
    refine (mul_le_mul_of_nonneg_left (isRelPrimeBind l hl).2 (NNReal.coe_nonneg _)).trans_eq ?_
    push_cast
    rw [inv_pow, ← (root l).2]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((K.Q : ℝ) ^ 21 * K.lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (K.Q : ℝ) ^ 25 := ⟨_, rfl⟩
  have valueNeZero_6 : 0 < θ := hθ ▸ by positivity
  have eta : ∀ l : ℕ, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * K.S.η ≤ B ^ 2 * θ ^ 4 / 2 := fun l => by
    have h₁ : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) ≤ m := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : B ^ 2 * θ ^ 4 = (m * K.erImpl 29) ^ 2 := by
      rw [hB, hθ, RealDepData.LamLowDepData.lamIdentity_4]
      field_simp
    have h₃ : 100 ≤ K.erImpl 29 := le_trans (by linarith [hN.oneBound_7 (i := 30) (by norm_num)])
      (hN.mulBoundInProof_6 (i := 29) (j := 30) (by norm_num))
    have h₄ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans m1)) 2
    have h₅ := mul_le_mul h₁ hN.levelLeOne K.S.hValuePos_2.le (zero_le_one.trans m1)
    rw [h₂]
    nlinarith
  have steps : ∀ l ≤ K.j₀, (A.natDegreeNeEval_2 q).b T (R.mvPolynomialEqAeval q m) - l * (ε * B + 2 * θ * B * radius T.shiftByNegFirstMoment) ≤
      (A.natDegreeNeEval_2 q).b T ((A.natDegreeNeEval_2 q).isUnitIffEval ((2⁻¹ ^ l * m : ℝ≥0) • R.U l)) := fun l hl => by
    induction l with
    | zero => simp [u₀, DepSubmoduleSubgroupEquivDepData.mvPolynomialEqAeval]
    | succ l ih =>
      have lt : l < K.j₀ := hl
      have bound : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * radius (R.U l).shiftByNegFirstMoment ≤ B := by
        refine (size l lt.le).trans (hB ▸ mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans m1))
        linarith [div_le_self g0Impl (root l).1]
      have step := ExplicitInequalitiesCondition.mulBoundInProof_265 midpoint K.S.bGt.twist (isRelPrimeBind l lt.le).1.1
          (isRelPrimeBind l lt.le).1.2.1 valueNeZero_6
        (hθ ▸ (div_le_one (hN.powStrictBound_2 25)).2 (hN.oneLeLam 25)) (N := K.Q ^ 100)
        (by rw [hθ]; push_cast; field_simp) bound (eta l) (hG.merge l lt).1 (hG.merge l lt).2
            (hT l lt)
      rw [succ, pow_succ', mul_assoc (2⁻¹ : ℝ≥0), Nat.cast_succ]
      linarith [ih lt.le]
  have last := (abs_le.1 ((A.natDegreeNeEval_2 q).distBound_13 T ((A.natDegreeNeEval_2 q).isUnitIffEval ((2⁻¹ ^ K.j₀ * m : ℝ≥0) • R.U K.j₀)))).2
  rw [(A.natDegreeNeEval_2 q).distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3] at last
  have deep : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
    rw [(root _).2, ← pow_add]
    exact_mod_cast hN.depth.1
  have small : g / √2 ^ K.j₀ + 2 * K.erImpl 60 ≤ K.lam := by
    have : g / √2 ^ K.j₀ ≤ K.lam / 2 := by
      rw [div_le_iff₀ (one_pos.trans_le (root _).1)]
      nlinarith
    linarith
  have powerSeries := valueNonneg T.shiftByNegFirstMoment
  have j0Impl : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hN.depth.2.2
  have constantZeroImpl : 0 ≤ B := hB ▸ by positivity
  have tot : (A.natDegreeNeEval_2 q).b T (R.mvPolynomialEqAeval q m) ≤ m *
      ((K.lam + 2 * K.erImpl 2) * radius T.shiftByNegFirstMoment + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left
        ((size _ le_rfl).trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans m1))) powerSeries
    have h₂ := mul_le_mul_of_nonneg_right j0Impl (show 0 ≤ ε * B + 2 * θ * B * radius T.shiftByNegFirstMoment by positivity)
    have h₃ : (K.Q : ℝ) ^ 2 * (ε * B + 2 * θ * B * radius T.shiftByNegFirstMoment) =
        m * (2 * K.erImpl 2 * radius T.shiftByNegFirstMoment + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
      rw [hB, hθ, RealDepData.LamLowDepData.lamIdentity_4]
      field_simp
      ring
    linarith [steps _ le_rfl]
  have matrixIdentity_5 : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hN.logDetEqMax.1]
  have hValuePosIdentity_6 := hN.valuePos_4 2
  have fst : K.L * (K.lam + 2 * K.erImpl 2) ≤ K.erImpl 11 * K.J := by
    have h₁ : K.L * K.lam = K.erImpl 13 * K.J := by rw [← RealDepData.LamLowDepData.lamIdentity_3, RealDepData.LamLowDepData.mulEqAdd_2]
    have h₂ : K.L * K.erImpl 2 = K.erImpl 15 * K.J := RealDepData.LamLowDepData.mulEqAdd_2 2
    have h₃ := mul_le_mul_of_nonneg_right
        (hN.mulBoundInProof_6 (i := 11) (j := 13) (by norm_num)) hN.valuePos_3.le
    have h₄ := mul_le_mul_of_nonneg_right
        (hN.mulBoundInProof_6 (i := 11) (j := 15) (by norm_num)) hN.valuePos_3.le
    have h₅ := mul_pos (hN.valuePos_4 11) hN.valuePos_3
    linarith
  calc _ ≤ Real.log (q : ℕ) * (m * ((K.lam + 2 * K.erImpl 2) * radius T.shiftByNegFirstMoment +
        (K.Q : ℝ) ^ 23 * K.lam * ε)) :=
        mul_le_mul_of_nonneg_left tot (Real.log_natCast_nonneg _)
    _ ≤ K.L * ((K.lam + 2 * K.erImpl 2) * radius T.shiftByNegFirstMoment + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
        rw [← mul_assoc, mul_comm _ (m : ℝ)]
        exact mul_le_mul_of_nonneg_right matrixIdentity_5 (by positivity)
    _ = K.L * (K.lam + 2 * K.erImpl 2) * radius T.shiftByNegFirstMoment + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε := by
        rw [← hN.powIdentity_14]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right fst powerSeries) le_rfl

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.E (subalgebraMvPolynomial submoduleInProof_21)

namespace DepPrimesCondition_5

theorem logLePow_20 {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have differentiableOnEqExp : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left differentiableOnEqExp hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

end DepPrimesCondition_5

theorem varArithmeticLattice : DepConditionCondition_17 := by
  intro lattice denDom A n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, -⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.natDegreeNeEval_2 q).integralIdentity (R.mvPolynomialEqAeval q m) = 0 := ((A.natDegreeNeEval_2 q).integralIdentityIdentity _ 0).2.1
  have mapDomainEqDegree := K.S.bGt.twist
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := mapDomainEqDegree.box q (R.mvPolynomialEqAeval q m) y z K.S.ratFuncSubmodule hvol K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := DepPrimesCondition_5.logLePow_20 K.S.bGt.nonneg K.S.one_le
    have hmgImpl := hK.lamBinEntropy
    simp only [SubReadSurjReadData.lamBinEntropy] at hmgImpl
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, hAevalIdentity_4⟩ := hg
    have hZImpl : submoduleInProof_21 g (R.Z ∘ Prod.map Sum.inl id) = R.Z ∘ Prod.map Sum.inl id :=
      funext fun x => ResidueGeometry.Renaming.zIdentity_2 hAevalIdentity_4 hdisj.symm (R.dependsOnInl x.1 x.2)
    have edgeInProof_6 : subalgebraMvPolynomial (submoduleInProof_21 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π := by
      rw [hZImpl]
      have h0 : subalgebraMvPolynomial (R.Z ∘ Prod.map Sum.inl id) (R.Z ∘ Prod.map Sum.inl id) 0 := by
        simp [subalgebraMvPolynomial, ResidueGeometry.eventProbability]
      exact h0.trans hK.arithmeticOrder.1.le
    have hd := hfix g edgeInProof_6
    have e1 := (mapDomainEqDegree.inv q g (g⁻¹ • R.mvPolynomialEqAeval q m)).2 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (mapDomainEqDegree.evalBoundInProof q (g⁻¹ • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) ((A.integralIdentityIdentity_3 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) = dist (g • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have logInProof_150 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ radius y.shiftByNegFirstMoment := dist_nonneg
    have torsionPoints_2 : 0 ≤ K.erImpl 60 := (hK.valuePos_4 60).le
    have hMBound : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
        simpa using hK.powLeF (i := 0) (j := 13) (by norm_num)
      have hL := hK.powIdentity_14
      have hLp := hK.valuePos_8
      have hPowEqMulLeMulOfNonnegRight_6 : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.logDetEqMax.1]
    have hstepImpl : Real.log ((q : ℕ) : ℝ) * (radius y.shiftByNegFirstMoment * dist (g⁻¹ • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m)) ≤
        K.erImpl 60 * K.J * radius y.shiftByNegFirstMoment := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (radius y.shiftByNegFirstMoment * dist (g • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (radius y.shiftByNegFirstMoment * (m * (3 * K.erImpl 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) logInProof_150
        _ = K.erImpl 60 * radius y.shiftByNegFirstMoment * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.erImpl 60 * radius y.shiftByNegFirstMoment * K.J := mul_le_mul_of_nonneg_left hMBound (mul_nonneg torsionPoints_2 hn)
        _ = K.erImpl 60 * K.J * radius y.shiftByNegFirstMoment := by ring
    rw [e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y ε hy hε hh
    have hb := denDom K dep τ hK hS R q m hG y ε hε fun l hl => hh ⟨l, hl⟩
    have hD := A.valueNonneg_4 hy.1
    simp only [SubmoduleMaskElimMaskData.logInProof_2]
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

private theorem matrixLeAffineHeight (hR : DepCondition_3) (hG : DepCondition_5) (hK' : StdSubmoduleCondition) (arithmeticCondition_166 : ArithmeticCondition_7)
    (hB : SubmoduleCardCondition_5) (hD : FamDistCondition) {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ) (hK : K.Std)
    (hS : DepTauCardDepData K dep τ) (s t : FamElimInrDepNilData dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.RangeStepCondition y ∧ K.SubmoduleSubmoduleConditionCondition_2 y ∧ K.subsemiringMvPolynomial a.F (K.mvPolynomialIffEval (matrixInProof_2 dep)) (G.wt dep s t) y (K.erImpl 60) 100 1 ∧
      A.D y ≤ K.affineHeightImpl a.wittVector_4 (G.wt dep s t) + K.erImpl 60 * K.lam * K.J ∧ radius y.shiftByNegFirstMoment ≤ K.Q * K.lam ∧
      A.logInProof_2 a.q a.Λ y ≤ 2 * K.erImpl 9 * K.lam * K.J := by
  have hN := hK.num
  have injectiveAlgebraMap_25 := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).depInProof_13 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.starPos]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.powLeF (by norm_num)
  obtain ⟨y, hFilterGt, hrp, affineHeightFinsupp⟩ := hK' K hK a.F a.wittVector_4 (G.wt dep s t) a.hElimGt
    (fun α => (a.size α).1) injectiveAlgebraMap_25.card.2.2 hsum
  have hfam : K.S.FamImpl a.F ((10 : ℕ) * K.π) :=
    ((hB K hN).2 a.F a.wittVector_4 a.hElimGt injectiveAlgebraMap_25.card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
  have sqrtLog_7 := (hD K hN a.F (K.mvPolynomialIffEval (matrixInProof_2 dep)) (G.wt dep s t) (G.wt dep s t) y y (K.erImpl 60) (K.erImpl 60)
    100 100 1 1 hfam hrp hrp (by norm_num) (by norm_num)
    (le_trans (by norm_num) (hN.powBoundInProof_13 (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have hrpImpl : K.subsemiringMvPolynomial a.F (K.mvPolynomialIffEval (matrixInProof_2 dep)) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.erImpl 50) 10
      (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (arithmeticCondition_166 K hN a.F (K.mvPolynomialIffEval (matrixInProof_2 dep))).mono _ y _ _ _ _ _ _ hrp (hN.powLePowOfLeOneInvPosLe (by norm_num))
      (by norm_num) (hN.oneLePow 10)
  have hSphereMembership := a.mvPolynomialInProof_4 1 s t y one_pos hst hrpImpl
  simp only [Nat.cast_one, one_mul] at hSphereMembership
  have relIndexInProof_2 : K.erImpl 60 ≤ K.lam := (hN.powLePowOfLeOneInvPosLe (Nat.zero_le 60)).trans_eq RealDepData.LamLowDepData.lamIdentity_3
  have hlam : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.leTransOnePosLe, hN.lamStrictBound]
  have hLamIdentity_23 : K.erImpl 60 * K.lam * K.J ≤ K.erImpl 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.powLePowOfLeOneInvPosLe (by norm_num)) hN.lamStrictBound.le) hN.valuePos_3.le
  refine ⟨y, hrp.1.1, hFilterGt, hrp, affineHeightFinsupp, ?_, ?_⟩
  · have := (abs_le.1 sqrtLog_7).2
    linarith
  · unfold SubmoduleMaskElimMaskData.logInProof_2
    linarith

theorem hKDep : DepConditionCondition_20 := by
  intro hR hG hK' arithmeticCondition_166 hB hD hyInProof_3 hT A n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : FamElimInrDepNilData dep → ℝ≥0, ∃ y : A.M.F, A.RangeStepCondition y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.SubmoduleSubmoduleConditionCondition_2 y ∧ K.subsemiringMvPolynomial a.F (K.mvPolynomialIffEval (matrixInProof_2 dep)) (G.wt dep s t) y (K.erImpl 60) 100 1 ∧
      A.D y ≤ K.affineHeightImpl a.wittVector_4 (G.wt dep s t) + K.erImpl 60 * K.lam * K.J ∧ radius y.shiftByNegFirstMoment ≤ K.Q * K.lam ∧
      A.logInProof_2 a.q a.Λ y ≤ 2 * K.erImpl 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := matrixLeAffineHeight hR hG hK' arithmeticCondition_166 hB hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (hyInProof_3 K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : FamElimInrDepNilData dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧
      (l : ℝ) ≤ b * K.sig + 2 * K.erImpl 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.erImpl 4 * K.J) ≤ A.polynomialInProof_2 a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.oneBound_7 (i := 4) (by norm_num)
      linarith
  choose subMembership hDep subMembership_52 subMembership_53 using hl
  exact ⟨⟨x, subMembership, hxf, hxr, fun s t b => ⟨hDep s t b, subMembership_52 s t b⟩, subMembership_53⟩⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end
