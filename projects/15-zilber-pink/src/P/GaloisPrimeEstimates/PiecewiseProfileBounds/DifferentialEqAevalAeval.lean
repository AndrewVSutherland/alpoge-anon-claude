module

public import P.ResidueGeometry.SplittingSteps.FinrankBound2
public import P.RationalPointApproximation.StepIntegrals.LamBound
public import P.RationalPointApproximation.StepIntegrals.ExportLift
import P.ResidueGeometry.SplittingSteps.Push

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory (dependsOnInProof)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Loc
export _root_.ArithmeticProofFramework.ResidueGeometry.Loc (rootSharpMordellConjecture)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Loc
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory (qBound submoduleInjective indepInProof_2)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (StepStepConditionCondition lamBound_4 submonoidEndAckMembership disjointBound injectiveData appStepCondition)
export _root_.ArithmeticProofFramework.ResidueGeometry (distLeErr stepCondition_6)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
export _root_.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData (dependsOnSubmoduleSize spanLeCard)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open RadialMetricAction

section ResidueFamilyEstimates
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

omit [NeZero q] [NeZero q'] in
theorem zModEqE {s : Sc} (B : Box q q') {E₀ : MixedSampleSpace → ZMod m} (h₀ : FilterPrimesPrimesCondition s E₀ (lieLeNorm B.Y)) :
    ∃ E : MixedSampleSpace → ZMod m, FilterPrimesPrimesCondition s E (lieLeNorm B.Y) ∧ Indep B.X (pairVariables B.Y E) ∧ ∀ v, moveVar (B.g v) E = E := by
  obtain ⟨E, U, hd, hu, -, hp, hf⟩ := disjointBound (Z := fun _ => ()) (V := submoduleInProof_2 m (lieLeNorm B.Y))
    (Loc.rootSharpMordellConjecture (Z := B.Y) ⟨_, dependsOnCoord _ _⟩ fun ω ω' h => by simp [submoduleInProof_2, lieLeNorm, h]) h₀.1
    ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun _ _ => by simp [eventProbability]⟩ B.I
  have hF : IsDeterminedBy E (pairVariables B.Y (submoduleSize U)) := fun ω ω' h => hf ω ω' (by simp_all [submoduleInProof_2, lieLeNorm, Prod.ext_iff])
  have hDerivativeIdentity_3 : Disjoint {coordIndex q B.naturalInProof_3} ({coordIndex q' B.naturalInProof_2} ∪ U) := Finset.disjoint_union_right.2
    ⟨Finset.disjoint_singleton.2 B.ne, Finset.disjoint_of_subset_left (by simp) hd⟩
  refine ⟨E, ⟨hu, hp.trans h₀.2⟩, ENNRealIsDenseTheory.indepInProof_2 (indepInProof (dependsOnCoord _ _)
    (ExportDependsOnTheory.dependsOnInProof (dependsOnCoord _ _) (dependsOnSubmoduleSize U)) hDerivativeIdentity_3)
    (zInProof (ENNRealIsDenseTheory.submoduleInjective _ _) hF), fun v => ShareDistSmulTheory.vIdentity ?_ hF⟩
  show pairVariables (moveVar (B.g v) B.Y) (moveVar (B.g v) (submoduleSize U)) = _
  rw [B.mvPolynomialInl_2, Renaming.zIdentity_2 (B.supportEqAlgebraMap v) hd (dependsOnSubmoduleSize U)]

theorem addBound_5 {A B C : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : eventProbability A ≤ eventProbability B + eventProbability C :=
  (measureReal_mono fun ω hω => h ω hω).trans (measureReal_union_le _ _)

omit [NeZero m] in
theorem zModLeSubmodule_5 {X : MixedSampleSpace → ZMod q} {Y : MixedSampleSpace → ZMod q'} {E : MixedSampleSpace → ZMod m} (hX : IsUniformLocal X)
    (hi : Indep X Y) (v : ℕ) :
    eventProbability (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠
      ((mvPolynomialPolynomial_2 X (fun ω => v * lieLeNorm Y ω) ω).val : ZMod m)) ≤
      eventProbability (fun ω => E ω ≠ submoduleInProof_2 m (lieLeNorm Y) ω) + v * q' / q := by
  refine (addBound_5 fun ω h => ?_).trans (add_le_add le_rfl
    (submoduleZModLePow (V := fun ω => (v : ℤ) * lieLeNorm Y ω) hX (ENNRealIsDenseTheory.indepInProof_2 hi fun ω ω' h => by
      simp [lieLeNorm, h]) fun ω => ?_))
  · by_contra! hc
    have h2 := congrArg (fun z : ℤ => (z : ZMod m)) hc.2
    simp only [lieLeNorm, submoduleInProof_2] at h2 hc ⊢
    push_cast at h2
    exact h (by rw [hc.1]; exact_mod_cast h2.symm)
  · rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (ENNRealIsDenseTheory.qBound Y ω) (Nat.cast_nonneg v)

end ResidueFamilyEstimates

theorem zModLeFinrankBound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (k : ℕ),
    k ≠ 0 → ∀ B : Box (s.logHeightLeFinrank_2 n C₀ (k + 1)) (s.logHeightLeFinrank_2 n C₀ k), ∃ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n),
      FilterPrimesPrimesCondition s E (lieLeNorm B.Y) ∧ Indep B.X (pairVariables B.Y E) ∧ (∀ v, moveVar (B.g v) E = E) ∧ ∀ v ≤ s.boxSubmoduleZMod C₀ + 1,
      eventProbability (fun ω => finrankBound p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠
        finrankBound p.1 n (mvPolynomialPolynomial_2 B.X (fun ω => v * lieLeNorm B.Y ω) ω)) ≤ s.J⁻¹ ^ 3 := by
  filter_upwards [arithmeticSubIff n (C₀ := C₀) (by omega), MatrixPosCardBitsData.hat, addLePow_8 n h₀, cBound 2]
    with s elimSym_2 submoduleZMod_124 hw hJImpl p k hk B
  have : ∀ k, NeZero (s.logHeightLeFinrank_2 n C₀ k) := fun k => ⟨by have := s.leAddLeftLamIdentityLe n C₀ k; omega⟩
  obtain ⟨hX, hY, hXY⟩ := indepIff.1 (B.valuationIdentity_2 (s.leAddLeftLamIdentityLe ..) (s.leAddLeftLamIdentityLe ..))
  obtain ⟨E₀, distInProof_12⟩ := submoduleZMod_124 (elimSym_2 _ B.Y (Nat.le_add_right_of_le (Nat.le_self_pow hk _)) hY) p
  obtain ⟨E, hE, hi, hg⟩ := zModEqE B distInProof_12
  refine ⟨E, hE, hi, hg, fun v hvImpl => (zModLeSubmodule_5 hX hXY v).trans ?_⟩
  have hx : s.J⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact hJImpl)
  have := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hvImpl)
    (Nat.cast_nonneg (s.logHeightLeFinrank_2 n C₀ k))) (Nat.cast_nonneg _)).trans (hw k)
  nlinarith [hE.2, mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ s.J⁻¹ ^ 3)]

theorem distBound_63 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1) [W.IsDense]
    (T : TowerConstantsImpl W n s.lam s.subringMembership), ∀ j < n, ∀ L L', IsUniformLocal L → IsUniformLocal L' →
    eventProbability (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 → dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [nLeLam 1, logBound_50 n C₀, lamBound_16, cBound 2, cLeLam 8]
    with s hf differentiableOnEqExp hw hJImpl hl p W _ T j hj L L' hL hL' hτ
  have hJ' : s.J⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact hJImpl)
  have hd := distLeBinEntropy (T.hLtInProof_2 j hj).eqv (ϱ := hiN s.subringMembership s.lam)
    (fun E E' hE => by rw [T.diagonalLePow j hj E E' hE, dist_self]) hL hL' hτ
    ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans hJ')
  have h1 := hf _ _ (by positivity) le_rfl (differentiableOnEqExp p)
  have hR := mul_le_mul_of_nonneg_right hw.2 (Real.sqrt_nonneg
    (Real.binEntropy (s.J⁻¹ ^ 3) + s.J⁻¹ ^ 3 * Real.log (((p.1 : ℕ) ^ n : ℕ))))
  have hi : s.lam⁻¹ ≤ 1 / 8 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact hl)
  push_cast [ZMod.card, Sc.tiImpl, pow_one] at hd hR h1 ⊢
  nlinarith

theorem distBound_64 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1) [W.IsDense]
    (T : TowerConstantsImpl W n s.lam s.subringMembership), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 →
    ∀ E₁ E₂ c, IsUniformLocal (pairVariables E₁ E₂) →
    dist (polynomialInProof_2 T j E₁ E₂ c) ((polynomialInProof_2 T j E₁ E₂ c).truncate a) ≤ s.tiImpl 17 := by
  filter_upwards [distBound_23 17, lamBound_16, evalEqDep (1600 * ((n : ℝ) + 1)), cLeLam 0, evalEqDep 0]
    with s hc hw subIff_4 hl ht p W _ T j hj a ha ha' E₁ E₂ c h
  have hE := indepIff.1 (shiftZMod h c)
  have hPolynomialDvdG : radius (T.G j E₂) ≤ √(n + 1) := (Real.le_sqrt (valueNonneg _) (by positivity)).2 (by
    rw [(T.hPowEqMul j hj.le E₂ hE.2.1).1]
    nlinarith [mul_le_mul_of_nonneg_left hw.1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
      (Nat.cast_le.2 hj.le : (j : ℝ) ≤ n)])
  have hn : radius (polynomialInProof_2 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := (spanLeCard _ _).trans (by
    rw [valuationIdentity_3]
    nlinarith [T.hLamBound j hj _ hE.1, mul_le_mul hw.2 hPolynomialDvdG (valueNonneg _) (by linarith)])
  have hs : 40 * √(n + 1 : ℝ) ≤ √s.t :=
    (Real.le_sqrt (by positivity) ht).2 (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  have h3 : s.lam * (√s.t * √s.t) = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]
  exact hc _ a (T.lamInProof_12 j hj _ _ (shiftZMod h c)) ha' (by
    nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 10 * √s.t),
      mul_le_mul_of_nonneg_left hs (mul_nonneg (by linarith : 0 ≤ s.lam) (Real.sqrt_nonneg s.t))])

theorem lamBound_24 : ∀ᶠ s : Sc in subIff_2, ∀ {L : Type} [CompleteRankLattice L] (x : L2Filtration L) (a : ℝ≥0), IntegrableDoubleFactorialCondition x →
    (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * radius x ^ 2 ≤ a ^ 2 → hiN s.subringMembership s.lam * dist x (x.truncate a) ≤ s.tiImpl 17 := by
  filter_upwards [distBound_23 19, lamBound_16, lamBound_4 2 1 17, evalEqDep 0, cLeLam 1]
    with s hc hw hti ht hl L _ x a hx ha h
  have := valueNonneg x
  have hd := hc x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (pow_le_pow_iff_left₀ (by positivity) a.2 two_ne_zero).1 (by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; norm_num; exact h)
  calc (hiN s.subringMembership s.lam : ℝ) * dist x (x.truncate a) ≤ 2 * s.lam * s.tiImpl 19 :=
        mul_le_mul hw.2 hd dist_nonneg (by linarith)
    _ ≤ s.tiImpl 17 := by simpa using hti

theorem differentialEqAevalAeval {p : ℕ} [Fact p.Prime] [NeZero p] {submoduleInProof_29 : ResidueGaussianGeometry p} {n : ℕ} {lam η : ℝ}
    (S : LamDenseIsDenseLamData submoduleInProof_29 n lam η) (L : SubBoundedLatticeHomData S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι]
    {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0} {r : ℕ} {π R : ℝ} (hValuePos_4 : 0 < ϑ) (hν : UnivFilterCondition ν π)
    (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ) (g : ι → mixedRenamingGroup)
    {w : S.W.M.F} (hw : StepCondition w R) {subringInProof_19 : submoduleInProof_29.M.F} (hz : StepStepConditionCondition subringInProof_19 ϑ (r * ϑ)) {ξ : L2Filtration L.S}
    (hξ : L.StepSubSubalgebraEndCondition ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) →
        dist (injectiveData submoduleInProof_29.mass ν ϑ r (fun i => g i • subringInProof_19) σ 0) (S.evalEqZero_2 (L.evalIdentity_14 0 ξ)) ≤
        √(err σ) + dist subringInProof_19 (S.evalEqZero_2 w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := submonoidEndAckMembership submoduleInProof_29.M submoduleInProof_29.mass
  have hNNRealIdentity_4 : (0 : ℝ) < ϑ := hValuePos_4
  have hr3Impl : (r : ℝ) ≤ r ^ 3 := by exact_mod_cast Nat.le_self_pow (by norm_num) r
  have hMulEqMulLeMulOfNonnegRight_15 : 2 * r * π ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hr3Impl hπ₀]
  have h2 : 2 * (r * (ϑ : ℝ)) * π ≤ ϑ := by nlinarith [mul_le_mul_of_nonneg_left hMulEqMulLeMulOfNonnegRight_15 hNNRealIdentity_4.le]
  have h2' : 2 * R * π ≤ ϑ := by nlinarith [mul_le_mul_of_nonneg_right hr hπ₀]
  have hzmImpl : ∀ i, StepStepConditionCondition (g i • subringInProof_19) ϑ (r * ϑ) := fun i => (stepCondition_3 (g i)).2 hz
  have hwr : ∀ i, StepCondition (g i • w) R := fun i => (stepCondition_3 (g i) (δ := 0)).1 hw
  obtain ⟨hIsAlgebraicIdentity_2, ha, -⟩ := L'.existsMatrixIsUnit hν hNNRealIdentity_4 (by positivity) h2 _ fun i => (hzmImpl i).2
  obtain ⟨finiteIndexInProof_30, hb, -⟩ := L'.existsMatrixIsUnit hν hNNRealIdentity_4 hR h2' (fun i => FiniteMassSubmoduleSystem.mapFiltration S.φ S.logLeNatAbs (g i • w))
    fun i => (stepCondition_6 _ S.logLeNatAbs (S.φ.app Unit).map_top' (δ := 0)).1 (hwr i)
  obtain ⟨err, e0, cardInProof_2, eD⟩ := distLeErr submoduleInProof_29.mass L' hValuePos_4 hν hπ hzmImpl ha
  refine ⟨err, e0, cardInProof_2, fun σ hσ => (dist_triangle4 _ (L'.evalIdentity_14 0 hIsAlgebraicIdentity_2) (L'.evalIdentity_14 0 finiteIndexInProof_30) _).trans ?_⟩
  have d2 : dist (L'.evalIdentity_14 0 hIsAlgebraicIdentity_2) (L'.evalIdentity_14 0 finiteIndexInProof_30) ≤ dist subringInProof_19 (S.evalEqZero_2 w) :=
    (L'.distBound_40 0 hIsAlgebraicIdentity_2 finiteIndexInProof_30).trans <| (ha.evalBoundInProof hb).trans_eq <| by
      simp only [S.submoduleLocEq, _root_.dist_smul]; exact Finset.expect_const Finset.univ_nonempty _
  have d3 : dist (L'.evalIdentity_14 0 finiteIndexInProof_30) (S.evalEqZero_2 (L.evalIdentity_14 0 ξ)) ≤ 9 * √r * ϑ := (dist_comm _ _).trans_le
    (appStepCondition S.W.mass submoduleInProof_29.mass S.φ S.logLeNatAbs L L' hValuePos_4 hν hπ hR hr hwr hξ hb 0)
  linarith [(le_abs_self _).trans (Real.abs_le_sqrt (eD σ hσ 0))]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
