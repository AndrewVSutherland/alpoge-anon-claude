module
public import P.GaloisPrimeEstimates.BumpProfiles.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.TowerConstants
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.IsAdmissibleWindow
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.AddEqMin
public import P.ResidueConePoints.DigitShiftInvariance.EmbeddingEqIndicatorIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem zModEqIndicatorIdentity_2 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W) (hp : 7 ≤ p)
    {η l : ℝ} (hValueNonneg_21 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l) (hIcoInclusion : ResidueGeometry.window η l ⊆ Set.Ico 1 (p : ℝ))
    {U : ℝ → ℝ≥0} (hU : IsBoundedWeight p U) (extInProof : ∀ μ, U μ ≤ 1) (hIccMembership : ∀ μ ∈ ResidueGeometry.window η l, U μ = 1) :
    ∃ hZeroGe_3 γ₂ : ℝ → ℝ≥0, Measurable hZeroGe_3 ∧ Measurable γ₂ ∧ (∀ μ, (hZeroGe_3 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧ (∀ μ ∈ Set.Ico 1 (p : ℝ), hZeroGe_3 μ - ResidueGeometry.aevalIdentity_4 η l = ResidueGeometry.windowTent η l μ) ∧
      ∀ e₁ e₂ : MixedSampleSpace → ZMod p, IsUniformLocal (pairVariables e₁ e₂) →
        hZImpl p (fun i => ((toNNRealSubmodule i : ℕ) : ℤ)) (fun v => D.weightedFiltration (l.toNNReal • U) fun ω => e₁ ω + ((toNNRealSubmodule v : ℕ) : ZMod p) * e₂ ω) 6 =
          D.weightedFiltration hZeroGe_3 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ D.weightedFiltration γ₂ (fun ω => e₁ ω + 2 * e₂ ω) := by
  classical
  have hAddEqExp_2 : ResidueGeometry.lo η l = l * (1 - η / 4) := rfl
  have hAddIdentity_149 : ResidueGeometry.hiEnd η l = l * (1 + η / 2) := rfl
  have hLoLeHi_2 : ResidueGeometry.lo η l < ResidueGeometry.hiEnd η l := by rw [hAddEqExp_2, hAddIdentity_149]; nlinarith
  have hOneLeLo : 1 ≤ ResidueGeometry.lo η l := by
    by_contra h
    push_neg at h
    have hx : (ResidueGeometry.lo η l + min 1 (ResidueGeometry.hiEnd η l)) / 2 ∈ ResidueGeometry.window η l := by
      constructor
      · have := lt_min h hLoLeHi_2; linarith
      · have := min_le_right 1 (ResidueGeometry.hiEnd η l); have := lt_min h hLoLeHi_2; linarith
    have := (hIcoInclusion hx).1
    have := min_le_left 1 (ResidueGeometry.hiEnd η l)
    have := lt_min h hLoLeHi_2
    linarith
  have hByIdentity_158 : ResidueGeometry.hiEnd η l ≤ p := by
    by_contra h
    push_neg at h
    have hx : (max (p : ℝ) (ResidueGeometry.lo η l) + ResidueGeometry.hiEnd η l) / 2 ∈ ResidueGeometry.window η l := by
      constructor
      · have := max_lt h hLoLeHi_2; have := le_max_right (p : ℝ) (ResidueGeometry.lo η l); linarith
      · have := max_lt h hLoLeHi_2; linarith
    have := (hIcoInclusion hx).2
    have := le_max_left (p : ℝ) (ResidueGeometry.lo η l)
    have := max_lt h hLoLeHi_2
    linarith
  set N : Finset (OnePoint (ZMod p)) := onePointZMod_5 p with hN
  set synthInstanceCheckSynthOrder : OnePoint (ZMod p) := ((6 : ZMod p) : OnePoint (ZMod p)) with hSumUnivSixIdentity
  set t2 : OnePoint (ZMod p) := ((2 : ZMod p) : OnePoint (ZMod p)) with ht2Impl
  set γ : ℝ → ℝ≥0 := l.toNNReal • U with gcdInProof_6
  have hγ : IsBoundedWeight p γ := hU.smul _
  have hcard : N.card = 3 := OnePointMeasurableRealToNNRealTheory.cardIdentity_4 hp
  set a : ℝ → ℝ≥0 := OnePointMeasurableRealToNNRealTheory.hom (OnePointMeasurableRealToNNRealTheory.algebraMapIdentity N) γ with mvPowerSeriesSlice
  set b : OnePoint (ZMod p) → ℝ → ℝ≥0 := fun t => OnePointMeasurableRealToNNRealTheory.hom (OnePointMeasurableRealToNNRealTheory.completionIdentity N synthInstanceCheckSynthOrder t) γ with hcposInProof_3
  have ha : IsBoundedWeight p a := (OnePointMeasurableRealToNNRealTheory.cardInProof_22 N).measurableRealToNNRealContinuous hγ
  have hb : ∀ t, IsBoundedWeight p (b t) := fun t => (OnePointMeasurableRealToNNRealTheory.cardCompletionIdentity N synthInstanceCheckSynthOrder t).measurableRealToNNRealContinuous hγ
  have realInProof_103 : ∀ μ, (γ μ : ℝ) ≤ l := by
    intro μ
    have h1 : (U μ : ℝ) ≤ 1 := by exact_mod_cast extInProof μ
    have h0 : (0 : ℝ) ≤ U μ := (U μ).2
    simp only [gcdInProof_6, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Real.coe_toNNReal _ hl.le]
    nlinarith
  have hsum : ∀ μ, 0 < μ → ∀ t, ((a + b t) μ : ℝ) =
      μ * ((3 * ((γ μ / μ.toNNReal : ℝ≥0) : ℝ) - onePointZMod_10 N (γ μ / μ.toNNReal)) / 2) +
        μ * (OnePointMeasurableRealToNNRealTheory.completionIdentity N synthInstanceCheckSynthOrder t (γ μ / μ.toNNReal) : ℝ) := by
    intro μ hμ t
    simp only [Pi.add_apply, NNReal.coe_add, mvPowerSeriesSlice, hcposInProof_3, OnePointMeasurableRealToNNRealTheory.toNNRealIdentity_3 hμ.le,
      OnePointMeasurableRealToNNRealTheory.cardIdentity_12, hcard]
    push_cast
    ring
  have hCompletionIdentityEqBy : ∀ t ω, (OnePointMeasurableRealToNNRealTheory.completionIdentity N synthInstanceCheckSynthOrder t ω : ℝ) ≤ onePointZMod_10 N ω := by
    intro t ω
    unfold OnePointMeasurableRealToNNRealTheory.completionIdentity
    split_ifs <;> simp
  have hAddOrderOfEqBy : ∀ ω : ℝ≥0, (onePointZMod_10 N ω : ℝ) ≤ 3 * ω := by
    intro ω
    have := OnePointMeasurableRealToNNRealTheory.cardBound_84 N ω
    rw [hcard] at this
    exact_mod_cast this
  have hToNNRealIdentity_6 : ∀ μ, 0 < μ → μ * ((γ μ / μ.toNNReal : ℝ≥0) : ℝ) = γ μ := by
    intro μ hμ
    rw [OnePointMeasurableRealToNNRealTheory.toNNRealIdentity_6 hμ.le]
    field_simp
  have hbound : ∀ t μ, ((a + b t) μ : ℝ) ≤ 3 * l := by
    intro t μ
    rcases le_or_gt μ 0 with hμ | hμ
    · have : μ.toNNReal = 0 := Real.toNNReal_of_nonpos hμ
      simp [mvPowerSeriesSlice, hcposInProof_3, OnePointMeasurableRealToNNRealTheory.hom, this]
      nlinarith
    · rw [hsum μ hμ t]
      have h1 := hCompletionIdentityEqBy t (γ μ / μ.toNNReal)
      have h2 := hAddOrderOfEqBy (γ μ / μ.toNNReal)
      have h3 := hToNNRealIdentity_6 μ hμ
      have h4 := realInProof_103 μ
      have m1 := mul_le_mul_of_nonneg_left h1 hμ.le
      have prodEqMul := mul_le_mul_of_nonneg_left h2 hμ.le
      nlinarith
  refine ⟨a + b synthInstanceCheckSynthOrder, a + b t2, (ha.add (hb synthInstanceCheckSynthOrder)).1, (ha.add (hb t2)).1, fun μ => hbound synthInstanceCheckSynthOrder μ,
    fun μ => hbound t2 μ, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨hμ1, hμp⟩ := hμ
    have hμ0 : 0 < μ := by linarith
    have hvImpl := hsum μ hμ0 synthInstanceCheckSynthOrder
    have inlInProof_61 := hToNNRealIdentity_6 μ hμ0
    set ω : ℝ≥0 := γ μ / μ.toNNReal with hω
    have hθ : (ResidueGeometry.aevalIdentity_4 η l : ℝ) = l * (2 - η / 2) := Real.coe_toNNReal _ (by nlinarith)
    by_cases hw : μ ∈ ResidueGeometry.window η l
    · have hUnitsIdentity_2 : U μ = 1 := hIccMembership μ hw
      have hCardIdentity_23 : (γ μ : ℝ) = l := by simp [gcdInProof_6, hUnitsIdentity_2, Real.coe_toNNReal _ hl.le]
      have hMulIdentity_87 : μ * (ω : ℝ) = l := by rw [inlInProof_61, hCardIdentity_23]
      obtain ⟨hW, hGenIdentity⟩ := addEqMin_3 hp hValueNonneg_21 hη hl hw hMulIdentity_87
      rw [← hN] at hW hGenIdentity
      have hMatrixBound : (OnePointMeasurableRealToNNRealTheory.completionIdentity N synthInstanceCheckSynthOrder synthInstanceCheckSynthOrder ω : ℝ) = onePointZMod_10 N ω := by
        unfold OnePointMeasurableRealToNNRealTheory.completionIdentity; rw [if_pos (hGenIdentity synthInstanceCheckSynthOrder)]
      have hvalImpl : ((a + b synthInstanceCheckSynthOrder) μ : ℝ) = min (3 * l - μ) (2 * μ) := by
        rw [hvImpl, hMatrixBound, ← hW]; ring
      obtain ⟨h1, h2⟩ := hw
      rw [hAddEqExp_2] at h1
      rw [hAddIdentity_149] at h2
      have m1 := mul_le_mul_of_nonneg_left hη hl.le
      have hgeImpl : ResidueGeometry.aevalIdentity_4 η l ≤ (a + b synthInstanceCheckSynthOrder) μ := by
        rw [← NNReal.coe_le_coe, hθ, hvalImpl]; apply le_min <;> nlinarith
      apply NNReal.eq
      rw [NNReal.coe_sub hgeImpl, hθ, hvalImpl]
      unfold ResidueGeometry.windowTent
      rw [Real.coe_toNNReal _ (by rw [hAddEqExp_2, hAddIdentity_149]; apply le_min <;> nlinarith), hAddEqExp_2, hAddIdentity_149,
        ← min_sub_sub_right]
      congr 1 <;> ring
    · have hψ : ResidueGeometry.windowTent η l μ = 0 := by
        unfold ResidueGeometry.windowTent
        apply Real.toNNReal_of_nonpos
        simp only [ResidueGeometry.window, Set.mem_Ioo, not_and_or, not_lt] at hw
        rcases hw with h | h
        · exact (min_le_right _ _).trans (by linarith)
        · exact (min_le_left _ _).trans (by linarith)
      rw [hψ]
      apply tsub_eq_zero_of_le
      rw [← NNReal.coe_le_coe, hθ, hvImpl]
      have hle := addLeMul_6 hp hValueNonneg_21 hη hl hOneLeLo hByIdentity_158 hμ1 hμp hw (ω := ω) (by rw [inlInProof_61]; exact realInProof_103 μ)
      rw [← hN] at hle
      have h1 := hCompletionIdentityEqBy synthInstanceCheckSynthOrder ω
      have m1 := mul_le_mul_of_nonneg_left h1 hμ0.le
      nlinarith
  · have hlab : ∀ i, OnePointMeasurableRealToNNRealTheory.natDegreeNeEval (D.B (Function.Embedding.refl ℕ)) γ (SrcSubMembershipConstSrcData.existsIdealMvPolynomial p ((toNNRealSubmodule i : ℕ) : ℤ)) =
        D.weightedFiltration γ fun ω => coordVar p 0 ω + ((toNNRealSubmodule i : ℕ) : ZMod p) * coordVar p 1 ω := by
      intro i
      have := embeddingEqIndicatorIdentity D hγ ((toNNRealSubmodule i : ℕ) : ZMod p)
      simp only [SrcSubMembershipConstSrcData.existsIdealMvPolynomial, Int.cast_natCast]
      exact this
    have h0 : ∀ u, u ≠ synthInstanceCheckSynthOrder → u ≠ t2 → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0 := by
      intro u hu1 hu2 μ _
      simp only [hcposInProof_3, OnePointMeasurableRealToNNRealTheory.hom]
      rw [(OnePointMeasurableRealToNNRealTheory.completionIdentityEqZero hp _).2 u hu1 hu2, mul_zero]
    have hcoord : hZImpl p (fun i => ((toNNRealSubmodule i : ℕ) : ℤ))
        (fun v => D.weightedFiltration γ fun ω => coordVar p 0 ω + ((toNNRealSubmodule v : ℕ) : ZMod p) * coordVar p 1 ω) 6 =
        D.weightedFiltration (a + b synthInstanceCheckSynthOrder) (fun ω => coordVar p 0 ω + 6 * coordVar p 1 ω) ⊞₂
          D.weightedFiltration (a + b t2) (fun ω => coordVar p 0 ω + 2 * coordVar p 1 ω) := by
      calc _ = fibZMod p (SrcSubMembershipConstSrcData.rangeBound p fun i => ((toNNRealSubmodule i : ℕ) : ℤ)) (OnePointMeasurableRealToNNRealTheory.natDegreeNeEval (D.B (Function.Embedding.refl ℕ)) γ)
              (SrcSubMembershipConstSrcData.existsIdealMvPolynomial p 6) := SrcSubMembershipConstSrcData.univIdentity_3 hlab 6
        _ = fibZMod p N (OnePointMeasurableRealToNNRealTheory.natDegreeNeEval (D.B (Function.Embedding.refl ℕ)) γ) synthInstanceCheckSynthOrder := by
              rw [SrcSubMembershipConstSrcData.rangeBoundIdentity]; simp only [SrcSubMembershipConstSrcData.existsIdealMvPolynomial, Int.cast_ofNat]; rfl
        _ = OnePointMeasurableRealToNNRealTheory.aevalIdentity_3 (D.B (Function.Embedding.refl ℕ)) N synthInstanceCheckSynthOrder γ := OnePointMeasurableRealToNNRealTheory.aevalIdentityIdentity_14 _ N synthInstanceCheckSynthOrder hγ
        _ = OnePointMeasurableRealToNNRealTheory.field (D.B (Function.Embedding.refl ℕ)) a b := rfl
        _ = OnePointMeasurableRealToNNRealTheory.natDegreeNeEval (D.B (Function.Embedding.refl ℕ)) (a + b synthInstanceCheckSynthOrder) synthInstanceCheckSynthOrder ⊞₂
              OnePointMeasurableRealToNNRealTheory.natDegreeNeEval (D.B (Function.Embedding.refl ℕ)) (a + b t2) t2 :=
            (OnePointMeasurableRealToNNRealTheory.completionIdentityGt N synthInstanceCheckSynthOrder hγ).fieldEqAdd _ (OnePointMeasurableRealToNNRealTheory.zModDistinct hp) h0
        _ = _ := congrArg₂ (· ⊞₂ ·) (embeddingEqIndicatorIdentity D (ha.add (hb synthInstanceCheckSynthOrder)) 6) (embeddingEqIndicatorIdentity D (ha.add (hb t2)) 2)
    intro e₁ e₂ he
    obtain ⟨g, hg1, hg2⟩ := IsUniformLocal.residualByPowEqDecayLog coordGt_3 he
    have h1 : ∀ ω, coordVar p 0 (g.1.symm ω) = e₁ ω := fun ω => congrFun hg1 ω
    have h2 : ∀ ω, coordVar p 1 (g.1.symm ω) = e₂ ω := fun ω => congrFun hg2 ω
    have hLogBound_36 : ∀ {γ' : ℝ → ℝ≥0}, IsBoundedWeight p γ' → ∀ c : ZMod p,
        g • D.weightedFiltration γ' (fun ω => coordVar p 0 ω + c * coordVar p 1 ω) = D.weightedFiltration γ' (fun ω => e₁ ω + c * e₂ ω) := by
      intro γ' hγ' c
      rw [D.eqv γ' hγ' g _ (zModInfty c)]
      congr 1
      funext ω
      simp only [moveVar, Function.comp_apply, h1, h2]
    have prodMulDistribHprod : ∀ y z : W.M.F, g • (y ⊞₂ z) = g • y ⊞₂ g • z := fun y z => W.subgroupEquivNatAbsEq_2 g y z
    have key := congrArg (fun y => g • y) hcoord
    beta_reduce at key
    have e1 : (fun v => g • (D.weightedFiltration γ fun ω => coordVar p 0 ω + ((toNNRealSubmodule v : ℕ) : ZMod p) * coordVar p 1 ω)) =
        fun v => D.weightedFiltration γ fun ω => e₁ ω + ((toNNRealSubmodule v : ℕ) : ZMod p) * e₂ ω := funext fun v => hLogBound_36 hγ _
    rw [appActGt (injectiveGtAlgebraicClosure hp) g, e1, prodMulDistribHprod, hLogBound_36 (ha.add (hb synthInstanceCheckSynthOrder)), hLogBound_36 (ha.add (hb t2))] at key
    exact key

end ZeroFreeHalfPlane
