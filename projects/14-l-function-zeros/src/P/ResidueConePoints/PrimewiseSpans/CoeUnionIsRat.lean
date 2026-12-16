module
public import P.GaloisPrimeEstimates.PrimeFamilies.FamilyConditionDrop
public import P.GaloisPrimeEstimates.PrimeFamilies.LamMatrix
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog
public import P.ResidueConePoints.PrimewiseSpans.InlIdentity
public import P.ResidueConePoints.PrimewiseSpans.DistEqCone
public import P.GaloisPrimeEstimates.ScaleParameters.NameSpanChartKindDataMono
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.Reindex
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.ResidueGeometry.UnipotentAveraging.DistBound
import P.ResidueGeometry.UnipotentAveraging.RankFuncCarrier
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

attribute [-instance] Ultralimits.instNeZeroNatHPowValPrime_p

private theorem singleSumEqSingleGt {Γ : Type} [Fintype Γ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) : IsUniformLocal fun o (_ : Unit) => E o := by
  have h' := ExportDependsOnTheory.submoduleIndep h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

private theorem submoduleConditionGt {m : ℕ} [NeZero m] {τ : ℝ} {E : MixedSampleSpace → ZMod m} {V : MixedSampleSpace → ℤ} (h : ZModCondition_2 τ E V) :
    SubmoduleCondition_2 τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨singleSumEqSingleGt h.1, fun _ => h.2⟩

private theorem PairMemDomUpperData.coneIdentity_9 (w : PairMemDomUpperData) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) : w.lNeCard P n (fun _ : Unit => a) E = w.coneImpl P n a (E ()) := by
  unfold PairMemDomUpperData.lNeCard boxSum
  simp [Finset.univ_unique, boxEqTop]

private theorem zModConditionLoc {m : ℕ} [NeZero m] {τ : ℝ} {E : MixedSampleSpace → ZMod m} {V : MixedSampleSpace → ℤ} (hV : Loc V) (g : mixedRenamingGroup)
    (h : ZModCondition_2 τ E (moveVar g V)) : ZModCondition_2 τ (moveVar g⁻¹ E) V := by
  refine ⟨h.1.locInProof g⁻¹, ?_⟩
  have hA : Loc fun o => E o ≠ submoduleInProof_2 m (moveVar g V) o := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, hJImpl⟩ := hV.locInProof g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E o = E o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : moveVar g V o = moveVar g V o' :=
      hJImpl fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [submoduleInProof_2, h1, h2]
  have e : (fun o => moveVar g⁻¹ E o ≠ submoduleInProof_2 m V o) = moveVar g⁻¹ (fun o => E o ≠ submoduleInProof_2 m (moveVar g V) o) := by
    conv_lhs => rw [← ExportDependsOnTheory.zIdentity_4 g⁻¹ V, inv_inv]
    rfl
  rw [e, locIdentity_2 g⁻¹ hA]
  exact h.2

private theorem PairMemDomUpperData.locInProof_59 (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, MeasurableCondition n a) {q : ℕ} [NeZero q] {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) {x : w.A.M.F}
    {e τ ε : ℝ} (h : w.NameSpanChartKindData ω n a X x e τ ε) (g : mixedRenamingGroup) : w.NameSpanChartKindData ω n a (moveVar g X) (g • x) e τ ε := by
  have hV : Loc (lieLeNorm X) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun o o' ho => by
      have h' : X o = X o' := hI ho
      unfold lieLeNorm
      rw [h']⟩
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω h le_rfl fun P hP hQ E hE => ?_
  have h7 : 7 ≤ (P : ℕ) := ω.naturalInProof P hP
  have hEImpl : ZModCondition_2 τ (moveVar g⁻¹ E) (lieLeNorm X) := zModConditionLoc hV g hE
  have hU : IsUniformLocal fun o (_ : Unit) => moveVar g⁻¹ E o := singleSumEqSingleGt hEImpl.1
  have hm := w.locIdentity_9 P h7 (fun _ : Unit => ha P hP) g hU
  rw [w.coneIdentity_9, w.coneIdentity_9] at hm
  simp only [ExportDependsOnTheory.zIdentity_4] at hm
  rw [resIdentity_7, ← hm, _root_.dist_smul]
  exact hQ _ hEImpl

private theorem coneIdentity_83 (w : PairMemDomUpperData) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)) : w.lNeCard P n (fun _ : Unit => a) (fun _ => E) = w.coneImpl P n a E := by
  simp [PairMemDomUpperData.lNeCard, boxSum, boxEqTop]

private theorem unfoldSqrtLeSqrtLe_4 {τ₁ τ₂ h₁ h₂ : ℝ} (isSymmInProof_32 : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hh₀ : 0 ≤ h₁) (hh : h₁ ≤ h₂) :
    toFunToLex τ₁ h₁ ≤ toFunToLex τ₂ h₂ := by
  unfold toFunToLex
  apply Real.sqrt_le_sqrt
  have h1 : τ₁ ^ ((3 : ℝ) / 4) ≤ τ₂ ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow isSymmInProof_32 hτ (by norm_num)
  have h2 : τ₁ * h₁ ≤ τ₂ * h₂ := mul_le_mul hτ hh hh₀ (isSymmInProof_32.trans hτ)
  linarith

private theorem rBound_17 (w : PairMemDomUpperData) {y : w.A.M.F} {R B : ℝ} (hy : IsRat w.d y R B) : radius y ≤ R :=
  ExpectSumCommExpectConstTheory.rBound_6 w.A.mass (MatrixTranslateIsSymmPhaseCases.IsRat.rNonneg hy) hy.range

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.exit {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n fun (_ : Nat.Primes) (_ : Unit) => a) {q : ℕ} [NeZero q]
    (hq : MatrixPosCardBitsData ω S n fun _ : Unit => q) {B e : ℝ} (hB : B ≤ G) (he₀ : 0 ≤ e) (he : e ≤ 1)
    (h : w.SrcCompatAevalIffTgtData ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) (fun _ : Unit => q) B e) :
    Nonempty (w.NeZeroSubmoduleZModDigitsData ω q n a (S ^ 3 + 1) (B + S ^ 30) (Real.sqrt (e + 1 / S) + 1 / S) (rankLeMinpoly S)
      (Real.sqrt (e + 1 / S) + 1 / S)) := by
  classical
  have hS : 100 ≤ S := hreg.1
  have hSLeSubmoduleCompletion : S ^ 50 ≤ G := hreg.2.1
  by_cases hValuationIdentity_3 : ∃ X₀ : MixedSampleSpace → ZMod q, IsUniformLocal X₀
  swap
  · have hZModIdentity_21 : ∀ X₀ : MixedSampleSpace → ZMod q, ¬ IsUniformLocal X₀ := fun X₀ hX => hValuationIdentity_3 ⟨X₀, hX⟩
    exact ⟨⟨fun _ => 0, fun _ E hE => absurd hE (hZModIdentity_21 E), fun X hX => absurd hX (hZModIdentity_21 X),
      fun X hX => absurd hX (hZModIdentity_21 X), fun X hX => absurd hX (hZModIdentity_21 X), fun X hX => absurd hX (hZModIdentity_21 X)⟩⟩
  obtain ⟨X₀, hValuationIdentity_3⟩ := hValuationIdentity_3
  have hS0 : (0 : ℝ) < S := by linarith
  have hG0Impl : 0 ≤ G := le_trans (by positivity) hSLeSubmoduleCompletion
  have hU₀ : IsUniformLocal fun o (_ : Unit) => X₀ o := singleSumEqSingleGt hValuationIdentity_3
  have hat := h (fun _ => X₀) hU₀
  have ht : lamInProof ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) fun _ => lieLeNorm X₀ :=
    lamMatrix (by linarith) ha hq (X := fun _ => X₀) hU₀
  obtain ⟨y, f, hy, hyz, rEqZero, hfsImpl, hfd⟩ := hat.zModBound_6 hreg ht (by linarith) (by linarith)
  set Z₀ : MixedSampleSpace → Unit → ℤ := fun o _ => lieLeNorm X₀ o with dependsOnInProof_13
  set z := projFixedByStabilizer Z₀ y with hz
  have hAlgebraicClosure : IsFixedByStabilizer Z₀ z := by
    exact MatrixTranslateIsSymmPhaseCases.submoduleMatrix_11 Z₀ y
  have hfunImpl : IsDeterminedBy Z₀ X₀ := fun o o' ho => by
    funext u
    simp only [dependsOnInProof_13, lieLeNorm, ho]
  have hfix : IsFixedByStabilizer X₀ z := hAlgebraicClosure.mono hfunImpl
  have hDistStrictBound : dist y z ≤ 1 / S := hyz
  set s := Real.sqrt (e + 1 / S) with hs
  have uniformPoints : 0 < e + 1 / S := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.2 uniformPoints
  have hss : s * s = e + 1 / S := Real.mul_self_sqrt uniformPoints.le
  have hmkImpl : ω.EvalGtNcardCondition s fun P => f P ≤ s := by
    unfold TotalDegreeRegularCondition.EvalGtNcardCondition
    have h1 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * s ≤
        ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P :=
      Finset.sum_le_sum fun P hP => by
        have hP' := (Finset.mem_filter.1 hP).2
        exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 hP')) (ω.nonneg P)
    have h2 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P ≤ ∑ P ∈ ω.S, ω.w P * f P :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
        mul_nonneg (ω.nonneg P) (rEqZero P)
    rw [← Finset.sum_mul] at h1
    have h3 : (∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P) * s ≤ s * s := by linarith
    exact le_of_mul_le_mul_right h3 hs0
  have hCardEqStep : w.NameSpanChartKindData ω n a X₀ z (s + 1 / S) (rankLeMinpoly S) (s + 1 / S) := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hmkImpl (by linarith [one_div_pos.2 hS0]) fun P hP hfP E hE => ?_
    have hd := hfd P hP (fun _ => E) (submoduleConditionGt hE)
    rw [w.coneIdentity_9] at hd
    calc dist (w.A.reduceFiltration P z) (w.coneImpl P n a E)
        ≤ dist (w.A.reduceFiltration P z) (w.A.reduceFiltration P y) + dist (w.A.reduceFiltration P y) (w.coneImpl P n a E) := dist_triangle _ _ _
      _ ≤ dist z y + f P := add_le_add (distBound_3 P z y) hd
      _ ≤ 1 / S + s := by rw [dist_comm]; linarith
      _ = s + 1 / S := add_comm _ _
  have logHeightLeFinrank := eqvEqY hValuationIdentity_3 hfix
  refine ⟨⟨locInProof_3 X₀ z, logHeightLeFinrank.1, fun X hX => ?_, fun X hX => logHeightLeFinrank.1.aevalEqU hX, fun X hX => ?_, fun X hX => ?_⟩⟩
  · obtain ⟨g, rfl⟩ := IsUniformLocal.conj hValuationIdentity_3 hX
    rw [locIdentity_6 hfix g, (actIndEq g z).2]
    exact MatrixTranslateIsSymmPhaseCases.valueEqZero_100 Z₀ hy.mean
  · obtain ⟨g, rfl⟩ := IsUniformLocal.conj hValuationIdentity_3 hX
    rw [locIdentity_6 hfix g]
    refine ⟨g • y, IsRat.g w.bGt hy g, ?_⟩
    rw [_root_.dist_smul]
    linarith [hs0.le]
  · obtain ⟨g, rfl⟩ := IsUniformLocal.conj hValuationIdentity_3 hX
    rw [locIdentity_6 hfix g]
    exact w.locInProof_59 (fun P hP => (ha.1 P hP).1 ()) hValuationIdentity_3 hCardEqStep g

theorem PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.unfoldEqv {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : MeasurableCondition n a) {ϱ : ℝ≥0} (hLamBound_3 : ∀ i μ, a i μ ≤ ϱ) {S R B e τ τ' ε : ℝ}
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) (hτ : τ ≤ τ') (hτ' : τ' ≤ 1 / 4)
    (submoduleZMod_124 : ∀ X : MixedSampleSpace → ZMod q, IsUniformLocal X → ∀ P ∈ ω.S, ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ n), ZModCondition_2 τ E (lieLeNorm X))
    (h : Nonempty (w.NeZeroSubmoduleZModDigitsData ω q n a R B e τ ε)) :
    Nonempty (w.NeZeroSubmoduleZModDigitsData ω q n a R B (e + 4 * ϱ * toFunToLex (2 * τ') S) τ' ε) := by
  obtain ⟨ζ⟩ := h
  have hValueNonneg_22 : 0 ≤ 4 * (ϱ : ℝ) * toFunToLex (2 * τ') S := by
    unfold toFunToLex
    positivity
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.mean, ζ.fix,
    fun X hX => PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w (ζ.approx X hX) le_rfl le_rfl (by linarith), fun X hX => ?_⟩⟩
  have hN := ζ.names X hX
  unfold PairMemDomUpperData.NameSpanChartKindData at hN ⊢
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hN le_rfl ?_
  intro P hP hQ E' hEImpl
  obtain ⟨E, hE⟩ := submoduleZMod_124 X hX P hP
  have d1 := hQ E hE
  have hpr := ZModCondition_2.integralBoundEqZero hE hEImpl
  have hp0 : 0 ≤ τ := (ExportDependsOnTheory.valueNonneg_6 _).trans hE.2
  have differentiableOnEqExp : 0 ≤ (n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (P.2.one_lt.le)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have d2 := PairMemDomUpperData.distLeCard w P (a := fun _ : Unit => a) (fun _ => ha) (ϱ := (ϱ : ℝ))
    (fun _ m μ => by exact_mod_cast hLamBound_3 m μ) (singleSumEqSingleGt hE.1) (singleSumEqSingleGt hEImpl.1)
    (τ' := τ + τ') (by linarith) (by linarith) (fun _ => hpr)
  rw [coneIdentity_83, coneIdentity_83] at d2
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at d2
  have hk : toFunToLex (τ + τ') (n * Real.log P) ≤ toFunToLex (2 * τ') S :=
    unfoldSqrtLeSqrtLe_4 (by linarith) (by linarith) differentiableOnEqExp (hn P hP)
  have hValueNonneg_43 : (0 : ℝ) ≤ ϱ := ϱ.2
  calc dist (w.A.reduceFiltration P (ζ.Y X)) (w.coneImpl P n a E')
      ≤ dist (w.A.reduceFiltration P (ζ.Y X)) (w.coneImpl P n a E) + dist (w.coneImpl P n a E) (w.coneImpl P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * (ϱ : ℝ) * toFunToLex (2 * τ') S := by
        have : 4 * (ϱ : ℝ) * toFunToLex (τ + τ') (n * Real.log P) ≤ 4 * (ϱ : ℝ) * toFunToLex (2 * τ') S :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        linarith

end ZeroFreeHalfPlane
