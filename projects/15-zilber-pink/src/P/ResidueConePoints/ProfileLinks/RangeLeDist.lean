module
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity
public import P.ResidueConePoints.ProfileLinks.IntegrableLeDoubleFactorial
public import P.PrimeDigitModels.DigitModelConstruction.PrimeDigitModel
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OnePointForallMemMap
public import P.ResidueConePoints.ProfileLinks.ExistsIndicatorIdentitySubmodule
public import P.ResidueConePoints.ProfileSpans.ValNatCastValLt
public import P.ResidueConePoints.ProfileLinks.DistEqRange
public import P.PrimeDigitModels.DigitModelConstruction.Chart
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.GaloisPrimeEstimates.ParameterInequalities.ExistsLift
public import P.PrimeDigitModels.DigitModelConstruction.Reindex
public import P.PrimeDigitModels.DigitModelConstruction.Shift
public import P.PrimeDigitModels.DigitModelConstruction.FlatForallIff
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.PrimeDigitModels.DigitModelConstruction.SpanUnivGtAdd

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.TsubEqZeroOfLeHYTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane.Cone


variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem indicatorMeasurableSetIoo_2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (i : ℕ) : IsBoundedWeight p (ZeroFreeHalfPlane.aevalEqRange p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem zMod_31 {m : ℕ} {E V : MixedSampleSpace → ZMod (p ^ m)} (hE : IsUniformLocal (pairVariables E V)) {i : ℕ} (hi : i < m) :
    IsUniformLocal (pairVariables (digitAt p i ∘ E) (digitAt p i ∘ V)) := by
  have h := IsUniformLocal.reindexImpl (IsUniformLocal.zModGt_9 hE) (i := fun α : Fin 2 => (α, (⟨i, hi⟩ : Fin m)))
    (fun α β h => (Prod.ext_iff.1 h).1)
  refine coordGt_2.1 ?_
  convert h using 1
  funext ω α
  fin_cases α <;> rfl

theorem addGt_94 {e f : MixedSampleSpace → ZMod p} (hE : IsUniformLocal (pairVariables e f)) {b : ZMod p} (hb : b ≠ 0) (k : ZMod p) :
    IsUniformLocal fun ω => b * e ω + k * f ω := by
  have h := Ultralimits.CombToNNRealTheory.updateGt (E := ![e, f]) (α := 0) (γ := 1) (IsUniformLocal.finTwoArrowEquivFinCasesGt hE) (by decide)
    (Ne.isUnit hb) k
  simpa using IsUniformLocal.ackMembership h 0

variable {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {a c : ℕ → ℝ → ℝ≥0} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (n + 1))}

theorem rangeLeDist (ha : MeasurableCondition (n + 1) a) (hc : MeasurableCondition n c) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    2 * ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a (m + 1) - c m)) (ZeroFreeHalfPlane.aevalEqRange p (a (m + 1) - c m)) ≤
      dist (spanRange S (n + 1) a E₁ ⊞₂ spanRange S (n + 1) c E₂)
        (spanRange S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ spanRange S (n + 1) c E₂) ^ 2 := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.seven_le
  obtain ⟨A, hA⟩ := ha.2.1
  set ϱ : ℝ≥0 := A + 1 with sumUnivTwo
  have hLamBound_3 : ∀ μ ∈ windowRange p, a 0 μ ≤ ϱ := fun μ _ => (hA 0 μ).trans (le_add_of_nonneg_right zero_le_one)
  have hc1 : MeasurableCondition (n + 1) c := ⟨hc.1, hc.2.1, hc.2.2.1, fun m hm => hc.2.2.2 m (by omega)⟩
  set T : MixedSampleSpace → ZMod p := digitAt p n ∘ E₂ with hT
  set R : MixedSampleSpace → ZMod (p ^ n) := lowDigits p n ∘ E₂ with hR
  set V : MixedSampleSpace → ZMod (p ^ (n + 1)) := fun ω => zMod_86 n (T ω) (R ω) with hV
  set L : MixedSampleSpace → ZMod (p ^ (n + 1)) := fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω with hL
  set L' : MixedSampleSpace → ZMod (p ^ (n + 1)) := fun ω => (β : ZMod (p ^ (n + 1))) * E₁ ω + κ * V ω with hL'
  set F : W.M.F := ϱ • entropyFiltration W T with hF
  set Pa := spanRange S (n + 1) a E₁ with hPa
  set idealInProof_3 := spanRange S (n + 1) c E₂ with hPc
  set spanRange_27 := spanRange S (n + 1) a L with hAnalyticAtEqCompOfEq_2
  set spanRange_29 := spanRange S (n + 1) a L' with spanRange_28
  have hE1 : IsUniformLocal E₁ := hE.computableGt
  have hE2Impl : IsUniformLocal E₂ := hE.snd
  have mvPolynomialInProof_224 := topInProof_16 (n := n) hE
  have hSumUnivTwo_3 := zModGt_30 (n := n) hE β κ
  have hSumUnivTwo_7 := zModGt_17 (n := n) hE
  have hTuImpl : IsUniformLocal T := mvPolynomialInProof_224.snd
  have aevalInProof_82 : IsUniformLocal R := mvPolynomialInProof_224.computableGt.snd
  have hOneIdentity_15 : IsUniformLocal V := hSumUnivTwo_7.snd
  have hValueNonneg_33 : IsUniformLocal L := (IsDenseHjTheory.updateGt hE β _).computableGt
  have hComputableGtIdentity : IsUniformLocal L' := hSumUnivTwo_3.computableGt.computableGt
  have submoduleMatrixGt : ∀ {Γ : Type} {Z : MixedSampleSpace → Γ} {x y : W.M.F}, IsFixedByStabilizer Z x → IsFixedByStabilizer Z y → IsFixedByStabilizer Z (x ⊞₂ y) :=
    fun hx hy g hg => by rw [isometrySmulLipschitzWithEq, hx g hg, hy g hg]
  have hSubmoduleMatrixEqEqv_5 : IsFixedByStabilizer E₁ Pa := (spanRange_4 S ha).eqv.aevalEqU hE1
  have hSubmoduleMatrixEqLeSucc : IsFixedByStabilizer R idealInProof_3 := (submoduleMatrixEqSpanRange S hc (Nat.le_succ n) hE2Impl).1
  have hSubmoduleMatrixEqEqv_4 : IsFixedByStabilizer L spanRange_27 := (spanRange_4 S ha).eqv.aevalEqU hValueNonneg_33
  have hSubmoduleMatrixEqEqv_7 : IsFixedByStabilizer L' spanRange_29 := (spanRange_4 S ha).eqv.aevalEqU hComputableGtIdentity
  have submoduleZMod_2 : IsFixedByStabilizer T F := ((submoduleInProof_64 (W := W)).eqv.smul ϱ).aevalEqU hTuImpl
  have hLamEqLamSubmodule : IsPolarToInvariants F := ((submoduleInProof_64 (W := W)).eqv.smul ϱ |>.aevalEqU hTuImpl) |> fun _ => (submoduleInProof_64.isCentered T hTuImpl).smul ϱ
  have hMatrixConditionEqTop_4 : IsPolarToInvariants Pa := (spanRange_4 S ha).isCentered E₁ hE1
  have hMatrixConditionEqTop_6 : IsPolarToInvariants idealInProof_3 := (spanRange_4 S hc1).isCentered E₂ hE2Impl
  have hBEqBy : IsDeterminedBy E₁ (pairVariables E₁ R) := fun _ _ h => congrArg Prod.fst h
  have hSumUnivTwo_8 : IsDeterminedBy R (pairVariables E₁ R) := fun _ _ h => congrArg Prod.snd h
  have hSumUnivTwo_5 : IsDeterminedBy L (pairVariables E₁ R) := zModGt_31 _ _
  have hCompApplyIdentity_2 : IsDeterminedBy T E₂ := fun _ _ h => by simp only [hT, Function.comp_apply, h]
  have hCompApplyIdentity : IsDeterminedBy R E₂ := fun _ _ h => by simp only [hR, Function.comp_apply, h]
  have hSumUnivTwo_2 : IsDeterminedBy L' (pairVariables L' T) := fun _ _ h => congrArg Prod.fst h
  have hSumUnivTwo_4 : IsDeterminedBy T (pairVariables L' T) := fun _ _ h => congrArg Prod.snd h
  have hIndepEqMvPolynomial : Indep T (pairVariables E₁ R) := mvPolynomialInProof_224.pEqZero.symm
  have hIndepIdentity_63 : Indep R (pairVariables L' T) := hSumUnivTwo_3.pEqZero.symm
  have hIndepEqMvPolynomial_3 : Indep L T := mvPolynomialInProof_224.pEqZero.mono hSumUnivTwo_5 fun _ _ h => h
  have d0 : dist (F ⊞₂ (Pa ⊞₂ idealInProof_3)) (F ⊞₂ (spanRange_27 ⊞₂ idealInProof_3)) = dist (Pa ⊞₂ idealInProof_3) (spanRange_27 ⊞₂ idealInProof_3) :=
    (distIdentity_3 hIndepEqMvPolynomial hLamEqLamSubmodule submoduleZMod_2 (submoduleMatrixGt (hSubmoduleMatrixEqEqv_5.mono hBEqBy) (hSubmoduleMatrixEqLeSucc.mono hSumUnivTwo_8)) (submoduleMatrixGt (hSubmoduleMatrixEqEqv_4.mono hSumUnivTwo_5) (hSubmoduleMatrixEqLeSucc.mono hSumUnivTwo_8))).1
  have mvPolynomialInProof_10 : F ⊞₂ (Pa ⊞₂ idealInProof_3) = Pa ⊞₂ (F ⊞₂ idealInProof_3) := by
    rw [(distIdentity_3 hIndepEqMvPolynomial hLamEqLamSubmodule submoduleZMod_2 (hSubmoduleMatrixEqEqv_5.mono hBEqBy) (hSubmoduleMatrixEqLeSucc.mono hSumUnivTwo_8)).2, boxMidIdentityEq F Pa,
      ← (distIdentity_3 hE.pEqZero hMatrixConditionEqTop_4 hSubmoduleMatrixEqEqv_5 (submoduleZMod_2.mono hCompApplyIdentity_2) (hSubmoduleMatrixEqLeSucc.mono hCompApplyIdentity)).2]
  have hlength : (fun ω => L ω + (κ : ZMod (p ^ (n + 1))) * ((T ω).val : ZMod (p ^ (n + 1)))) = L' := by
    funext ω
    simp only [hL, hL', hV, zMod_86]
    rw [show (p : ZMod (p ^ (n + 1))) * κ * E₂ ω = κ * ((p : ZMod (p ^ (n + 1))) * E₂ ω) by ring, zModEqPolynomialIdentity_2]
    simp only [hR, Function.comp_apply]
    ring
  have shift : spanRange_27 ⊞₂ F = spanRange_29 ⊞₂ F := by
    have h := spanRangeIdentity_3 S (fun t : ZMod p => (κ : ZMod (p ^ (n + 1))) * (t.val : ZMod (p ^ (n + 1)))) ha hLamBound_3 hValueNonneg_33 hIndepEqMvPolynomial_3
    rw [hlength] at h
    exact h.symm
  have subgroupEquiv_9 : F ⊞₂ (spanRange_27 ⊞₂ idealInProof_3) = spanRange_29 ⊞₂ (F ⊞₂ idealInProof_3) := by
    rw [(distIdentity_3 hIndepEqMvPolynomial hLamEqLamSubmodule submoduleZMod_2 (hSubmoduleMatrixEqEqv_4.mono hSumUnivTwo_5) (hSubmoduleMatrixEqLeSucc.mono hSumUnivTwo_8)).2, boxMidIdentityEq F spanRange_27, shift]
    have h1 := (distIdentity_3 hIndepIdentity_63 hMatrixConditionEqTop_6 hSubmoduleMatrixEqLeSucc (submoduleZMod_2.mono hSumUnivTwo_4) (hSubmoduleMatrixEqEqv_7.mono hSumUnivTwo_2)).2
    calc (spanRange_29 ⊞₂ F) ⊞₂ idealInProof_3 = idealInProof_3 ⊞₂ (F ⊞₂ spanRange_29) := by rw [boxMidIdentityEq, boxMidIdentityEq spanRange_29 F]
      _ = (idealInProof_3 ⊞₂ F) ⊞₂ spanRange_29 := h1
      _ = spanRange_29 ⊞₂ (F ⊞₂ idealInProof_3) := by rw [boxMidIdentityEq, boxMidIdentityEq        idealInProof_3 F]
  set gcdInProof_2 : ℕ → ℝ → ℝ≥0 := fun i => if i = 0 then (fun _ => ϱ) else ZeroFreeHalfPlane.aevalEqRange p (c (i - 1)) with sumUnivTwo_2
  have hSubMemIdeal_2 : ∀ i, IsBoundedWeight p (gcdInProof_2 i) := by
    intro i
    rcases i with _ | i
    · simp only [sumUnivTwo_2, ite_true]
      exact ⟨measurable_const, ⟨ϱ, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩
    · simp only [sumUnivTwo_2, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      exact indicatorMeasurableSetIoo_2 hc i
  have hZModIdentity_38 : digitAt p 0 ∘ V = T := funext fun ω => zModEqT_2 _ _
  have hSumUnivTwo : down p n ∘ V = R := funext fun ω => zModEqR _ _
  have hZModIdentity_35 : ∀ i, digitAt p (i + 1) ∘ V = digitAt p i ∘ R := fun i => funext fun ω => by
    simp only [Function.comp_apply, hV]
    rw [← zModIdentity_27, zModEqR]
  have squarefreeInProof_10 : IsUniformLocal fun ω α => ![E₁, V] α ω := IsUniformLocal.finTwoArrowEquivFinCasesGt hSumUnivTwo_7
  obtain ⟨𝒦, spanInProof_19⟩ := existsFlatIndicatorIdentity D squarefreeInProof_10
  have submoduleZMod_55 : F ⊞₂ digitFiltration D n (fun i => ZeroFreeHalfPlane.aevalEqRange p (c i)) R = digitFiltration D (n + 1) gcdInProof_2 V := by
    have hb : ∀ i < n + 1, D.weightedFiltration (gcdInProof_2 i) (digitAt p i ∘ V) ∈ 𝒦 := fun i hi => by
      simpa using spanInProof_19.indicatorIdentity (hSubMemIdeal_2 i) 1 i hi
    unfold digitFiltration
    rw [IndepIsDenseTheory.spanIdentity_25 spanInProof_19.flat hb, hZModIdentity_38]
    congr 1
    · simp only [hF, sumUnivTwo_2, ite_true]
      rw [show (fun _ : ℝ => ϱ) = ϱ • (fun _ : ℝ => (1 : ℝ≥0)) by funext; simp,
        PrimeDigitModel.smul D (γ := fun _ => 1) ⟨measurable_const, ⟨1, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩ hTuImpl]
      rw [show (fun _ : ℝ => (1 : ℝ≥0)) = 1 from rfl, D.one T hTuImpl]
    · refine spanIdentity fun i _ => ?_
      rw [hZModIdentity_35 i]
      simp [sumUnivTwo_2]
  have hContinuousOnIdentity : idealInProof_3 = spanRange S n c R := (submoduleMatrixEqSpanRange S hc (Nat.le_succ n) hE2Impl).2
  have hIndepIdentity_58 : Indep T R := (Indep.mono mvPolynomialInProof_224.pEqZero hSumUnivTwo_8 fun _ _ h => h).symm
  have hSubmoduleMatrixIdentity_33 : IsFixedByStabilizer R (spanRange S n c R) := by rw [← hContinuousOnIdentity]; exact hSubmoduleMatrixEqLeSucc
  have nb := IndepIsDenseTheory.matrixInProof_149 hIndepIdentity_58 hLamEqLamSubmodule submoduleZMod_2 (matrixConditionMatrix_2 aevalInProof_82).2 hSubmoduleMatrixIdentity_33
    ((spanRange_5 (D := D) (indicatorMeasurableSetIoo_2 hc)).eqv.aevalEqU aevalInProof_82) ((n : ℝ≥0) / ϱ) (matrixGt_8 S hc aevalInProof_82)
  have e1 : truncEntropySum W (n + 1) V = ((n : ℝ≥0) / ϱ) • F ⊞₂ truncEntropySum W n R := by
    rw [(matrixEqZMod_2 hOneIdentity_15).1, hZModIdentity_38, hSumUnivTwo, hF, smul_smul, div_mul_cancel₀ _ (by positivity : ϱ ≠ 0)]
  have n1 : ResidueGeometry.IsAsymptotic (truncEntropySum W (n + 1) V) (F ⊞₂ idealInProof_3) (digitFiltration D (n + 1) gcdInProof_2 V) := by
    rw [e1, hContinuousOnIdentity, ← submoduleZMod_55]
    exact nb
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt⟩
  set g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![(β : ZMod (p ^ (n + 1))), (κ : ZMod (p ^ (n + 1))); 0, 1]
    with hg
  set g₁ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![1, 0; 0, 1] with hg₁
  have inlInrSubmodule : IsUnit g := (Matrix.isUnit_iff_isUnit_det _).2 (by simp [hg, Matrix.det_fin_two_of])
  have hIsUnitEqMatrix_4 : IsUnit g₁ := (Matrix.isUnit_iff_isUnit_det _).2 (by simp [hg₁, Matrix.det_fin_two_of])
  have wIdentity_5 : natDegreeNeEval (g 0) ![E₁, V] = L' := by funext ω; simp [natDegreeNeEval, Fin.sum_univ_two, hg, hL']
  have yEqElim : natDegreeNeEval (g 1) ![E₁, V] = V := by funext ω; simp [natDegreeNeEval, Fin.sum_univ_two, hg]
  have hHouseIdentity : natDegreeNeEval (g₁ 0) ![E₁, V] = E₁ := by funext ω; simp [natDegreeNeEval, Fin.sum_univ_two, hg₁]
  have logHeightIdentity_6 : natDegreeNeEval (g₁ 1) ![E₁, V] = V := by funext ω; simp [natDegreeNeEval, Fin.sum_univ_two, hg₁]
  have zMod_112 : digitAt p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [digitAt]
  have hZModIdentity_32 : digitAt p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by simp [digitAt, ZMod.val_one]
  have hProdNeMulNeZero : ∀ i, submoduleZMod_14 i (g 0) ![E₁, V] = fun ω => digitAt p 0 (β : ZMod (p ^ (n + 1))) * digitAt p i (E₁ ω) +
      digitAt p 0 (κ : ZMod (p ^ (n + 1))) * digitAt p i (V ω) := by
    intro i; funext ω; simp [submoduleZMod_14, natDegreeNeEval, Fin.sum_univ_two, hg]
  have hSubmoduleZModEqZMod_2 : ∀ i, submoduleZMod_14 i (g 1) ![E₁, V] = digitAt p i ∘ V := by
    intro i; funext ω; simp [submoduleZMod_14, natDegreeNeEval, Fin.sum_univ_two, hg, zMod_112, hZModIdentity_32]
  have hSubmoduleZModEqZMod : ∀ i, submoduleZMod_14 i (g₁ 0) ![E₁, V] = digitAt p i ∘ E₁ := by
    intro i; funext ω; simp [submoduleZMod_14, natDegreeNeEval, Fin.sum_univ_two, hg₁, zMod_112, hZModIdentity_32]
  have hSubmoduleZModEqZMod_3 : ∀ i, submoduleZMod_14 i (g₁ 1) ![E₁, V] = digitAt p i ∘ V := by
    intro i; funext ω; simp [submoduleZMod_14, natDegreeNeEval, Fin.sum_univ_two, hg₁, zMod_112, hZModIdentity_32]
  have hSumUnivTwo_6 : IsDeterminedBy T V := fun ω ω' h => by
    have := congrArg (digitAt p 0) h
    simpa [hV, zModEqT_2] using this
  have hSumUnivTwo_9 : IsDeterminedBy R V := fun ω ω' h => by
    have := congrArg (down p n) h
    simpa [hV, zModEqR] using this
  have fVImpl : IsFixedByStabilizer V (F ⊞₂ idealInProof_3) := submoduleMatrixGt (submoduleZMod_2.mono hSumUnivTwo_6) (hSubmoduleMatrixEqLeSucc.mono hSumUnivTwo_9)
  set γ : Fin 2 → ℕ → ℝ → ℝ≥0 := ![fun i => ZeroFreeHalfPlane.aevalEqRange p (a i), gcdInProof_2] with gcdInProof_6
  have hγ : ∀ α i, IsBoundedWeight p (γ α i) := by
    intro α i
    fin_cases α
    · exact indicatorMeasurableSetIoo_2 ha i
    · exact hSubMemIdeal_2 i
  have upTop := chartImpl squarefreeInProof_10 g inlInrSubmodule γ hγ ![spanRange_29, F ⊞₂ idealInProof_3]
    (by intro α; fin_cases α
        · simpa [wIdentity_5] using hSubmoduleMatrixEqEqv_7
        · simpa [yEqElim] using fVImpl)
    (by intro α; fin_cases α
        · simpa [wIdentity_5, gcdInProof_6] using matrixGt_8 S ha hComputableGtIdentity
        · simpa [yEqElim, gcdInProof_6] using n1) hp
  have ofRealIdentity := chartImpl squarefreeInProof_10 g₁ hIsUnitEqMatrix_4 γ hγ ![Pa, F ⊞₂ idealInProof_3]
    (by intro α; fin_cases α
        · simpa [hHouseIdentity] using hSubmoduleMatrixEqEqv_5
        · simpa [logHeightIdentity_6] using fVImpl)
    (by intro α; fin_cases α
        · simpa [hHouseIdentity, gcdInProof_6] using matrixGt_8 S ha hE1
        · simpa [logHeightIdentity_6, gcdInProof_6] using n1) hp
  rw [LevelLift.spanIdentity_6, LevelLift.spanIdentity_6] at ofRealIdentity upTop
  simp only [hProdNeMulNeZero, hSubmoduleZModEqZMod_2, hSubmoduleZModEqZMod, hSubmoduleZModEqZMod_3, gcdInProof_6, Matrix.cons_val_zero, Matrix.cons_val_one] at ofRealIdentity upTop
  set Y := boxSum (Finset.range (n + 1)) (fun i => D.weightedFiltration (ZeroFreeHalfPlane.aevalEqRange p (a i)) (digitAt p i ∘ E₁)) ⊞₂
    boxSum (Finset.range (n + 1)) (fun i => D.weightedFiltration (gcdInProof_2 i) (digitAt p i ∘ V)) with hY
  set Y' := boxSum (Finset.range (n + 1)) (fun i => D.weightedFiltration (ZeroFreeHalfPlane.aevalEqRange p (a i)) fun ω =>
      digitAt p 0 (β : ZMod (p ^ (n + 1))) * digitAt p i (E₁ ω) + digitAt p 0 (κ : ZMod (p ^ (n + 1))) * digitAt p i (V ω)) ⊞₂
    boxSum (Finset.range (n + 1)) (fun i => D.weightedFiltration (gcdInProof_2 i) (digitAt p i ∘ V)) with hY'
  obtain ⟨B, hB⟩ := IsUniformLocal.existsIndRangeIdentity squarefreeInProof_10
  obtain ⟨hyInProof_2, topInProof, -, -, -, detBound⟩ := existsSpanUnivMatrixCondition_2 (W := W) squarefreeInProof_10 hB
  have powEqMul_2 : ∀ (s : Finset ℕ) (u : ℕ → W.M.F), (∀ i ∈ s, L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (n + 1) ![E₁, V]) hyInProof_2 (u i)) →
      L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (n + 1) ![E₁, V]) hyInProof_2 (boxSum s u) := by
    intro s u hu
    unfold boxSum
    have key : ∀ l : List ℕ, (∀ i ∈ l, L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (n + 1) ![E₁, V]) hyInProof_2 (u i)) →
        L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (n + 1) ![E₁, V]) hyInProof_2 ((l.map u).foldr (· ⊞₂ ·) 0) := by
      intro l
      induction l with
      | nil => intro _; simpa using topInProof.smulStep topInProof.constSmul 0
      | cons x l ih =>
        intro h
        simp only [List.map_cons, List.foldr_cons]
        exact topInProof.stepInProof (h x (by simp)) (ih fun i hi => h i (by simp [hi]))
    exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)
  have hSubmoduleZMod_3 : ∀ i < n + 1, ∀ (δ : ℝ → ℝ≥0), IsBoundedWeight p δ → ∀ f : MixedSampleSpace → ZMod p, IsUniformLocal f →
      IsDeterminedBy f (fun ω α => digitAt p i (![E₁, V] α ω)) →
      L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (n + 1) ![E₁, V]) hyInProof_2 (D.weightedFiltration δ f) :=
    fun i hi δ hδ f hf hfo => detBound i hi _ (((D.eqvRefl hδ).eqv.aevalEqU hf).mono hfo)
  have hZModIdentity_30 : ∀ i < n + 1, IsUniformLocal (pairVariables (digitAt p i ∘ E₁) (digitAt p i ∘ V)) := fun i hi => zMod_31 hSumUnivTwo_7 hi
  have hZModIdentity_43 : ∀ i, IsDeterminedBy (digitAt p i ∘ E₁) (fun ω α => digitAt p i (![E₁, V] α ω)) := fun i ω ω' h => by
    simpa using congrFun h 0
  have hZModIdentity_48 : ∀ i, IsDeterminedBy (digitAt p i ∘ V) (fun ω α => digitAt p i (![E₁, V] α ω)) := fun i ω ω' h => by
    simpa using congrFun h 1
  have hZModGt_2 : ∀ i (b k : ZMod p), IsDeterminedBy (fun ω => b * digitAt p i (E₁ ω) + k * digitAt p i (V ω))
      (fun ω α => digitAt p i (![E₁, V] α ω)) := fun i b k ω ω' h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    simp only [h0, h1]
  have mulIdentity_70 : L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (n + 1) ![E₁, V]) hyInProof_2
      (boxSum (Finset.range (n + 1)) fun i => D.weightedFiltration (gcdInProof_2 i) (digitAt p i ∘ V)) :=
    powEqMul_2 _ _ fun i hi => hSubmoduleZMod_3 i (Finset.mem_range.1 hi) _ (hSubMemIdeal_2 i) _ (hZModIdentity_30 i (Finset.mem_range.1 hi)).snd (hZModIdentity_48 i)
  have kY : L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (n + 1) ![E₁, V]) hyInProof_2 Y :=
    topInProof.stepInProof (powEqMul_2 _ _ fun i hi => hSubmoduleZMod_3 i (Finset.mem_range.1 hi) _ (indicatorMeasurableSetIoo_2 ha i) _
      (hZModIdentity_30 i (Finset.mem_range.1 hi)).computableGt (hZModIdentity_43 i)) mulIdentity_70
  have hSpanUnivIdentity_8 : L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (n + 1) ![E₁, V]) hyInProof_2 Y' :=
    topInProof.stepInProof (powEqMul_2 _ _ fun i hi => hSubmoduleZMod_3 i (Finset.mem_range.1 hi) _ (indicatorMeasurableSetIoo_2 ha i) _
      (addGt_94 (hZModIdentity_30 i (Finset.mem_range.1 hi)) (zModNeZero_13 β) _) (hZModGt_2 i _ _)) mulIdentity_70
  have detLaw : asymptoticDist (spanUniv_4 W (n + 1) ![E₁, V]) (Pa ⊞₂ (F ⊞₂ idealInProof_3)) (spanRange_29 ⊞₂ (F ⊞₂ idealInProof_3)) = dist Y Y' := by
    rw [ofRealIdentity.distIdentity_28, distMeasureIdentity_2, upTop.distIdentity_28, distMeasureIdentity_2, distMeasureEqDist topInProof kY hSpanUnivIdentity_8]
  have key : dist Y Y' ^ 2 =
      ∑ i ∈ Finset.range (n + 1), 2 * ∫ μ, ((ZeroFreeHalfPlane.aevalEqRange p (a i) μ - gcdInProof_2 i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m :=
    distEqRange D hSumUnivTwo_7 (zModNeZero_13 β) (zModNeZero_13 κ) (indicatorMeasurableSetIoo_2 ha) hSubMemIdeal_2
  have arith : ∑ i ∈ Finset.range (n + 1), 2 * ∫ μ, ((ZeroFreeHalfPlane.aevalEqRange p (a i) μ - gcdInProof_2 i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m =
      2 * ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a (m + 1) - c m)) (ZeroFreeHalfPlane.aevalEqRange p (a (m + 1) - c m)) := by
    rw [PrimeDigitModel.measureIdentity_2 D hp, Finset.sum_range_succ', Finset.mul_sum]
    have h0 : ∫ μ, ((ZeroFreeHalfPlane.aevalEqRange p (a 0) μ - gcdInProof_2 0 μ : ℝ≥0) : ℝ) ^ 2 ∂logMeasure p = 0 := by
      have : ∀ μ, ZeroFreeHalfPlane.aevalEqRange p (a 0) μ - gcdInProof_2 0 μ = 0 := fun μ => by
        simp only [sumUnivTwo_2, ite_true]
        exact tsub_eq_zero_of_le ((Set.indicator_le_self _ _ μ).trans
          ((hA 0 μ).trans (le_add_of_nonneg_right zero_le_one)))
      simp [this]
    rw [h0, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    unfold weightInner
    congr 1
    funext μ
    simp only [sumUnivTwo_2, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    by_cases h : μ ∈ windowRange p
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem h, sq]
    · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem h]
  have hd : dist Y Y' ≤ dist (Pa ⊞₂ (F ⊞₂ idealInProof_3)) (spanRange_29 ⊞₂ (F ⊞₂ idealInProof_3)) := detLaw ▸ distMeasureLeDist _ _ _
  calc 2 * ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a (m + 1) - c m)) (ZeroFreeHalfPlane.aevalEqRange p (a (m + 1) - c m))
      = dist Y Y' ^ 2 := by rw [key, arith]
    _ ≤ dist (Pa ⊞₂ (F ⊞₂ idealInProof_3)) (spanRange_29 ⊞₂ (F ⊞₂ idealInProof_3)) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
    _ = dist (Pa ⊞₂ idealInProof_3) (spanRange_27 ⊞₂ idealInProof_3) ^ 2 := by rw [← mvPolynomialInProof_10, ← subgroupEquiv_9, d0]

end ZeroFreeHalfPlane.TsubEqZeroOfLeHYTheory
