module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.RelGrpOver
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedFiltration
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius
import P.IntegralSubmoduleSystems.IntegralModelReduction.Matrix
import P.IntegralSubmoduleSystems.IntegralModelReduction.GrpOverBound
import P.IntegralSubmoduleSystems.IntegralModelReduction.AddBound
import P.IntegralSubmoduleSystems.IntegralModelReduction.ComapMatrixEq
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.PullEqFam
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SatTendstoAtTopCiSup
import P.Framework.SubmoduleSystems.MeasuredSystems.RelIdentity
import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
import P.Framework.GaussianModels.StepRankIntegrals.RangeGtRel
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PadicValIntBound

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms Polynomial

namespace PairCondition
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓)

theorem rangeStep_8 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) :
    (Set.range z.step).Finite := by
  classical
  refine ((Finset.Icc (-(R : ℤ)) (R + 1)).image fun i : ℤ => z.step (i : ℝ)).finite_toSet.subset ?_
  rintro _ ⟨a, rfl⟩
  simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
  rw [hz.1 a]
  by_cases h1 : ⌈a⌉ ≤ -(R : ℤ)
  · refine ⟨-(R : ℤ), ⟨le_rfl, by omega⟩, ?_⟩
    have hle : ((⌈a⌉ : ℤ) : ℝ) ≤ ((-(R : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
    have e1 : z.step (((-(R : ℤ)) : ℤ) : ℝ) = ⊤ := by simpa using hz.2.1
    rw [e1]
    exact (top_le_iff.1 (e1 ▸ z.anti hle)).symm
  by_cases h2 : (R : ℤ) + 1 ≤ ⌈a⌉
  · refine ⟨(R : ℤ) + 1, ⟨by omega, le_rfl⟩, ?_⟩
    have hle : (((R : ℤ) + 1 : ℤ) : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h2
    have e1 : z.step ((((R : ℤ) + 1 : ℤ)) : ℝ) = ⊥ := by simpa using hz.2.2
    rw [e1]
    exact (le_bot_iff.1 (e1 ▸ z.anti hle)).symm
  · exact ⟨⌈a⌉, ⟨by omega, by omega⟩, rfl⟩

theorem padicValIntBound_3 {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {s u : O} (hsuImpl : s ≠ u) (hP : s - u ∈ 𝔓)
    {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) :
    (B.val (s - u) : ℝ) * (𝔟.matrixLimUnder (toF (matrixInProof_31 u)) z R - z.firstMoment * 𝔟.rank - B.relGrpOver_3 𝔟 s (2 * R)) ≤
      B.T.limUnderAtTop_2 (B.grpOver (𝔟.fiber (algebraMap O 𝔽 s, 1))) (B.surjectiveIffValuation.isUnitIffEval ((B.val (s - u) : ℝ≥0) • z)).pt.1 := by
  classical
  set T := B.T with hT
  set n := 2 * R with hn
  set w : ℕ := B.val (s - u) with starInProof_8
  set quantitativeInProof_4 : ℝ≥0 := (w : ℝ≥0) with hqnImpl
  have hFinitePlaceIdentity_6 : s - u ≠ 0 := sub_ne_zero.2 hsuImpl
  have hw1 : 1 ≤ w := by
    have h := (B.algebraMapInProof_8 (s - u) hFinitePlaceIdentity_6 1).1 (by rw [pow_one]; exact hP)
    exact h
  set I := B.grpOver (𝔟.fiber (algebraMap O 𝔽 s, 1)) with hI
  have hp : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := B.hGrpOverIdentity (𝔟.fiber (algebraMap O 𝔽 s, 1))
  have hrk : T.localRank I = 𝔟.rank := by rw [hpure.2, SaturatedFamily.tendstoNhdsUniqueEq 𝔟 hp]
  have hIntegrableOnEqBy : I ≤ T.o.pow Unit := hpure.1.2.1
  have hg : (toF (matrixInProof_31 u) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [matrixInProof_31, Matrix.det_fin_two]
  set hTermAevalIdentity : M.Sub (Fin n) := 𝔟.supportMemIdeal (toF (matrixInProof_31 u)) n with hLogIdentity_41
  have hN : hTermAevalIdentity.map (BinaryForms.polyMulMatrix (Polynomial.X : 𝔽[X]) n n) ≤ hTermAevalIdentity := SaturatedFamily.chartMatrixLe 𝔟 hg Polynomial.X n
  have hMulIdentityIdentity_2 : FiniteMassSubmoduleSystem.rank hTermAevalIdentity = n * 𝔟.rank := SaturatedFamily.mulIdentity_17 𝔟 hg n
  have hfin : (Set.range z.step).Finite := rangeStep_8 hz
  let U : ℕ → M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have mono : Monotone U := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact z.anti (by linarith)
  have top : U n = ⊤ := by
    have hc : (R : ℝ) - ((2 * R : ℕ) : ℝ) = -(R : ℝ) := by push_cast; ring
    simp only [U, hn, hc]
    exact hz.2.1
  have hqr : ((quantitativeInProof_4 : ℝ≥0) : ℝ) = (w : ℝ) := by simp [hqnImpl]
  set N := T.scale ((R : ℝ) * (quantitativeInProof_4 : ℝ)) (B.surjectiveIffValuation.realizeFiltration (quantitativeInProof_4 • z)).pt.1 with hXIdentity_2
  have hnq : ∀ i : ℕ, T.scale ((i * w : ℕ) : ℝ) (B.grpOver (U i)) ≤ N := by
    intro i
    have h' := PadicValIntPureTheory.grpOverLeMul B.surjectiveIffValuation hfin quantitativeInProof_4 (R : ℝ) (i : ℝ)
    have e : ((i * w : ℕ) : ℝ) = (i : ℝ) * (quantitativeInProof_4 : ℝ) := by rw [hqr]; push_cast; ring
    rw [e]
    exact h'
  set Y := T.scale ((n * w : ℕ) : ℝ) (T.o.pow Unit) with hAlgebraMapEqAeval
  have hTraceIdentity : Y ≤ N := by
    have h' := hnq n
    rwa [top, B.subIdentity_2] at h'
  have h6Impl := B.relLeENNReal_3 hFinitePlaceIdentity_6 mono top hnq hN
  set ratFuncSubmodule_2 := B.optionEquivLeftEqAeval_3 (BinaryForms.monomialRow (s - u, 1) n) (B.grpOver hTermAevalIdentity) with hMvPolynomialIdentity_7
  have key : ∀ e : ℕ, T.rel I N ≤ (w : ENNReal) *
      T.rel I (B.optionEquivLeftEqAeval_3 (BinaryForms.monomialRow (s, 1) e) (B.grpOver (𝔟.b e)) ⊔ T.scale (2 * R) I) + T.rel ratFuncSubmodule_2 N := by
    intro e
    set F' : Matrix (Fin e) (Fin e) O := BinaryForms.symPowMatrix !![1, u; 0, 1] e with hF'
    set G' : M.Sub (Fin e) := (𝔟.b e).map (toF F') with hG'
    have hToFEqSupportMonomial : toF F' = BinaryForms.symPowMatrix ((!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map (algebraMap O 𝔽)) e :=
      BinaryForms.matrixIdentity_35 (algebraMap O 𝔽) _ e
    have hprodImpl : ((!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map (algebraMap O 𝔽)) *
        (toF (matrixInProof_31 u) : Matrix (Fin 2) (Fin 2) 𝔽) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [matrixInProof_31, Matrix.mul_apply, Fin.sum_univ_two]
    have hback : G'.map (BinaryForms.symPowMatrix (toF (matrixInProof_31 u)) e) = 𝔟.b e := by
      rw [hG', hToFEqSupportMonomial, SubmoduleSystem.Sub.hIdentity, ← BinaryForms.matrixIdentity_16, hprodImpl, BinaryForms.matrixEqOne_3, SubmoduleSystem.Sub.matrixEqS]
    have hJImpl : G'.map (BinaryForms.trunc 𝔽 n e) ≤ hTermAevalIdentity := by
      have hDetEqBy : G' ≤ (𝔟.b e).comap (BinaryForms.symPowMatrix (toF (matrixInProof_31 u)) e) := by
        rw [← SubmoduleSystem.Sub.comapSubmoduleIff, hback]
      exact le_trans (SubmoduleSystem.Sub.monoIdentity _ hDetEqBy) (le_iSup (fun e' =>
        ((𝔟.b e').comap (BinaryForms.symPowMatrix (toF (matrixInProof_31 u)) e')).map (BinaryForms.trunc 𝔽 n e')) e)
    have logHeightLeFinrank : BinaryForms.monomialRow (s - u, 1) e * F' = BinaryForms.monomialRow (s, 1) e := by
      rw [hF', BinaryForms.matrixIdentity_38]
      congr 1
      simp
    have h2 : B.optionEquivLeftEqAeval_3 (BinaryForms.monomialRow (s, 1) e) (B.grpOver (𝔟.b e)) ≤ B.optionEquivLeftEqAeval_3 (BinaryForms.monomialRow (s - u, 1) e) (B.grpOver G') := by
      rw [← logHeightLeFinrank, ← B.xIdentity_19]
      exact (B.galoisConnectionInProof _).monotone_l (B.toLinearMapIdentity F' (𝔟.b e))
    have h3 := B.grpOverBound hFinitePlaceIdentity_6 hJImpl
    set submoduleSystemSub_37 := B.optionEquivLeftEqAeval_3 (BinaryForms.monomialRow (s, 1) e) (B.grpOver (𝔟.b e)) with hDifferentiableOnIdentity
    have hMatrixIdentity_54 : submoduleSystemSub_37 ∈ T.C Unit := B.matrixInProof_159 _ _ (B.hGrpOverIdentity (𝔟.b e)).1.1
    have t1 : T.rel I N ≤ T.rel I (submoduleSystemSub_37 ⊔ T.scale ((w : ℕ) * (2 * R : ℝ)) I) +
        T.rel (submoduleSystemSub_37 ⊔ T.scale ((w : ℕ) * (2 * R : ℝ)) I) N :=
      MeasuredSubmoduleSystem.relBound_2 _ _ _ _
    have hPadicValIntEqBy : T.scale ((w : ℕ) * (2 * R : ℝ)) I ≤ N := by
      refine le_trans ?_ hTraceIdentity
      have e1 : ((w : ℕ) : ℝ) * (2 * R : ℝ) = ((n * w : ℕ) : ℝ) := by
        rw [hn]; push_cast; ring
      rw [hAlgebraMapEqAeval, e1]
      exact (T.monotoneInProof _ hpure.1.1 T.hSSIdentityMem).2 hIntegrableOnEqBy
    have t2 : T.rel (submoduleSystemSub_37 ⊔ T.scale ((w : ℕ) * (2 * R : ℝ)) I) N ≤ T.rel ratFuncSubmodule_2 N := by
      calc _ ≤ T.rel submoduleSystemSub_37 N + T.rel (T.scale ((w : ℕ) * (2 * R : ℝ)) I) N := by
            simpa using RelAddEdistTheory.relBound_9 _ submoduleSystemSub_37 N _ N
        _ = T.rel submoduleSystemSub_37 N := by rw [T.rel_eq_zero_of_le hPadicValIntEqBy, add_zero]
        _ ≤ T.rel (ratFuncSubmodule_2 ⊔ Y) N := RelAddEdistTheory.relBound_3 _ (h2.trans h3) N
        _ ≤ T.rel ratFuncSubmodule_2 N + T.rel Y N := by simpa using RelAddEdistTheory.relBound_9 _ ratFuncSubmodule_2 N Y N
        _ = T.rel ratFuncSubmodule_2 N := by rw [T.rel_eq_zero_of_le hTraceIdentity, add_zero]
    have t3Impl := PadicValIntPureTheory.relBound_18 (T := T) hpure.1.1 hMatrixIdentity_54 (by positivity : (0 : ℝ) ≤ 2 * R) w
    calc T.rel I N ≤ _ := t1
      _ ≤ _ := add_le_add t3Impl t2
      _ = _ := rfl
  have hENNRealIdentity_5 : 0 ≤ 𝔟.rank := by rw [← hrk]; exact ENNReal.toReal_nonneg
  set wr : ℝ := (w : ℝ) with hwr
  have hPosIffNeZeroIdentity : 0 < wr := by rw [hwr]; exact_mod_cast hw1
  set supportMonomial_40 := FiniteMassSubmoduleSystem.rank (hTermAevalIdentity ⊓ BinaryForms.piSubspace fun j : Fin n => U j) with supportMonomial_41
  have hSupportGtLog_2 : T.rel ratFuncSubmodule_2 N ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add h6Impl)
  have hAlgebraMapIdentity_10 : (T.rel ratFuncSubmodule_2 N).toReal ≤ wr * (2 * R * 𝔟.rank - supportMonomial_40) := by
    have e2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h6Impl
    rw [ENNReal.toReal_add hSupportGtLog_2 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at e2
    have hn' : (n : ℝ) = 2 * R := by rw [hn]; push_cast; ring
    rw [hMulIdentityIdentity_2, hn'] at e2
    have h1 := le_max_left (wr * supportMonomial_40) 0
    have h2 : max (wr * (2 * R * 𝔟.rank)) 0 = wr * (2 * R * 𝔟.rank) := max_eq_left (by positivity)
    rw [h2] at e2
    nlinarith
  have htermImpl : ∀ e : ℕ, ((T.rel I N).toReal - wr * (2 * R * 𝔟.rank - supportMonomial_40)) / wr ≤
      (T.rel I (B.optionEquivLeftEqAeval_3 (BinaryForms.monomialRow (s, 1) e) (B.grpOver (𝔟.b e)) ⊔ T.scale (2 * R) I)).toReal := by
    intro e
    have hte : T.rel I (B.optionEquivLeftEqAeval_3 (BinaryForms.monomialRow (s, 1) e) (B.grpOver (𝔟.b e)) ⊔ T.scale (2 * R) I) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (RelAddEdistTheory.relBound _ _ le_sup_right)
      have h' := PadicValIntPureTheory.relEqENNReal_5 (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I)
        (by positivity : (0 : ℝ) ≤ 2 * R)
      rw [bot_sup_eq, T.rel_eq_zero_of_le bot_le, add_zero] at h'
      rw [h']
      exact ENNReal.ofReal_ne_top
    have hm : (w : ENNReal) *
        T.rel I (B.optionEquivLeftEqAeval_3 (BinaryForms.monomialRow (s, 1) e) (B.grpOver (𝔟.b e)) ⊔ T.scale (2 * R) I) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hte
    have hk := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hm, hSupportGtLog_2⟩) (key e)
    rw [ENNReal.toReal_add hm hSupportGtLog_2, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hk
    rw [div_le_iff₀ hPosIffNeZeroIdentity, mul_comm]
    linarith
  have hτ : ((T.rel I N).toReal - wr * (2 * R * 𝔟.rank - supportMonomial_40)) / wr ≤ B.relGrpOver_3 𝔟 s (2 * R) :=
    le_ciInf htermImpl
  have hτ' : (T.rel I N).toReal ≤ wr * (2 * R * 𝔟.rank - supportMonomial_40) + wr * B.relGrpOver_3 𝔟 s (2 * R) := by
    rw [div_le_iff₀ hPosIffNeZeroIdentity] at hτ
    linarith [mul_comm (B.relGrpOver_3 𝔟 s (2 * R)) wr]
  have hb : ((R : ℝ) - z.firstMoment) * (quantitativeInProof_4 : ℝ) * T.localRank I - (T.rel I N).toReal ≤
      T.limUnderAtTop_2 I (B.surjectiveIffValuation.isUnitIffEval (quantitativeInProof_4 • z)).pt.1 := PadicValIntPureTheory.relBound_21 B.surjectiveIffValuation hpure.1 z quantitativeInProof_4 (R : ℝ)
  rw [hqr, hrk] at hb
  have hcon : 𝔟.matrixLimUnder (toF (matrixInProof_31 u)) z R = supportMonomial_40 - R * 𝔟.rank := rfl
  show wr * (𝔟.matrixLimUnder (toF (matrixInProof_31 u)) z R - z.firstMoment * 𝔟.rank - B.relGrpOver_3 𝔟 s (2 * R)) ≤
    T.limUnderAtTop_2 I (B.surjectiveIffValuation.isUnitIffEval (quantitativeInProof_4 • z)).pt.1
  rw [hcon]
  calc wr * (supportMonomial_40 - R * 𝔟.rank - z.firstMoment * 𝔟.rank - B.relGrpOver_3 𝔟 s (2 * R))
      = ((R : ℝ) - z.firstMoment) * wr * 𝔟.rank -
          (wr * (2 * R * 𝔟.rank - supportMonomial_40) + wr * B.relGrpOver_3 𝔟 s (2 * R)) := by ring
    _ ≤ ((R : ℝ) - z.firstMoment) * wr * 𝔟.rank - (T.rel I N).toReal := by linarith
    _ ≤ _ := hb

end PairCondition
end ZeroFreeHalfPlane.Field
