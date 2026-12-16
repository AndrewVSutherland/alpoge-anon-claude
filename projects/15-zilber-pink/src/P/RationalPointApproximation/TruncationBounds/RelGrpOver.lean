module

public import P.RationalPointApproximation.TruncationBounds.ValuationLamCondition
public import P.IntegralSubmoduleSystems.IntegralModelReduction.MulBound2
import P.Framework.SubmoduleSystems.MeasuredSystems.RelIdentity
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SqrtBound
import P.Framework.GaussianModels.StepRankIntegrals.StepGt
import P.Framework.GaussianModels.StepRankIntegrals.RangeGtRel
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction BinaryForms

variable {A : ArithmeticGaussianGeometry} (P : Nat.Primes)

def relGrpOver_3 (𝔟 : SaturatedFamily A.M) (s : ℤ) (E : ℝ) : ℝ :=
  ⨅ e : ℕ, ((A.pl P).T.rel (A.realize P (𝔟.fiber ((s : ℚ), 1)))
    ((A.realize P (𝔟.b e)).map (PadicValIntPureTheory.ev s e) ⊔ (A.pl P).T.scale E (A.realize P (𝔟.fiber ((s : ℚ), 1))))).toReal

theorem valueNonneg_109 (𝔟 : SaturatedFamily A.M) (s : ℤ) (E : ℝ) : 0 ≤ relGrpOver_3 P 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem mulBoundInProof_47 (𝔟 : SaturatedFamily A.M) (s : ℤ) {E : ℝ} (hE : 0 ≤ E) : relGrpOver_3 P 𝔟 s E ≤ E * 𝔟.rank := by
  set T := (A.pl P).T
  set I := A.realize P (𝔟.fiber ((s : ℚ), 1))
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := A.isPure_and_localRank_eq_rank P (𝔟.fiber ((s : ℚ), 1))
  have hrk : T.localRank I = 𝔟.rank := by rw [hpure.2, SaturatedFamily.tendstoNhdsUniqueEq 𝔟 hp]
  have hIcoInclusion : T.rel I (T.scale E I) = ENNReal.ofReal (E * 𝔟.rank) := by
    have h := PadicValIntPureTheory.relEqENNReal_5 (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I) hE
    rw [bot_sup_eq, T.rel_eq_zero_of_le bot_le, add_zero, hrk] at h
    exact h
  have hbdd : BddBelow (Set.range fun e : ℕ => (T.rel I
      ((A.realize P (𝔟.b e)).map (PadicValIntPureTheory.ev s e) ⊔ T.scale E I)).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 0).trans ?_
  have hle : T.rel I ((A.realize P (𝔟.b 0)).map (PadicValIntPureTheory.ev s 0) ⊔ T.scale E I) ≤ T.rel I (T.scale E I) :=
    RelAddEdistTheory.relBound _ _ le_sup_right
  have hnn : 0 ≤ E * 𝔟.rank := mul_nonneg hE (by rw [← hrk]; exact ENNReal.toReal_nonneg)
  calc _ ≤ (T.rel I (T.scale E I)).toReal := ENNReal.toReal_mono (by rw [hIcoInclusion]; exact ENNReal.ofReal_ne_top) hle
    _ = E * 𝔟.rank := by rw [hIcoInclusion, ENNReal.toReal_ofReal hnn]

theorem constEqZero_3 (s : ℤ) (E : ℝ) : relGrpOver_3 P (SaturatedFamily.const (⊤ : A.M.Sub Unit)) s E = 0 := by
  classical
  refine le_antisymm ?_ (valueNonneg_109 P _ s E)
  have hbdd : BddBelow (Set.range fun e : ℕ =>
      ((A.pl P).T.rel (A.realize P ((SaturatedFamily.const (⊤ : A.M.Sub Unit)).fiber ((s : ℚ), 1)))
        ((A.realize P ((SaturatedFamily.const (⊤ : A.M.Sub Unit)).b e)).map (PadicValIntPureTheory.ev s e) ⊔
          (A.pl P).T.scale E (A.realize P ((SaturatedFamily.const (⊤ : A.M.Sub Unit)).fiber ((s : ℚ), 1))))).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 1).trans (le_of_eq ?_)
  set t : Matrix Unit (Fin 1) ℤ := PadicValIntPureTheory.ev s 1 with ht
  set r : Matrix (Fin 1) Unit ℤ := Matrix.of fun _ _ => 1 with hr
  have hrtImpl : r * t = 1 := by
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply]
    simp [hr, ht, PadicValIntPureTheory.depIdentity_2]
  have htrImpl : intMatrixCast ℚ t * intMatrixCast ℚ r = 1 := by
    ext i j
    obtain ⟨⟩ := i; obtain ⟨⟩ := j
    rw [Matrix.mul_apply]
    simp [hr, ht, PadicValIntPureTheory.depIdentity_2, intMatrixCast]
  have himgImpl : (⊤ : A.M.Sub Unit) ≤ ArithmeticGaussianGeometry.rationalImage t ⊤ := by
    calc (⊤ : A.M.Sub Unit) = SubmoduleSystem.Sub.map (intMatrixCast ℚ t * intMatrixCast ℚ r) ⊤ := by rw [htrImpl, SubmoduleSystem.Sub.matrixEqS]
      _ = SubmoduleSystem.Sub.map (intMatrixCast ℚ t) (SubmoduleSystem.Sub.map (intMatrixCast ℚ r) ⊤) := by rw [SubmoduleSystem.Sub.hIdentity]
      _ ≤ ArithmeticGaussianGeometry.rationalImage t ⊤ := SubmoduleSystem.Sub.monoIdentity _ le_top
  have hsplit := ArithmeticGaussianGeometry.grpOverIdentity_3 (A := A) (ℓ := P) hrtImpl (⊤ : A.M.Sub (Fin 1))
  rw [SaturatedFamily.constEqS, SaturatedFamily.constEqTop, ← hsplit]
  have hle : A.realize P (⊤ : A.M.Sub Unit) ≤ A.realize P (ArithmeticGaussianGeometry.rationalImage t ⊤) := (A.realize P).monotone himgImpl
  rw [(A.pl P).T.rel_eq_zero_of_le (le_sup_of_le_left hle)]
  simp

theorem constEqZero_2 (s : ℤ) (E : ℝ) : relGrpOver_3 P (SaturatedFamily.const (⊥ : A.M.Sub Unit)) s E = 0 := by
  unfold relGrpOver_3
  simp only [SaturatedFamily.constEqS, ArithmeticGaussianGeometry.subEqBot]
  simp [(A.pl P).T.rel_eq_zero_of_le bot_le]

theorem rangeStep_7 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) :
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

theorem padicValIntBound_3 {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) {s u : ℤ} (hsuImpl : s ≠ u) (hP : ((P : ℕ) : ℤ) ∣ s - u)
    {z : A.M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) :
    (padicValInt P (s - u) : ℝ) * (𝔟.matrixLimUnder (zMod_9 u) z R - z.firstMoment * 𝔟.rank - relGrpOver_3 P 𝔟 s (2 * R)) ≤
      A.grpOverPrimes P (𝔟.fiber ((s : ℚ), 1)) ((A.pl P).isUnitIffEval ((padicValInt P (s - u) : ℝ≥0) • z)) := by
  classical
  set T := (A.pl P).T with hT
  set n := 2 * R with hn
  set quantitativeInProof_4 : ℝ≥0 := (padicValInt P (s - u) : ℝ≥0) with hqnImpl
  have hFinitePlaceIdentity_6 : s - u ≠ 0 := sub_ne_zero.2 hsuImpl
  have hw1 : 1 ≤ padicValInt P (s - u) := by
    have hd : (P : ℕ) ∣ (s - u).natAbs := Int.natCast_dvd.1 hP
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 hFinitePlaceIdentity_6) hd
  set I := A.realize P (𝔟.fiber ((s : ℚ), 1)) with hI
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := A.isPure_and_localRank_eq_rank P (𝔟.fiber ((s : ℚ), 1))
  have hrk : T.localRank I = 𝔟.rank := by rw [hpure.2, SaturatedFamily.tendstoNhdsUniqueEq 𝔟 hp]
  have hIntegrableOnEqBy : I ≤ T.o.pow Unit := hpure.1.2.1
  have hg : (zMod_9 u).det ≠ 0 := by simp [zMod_9, Matrix.det_fin_two]
  set hTermAevalIdentity : A.M.Sub (Fin n) := 𝔟.supportMemIdeal (zMod_9 u) n with hLogIdentity_41
  have hN : ArithmeticGaussianGeometry.rationalImage (PadicValIntPureTheory.shift n) hTermAevalIdentity ≤ hTermAevalIdentity := by
    rw [ArithmeticGaussianGeometry.rationalImage, PadicValIntPureTheory.shiftIdentity_3]
    exact SaturatedFamily.chartMatrixLe 𝔟 hg Polynomial.X n
  have hMulIdentityIdentity_2 : FiniteMassSubmoduleSystem.rank hTermAevalIdentity = n * 𝔟.rank := SaturatedFamily.mulIdentity_17 𝔟 hg n
  have hfin : (Set.range z.step).Finite := rangeStep_7 hz
  let U : ℕ → A.M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have mono : Monotone U := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact z.anti (by linarith)
  have top : U n = ⊤ := by
    have hc : (R : ℝ) - ((2 * R : ℕ) : ℝ) = -(R : ℝ) := by push_cast; ring
    simp only [U, hn, hc]
    exact hz.2.1
  have hqr : ((quantitativeInProof_4 : ℝ≥0) : ℝ) = (padicValInt P (s - u) : ℝ) := by simp [hqnImpl]
  have hnq : ∀ i : ℕ, T.scale ((i : ℝ) * (padicValInt P (s - u) : ℝ)) (A.realize P (U i)) ≤
      T.scale ((R : ℝ) * (quantitativeInProof_4 : ℝ)) ((A.pl P).realizeFiltration (quantitativeInProof_4 • z)).pt.1 := by
    intro i
    have h' := PadicValIntPureTheory.grpOverLeMul (A.pl P) hfin quantitativeInProof_4 (R : ℝ) (i : ℝ)
    rw [A.realize_eq_pl, ← hqr]
    exact h'
  set N := T.scale ((R : ℝ) * (quantitativeInProof_4 : ℝ)) ((A.pl P).realizeFiltration (quantitativeInProof_4 • z)).pt.1 with hXIdentity_2
  set Y := T.scale ((n : ℝ) * (padicValInt P (s - u) : ℝ)) (T.o.pow Unit) with hAlgebraMapEqAeval
  have hTraceIdentity : Y ≤ N := by
    have h' := hnq n
    rwa [top, ArithmeticGaussianGeometry.subIdentity_2] at h'
  have h6Impl := PadicValIntPureTheory.relLeENNReal_3 P hFinitePlaceIdentity_6 mono top hnq hN
  set ratFuncSubmodule_2 := SubmoduleSystem.Sub.map (PadicValIntPureTheory.ev (s - u) n) (A.realize P hTermAevalIdentity) with hMvPolynomialIdentity_7
  have key : ∀ e : ℕ, T.rel I N ≤ (padicValInt P (s - u) : ENNReal) *
      T.rel I ((A.realize P (𝔟.b e)).map (PadicValIntPureTheory.ev s e) ⊔ T.scale (2 * R) I) + T.rel ratFuncSubmodule_2 N := by
    intro e
    set F' : Matrix (Fin e) (Fin e) ℤ := BinaryForms.symPowMatrix !![1, u; 0, 1] e with hF'
    set G' : A.M.Sub (Fin e) := ArithmeticGaussianGeometry.rationalImage F' (𝔟.b e) with hG'
    have hToFEqSupportMonomial : intMatrixCast ℚ F' = BinaryForms.symPowMatrix !![1, (u : ℚ); 0, 1] e := by
      have hm : (!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ) = !![1, (u : ℚ); 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [← hm, ← BinaryForms.matrixIdentity_35]
      rfl
    have hprodImpl : (!![1, (u : ℚ); 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) * zMod_9 u = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [zMod_9]
    have hback : SubmoduleSystem.Sub.map (BinaryForms.symPowMatrix (zMod_9 u) e) G' = 𝔟.b e := by
      rw [hG', ArithmeticGaussianGeometry.rationalImage, hToFEqSupportMonomial, SubmoduleSystem.Sub.hIdentity, ← BinaryForms.matrixIdentity_16, hprodImpl, BinaryForms.matrixEqOne_3, SubmoduleSystem.Sub.matrixEqS]
    have hJImpl : ArithmeticGaussianGeometry.rationalImage (BinaryForms.trunc ℤ n e) G' ≤ hTermAevalIdentity := by
      have hDetEqBy : G' ≤ SubmoduleSystem.Sub.comap (BinaryForms.symPowMatrix (zMod_9 u) e) (𝔟.b e) := by
        rw [← SubmoduleSystem.Sub.comapSubmoduleIff, hback]
      rw [ArithmeticGaussianGeometry.rationalImage, PadicValIntPureTheory.truncIdentity_2]
      exact le_trans (SubmoduleSystem.Sub.monoIdentity _ hDetEqBy) (le_iSup (fun e' =>
        SubmoduleSystem.Sub.map (BinaryForms.trunc ℚ n e') (SubmoduleSystem.Sub.comap (BinaryForms.symPowMatrix (zMod_9 u) e') (𝔟.b e'))) e)
    have logHeightLeFinrank : PadicValIntPureTheory.ev (s - u) e * F' = PadicValIntPureTheory.ev s e := by
      rw [hF']
      erw [BinaryForms.matrixIdentity_38]
      congr 1
      simp
    have h2 : SubmoduleSystem.Sub.map (PadicValIntPureTheory.ev s e) (A.realize P (𝔟.b e)) ≤ SubmoduleSystem.Sub.map (PadicValIntPureTheory.ev (s - u) e) (A.realize P G') := by
      rw [← logHeightLeFinrank, ← SubmoduleSystem.Sub.hIdentity]
      exact SubmoduleSystem.Sub.monoIdentity _ (A.map_realize_le P F' (𝔟.b e))
    have h3 := PadicValIntPureTheory.grpOverBound P hFinitePlaceIdentity_6 hJImpl
    set submoduleSystemSub_37 := SubmoduleSystem.Sub.map (PadicValIntPureTheory.ev s e) (A.realize P (𝔟.b e)) with hDifferentiableOnIdentity
    have hMatrixIdentity_54 : submoduleSystemSub_37 ∈ T.C Unit := T.map_mem_C _ _ (A.isPure_and_localRank_eq_rank P (𝔟.b e)).1.1
    have t1 : T.rel I N ≤ T.rel I (submoduleSystemSub_37 ⊔ T.scale ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) +
        T.rel (submoduleSystemSub_37 ⊔ T.scale ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N :=
      MeasuredSubmoduleSystem.relBound_2 _ _ _ _
    have hPadicValIntEqBy : T.scale ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I ≤ N := by
      refine le_trans ?_ hTraceIdentity
      have e1 : ((padicValInt P (s - u) : ℕ) : ℝ) * (2 * R : ℝ) = (n : ℝ) * (padicValInt P (s - u) : ℝ) := by
        simp [hn]; ring
      rw [hAlgebraMapEqAeval, e1]
      exact (T.monotoneInProof _ hpure.1.1 T.hSSIdentityMem).2 hIntegrableOnEqBy
    have t2 : T.rel (submoduleSystemSub_37 ⊔ T.scale ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N ≤ T.rel ratFuncSubmodule_2 N := by
      calc _ ≤ T.rel submoduleSystemSub_37 N + T.rel (T.scale ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N := by
            simpa using RelAddEdistTheory.relBound_9 _ submoduleSystemSub_37 N _ N
        _ = T.rel submoduleSystemSub_37 N := by rw [T.rel_eq_zero_of_le hPadicValIntEqBy, add_zero]
        _ ≤ T.rel (ratFuncSubmodule_2 ⊔ Y) N := RelAddEdistTheory.relBound_3 _ (h2.trans h3) N
        _ ≤ T.rel ratFuncSubmodule_2 N + T.rel Y N := by simpa using RelAddEdistTheory.relBound_9 _ ratFuncSubmodule_2 N Y N
        _ = T.rel ratFuncSubmodule_2 N := by rw [T.rel_eq_zero_of_le hTraceIdentity, add_zero]
    have t3Impl := PadicValIntPureTheory.relBound_18 (T := T) hpure.1.1 hMatrixIdentity_54 (by positivity : (0 : ℝ) ≤ 2 * R)
      (padicValInt P (s - u))
    calc T.rel I N ≤ _ := t1
      _ ≤ _ := add_le_add t3Impl t2
      _ = _ := rfl
  have hENNRealIdentity_5 : 0 ≤ 𝔟.rank := by rw [← hrk]; exact ENNReal.toReal_nonneg
  set w : ℝ := (padicValInt P (s - u) : ℝ) with hw
  have hPosIffNeZeroIdentity : 0 < w := by rw [hw]; exact_mod_cast hw1
  set supportMonomial_40 := FiniteMassSubmoduleSystem.rank (hTermAevalIdentity ⊓ BinaryForms.piSubspace fun j : Fin n => U j) with supportMonomial_41
  have hSupportGtLog_2 : T.rel ratFuncSubmodule_2 N ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add h6Impl)
  have hAlgebraMapIdentity_10 : (T.rel ratFuncSubmodule_2 N).toReal ≤ w * (2 * R * 𝔟.rank - supportMonomial_40) := by
    have e2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h6Impl
    rw [ENNReal.toReal_add hSupportGtLog_2 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at e2
    have hn' : (n : ℝ) = 2 * R := by rw [hn]; push_cast; ring
    rw [hMulIdentityIdentity_2, hn'] at e2
    have h1 := le_max_left (w * supportMonomial_40) 0
    have h2 : max (w * (2 * R * 𝔟.rank)) 0 = w * (2 * R * 𝔟.rank) := max_eq_left (by positivity)
    rw [h2] at e2
    nlinarith
  have htermImpl : ∀ e : ℕ, ((T.rel I N).toReal - w * (2 * R * 𝔟.rank - supportMonomial_40)) / w ≤
      (T.rel I ((A.realize P (𝔟.b e)).map (PadicValIntPureTheory.ev s e) ⊔ T.scale (2 * R) I)).toReal := by
    intro e
    have hte : T.rel I ((A.realize P (𝔟.b e)).map (PadicValIntPureTheory.ev s e) ⊔ T.scale (2 * R) I) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (RelAddEdistTheory.relBound _ _ le_sup_right)
      have h' := PadicValIntPureTheory.relEqENNReal_5 (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I)
        (by positivity : (0 : ℝ) ≤ 2 * R)
      rw [bot_sup_eq, T.rel_eq_zero_of_le bot_le, add_zero] at h'
      rw [h']
      exact ENNReal.ofReal_ne_top
    have hm : (padicValInt P (s - u) : ENNReal) *
        T.rel I ((A.realize P (𝔟.b e)).map (PadicValIntPureTheory.ev s e) ⊔ T.scale (2 * R) I) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hte
    have hk := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hm, hSupportGtLog_2⟩) (key e)
    rw [ENNReal.toReal_add hm hSupportGtLog_2, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hk
    rw [div_le_iff₀ hPosIffNeZeroIdentity, mul_comm]
    linarith
  have hτ : ((T.rel I N).toReal - w * (2 * R * 𝔟.rank - supportMonomial_40)) / w ≤ relGrpOver_3 P 𝔟 s (2 * R) :=
    le_ciInf htermImpl
  have hτ' : (T.rel I N).toReal ≤ w * (2 * R * 𝔟.rank - supportMonomial_40) + w * relGrpOver_3 P 𝔟 s (2 * R) := by
    rw [div_le_iff₀ hPosIffNeZeroIdentity] at hτ
    linarith [mul_comm (relGrpOver_3 P 𝔟 s (2 * R)) w]
  have hb : ((R : ℝ) - z.firstMoment) * (quantitativeInProof_4 : ℝ) * T.localRank I - (T.rel I N).toReal ≤
      T.limUnderAtTop_2 I ((A.pl P).isUnitIffEval (quantitativeInProof_4 • z)).pt.1 := PadicValIntPureTheory.relBound_21 (A.pl P) hpure.1 z quantitativeInProof_4 (R : ℝ)
  rw [hqr, hrk] at hb
  have hcon : 𝔟.matrixLimUnder (zMod_9 u) z R = supportMonomial_40 - R * 𝔟.rank := rfl
  show w * (𝔟.matrixLimUnder (zMod_9 u) z R - z.firstMoment * 𝔟.rank - relGrpOver_3 P 𝔟 s (2 * R)) ≤
    T.limUnderAtTop_2 I ((A.pl P).isUnitIffEval (quantitativeInProof_4 • z)).pt.1
  rw [hcon]
  calc w * (supportMonomial_40 - R * 𝔟.rank - z.firstMoment * 𝔟.rank - relGrpOver_3 P 𝔟 s (2 * R))
      = ((R : ℝ) - z.firstMoment) * w * 𝔟.rank -
          (w * (2 * R * 𝔟.rank - supportMonomial_40) + w * relGrpOver_3 P 𝔟 s (2 * R)) := by ring
    _ ≤ ((R : ℝ) - z.firstMoment) * w * 𝔟.rank - (T.rel I N).toReal := by linarith
    _ ≤ _ := hb

theorem integrableGtStep_8 (c : SaturatedFiltration A.M) (s : ℤ) (E : ℝ) :
    MeasureTheory.Integrable fun a => relGrpOver_3 P (c.step a) s E := by
  have h := BinaryForms.AntiSumRangeSuccTheory.integrableGtStep_4 c (fun 𝔟 => relGrpOver_3 P 𝔟 s E) (constEqZero_2 P s E)
    (constEqZero_3 P s E)
  simpa using h

theorem toFLeAlgebraMap (c : SaturatedFiltration A.M) {s u : ℤ} (hsuImpl : s ≠ u) (hP : ((P : ℕ) : ℤ) ∣ s - u)
    {z : A.M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) :
    c.matrixLimUnder (zMod_9 u) z R - z.firstMoment * (c.fiber ((s : ℚ), 1)).firstMoment - ∫ a, relGrpOver_3 P (c.step a) s (2 * R) ≤
      (A.pl P).b (c.fiber ((s : ℚ), 1)) ((A.pl P).isUnitIffEval z) := by
  classical
  set p : ℚ × ℚ := ((s : ℚ), 1) with hSpanIdentity
  have hp : p ≠ 0 := by simp [hSpanIdentity, Prod.ext_iff]
  have hFinitePlaceIdentity_6 : s - u ≠ 0 := sub_ne_zero.2 hsuImpl
  have hw1 : 1 ≤ padicValInt P (s - u) := by
    have hd : (P : ℕ) ∣ (s - u).natAbs := Int.natCast_dvd.1 hP
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 hFinitePlaceIdentity_6) hd
  set quantitativeInProof_4 : ℝ≥0 := (padicValInt P (s - u) : ℝ≥0) with hqnImpl
  set w : ℝ := (padicValInt P (s - u) : ℝ) with hw
  have hPosIffNeZeroIdentity : 0 < w := by rw [hw]; exact_mod_cast hw1
  have hqr : ((quantitativeInProof_4 : ℝ≥0) : ℝ) = w := by simp [hqnImpl, hw]
  have hm : totalRank (A.M.Sub Unit) = 1 := ArithmeticProofFramework.ResidueGeometry.subEqOne A
  set y := c.fiber p with hy
  have hstepImpl : ∀ a, y.step a = (c.step a).fiber p := fun a => IsL2Filtration.stepEqApp _ a
  have hRangeEqBy_5 : (Set.range y.step).Finite := by
    have hsub : Set.range y.step ⊆ (fun 𝔟 : SaturatedFamily A.M => 𝔟.fiber p) '' Set.range c.step := by
      rintro _ ⟨a, rfl⟩
      exact ⟨c.step a, ⟨a, rfl⟩, (hstepImpl a).symm⟩
    exact (c.fin.image _).subset hsub
  set n0 := (A.pl P).isUnitIffEval (quantitativeInProof_4 • z) with hn0Impl
  have hIntegralIdentityIdentity_3 : (A.pl P).integralIdentity n0 = 0 := ((A.pl P).integralIdentityIdentity (quantitativeInProof_4 • z) 0).2.1
  have hg : (zMod_9 u).det ≠ 0 := by simp [zMod_9, Matrix.det_fin_two]
  set f : SaturatedFamily A.M → ℝ := fun 𝔟 =>
    𝔟.matrixLimUnder (zMod_9 u) z R - z.firstMoment * 𝔟.rank - relGrpOver_3 P 𝔟 s (2 * R) with hf
  have hI1 : MeasureTheory.Integrable fun a =>
      (c.step a).matrixLimUnder (zMod_9 u) z R - if a < 0 then z.firstMoment else 0 :=
    BinaryForms.AntiSumRangeSuccTheory.integrableGtStep_4 c (fun 𝔟 => 𝔟.matrixLimUnder (zMod_9 u) z R)
      (by simp only [BinaryForms.AntiSumRangeSuccTheory.constEqMatrix hg hz, L2Filtration.botEqZero, matrixEqZero_2])
      (by simp only [BinaryForms.AntiSumRangeSuccTheory.constEqMatrix hg hz, L2Filtration.topIdentity_3])
  have hI2 := L2Filtration.integrableGtStep_5 y
  have powIdentity_9 := integrableGtStep_8 P c s (2 * R)
  have hfeq : (fun a => f (c.step a)) = fun a =>
      ((c.step a).matrixLimUnder (zMod_9 u) z R - if a < 0 then z.firstMoment else 0) -
        z.firstMoment * (RealValuedLattice.val (y.step a) - if a < 0 then totalRank (A.M.Sub Unit) else 0) -
          relGrpOver_3 P (c.step a) s (2 * R) := by
    funext a
    rw [hstepImpl a, FiniteMassSubmoduleSystem.subCardEq, SaturatedFamily.tendstoNhdsUniqueEq _ hp, hm]
    simp only [hf]
    split_ifs <;> ring
  have hJImpl : MeasureTheory.Integrable fun a =>
      ((c.step a).matrixLimUnder (zMod_9 u) z R - if a < 0 then z.firstMoment else 0) -
        z.firstMoment * (RealValuedLattice.val (y.step a) - if a < 0 then totalRank (A.M.Sub Unit) else 0) :=
    hI1.sub (hI2.const_mul _)
  have hStepIdentity_4 : ∫ a, f (c.step a) =
      c.matrixLimUnder (zMod_9 u) z R - z.firstMoment * y.firstMoment - ∫ a, relGrpOver_3 P (c.step a) s (2 * R) := by
    rw [hfeq, MeasureTheory.integral_sub hJImpl powIdentity_9,
      MeasureTheory.integral_sub hI1 (hI2.const_mul _), MeasureTheory.integral_const_mul,
      ← L2Filtration.stepIdentity_7]
    rfl
  have hfint : MeasureTheory.Integrable fun a => f (c.step a) := by
    rw [hfeq]
    exact hJImpl.sub powIdentity_9
  have hgint : MeasureTheory.Integrable fun a => A.grpOverPrimes P ((c.step a).fiber p) n0 := by
    have h' := BinaryForms.AntiSumRangeSuccTheory.integrableGtStep_4 c (fun 𝔟 => A.grpOverPrimes P (𝔟.fiber p) n0)
      (by simp only [SaturatedFamily.constEqS]; exact ArithmeticGaussianGeometry.subEqZero_5 P n0)
      (by simp only [SaturatedFamily.constEqS]; exact ArithmeticGaussianGeometry.subEqZero_4 P hIntegralIdentityIdentity_3)
    simp only [ite_self, sub_zero] at h'
    exact h'
  have hptImpl : ∀ a, w * f (c.step a) ≤ A.grpOverPrimes P ((c.step a).fiber p) n0 :=
    fun a => padicValIntBound_3 P (c.deg a) hsuImpl hP hz
  have hmono : ∫ a, w * f (c.step a) ≤ ∫ a, A.grpOverPrimes P ((c.step a).fiber p) n0 :=
    MeasureTheory.integral_mono (hfint.const_mul w) hgint hptImpl
  rw [MeasureTheory.integral_const_mul, hStepIdentity_4] at hmono
  have hby : (A.pl P).b y n0 = ∫ a, A.grpOverPrimes P ((c.step a).fiber p) n0 := by
    rw [ArithmeticGaussianGeometry.stepIdentity_5 P hRangeEqBy_5 hIntegralIdentityIdentity_3]
    simp_rw [hstepImpl]
  rw [← hby] at hmono
  have hHpure : ∀ n, (A.pl P).b y n = (A.pl P).b y.shiftByNegFirstMoment n := fun n => by
    have h' := (A.pl P).natAbsEqMul 1 (-y.firstMoment) y n
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'.symm
  have hnuImpl : ∀ (x : A.M.F) (t : ℝ≥0), (A.pl P).isUnitIffEval (t • x) = (A.pl P).isUnitIffEval (t • x.shiftByNegFirstMoment) := by
    intro x t
    show (A.pl P).realizeFiltration (t • x).shiftByNegFirstMoment = (A.pl P).realizeFiltration (t • x.shiftByNegFirstMoment).shiftByNegFirstMoment
    rw [L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, L2Filtration.midEq hm]
  have hy0 : y.shiftByNegFirstMoment.firstMoment = 0 := L2Filtration.valueEqZero_13 hm y
  have hx0 : (quantitativeInProof_4 • z.shiftByNegFirstMoment).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, L2Filtration.valueEqZero_13 hm, mul_zero]
  have hq1Impl : (1 : ℝ≥0) ≤ quantitativeInProof_4 := by rw [hqnImpl]; exact_mod_cast hw1
  have hInvLtOneOfOneLtIdentity : quantitativeInProof_4⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1Impl
  have hscImpl := mulBoundInProof_49 (A.pl P) hy0 hx0 hInvLtOneOfOneLtIdentity
  have hq0Impl : quantitativeInProof_4 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hq1Impl)
  have hqqImpl : quantitativeInProof_4⁻¹ • quantitativeInProof_4 • z.shiftByNegFirstMoment = z.shiftByNegFirstMoment := by rw [smul_smul, inv_mul_cancel₀ hq0Impl, one_smul]
  rw [hqqImpl] at hscImpl
  have e1 : (A.pl P).b y n0 = (A.pl P).b y.shiftByNegFirstMoment ((A.pl P).isUnitIffEval (quantitativeInProof_4 • z.shiftByNegFirstMoment)) := by
    rw [hHpure, hn0Impl, hnuImpl]
  have e2 : (A.pl P).b y ((A.pl P).isUnitIffEval z) = (A.pl P).b y.shiftByNegFirstMoment ((A.pl P).isUnitIffEval z.shiftByNegFirstMoment) := by
    rw [hHpure]
    have h' := hnuImpl z 1
    rw [one_smul, one_smul] at h'
    rw [h']
  rw [e2]
  have hNNRealIdentity_8 : ((quantitativeInProof_4⁻¹ : ℝ≥0) : ℝ) = 1 / w := by rw [NNReal.coe_inv, hqr, one_div]
  rw [hNNRealIdentity_8, ← e1] at hscImpl
  calc _ = 1 / w * (w * (c.matrixLimUnder (zMod_9 u) z R - z.firstMoment * y.firstMoment -
          ∫ a, relGrpOver_3 P (c.step a) s (2 * R))) := by field_simp
    _ ≤ 1 / w * (A.pl P).b y n0 := by gcongr
    _ ≤ _ := hscImpl

end ZeroFreeHalfPlane
