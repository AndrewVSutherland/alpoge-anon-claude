import P.NumberFieldHouses.IntegralPointsAllDegrees.MvPolynomialDvdAeval
import P.NumberFieldHouses.IntegralPointsAllDegrees.Arithmetic
import P.NumberFieldHouses.IdealNormBounds.EvalIdentity
import P.NumberFieldHouses.IntegralPointsAllDegrees.FinrankFinrankPos2
import P.NumberFieldHouses.IntegralPointsAllDegrees.LamNonneg

noncomputable section
namespace Arithmetic.IntegralPoints.AllDegrees
open NumberField Polynomial Arithmetic.IntegralPoints.ModelInProof Arithmetic.IntegralPoints.AllDegrees.ModelInProof
open modularFormCard (varLocalHeight)
open AllDegreesForm (cfInProof_2)

theorem addLeExp_6 {F : Type} [Field F] [NumberField F] {j : ℕ}
    (hj : j ≤ Module.finrank ℚ F) : 2 * ((j : ℝ) + 1) ≤ Real.exp (2 * cfInProof_2 F) := by
  have hd1Impl : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hjR : (j : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast hj
  have differentiableOnEqExp := Real.log_nonneg hd1Impl
  have hr := AllDegreesForm.valueNonneg_11 F
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2Impl : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  calc 2 * ((j : ℝ) + 1) ≤ 4 * Module.finrank ℚ F := by linarith
    _ ≤ Real.exp 2 * Real.exp (Real.log (Module.finrank ℚ F)) := by
        rw [Real.exp_log (by linarith)]
        exact mul_le_mul_of_nonneg_right he2Impl (by linarith)
    _ = Real.exp (2 + Real.log (Module.finrank ℚ F)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 * cfInProof_2 F) := by
        refine Real.exp_le_exp.2 ?_
        unfold cfInProof_2
        linarith

theorem residueFieldHC : ModelInProof := by
  intro a N l F _ _ G s t hD hirr hat
  classical
  have hdegImpl := hD.shape.deg
  have hN2 := hD.N2
  have ha1Impl := hD.a1
  have hN1 : 1 ≤ N := by omega
  have hD1 : DataImpl a N 0 (mvPolynomialDvdAeval (l : F) G) := dataInProof_7 hD
  have powIdentity_75 : D.aevalIdentity_25 (mvPolynomialDvdAeval (l : F) G) t (s + l * t) = 0 := by rw [aevalIdentityIdentity_84]; exact hat
  have hirr1 := irreducibleMapRingHom (algebraMap F (AlgebraicClosure F)) hirr (l : F)
  obtain ⟨j, hjd, -, hw⟩ := Arithmetic.D.NumberFieldFinrankCondition_57.logBound_8 t (1 : F[X]) one_ne_zero
  have hFinrankIdentity_13 : j ≤ Module.finrank ℚ F := by simpa using hjd
  obtain ⟨m, y, hm0, hlm, hy⟩ := AllDegreesForm.finrankFinrankPos_9 F ((_ : ℕ) × ℕ)
    (G.support.sigma fun i => (G.coeff i).support) (fun p => (G.coeff p.1).coeff p.2)
  have hsum : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support), AbcStatement.ht ((G.coeff p.1).coeff p.2) =
      matrixInProof_188 G := by
    rw [Finset.sum_sigma]
    rfl
  rw [hsum] at hlm hy
  have hfe := AllDegreesForm.oneBound_11 (F := F)
  have hArithmeticEqSumNonneg : ∀ f : F[X], 0 ≤ Arithmetic.D.hU f := fun f => Finset.sum_nonneg fun _ _ => Arithmetic.D.PairFilterLogUpdateCommData.abcStatementNonneg_3 _
  have hToNNRealEqCoeToNNReal_4 : 0 ≤ matrixInProof_188 G := Finset.sum_nonneg fun i _ => hArithmeticEqSumNonneg _
  set constantZeroImpl : ℝ := matrixInProof_188 G + 2 * cfInProof_2 F with constantZeroInProof_9
  have hB0 : 0 ≤ constantZeroImpl := by rw [constantZeroInProof_9]; linarith
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  set S := (algebraMap (𝓞 F) F).range with hS
  set c : F := (m : F) with hCEqAdd
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
  have hc : c ≠ 0 := fun h => hm0 (hinj (by rw [map_zero]; exact h))
  have hmSImpl : c ∈ S := ⟨m, rfl⟩
  have hContDiffOnIdentity : house c ≤ Real.exp constantZeroImpl := (Arithmetic.D.NumberFieldDenMvPolynomialCofData.houseLeExp m).trans (Real.exp_le_exp.2 hlm)
  have hCoeffMemSubring : ∀ i k, c * (G.coeff i).coeff k ∈ S ∧ house (c * (G.coeff i).coeff k) ≤ Real.exp constantZeroImpl := by
    intro i k
    by_cases hmem : (⟨i, k⟩ : (_ : ℕ) × ℕ) ∈ G.support.sigma fun i => (G.coeff i).support
    · obtain ⟨hy1, hy2⟩ := hy _ hmem
      have hCoeffIdentity_8 : (y ⟨i, k⟩ : F) = c * (G.coeff i).coeff k := hy1
      rw [← hCoeffIdentity_8]
      exact ⟨⟨y _, rfl⟩, (Arithmetic.D.NumberFieldDenMvPolynomialCofData.houseLeExp _).trans (Real.exp_le_exp.2 hy2)⟩
    · have hz : (G.coeff i).coeff k = 0 := by
        simp only [Finset.mem_sigma, Polynomial.mem_support_iff, not_and_or, not_not] at hmem
        rcases hmem with h | h
        · rw [h, coeff_zero]
        · exact h
      rw [hz, mul_zero, h0]
      exact ⟨S.zero_mem, (Real.exp_pos _).le⟩
  have hNatDegreeEqNatDegreeCMulLe : (C (C c) * G).natDegree ≤ N := (natDegree_C_mul_le _ _).trans hdegImpl.le
  have hCoeffMembership_3 : ∀ i k, c * ((mvPolynomialDvdAeval (l : F) G).coeff i).coeff k ∈ S ∧
      house (c * ((mvPolynomialDvdAeval (l : F) G).coeff i).coeff k) ≤ (N + 1) * ((2 * (l + 1)) ^ N * Real.exp constantZeroImpl) := by
    intro i k
    have h := coeffLePow_3 (l := l) S hNatDegreeEqNatDegreeCMulLe (Real.exp_pos constantZeroImpl).le
      (fun i k => by rw [coeff_C_mul, coeff_C_mul]; exact (hCoeffMemSubring i k).1)
      (fun i k => by rw [coeff_C_mul, coeff_C_mul]; exact (hCoeffMemSubring i k).2) i k
    rwa [mulIdentity_251, polynomialIdentity_15, coeff_C_mul, coeff_C_mul] at h
  set submonoidInProof := mvPolynomialDvdAeval (l : F) G with hG1Impl
  have hMinpolyIdentity_2 := hD1.shape.deg
  have hShapeIdentity_4 := hD1.shape.monic
  set r : F := -(j : F) with hr
  set SubringMvPolynomialCondition : F[X][X] := (submonoidInProof.map (shift r)).scaleRoots (C c) with hGf
  have hDf : DataImpl a N 0 SubringMvPolynomialCondition := dataScaleRoots (dataShift hD1 r) hc
  have hcoefImpl : ∀ i k, (SubringMvPolynomialCondition.coeff i).coeff k = (taylor r (submonoidInProof.coeff i)).coeff k * c ^ (N - i) := by
    intro i k
    rw [hGf, coeff_scaleRoots, coeff_map, natDegree_map_eq_of_injective (injectiveShift r), hMinpolyIdentity_2, ← C_pow,
      coeff_mul_C, shiftEqMonomial]
  have hfac : ∀ i k, i < N → (SubringMvPolynomialCondition.coeff i).coeff k = (taylor r (C c * submonoidInProof.coeff i)).coeff k * c ^ (N - i - 1) := by
    intro i k hi
    have hp : c ^ (N - i) = c * c ^ (N - i - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hcoefImpl, taylor_mul, taylor_C, coeff_C_mul, hp]
    ring
  have hrS : r ∈ S := S.neg_mem (natCast_mem S j)
  have hint' : ∀ i k, (SubringMvPolynomialCondition.coeff i).coeff k ∈ S := by
    intro i k
    rcases lt_trichotomy i N with hi | hi | hi
    · rw [hfac i k hi]
      refine S.mul_mem (taylorMemS S hrS (fun n => ?_) k) (S.pow_mem hmSImpl _)
      rw [coeff_C_mul]
      exact (hCoeffMembership_3 i n).1
    · have h1 : submonoidInProof.coeff i = 1 := by rw [hi, ← hMinpolyIdentity_2]; exact hShapeIdentity_4.coeff_natDegree
      rw [hcoefImpl, h1, taylor_one, hi, Nat.sub_self, pow_zero, mul_one, coeff_C]
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · rw [hcoefImpl, coeff_eq_zero_of_natDegree_lt (p := submonoidInProof) (n := i) (by omega), map_zero, coeff_zero, zero_mul]
      exact S.zero_mem
  set B1Impl : ℝ := (N + 1) * ((2 * (l + 1)) ^ N * Real.exp constantZeroImpl) with hB1
  have hTaylorOne_2 : 0 ≤ B1Impl := by positivity
  have logMax_18 : ∀ i k, i < N → house ((SubringMvPolynomialCondition.coeff i).coeff k) ≤
      ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * B1Impl) * Real.exp constantZeroImpl ^ (N - 1) := by
    intro i k hi
    rw [hfac i k hi]
    refine (house_mul_le _ _).trans (mul_le_mul ?_ ?_ (house_nonneg _) (by positivity))
    · refine houseLePow_4 ?_ hTaylorOne_2 (fun n => ?_) j k
      · exact (natDegree_C_mul_le _ _).trans ((hD1.shape.wt i).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      · rw [coeff_C_mul]
        exact (hCoeffMembership_3 i n).2
    · refine (house_pow _ _).le.trans ((pow_le_pow_left₀ (house_nonneg _) hContDiffOnIdentity _).trans ?_)
      exact pow_le_pow_right₀ (Real.one_le_exp hB0) (by omega)
  set X : ℝ := matrixInProof_188 G + Real.log (l + 1) + cfInProof_2 F with hX
  have logInProof_152 : 0 ≤ Real.log ((l : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  have hbase : algebraMapIdentity a N 1 = 30 * a * N ^ 2 * 1 := by unfold algebraMapIdentity; push_cast; ring
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha1Impl
  have realInProof_33 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hPR : (0 : ℝ) ≤ a * N := by positivity
  have wittVector_115 : (N : ℝ) ≤ a * N := by nlinarith
  have hPowEqBy_20 : 9 * ((a : ℝ) * N) ≤ algebraMapIdentity a N 1 ^ 3 := by
    have hb1 : 9 * ((a : ℝ) * N) ≤ algebraMapIdentity a N 1 := by rw [hbase]; nlinarith
    have hTaylorOne : (1 : ℝ) ≤ algebraMapIdentity a N 1 := by linarith
    exact hb1.trans (le_self_pow₀ hTaylorOne (by norm_num))
  set E : ℝ := a * N + a * N * (2 * cfInProof_2 F) + N + N * (1 + Real.log (l + 1)) + N * constantZeroImpl with hE
  have hEX : E ≤ 9 * ((a : ℝ) * N) * X := by
    have hfX : cfInProof_2 F ≤ X := by rw [hX]; linarith
    have hSumNeZero : Real.log ((l : ℝ) + 1) ≤ X := by rw [hX]; linarith
    have modInProof : matrixInProof_188 G ≤ X := by rw [hX]; linarith
    have k1Impl : (a : ℝ) * N * 1 ≤ a * N * X := mul_le_mul_of_nonneg_left hX1 hPR
    have k2Impl : (a : ℝ) * N * cfInProof_2 F ≤ a * N * X := mul_le_mul_of_nonneg_left hfX hPR
    have k3 : (N : ℝ) * X ≤ a * N * X := mul_le_mul_of_nonneg_right wittVector_115 (by linarith)
    have k4 : (N : ℝ) * 1 ≤ N * X := mul_le_mul_of_nonneg_left hX1 (by linarith)
    have k5 : (N : ℝ) * Real.log (l + 1) ≤ N * X := mul_le_mul_of_nonneg_left hSumNeZero (by linarith)
    have k6 : (N : ℝ) * matrixInProof_188 G ≤ N * X := mul_le_mul_of_nonneg_left modInProof (by linarith)
    have frameInProof_6 : (N : ℝ) * cfInProof_2 F ≤ N * X := mul_le_mul_of_nonneg_left hfX (by linarith)
    rw [hE, constantZeroInProof_9]
    nlinarith
  have hprodImpl : ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * B1Impl) * Real.exp constantZeroImpl ^ (N - 1) ≤
      Real.exp (algebraMapIdentity a N 1 ^ 3 * X) := by
    have e1 : ((a * N : ℕ) : ℝ) + 1 ≤ Real.exp (a * N) := by
      have := Real.add_one_le_exp ((a * N : ℕ) : ℝ)
      push_cast at this ⊢
      exact this
    have e2 : (2 * ((j : ℝ) + 1)) ^ (a * N) ≤ Real.exp (a * N * (2 * cfInProof_2 F)) := by
      have h := pow_le_pow_left₀ (by positivity) (addLeExp_6 hFinrankIdentity_13) (a * N)
      rw [← Real.exp_nat_mul] at h
      push_cast at h
      exact h
    have e3Impl : (N : ℝ) + 1 ≤ Real.exp N := Real.add_one_le_exp _
    have e4 : (2 * ((l : ℝ) + 1)) ^ N ≤ Real.exp (N * (1 + Real.log (l + 1))) := by
      have h2 : 2 * ((l : ℝ) + 1) ≤ Real.exp (1 + Real.log (l + 1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact mul_le_mul_of_nonneg_right he1 (by positivity)
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) h2 N
    have e5 : Real.exp constantZeroImpl * Real.exp constantZeroImpl ^ (N - 1) = Real.exp (N * constantZeroImpl) := by
      rw [← pow_succ', Nat.sub_add_cancel hN1, Real.exp_nat_mul]
    calc ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * B1Impl) * Real.exp constantZeroImpl ^ (N - 1)
        = (((a * N : ℕ) : ℝ) + 1) * (2 * ((j : ℝ) + 1)) ^ (a * N) * ((N : ℝ) + 1) * (2 * ((l : ℝ) + 1)) ^ N *
            (Real.exp constantZeroImpl * Real.exp constantZeroImpl ^ (N - 1)) := by
          rw [hB1]
          ring
      _ ≤ Real.exp (a * N) * Real.exp (a * N * (2 * cfInProof_2 F)) * Real.exp N *
            Real.exp (N * (1 + Real.log (l + 1))) * Real.exp (N * constantZeroImpl) := by
          rw [e5]
          gcongr
      _ = Real.exp E := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (algebraMapIdentity a N 1 ^ 3 * X) := by
          refine Real.exp_le_exp.2 (hEX.trans ?_)
          exact mul_le_mul_of_nonneg_right hPowEqBy_20 (by linarith)
  have hPowEqBy_669 : 0 ≤ algebraMapIdentity a N 1 ^ 3 * X := by
    have : (0 : ℝ) ≤ algebraMapIdentity a N 1 := by rw [hbase]; positivity
    exact mul_nonneg (pow_nonneg this 3) (by linarith)
  have hfinalImpl : ∀ i k, house ((SubringMvPolynomialCondition.coeff i).coeff k) ≤ Real.exp (algebraMapIdentity a N 1 ^ 3 * X) := by
    intro i k
    rcases lt_or_ge i N with hi | hi
    · exact (logMax_18 i k hi).trans hprodImpl
    · have h1 : house ((SubringMvPolynomialCondition.coeff i).coeff k) ≤ 1 := by
        rw [hcoefImpl]
        rcases eq_or_lt_of_le hi with hi | hi
        · have h1 : submonoidInProof.coeff i = 1 := by rw [← hi, ← hMinpolyIdentity_2]; exact hShapeIdentity_4.coeff_natDegree
          rw [h1, taylor_one, ← hi, Nat.sub_self, pow_zero, mul_one, coeff_C]
          split_ifs
          · rw [← Nat.cast_one (R := F), Arithmetic.D.houseEqN, Nat.cast_one]
          · rw [h0]
            norm_num
        · rw [coeff_eq_zero_of_natDegree_lt (p := submonoidInProof) (n := i) (by omega), map_zero, coeff_zero, zero_mul, h0]
          norm_num
      exact h1.trans (Real.one_le_exp hPowEqBy_669)
  have hlift : SubringMvPolynomialCondition ∈ lifts (mapRingHom (algebraMap (𝓞 F) F)) := by
    refine (lifts_iff_coeff_lifts SubringMvPolynomialCondition).2 fun i => ?_
    obtain ⟨q, hq⟩ := (mem_lifts (SubringMvPolynomialCondition.coeff i)).1 ((lifts_iff_coeff_lifts _).2 fun k => RingHom.mem_range.1 (hint' i k))
    exact ⟨q, hq⟩
  obtain ⟨matrixSubmoduleZMod, hLe_48⟩ := (mem_lifts SubringMvPolynomialCondition).1 hlift
  have hupImpl : up matrixSubmoduleZMod = SubringMvPolynomialCondition := hLe_48
  have hinj2 : Function.Injective (mapRingHom (algebraMap (𝓞 F) F)) := map_injective _ hinj
  have hshapeImpl : DepTauCardDepData a N matrixSubmoduleZMod := by
    have hs := hDf.shape
    rw [← hLe_48] at hs
    refine ⟨monic_of_injective hinj2 hs.monic, ?_, fun i => ?_⟩
    · rw [← natDegree_map_eq_of_injective hinj2 matrixSubmoduleZMod]
      exact hs.deg
    · have h := hs.wt i
      rw [coeff_map, coe_mapRingHom, natDegree_map_eq_of_injective hinj] at h
      exact h
  set ι := algebraMap F (AlgebraicClosure F) with hι
  have hcomm : (mapRingHom ι).comp (shift r) = (shift (ι r)).comp (mapRingHom ι) := by
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, coe_mapRingHom, shiftEqMonomial, map_taylor]
  have hmapImpl : SubringMvPolynomialCondition.map (mapRingHom ι) = ((submonoidInProof.map (mapRingHom ι)).map (shift (ι r))).scaleRoots (C (ι c)) := by
    have hlc : (mapRingHom ι) (submonoidInProof.map (shift r)).leadingCoeff ≠ 0 := by
      rw [(hShapeIdentity_4.map (shift r)).leadingCoeff, map_one]
      exact one_ne_zero
    rw [hGf, map_scaleRoots _ _ _ hlc, Polynomial.map_map, hcomm, ← Polynomial.map_map, coe_mapRingHom, map_C]
  have hirr' : Irreducible (SubringMvPolynomialCondition.map (mapRingHom ι)) := by
    rw [hmapImpl]
    exact irreducibleScaleRoots (irreducibleShift hirr1 _)
      (Polynomial.isUnit_C.2 (Ne.isUnit ((map_ne_zero ι).2 hc)))
  have hptImpl : D.aevalIdentity_25 SubringMvPolynomialCondition (t + j) (c * (s + l * t)) = 0 := by
    have bijOnInProof_6 : shift r (C (s + l * t)) = C (s + l * t) := taylor_C r _
    have hatImpl : (submonoidInProof.eval (C (s + l * t))).eval t = 0 := powIdentity_75
    show (SubringMvPolynomialCondition.eval (C (c * (s + l * t)))).eval (t + j) = 0
    rw [hGf, C_mul, scaleRoots_eval_mul, eval_map, ← bijOnInProof_6, eval₂_at_apply, eval_mul, shiftEqMonomial, taylor_eval, hr,
      add_neg_cancel_right, hatImpl, mul_zero]
  refine ⟨matrixSubmoduleZMod, j, c * (s + l * t), hshapeImpl, hupImpl ▸ hDf, hupImpl ▸ hirr', fun i k => ?_, hupImpl ▸ hptImpl, hFinrankIdentity_13, fun φ => ?_⟩
  · have hvImpl : (((matrixSubmoduleZMod.coeff i).coeff k : 𝓞 F) : F) = (SubringMvPolynomialCondition.coeff i).coeff k := by
      rw [← hupImpl]
      simp only [up, coeff_map, coe_mapRingHom]
    refine Arithmetic.D.NumberFieldDenMvPolynomialCofData.logBound_21 _ hPowEqBy_669 ?_
    rw [hvImpl]
    exact hfinalImpl i k
  · have h := hw (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h

end Arithmetic.IntegralPoints.AllDegrees
