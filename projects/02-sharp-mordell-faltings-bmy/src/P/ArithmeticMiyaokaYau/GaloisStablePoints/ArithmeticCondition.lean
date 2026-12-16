import P.ArithmeticMiyaokaYau.GaloisStablePoints.Points

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module NumberField DynamicalSetting MvPolynomial
open scoped Classical

theorem logBound_420 {s : ℕ} (x y : Fin s → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i, x i ≤ Real.exp c * max 1 (⨆ j, y j)) :
    Real.log (max 1 (⨆ i, x i)) ≤ Real.log (max 1 (⨆ j, y j)) + c := by
  have hM : 1 ≤ max 1 (⨆ j, y j) := le_max_left _ _
  have hM0Impl : 0 < max 1 (⨆ j, y j) := lt_of_lt_of_le one_pos hM
  have he := Real.one_le_exp hc
  have h1 : 1 ≤ Real.exp c * max 1 (⨆ j, y j) := by nlinarith
  have hle : max 1 (⨆ i, x i) ≤ Real.exp c * max 1 (⨆ j, y j) :=
    max_le h1 (Real.iSup_le h (by linarith))
  calc Real.log (max 1 (⨆ i, x i)) ≤ Real.log (Real.exp c * max 1 (⨆ j, y j)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hle
    _ = _ := by rw [Real.log_mul (Real.exp_pos c).ne' hM0Impl.ne', Real.log_exp]; ring

theorem arithmeticCondition_133 : ArithmeticCondition_313 := by
  intro MonoSubringValuationSubringData SubGtCarrier BSImpl d s
  obtain ⟨CardBoxCondition, hMaxEqLeMaxRight_8, hCB⟩ := BSImpl d s
  refine ⟨CardBoxCondition + 1, by linarith, ?_⟩
  intro F _ _ _ hd b r u η hη hP hM a
  obtain ⟨S, hLogIdentity_10, hInfInProof_3⟩ := hCB F hd b hP
  obtain ⟨P⟩ := MonoSubringValuationSubringData.idealNeZero F
  obtain ⟨hInfInProof_5, hInfInProof_4⟩ := MonoSubringValuationSubringData.mvPolynomialNorm F P
  have hPlainIdentity_2 : 0 ≤ valuationLtOne_5 F := (MonoSubringValuationSubringData.plain F).2.2.2.1
  obtain ⟨E, _, _, _, hFE, hZImpl⟩ :=
    (MonoSubringValuationSubringData.plain F).2.1 (Finset.univ.image b ∪ Finset.univ.image (u a))
  have hEMembership : ∀ i, subalgebraInProof E (b i) := fun i => hZImpl _ (by simp)
  have algebraMapRatFunc_6 : ∀ i, subalgebraInProof E (u a i) := fun i => hZImpl _ (by simp)
  obtain ⟨T, hT⟩ := MonoSubringValuationSubringData.ext E
  obtain ⟨MatrixFilterCondition⟩ := MonoSubringValuationSubringData.below F E T hFE
  obtain ⟨-, hSum_2, hSum_3⟩ := MonoSubringValuationSubringData.sum E T (Fin s) (u a) algebraMapRatFunc_6
  obtain ⟨-, evalNeZero_21, hSum_4⟩ := MonoSubringValuationSubringData.sum E T (Fin s) b hEMembership
  simp only [Ext.disjointUnionImpl] at hSum_3 hSum_4
  obtain ⟨φ, hφ⟩ : ∃ φ : FinitePlace F → ℝ,
      ∀ l, φ l = P.hasDerivAtEqEta l + (↑S : Set (FinitePlace F)).indicator dNotMemAdjoin l := ⟨_, fun l => rfl⟩
  have hByIdentity_237 : ∀ l, 0 ≤ P.hasDerivAtEqEta l := by
    intro l
    have hp := P.prime l
    have hpF : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hLogEqLogNonneg_18 : 0 < l (P.p l) := NumberField.FinitePlace.pos_iff.2 hpF
    have hle : 1 ≤ l (P.π l / P.p l) := by
      rw [map_div₀, le_div_iff₀ hLogEqLogNonneg_18, one_mul]; exact P.top l _ (P.lt l)
    exact Real.log_nonneg hle
  have hInfInProof_2 : ∀ l, 0 ≤ dNotMemAdjoin l := fun l =>
    le_trans (Real.log_nonneg (by exact_mod_cast (P.prime l).one_lt.le)) (P.le l)
  have hConstantCoeffEqZero : ∀ l, 0 ≤ φ l := fun l => by
    rw [hφ]; exact add_nonneg (hByIdentity_237 l) (Set.indicator_nonneg (fun l _ => hInfInProof_2 l) l)
  have hSupportEqBy_11 : (Function.support φ).Finite := by
    apply (hInfInProof_5.union S.finite_toSet).subset
    intro l hl
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not, Finset.mem_coe] at hc
    apply hl
    rw [hφ, hc.1, Set.indicator_of_notMem (by simpa using hc.2)]
    simp
  have hSumIdentity_8 : ∑ᶠ l, φ l ≤ valuationLtOne_5 F + CardBoxCondition * (ht b + 1) := by
    rw [finsum_congr hφ, finsum_add_distrib hInfInProof_5
      (S.finite_toSet.subset Set.support_indicator_subset), ← finsum_mem_def,
      finsum_mem_coe_finset]
    linarith
  have hSupportEqBy_3 : (Function.support fun w => MatrixFilterCondition.t w * φ (MatrixFilterCondition.fin w)).Finite := by
    refine (hSupportEqBy_11.preimage' fun l _ => MatrixFilterCondition.fibre l).subset ?_
    intro w hw
    simp only [Set.mem_preimage, Function.mem_support] at hw ⊢
    intro h0
    exact hw (by rw [h0, mul_zero])
  have hinf : ∀ v : InfinitePlace E, Real.log (max 1 (⨆ i, T.inf v (u a i))) ≤
      Real.log (max 1 (⨆ i, T.inf v (b i))) + η := by
    intro v
    obtain ⟨σ, hσ⟩ := hT.inf v
    apply logBound_420 _ _ η hη
    intro i
    have hs := ((hM.inf σ) a).1 i
    have e1 : T.inf v (u a i) = T.inf v (u a i / b i) * T.inf v (b i) := by
      rw [← AbsoluteValue.map_mul, div_mul_cancel₀ _ (hP.ne i)]
    have hle : T.inf v (b i) ≤ max 1 (⨆ j, T.inf v (b j)) :=
      le_trans (le_ciSup (f := fun j => T.inf v (b j)) (Set.finite_range _).bddAbove i)
        (le_max_right _ _)
    rw [e1, hσ (u a i / b i)]
    calc ‖σ (u a i / b i)‖ * T.inf v (b i) ≤ Real.exp η * T.inf v (b i) :=
          mul_le_mul_of_nonneg_right hs (AbsoluteValue.nonneg _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (Real.exp_pos η).le
  have hfin : ∀ w : FinitePlace E, Real.log (max 1 (⨆ i, T.fin w (u a i))) ≤
      Real.log (max 1 (⨆ i, T.fin w (b i))) + MatrixFilterCondition.t w * φ (MatrixFilterCondition.fin w) := by
    intro w
    set l := MatrixFilterCondition.fin w with hl
    have ht1Impl : 1 ≤ MatrixFilterCondition.t w := MatrixFilterCondition.pos w
    have isAbovePlace_4 : HermiteCondition (T.fin w) l := ⟨hT.fin w, MatrixFilterCondition.t w, by linarith, MatrixFilterCondition.evalEqZero_10 w⟩
    have hp := P.prime l
    have hpF : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hLogEqLogNonneg_18 : 0 < l (P.p l) := NumberField.FinitePlace.pos_iff.2 hpF
    have hInfInProof : l (P.p l) < 1 := P.lt l
    have hExpIdentity_14 : l (P.π l) = Real.exp (-dNotMemAdjoin l) := P.size l
    have hValueNeZero : P.π l ≠ 0 :=
      NumberField.FinitePlace.pos_iff.1 (by rw [hExpIdentity_14]; exact Real.exp_pos _)
    have isDedekindDomainHeightOneSpectrum_8 : P.hasDerivAtEqEta l = Real.log (l (P.π l)) - Real.log (l (P.p l)) := by
      unfold FinitePlacePrimePrimeData.hasDerivAtEqEta
      rw [map_div₀, Real.log_div (by rw [hExpIdentity_14]; exact (Real.exp_pos _).ne') hLogEqLogNonneg_18.ne']
    have hVpImpl : T.fin w (P.p l : AlgebraicClosureCarrier) = l (P.p l) ^ MatrixFilterCondition.t w := by
      rw [← MatrixFilterCondition.evalEqZero_10 w, up, map_natCast (algebraMap F AlgebraicClosureCarrier)]
    have hM1 : 1 ≤ max 1 (⨆ j, T.fin w (b j)) := le_max_left _ _
    have hbMImpl : ∀ i, T.fin w (b i) ≤ max 1 (⨆ j, T.fin w (b j)) := fun i =>
      le_trans (le_ciSup (f := fun j => T.fin w (b j)) (Set.finite_range _).bddAbove i)
        (le_max_right _ _)
    by_cases hS : l ∈ S
    · have hInlEqOverLine : φ l = P.hasDerivAtEqEta l + dNotMemAdjoin l := by
        rw [hφ, Set.indicator_of_mem (by simpa using hS)]
      rw [hInlEqOverLine]
      apply logBound_420 _ _ _
        (mul_nonneg (by linarith) (add_nonneg (hByIdentity_237 l) (hInfInProof_2 l)))
      intro i
      have hsh := hM.fin (T.fin w) (hT.fin w) (P.p l) hp
        (by rw [hVpImpl]; exact Real.rpow_lt_one hLogEqLogNonneg_18.le hInfInProof (by linarith))
      have hc := hsh.coord a i
      rw [AbsoluteValue.map_mul, hVpImpl] at hc
      have hkeyImpl : Real.exp (MatrixFilterCondition.t w * (P.hasDerivAtEqEta l + dNotMemAdjoin l)) * l (P.p l) ^ MatrixFilterCondition.t w = 1 := by
        rw [Real.rpow_def_of_pos hLogEqLogNonneg_18, ← Real.exp_add, isDedekindDomainHeightOneSpectrum_8, hExpIdentity_14, Real.log_exp, ← Real.exp_zero]
        congr 1
        ring
      calc T.fin w (u a i)
          = Real.exp (MatrixFilterCondition.t w * (P.hasDerivAtEqEta l + dNotMemAdjoin l)) * (l (P.p l) ^ MatrixFilterCondition.t w * T.fin w (u a i)) := by
            rw [← mul_assoc, hkeyImpl, one_mul]
        _ ≤ Real.exp (MatrixFilterCondition.t w * (P.hasDerivAtEqEta l + dNotMemAdjoin l)) * T.fin w (b i) :=
            mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
        _ ≤ _ := mul_le_mul_of_nonneg_left (hbMImpl i) (Real.exp_pos _).le
    · have hInlEqOverLine : φ l = P.hasDerivAtEqEta l := by
        rw [hφ, Set.indicator_of_notMem (by simpa using hS), add_zero]
      rw [hInlEqOverLine]
      apply logBound_420 _ _ _ (mul_nonneg (by linarith) (hByIdentity_237 l))
      intro i
      have hU := SubGtCarrier F P s r b u η (T.fin w) l hP hM isAbovePlace_4 (hInfInProof_3 l hS (T.fin w) isAbovePlace_4) a i
      rw [MatrixFilterCondition.evalEqZero_10 w] at hU
      have hpos : 0 < l (P.π l / P.p l) :=
        NumberField.FinitePlace.pos_iff.2 (div_ne_zero hValueNeZero hpF)
      have e2 : l (P.π l / P.p l) ^ MatrixFilterCondition.t w = Real.exp (MatrixFilterCondition.t w * P.hasDerivAtEqEta l) := by
        rw [Real.rpow_def_of_pos hpos, FinitePlacePrimePrimeData.hasDerivAtEqEta, mul_comm]
      calc T.fin w (u a i) ≤ Real.exp (MatrixFilterCondition.t w * P.hasDerivAtEqEta l) := hU.trans_eq e2
        _ ≤ _ := le_mul_of_one_le_right (Real.exp_pos _).le hM1
  have hmult : ∑ v : InfinitePlace E, (v.mult : ℝ) = (finrank ℚ E : ℝ) := by
    exact_mod_cast NumberField.InfinitePlace.sum_mult_eq
  have hInfinitePlaceMult : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (u a i))) ≤
      (finrank ℚ E : ℝ) * η +
        ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (b i))) := by
    calc _ ≤ ∑ v : InfinitePlace E,
          ((v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (b i))) + (v.mult : ℝ) * η) :=
          Finset.sum_le_sum fun v _ => by
            have h1 := hinf v
            have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
            nlinarith
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hmult]; ring
  have hLogIdentity_21 : ∑ᶠ w, Real.log (max 1 (⨆ i, T.fin w (u a i))) ≤
      ∑ᶠ w, Real.log (max 1 (⨆ i, T.fin w (b i))) + ∑ᶠ w, MatrixFilterCondition.t w * φ (MatrixFilterCondition.fin w) := by
    rw [← finsum_add_distrib evalNeZero_21 hSupportEqBy_3]
    exact finsum_le_finsum hSum_2 (Function.HasFiniteSupport.fun_add evalNeZero_21 hSupportEqBy_3) hfin
  have hg0 : 0 ≤ ∑ᶠ w, MatrixFilterCondition.t w * φ (MatrixFilterCondition.fin w) :=
    finsum_nonneg fun w => mul_nonneg (by linarith [MatrixFilterCondition.pos w]) (hConstantCoeffEqZero _)
  have hDF : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hDE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have hfsImpl := MatrixFilterCondition.sumEqFinrank φ hSupportEqBy_11
  have hMulLeMulOfNonnegLeftIdentity_33 := mul_le_mul_of_nonneg_left hSumIdentity_8 hDE.le
  have hg1 : ∑ᶠ w, MatrixFilterCondition.t w * φ (MatrixFilterCondition.fin w) ≤ (finrank ℚ E : ℝ) * (valuationLtOne_5 F + CardBoxCondition * (ht b + 1)) := by
    nlinarith
  have key : (finrank ℚ E : ℝ) * ht (u a) ≤
      (finrank ℚ E : ℝ) * (η + ht b + (valuationLtOne_5 F + CardBoxCondition * (ht b + 1))) := by
    nlinarith
  have h2 := le_of_mul_le_mul_left key hDE
  nlinarith [mul_nonneg hMaxEqLeMaxRight_8 hPlainIdentity_2]

end Arithmetic.Parshin.PluricanonicalDegree
