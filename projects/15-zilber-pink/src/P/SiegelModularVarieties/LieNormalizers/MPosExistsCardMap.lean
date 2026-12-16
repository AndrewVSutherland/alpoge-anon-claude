import P.SiegelModularVarieties.LieNormalizers.PowBound
import P.SiegelModularVarieties.LieNormalizers.EmpNone
import P.SiegelModularVarieties.LieNormalizers.OrdZpowLtZpowIffRightOfLtOne
set_option autoImplicit false
noncomputable section

section
namespace OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 matrixInProof_49 CardSubalgebraCondition Dv Bd CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialInProof_26 padicIntDistinct CardInrIdentityCondition AnalyticOnNhdSubfieldCondition mvPolynomialEqLam ArithmeticSubmoduleMatrixCondition finrankBound AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition finSuccEquivIdentity aMembership_5)
variable {g r M m n : ℕ}
open NumberField
open SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition (PbImpl)
set_option maxHeartbeats 600000 in
theorem uniformPointsAevalIffMap (SubringSubtypeCondition : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (h0 : submoduleField) : ContainsSpecialLinearSubCondition_4 → ValuationSubringRelativeInequality_2 → MvPolynomialCondition_4 → SubFinrankCondition → SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldValuationSubringCondition → kroneckerMapTraceEnd → MBImpl → ContainsSpecialLinearValuation := by
  intro hC h1 uniformPoints_3 aevalIff_3 hJImpl wt hM g M lw r R₀ hB₀ hg₀ hr₀ hOneBound_23 withReducibleInProof_8
  have M0 := mPos lw
  classical
  obtain ⟨m, I, hExistsCard, hI⟩ := existsCard_7 g r M
  have hCardBoundIdentity := MixedSiegelBounds.R.cardBound_29 hB₀ hg₀ hr₀ hOneBound_23
  have hCardBoundIdentity_3 := MixedSiegelBounds.R.cardBound_157 hB₀ hg₀ hOneBound_23
  have hPolynomialIdentityIdentity_17 : m ≤ SiegelOptimalBounds.E 2 R₀ := (by refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hB₀ ?_) (by norm_num); rw [hExistsCard]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide))
  clear hExistsCard
  obtain ⟨C, c, hWithReducible_4, hPolynomialIdentityIdentity_2, hC⟩ := hC g r M m lw _ (hB₀.E 2) (SiegelOptimalBounds.cardLeMinpoly 2 hg₀) (SiegelOptimalBounds.cardLeMinpoly 2 hr₀) (SiegelOptimalBounds.cardLeMinpoly 2 hOneBound_23) hPolynomialIdentityIdentity_17
    (withReducibleInProof_8.mono (SiegelOptimalBounds.rBound _ _))
  rw [SiegelOptimalBounds.addIdentity_3] at hWithReducible_4 hPolynomialIdentityIdentity_2 hC
  obtain ⟨N₀, hDiag, diag⟩ := existsSubBaseVar SubringSubtypeCondition l g r
  obtain ⟨c', 𝒯, valuationLtOne, -⟩ := lw.2.1 g (.inl rfl)
  have submoduleInProof_8 := hM g r M c' 𝒯 valuationLtOne
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (toLexInProof g M × Finset (elimAddCases g r M) × elimAddCases g r M) = n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (elimAddCases g r M) = q := ⟨_, rfl⟩
  have hPolynomialIdentityIdentity_8 : n ≤ SiegelOptimalBounds.E 2 R₀ := (by refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hB₀ ?_) (by norm_num); rw [← hn, Fintype.card_prod, Fintype.card_prod, Fintype.card_finset]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide))
  rw [hq] at hCardBoundIdentity
  obtain ⟨ePImpl, hAddSubgroupConst_2, hEqnEqBy⟩ := ((((SiegelOptimalBounds.addSubgroupInProof_6.const 2).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl).mul (SiegelOptimalBounds.addSubgroupInProof_6.const (n * (m * (q + 6))))).add (SiegelOptimalBounds.addSubgroupInProof_6.const 2)).ex
  have hPolynomialIdentityIdentity_15 : ePImpl ≤ SiegelOptimalBounds.E 70 R₀ := (by refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 2) hB₀ ?_) (by norm_num); rw [hAddSubgroupConst_2]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide))
  obtain ⟨e, hAddSubgroupConst, he⟩ := SiegelOptimalBounds.addSubgroupInProof_6.ex <| (SiegelOptimalBounds.addSubgroupInProof_6.const (M + 1 + N₀)).add ((SiegelOptimalBounds.addSubgroupInProof_6.const (n + 1)).mul
    (((((SiegelOptimalBounds.addSubgroupInProof_6.const 2).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl).mul (SiegelOptimalBounds.addSubgroupInProof_6.const (n * (m * (q + 6))))).add (SiegelOptimalBounds.addSubgroupInProof_6.const 2)).pow c))
  refine ⟨2 * e, (by refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 68) hB₀ ?_) (by norm_num); rw [hAddSubgroupConst, hDiag]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)),
    fun A A2 => ?_⟩
  clear hAddSubgroupConst hDiag hAddSubgroupConst_2 hCardBoundIdentity hCardBoundIdentity_3 hPolynomialIdentityIdentity_17 hWithReducible_4 hPolynomialIdentityIdentity_2 hPolynomialIdentityIdentity_8
  obtain ⟨a, hTopPowBound, a2, a1, top⟩ := powBoundInProof_676 A2
  replace top := top e _ (he a a2)
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * (q + 6))) + 2 = P := ⟨_, rfl⟩
  simp only [hP] at top
  push_cast at top
  have finsuppStrictBound : (0 : ℝ) ≤ (P : ℝ) ^ c := pow_nonneg (Nat.cast_nonneg _) _
  have w1Impl : (0 : ℝ) ≤ n * (P : ℝ) ^ c := mul_nonneg (Nat.cast_nonneg _) finsuppStrictBound
  have w2Impl : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have submoduleExpSym : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  obtain ⟨B, hMonoLeAddRight, hC⟩ := hC P (by omega)
  refine ⟨B, hTopPowBound ▸ SiegelOptimalBounds.up (MixedSiegelBounds.R.shift (hB₀.E 70) (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) _) hPolynomialIdentityIdentity_15
    ((hP.symm.trans_le (hEqnEqBy a a2)).trans Nat.lt_two_pow_self.le) hMonoLeAddRight), fun 𝔲 T T' k _ y y' hu hy hy' => ?_⟩
  clear hMonoLeAddRight hPolynomialIdentityIdentity_15 hEqnEqBy
  have h00Impl := valueNonneg_2 y
  have t0 : 0 ≤ ht y / A := by positivity
  have emp : T' ∈ fixedFieldMemIcc (subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T) → submoduleInProof_3 k (fun O => NotInPrimeSubalgebraCondition (rtImpl (OptimalSubvarieties.co M T)) (rtImpl (OptimalSubvarieties.co M T')) O ∧
      (ValuationCondition_3 M T' O ∧ ¬ DimFinrankCondition M ⊥ T' O) ∧ (T' ∉ fixedFieldMemIcc (subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T) ∨ DimFinrankCondition M 𝔲 T' O)) (ht y / A + A ^ (2 * e)) :=
    fun h => submoduleInProof_279 (by positivity) fun O ⟨_, p, q⟩ => q.elim (· h) fun ⟨χ, x, _, t⟩ =>
      p.2 ⟨χ, x, fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; simp [idealSpan_2], t⟩
  by_cases eq : rtImpl (OptimalSubvarieties.co M T') = rtImpl (OptimalSubvarieties.co M T)
  · obtain ⟨x, hx⟩ := (submoduleInProof_8.off T hy.1).2 none
    obtain ⟨γ, g1, g2⟩ := submoduleInProof_8.sep T hy.1 T' hy'.1 (simpAllOneNeZero (fun z => hx (congrFun z _)) eq)
    exact ⟨.inr (g2 ▸ diag 𝔲 γ _ (baseVarInProof_2 l g1) (by linarith) T hy.1), .inl (emp ⟨γ, g1, T, yMemSubmoduleSubmodule _ hy.1, g2⟩)⟩
  by_cases out : ∃ t, PostCarrier (M := M) 𝔲 (P ^ c) B T T' (.inl t)
  · obtain ⟨t, o⟩ := out
    obtain ⟨nb, 𝔫, n1, -, n2Impl, toNNRealSubmodule, γ, g1, T₁, g2, continuousLinearMapInProof⟩ := postCarrier o (by linarith : (P : ℝ) ^ c ≤ A ^ (2 * e))
    refine ⟨.inr nb, or_iff_not_imp_left.2 fun h => ⟨𝔫, n1, toNNRealSubmodule, fun s => h (emp ?_), n2Impl⟩⟩
    have := arithmeticActionIdentity_48 SubringSubtypeCondition l (baseVarInProof_2 l g1) 𝔲 hy'.1 (s g2)
    rw [← continuousLinearMapInProof] at this
    exact ⟨γ⁻¹, inv_mem g1, _, ⟨arithmeticActionMembership SubringSubtypeCondition l (baseVarInProof_2 l g1) hy'.1, by simpa using neg_mem this.2⟩,
      (arithmeticActionIdentity_2 SubringSubtypeCondition l (baseVarInProof_2 l g1) hy'.1).symm⟩
  obtain ⟨H, hb, hH⟩ := addBound_150 y
  have alg : ∀ x : k, IsAlgebraic ℚ (x : ℂ) := fun x => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  have z1Impl : ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ (8 * M ^ 2) = 1 := SiegelModularVarieties.GaloisOrbitLemmas.R.subringIdentityEqOne M0
  have hMulEqLeTrans : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ i, submoduleInProof_3 k (R1Impl y y' i) ((m * (q + 6) : ℕ) * (ht y + 1) / P + P ^ c) := by
    rintro ⟨c₀, U, c₁⟩
    by_cases ex : ∃ O, R1Impl y y' (c₀, U, c₁) O
    swap
    · exact submoduleInProof_279 (by positivity) (not_exists.1 ex)
    obtain ⟨O₁, v₁, tr, ne, -, un₁, -, σ₁, i₁, s₁⟩ := ex
    obtain ⟨u, hu₁⟩ : ∃ u : elimAddCases g r M → k, ∀ x, y (x, none, c₀) = u x := ⟨_, fun _ => rfl⟩
    obtain ⟨u', hu₂⟩ : ∃ u' : elimAddCases g r M → k, ∀ x, y' (x, none, c₀) = u' x := ⟨_, fun _ => rfl⟩
    have euImpl : ∀ x, (u x : ℂ) = F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T x := fun x => hu₁ x ▸ hy.2.2 _
    have hHyIdentity : ∀ x, (u' x : ℂ) = F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T' x := fun x => hu₂ x ▸ hy'.2.2 _
    have bu : ∀ x, CoeffWeightedHomogeneousComponent H (u x) 1 := fun x => hu₁ x ▸ hb _
    replace s₁ : ∀ x, σ₁ (u x) = u' x := fun x => hu₁ x ▸ hu₂ x ▸ s₁ _
    have hTransLeIdentity_3 : ∀ x, CoeffWeightedHomogeneousComponent H (u' x) 1 := fun x => ⟨(bu x).1, (heightIdentity_5 h0 σ₁ (s₁ x)).trans_le (bu x).2⟩
    simp only [hu₁, hu₂] at ne un₁
    have hHuIdentity : ∀ x ∈ U, u' x ≠ 0 := fun x h z => by simpa [z] using un₁ x h
    have u0 : ∀ x ∈ U, u x ≠ 0 := fun x h z => hHuIdentity x h (by simpa [z] using (s₁ x).symm)
    obtain ⟨x₀, hx₀⟩ := tr.2 none
    have d : OptimalSubvarieties.co M T (none, c₀) ≠ 0 := fun z => u0 _ hx₀ (Subtype.ext ((euImpl _).trans (by rw [F.totalDegreeEqAeval, z, div_zero]; rfl)))
    have d' : OptimalSubvarieties.co M T' (none, c₀) ≠ 0 := fun z =>
      hHuIdentity _ hx₀ (Subtype.ext ((hHyIdentity _).trans (by rw [F.totalDegreeEqAeval, z, div_zero]; rfl)))
    have z0 : u c₁ - u' c₁ ≠ 0 := sub_ne_zero.2 ne
    obtain ⟨ξ, yz, hOrd_3, hOrd_4, hOrd_9, hLogBound_4, hOrd_7, hOrd_5, -, hallImpl⟩ := hI k (u c₁ - u' c₁) ⟨_, hy.2.1⟩ (∏ x ∈ U, u x)⁻¹
      (∏ x ∈ U, u' x)⁻¹ u u' (fun x => (u x - u' x) / (u c₁ - u' c₁)) fun _ => 0
    have hat : RelativeInequalityAt I c₀ T T' fun i => ξ i :=
      ⟨hy.1, hy'.1, d, d', by simp only [hOrd_3], fun x => ⟨by simp only [hLogBound_4, euImpl], by simp only [hOrd_7, hHyIdentity]⟩⟩
    have his : Is I C P ξ (.inl (U, c₁)) := by
      refine ⟨tr, ?_, ?_, by rw [yz, hLogBound_4, hOrd_7], fun x => by rw [yz, hLogBound_4, hOrd_7, hOrd_5, mul_div_cancel₀ _ z0]⟩
      · simp only [hOrd_4, hLogBound_4]; exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 u0)
      · simp only [hOrd_9, hOrd_7]; exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 hHuIdentity)
    have hInlIdentity_37 : Is I C P (fun i => (ξ i : ℂ)) (.inl (U, c₁)) :=
      ⟨tr, by simpa using congrArg (algebraMap k ℂ) his.2.1, by simpa using congrArg (algebraMap k ℂ) his.2.2.1,
        congrArg (algebraMap k ℂ) his.2.2.2.1, fun x => congrArg (algebraMap k ℂ) (his.2.2.2.2 x)⟩
    have hAlgebraMapIdentity_21 : O₁.valuation ((8 * M ^ 2 : ℕ) : ℂ) = 1 := by
      obtain ⟨j, hj⟩ : 8 ∣ M := Dvd.dvd.trans (by norm_num) lw.1
      have le : ∀ x : ℕ, O₁.valuation (x : ℂ) ≤ 1 := fun x => (O₁.valuation_le_one_iff _).2 (natCast_mem O₁ x)
      refine le_antisymm (le _) ?_
      have : O₁.valuation ((M : ℂ) ^ 3) = O₁.valuation ((8 * M ^ 2 : ℕ) : ℂ) * O₁.valuation (j : ℂ) := by
        rw [← map_mul, pow_succ' _ 2]; congr 1; nth_rewrite 1 [hj]; push_cast; ring
      rw [map_pow, v₁, one_pow] at this
      exact this.trans_le (mul_le_of_le_one_right' (le j))
    obtain ⟨μ, mk, -⟩ := uniformPoints_3 g r M lw σ₁ c₀ T hy.1 T' hy'.1 d (SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.aIdentity_24 i₁ hAlgebraMapIdentity_21 z1Impl) fun x => by rw [← euImpl, ← hHyIdentity, s₁]
    have hLogBound_2 : U.card ≤ q + 6 := (hq ▸ Finset.card_le_univ U).trans (Nat.le_add_right _ _)
    refine prodLeProdPowLePowLeftLe ((hC I c₀ _ T T' 𝔲 k ξ hat his (by rwa [yz]) hu (aevalIff_3 g r σ₁ T T' μ 𝔲 mk hu).1).resolve_left
      fun o => out ⟨_, o⟩) ?_ (add_le_add_left (div_le_div_of_nonneg_right (hH m (q + 6) ξ (hallImpl (CoeffWeightedHomogeneousComponent H · (q + 6))
        (((bu _).intermediateFieldGt (hTransLeIdentity_3 _)).mono (by omega)) ((bu c₁).aDistinct (SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.heightEqZero hMulEqLeTrans (Subtype.ext z1Impl)) _)
        (((bu c₁).inlMemInr U bu).fderivIdentity.mono hLogBound_2) (((bu c₁).inlMemInr U hTransLeIdentity_3).fderivIdentity.mono hLogBound_2) (fun x => (bu x).mono (by omega))
        (fun x => (hTransLeIdentity_3 x).mono (by omega)) (fun x => (((bu x).intermediateFieldGt (hTransLeIdentity_3 x)).evalLePow ((bu _).intermediateFieldGt (hTransLeIdentity_3 _))).mono (by omega))
        fun _ => (bu c₁).aDistinct Height.logHeight₁_zero _)) (Nat.cast_nonneg _)) _)
    rintro O ⟨valuationInProof_88, -, -, m', subfieldIdentity_3, valuationBound, σ, valuationLtOne_6, s⟩
    simp only [hu₁, hu₂] at m' subfieldIdentity_3 valuationBound
    replace s : ∀ x, σ (u x) = u' x := fun x => hu₁ x ▸ hu₂ x ▸ s _
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => xMemO_9 valuationLtOne_6 (alg _) (s x ▸ m' x)
    have lt : ∀ x, O.valuation ((u x : ℂ) - u' x) < 1 := fun x => by
      rw [Valuation.map_sub_swap, ← s]; exact valuationLtOne_6 _ (alg _) (mem x)
    have un : ∀ x ∈ U, O.valuation (u x : ℂ) = 1 := fun x h => by
      rw [← sub_add_cancel (u x : ℂ) (u' x), Valuation.map_add_eq_of_lt_right _ (by rw [subfieldIdentity_3 x h]; exact lt x), subfieldIdentity_3 x h]
    have wyImpl : ∀ i, (ξ i : ℂ) ∈ O := by
      refine hallImpl (fun x => (x : ℂ) ∈ O) (sub_mem (mem _) (m' _))
        ((O.valuation_le_one_iff _).1 (SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.valuationEqOne_18 O hMulEqLeTrans z1Impl).le) ?_ ?_ mem m' (fun x => ?_) fun _ => zero_mem O
      · rw [← O.valuation_le_one_iff]; simp [Finset.prod_eq_one un]
      · rw [← O.valuation_le_one_iff]; simp [Finset.prod_eq_one subfieldIdentity_3]
      · rw [← O.valuation_le_one_iff]; simpa using div_le_one_of_le₀ (valuationBound x) zero_le
    refine ⟨wyImpl, by rw [yz]; exact lt c₁, fun O' e p j pp PpImpl _ vp => ?_⟩
    obtain ⟨σ', hOrd_6, hσ'⟩ := hJImpl k O O' σ e.symm valuationLtOne_6
    refine h1 g r M m lw I c₀ _ T T' _ C P 𝔲 (p ^ j) O' σ' hat hInlIdentity_37 (fun i => alg _) hu
      (pp.odd_of_ne_two (by omega)).pow (by rw [map_mul, valuationEqOne_49 e valuationInProof_88, Nat.cast_pow, map_pow, vp, one_pow, one_mul])
      (fun i => ?_) hOrd_6 fun x => ?_
    · have : ξ i ∈ O.comap (algebraMap k ℂ) := wyImpl i
      rwa [← e] at this
    · simp only [hLogBound_4, hOrd_7]
      exact (hσ' _ (u x).2 (s x ▸ (u' x).2)).trans (s x)
  have main : submoduleInProof_3 k (fun O => NotInPrimeSubalgebraCondition (rtImpl (OptimalSubvarieties.co M T)) (rtImpl (OptimalSubvarieties.co M T')) O ∧ ValuationCondition_3 M T' O ∧ ¬ DimFinrankCondition M ⊥ T' O)
      (ht y / A + A ^ (2 * e)) := by
    refine prodLeProdPowLePowLeftLe ((wt k).1 _ Finset.univ (fun o : Option _ => o.elim (fun O => O.valuation (M : ℂ) < 1) (R1Impl y y'))
      (fun o => o.elim (Real.log M) fun _ => (m * (q + 6) : ℕ) * (ht y + 1) / P + P ^ c) _ ?_ fun O _ h => ?_)
      (fun _ h => h) ?_
    · rintro (_ | i) -
      exacts [(wt k).2.1 M M0, cls i]
    · rcases ((O.valuation_le_one_iff _).2 (natCast_mem O M)).eq_or_lt with v | v
      · obtain ⟨i, hi⟩ := existsHaveIExistsMax M0 hy hy' ((submoduleInProof_8.off T' hy'.1).2 none) eq v h.1 h.2.1 h.2.2
        exact ⟨some i, Finset.mem_univ _, hi⟩
      · exact ⟨none, Finset.mem_univ _, v⟩
    · simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]
      have := addBound_191 (n := n) (w := m * (q + 6)) (P := P) h00Impl A2 a1 (by omega)
      have := Real.log_le_self w2Impl
      linarith
  exact ⟨.inl main, .inl (prodLeProdPowLePowLeftLe main (fun _ h => ⟨h.1, h.2.1⟩) le_rfl)⟩
end OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
end
section
namespace OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 matrixInProof_49 CardSubalgebraCondition Dv Bd CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialInProof_26 padicIntDistinct CardInrIdentityCondition AnalyticOnNhdSubfieldCondition mvPolynomialEqLam ArithmeticSubmoduleMatrixCondition finrankBound AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition finSuccEquivIdentity aMembership_5)
variable {g r M m n : ℕ}
open NumberField
open SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition (PbImpl)
set_option maxHeartbeats 600000 in
theorem mPosExistsCardMap (SubringSubtypeCondition : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (hM : MBImpl) : ContainsSpecialLinearSubCondition_4 → NumberFieldValuationSubringCondition_5 → kroneckerMapTraceEnd → B1Impl → ContainsSpecialLinearNumberField_2 := by
  intro hC h2 wt b1Impl g M lw r R₀ hB₀ hg₀ hr₀ hOneBound_23 withReducibleInProof_8
  classical
  have M0 := mPos lw
  obtain ⟨m, I, hExistsCard, hI⟩ := existsCard_7 g r M
  have hCardBoundIdentity := MixedSiegelBounds.R.cardBound_29 hB₀ hg₀ hr₀ hOneBound_23
  have hCardBoundIdentity_3 := MixedSiegelBounds.R.cardBound_157 hB₀ hg₀ hOneBound_23
  have hPolynomialIdentityIdentity_17 : m ≤ SiegelOptimalBounds.E 2 R₀ := (by refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hB₀ ?_) (by norm_num); rw [hExistsCard]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide))
  clear hExistsCard
  obtain ⟨C, c, hWithReducible_4, hPolynomialIdentityIdentity_2, hC⟩ := hC g r M m lw _ (hB₀.E 2) (SiegelOptimalBounds.cardLeMinpoly 2 hg₀) (SiegelOptimalBounds.cardLeMinpoly 2 hr₀) (SiegelOptimalBounds.cardLeMinpoly 2 hOneBound_23) hPolynomialIdentityIdentity_17
    (withReducibleInProof_8.mono (SiegelOptimalBounds.rBound _ _))
  rw [SiegelOptimalBounds.addIdentity_3] at hWithReducible_4 hPolynomialIdentityIdentity_2 hC
  obtain ⟨normedFieldEqNorm, n0, n1⟩ := valuePos_100 r
  obtain ⟨c', 𝒯, valuationLtOne, hT⟩ := lw.2.1 g (.inl rfl)
  have submoduleInProof_8 := hM g r M c' 𝒯 valuationLtOne
  obtain ⟨q₀, hq₀⟩ : ∃ q, Fintype.card (toLexInProof g M) = q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (elimAddCases g r M) = q := ⟨_, rfl⟩
  have pAImpl := (SiegelOptimalBounds.addSubgroupInProof_6.const 2).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl
  have filterIdentity := (SiegelOptimalBounds.addSubgroupInProof_6.const (C + 1)).mul pAImpl
  have pE := pAImpl.add ((filterIdentity.mul pAImpl).mul (SiegelOptimalBounds.addSubgroupInProof_6.const r))
  have existsIsUnitFactorial_2 := (SiegelOptimalBounds.addSubgroupInProof_6.const q₀).mul ((SiegelOptimalBounds.addSubgroupInProof_6.const q₀).mul (pE.pow q))
  have pW := (((SiegelOptimalBounds.addSubgroupInProof_6.const 2).mul pE).add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)).mul ((SiegelOptimalBounds.addSubgroupInProof_6.const 1).add (filterIdentity.mul (SiegelOptimalBounds.addSubgroupInProof_6.const r)))
  have pPImpl := ((pAImpl.mul (existsIsUnitFactorial_2.mul ((SiegelOptimalBounds.addSubgroupInProof_6.const m).mul pW))).add pE).add (SiegelOptimalBounds.addSubgroupInProof_6.const 2)
  rw [hq] at hCardBoundIdentity
  rw [hq₀] at hCardBoundIdentity_3
  obtain ⟨e, hAddSubgroupConst, he⟩ := SiegelOptimalBounds.addSubgroupInProof_6.ex <| (SiegelOptimalBounds.addSubgroupInProof_6.const (M + 1)).add ((existsIsUnitFactorial_2.add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)).mul (pPImpl.pow c))
  refine ⟨2 * e, (by refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 68) hB₀ ?_) (by norm_num); rw [hAddSubgroupConst]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)),
    fun A A2 T k _ y hy => or_iff_not_imp_right.2 fun nd => ?_⟩
  clear hAddSubgroupConst pAImpl filterIdentity pE existsIsUnitFactorial_2 pW pPImpl hCardBoundIdentity hCardBoundIdentity_3 hPolynomialIdentityIdentity_17 hWithReducible_4 hPolynomialIdentityIdentity_2
  obtain ⟨a, a2, a1, top⟩ := powBoundInProof_337 A2
  replace top := top e _ (he a a2)
  obtain ⟨⟨U₀, u1, primrecGtUnpair⟩, wittVector⟩ := submoduleInProof_8.off T hy.1
  have evalEqFderiv := fun O p => addGt_55 (A := 2 * a) (O := O) (p := p) M0 hy ((hT _).1 u1) (Finset.prod_ne_zero_iff.1 primrecGtUnpair) n0
    (fun o => (n1 o).2) C (by omega)
  beta_reduce at top
  generalize 2 * a + (C + 1) * (2 * a) * (2 * a) * r = E at top evalEqFderiv
  generalize (C + 1) * (2 * a) = N₀ at top evalEqFderiv
  obtain ⟨n, hn⟩ : ∃ n, q₀ * (q₀ * E ^ q) = n := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, (2 * E + 1) * (1 + N₀ * r) = W := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * W)) + E + 2 = P := ⟨_, rfl⟩
  rw [hn, hW, hP] at top
  push_cast at top
  have finsuppStrictBound : (0 : ℝ) ≤ (P : ℝ) ^ c := by positivity
  have w1Impl : (0 : ℝ) ≤ n * (P : ℝ) ^ c := by positivity
  have w2Impl : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  obtain ⟨B, -, hC⟩ := hC P (by omega)
  have h00Impl := valueNonneg_2 y
  obtain ⟨H, hb, hH⟩ := addBound_150 y
  have z1Impl : ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ (8 * M ^ 2) = 1 := SiegelModularVarieties.GaloisOrbitLemmas.R.subringIdentityEqOne M0
  have hMulEqLeTrans : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ (c₀ c₁ : toLexInProof g M) (o : elimAddCases g r M → ℕ), (∀ x, o x ≤ E) →
      submoduleInProof_3 k (R2Impl (fun x => y (x, none, c₀)) normedFieldEqNorm C N₀ c₁ o) ((m * W : ℕ) * (ht y + 1) / P + P ^ c) := by
    intro c₀ c₁ o isBigOInProof
    by_cases ex : ∃ O, R2Impl (fun x => y (x, none, c₀)) normedFieldEqNorm C N₀ c₁ o O
    swap
    · exact submoduleInProof_279 (by positivity) (not_exists.1 ex)
    obtain ⟨-, -, z0, starIdentitySubEqAddNeg, ⟨b, hb₀⟩, cl, -⟩ := ex
    obtain ⟨z, hz⟩ : ∃ z, y ((none, c₁), none, c₀) = z := ⟨_, rfl⟩
    simp only [hz] at z0
    have matrixInProof_49 : (z : ℂ) ≠ 0 := fun e => z0 (Subtype.ext e)
    have d : OptimalSubvarieties.co M T (none, c₀) ≠ 0 := fun e => matrixInProof_49 (by rw [← hz, hy.2.2, rtImpl, e, div_zero])
    have hS : (log z * N₀ / (Real.pi * Complex.I)) • (1 : Pt r) ∈ submoduleMatrix_6 ℂ (subInProof_28 r) := Submodule.smul_mem _ _
      (Submodule.subset_span ⟨1, Submodule.subset_span isSymm_one, Matrix.map_one _ Rat.cast_zero Rat.cast_one⟩)
    have sh := distBoundEqMul l b1Impl M submoduleSpanInduction_2 hy.1 hS
    have w₁ := (((l.extInProof_3 g r).2.2 T hy.1).2.2.2.2.2 _ submoduleSpanInduction_2).2.2.2.ge ⟨_, hS, rfl⟩
    generalize T + distBound_6 g _ = T₁ at sh w₁
    replace sh : ∀ x, OptimalSubvarieties.co M T₁ x = OptimalSubvarieties.co M T x * z ^ (N₀ * normedFieldEqNorm x.1) := fun x => by
      have e : mvPolynomialGt 1 x.1 = normedFieldEqNorm x.1 := by
        have := congrArg (Rat.cast : ℚ → ℂ) (n1 x.1).1
        rw [mvPolynomialGt, one_mulVec]
        simpa [dotProduct] using this.symm
      have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [sh, mulIdentity_196, e, SiegelModularVarieties.ex]
      nth_rewrite 2 [← exp_log matrixInProof_49]
      rw [← exp_nat_mul]
      congr 2; push_cast; field_simp
    have d₁ : OptimalSubvarieties.co M T₁ (none, c₀) = OptimalSubvarieties.co M T (none, c₀) := by rw [sh, n0]; simp
    have p₁ : MvPolynomialAevalCondition M T₁ k fun i => y i * z ^ (N₀ * normedFieldEqNorm i.1.1) / z ^ (N₀ * normedFieldEqNorm i.2.1) := ⟨w₁.1, hy.2.1, fun i => by
      rw [rtImpl, sh, sh, ← div_mul_div_comm, ← mul_div_assoc]
      simp [hy.2.2, rtImpl]⟩
    obtain ⟨u, hu⟩ : ∃ u : elimAddCases g r M → k, ∀ x, y (x, none, c₀) * z ^ (N₀ * normedFieldEqNorm x.1) = u x := ⟨_, fun _ => rfl⟩
    have valuationEqOne_12 : u (none, c₁) = z := by rw [← hu, hz, n0]; simp
    have u0 : ∀ x, u x = 0 ↔ y (x, none, c₀) = 0 := fun x => by rw [← hu, mul_eq_zero, or_iff_left (pow_ne_zero _ z0)]
    have submoduleInProof_54 : ∀ x, OptimalSubvarieties.co M T x ≠ 0 → u x ≠ 0 := fun x h e => div_ne_zero h d
      ((hy.2.2 (x, none, c₀)).symm.trans (by rw [(u0 x).1 e]; rfl))
    have euImpl : ∀ x, (u x : ℂ) = F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T₁ x := fun x => by
      rw [F.totalDegreeEqAeval, d₁, sh, mul_div_right_comm, ← hu]
      simp [hy.2.2, rtImpl]
    have bu : ∀ x, CoeffWeightedHomogeneousComponent H (u x) (1 + N₀ * r) := fun x => hu x ▸ ((hb _).mul ((hz ▸ hb _ : CoeffWeightedHomogeneousComponent H z 1).pow _)).mono
      (by rw [mul_one]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (n1 _).2.1) 1)
    have rootsInProof_2 : ∀ x, CoeffWeightedHomogeneousComponent H (u x) W := fun x => (bu x).mono (hW ▸ Nat.le_mul_of_pos_left _ (by omega))
    have hSpanLeGrpOver : ∀ x, CoeffWeightedHomogeneousComponent H (u x ^ o (none, c₁) / z ^ o x) W := fun x =>
      (((bu x).pow _).evalLePow ((valuationEqOne_12 ▸ bu _ : CoeffWeightedHomogeneousComponent H z _).pow _)).mono (by
        rw [← add_mul, ← hW]; exact Nat.mul_le_mul_right _ (by have := isBigOInProof x; have := isBigOInProof (none, c₁); omega))
    obtain ⟨ξ, yz, hOrd_3, -, -, hLogBound_4, hOrd_7, hOrd_5, hOrd_8, hallImpl⟩ := hI k z ⟨_, hy.2.1⟩ 0 0 u u
      (fun x => u x ^ o (none, c₁) / z ^ o x) fun x => (u x ^ o (none, c₁) / z ^ o x)⁻¹
    have hat : RelativeInequalityAt I c₀ T₁ T₁ fun i => ξ i := ⟨w₁.1, w₁.1, d₁ ▸ d, d₁ ▸ d, by simp only [hOrd_3],
      fun x => ⟨by simp only [hLogBound_4, euImpl], by simp only [hOrd_7, euImpl]⟩⟩
    have his : Is I C P ξ (.inr (Finset.univ.filter fun x => u x = 0, o, c₁)) := by
      refine ⟨by simpa [valuationEqOne_12] using z0, starIdentitySubEqAddNeg, fun x => (isBigOInProof x).trans (by omega), by rw [yz, hLogBound_4, valuationEqOne_12], fun x => by rw [hLogBound_4, hOrd_7],
        fun x h => by simpa [hLogBound_4] using h, fun x h => ⟨by rw [hLogBound_4, yz, hOrd_5, mul_div_cancel₀ _ (pow_ne_zero _ z0)], ?_⟩,
        ⟨Finset.univ.filter fun x => ¬ u x = 0, ⟨⟨U₀, (hT _).1 u1, fun x h => Finset.mem_filter.2
          ⟨Finset.mem_univ _, submoduleInProof_54 _ (Finset.prod_ne_zero_iff.1 primrecGtUnpair x h)⟩⟩, fun o => (wittVector o).imp fun x h =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, submoduleInProof_54 _ h⟩⟩, (Finset.disjoint_filter_filter_not _ _ _).symm⟩,
        ⟨b, fun x h => (hb₀ x h).imp_left fun e => Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩⟩, N₀,
        fun x h => (n1 x.1).1 ▸ cl x fun e => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩)⟩
      rw [hOrd_5, hOrd_8]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using h)) (pow_ne_zero _ z0))
    have b0Impl := (rootsInProof_2 (none, c₁)).aDistinct (y := 0) Height.logHeight₁_zero W
    refine prodLeProdPowLePowLeftLe ((hC I c₀ _ T₁ T₁ (subInProof_28 r) k ξ hat his (by rwa [yz]) submoduleSpanInduction_2 rfl).resolve_left
      fun o => nd (arithmeticActionLieIdentity SubringSubtypeCondition l hy.1 w₁ o (by linarith))) ?_ (add_le_add_left (div_le_div_of_nonneg_right
        (hH m W ξ (hallImpl (CoeffWeightedHomogeneousComponent H · W) (valuationEqOne_12 ▸ rootsInProof_2 _) (b0Impl.aDistinct (SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.heightEqZero hMulEqLeTrans (Subtype.ext z1Impl)) _) b0Impl b0Impl rootsInProof_2 rootsInProof_2 hSpanLeGrpOver
          fun x => (hSpanLeGrpOver x).fderivIdentity)) (Nat.cast_nonneg _)) _)
    rintro O ⟨valuationInProof_88, -, -, -, -, π, hAlgebraMapNeZero_2, isUnitInProof_122, valuationBound, ord⟩
    simp only [hz, hu, ne_eq, ← u0] at ord
    have g0Impl : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun e => hAlgebraMapNeZero_2 (Subtype.ext e)
    have aevalMembership : O.valuation (z : ℂ) = O.valuation (π : ℂ) ^ o (none, c₁) := valuationEqOne_12 ▸ ord _ (valuationEqOne_12 ▸ z0)
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => by
      by_cases e : u x = 0
      · rw [e]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, ord x e]; exact pow_le_one' isUnitInProof_122.le _
    have un : ∀ x, u x ^ o (none, c₁) / z ^ o x = 0 ∨ O.valuation ((u x ^ o (none, c₁) / z ^ o x : k) : ℂ) = 1 := fun x => by
      by_cases e : u x = 0
      · left; rw [e, zero_pow starIdentitySubEqAddNeg.ne', zero_div]
      · right
        simp only [IntermediateField.coe_div, SubmonoidClass.coe_pow, map_div₀, map_pow]
        rw [ord x e, aevalMembership, ← pow_mul, ← pow_mul, mul_comm]
        exact div_self (pow_ne_zero _ g0Impl)
    refine ⟨hallImpl (fun x => (x : ℂ) ∈ O) (valuationEqOne_12 ▸ mem _) ((O.valuation_le_one_iff _).1 (SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.valuationEqOne_18 O hMulEqLeTrans z1Impl).le)
      (zero_mem O) (zero_mem O) mem mem (fun x => ?_) fun x => ?_, by rw [yz, aevalMembership]; exact pow_lt_one' isUnitInProof_122 starIdentitySubEqAddNeg.ne',
      fun O' e p j pp PpImpl _ vp => ?_⟩
    · rcases un x with e | e
      · rw [e]; exact zero_mem O
      · exact (O.valuation_le_one_iff _).1 e.le
    · rcases un x with e | e
      · rw [e, _root_.inv_zero]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, e, _root_.inv_one]
    have s := statement_eq_proof_type e
    obtain ⟨N, s', k1Impl, k2Impl, k3, k4⟩ := h2 g r M lw c₀ T₁ k _ (subInProof_28 r) p j (o (none, c₁)) O' z π p₁ (d₁ ▸ d) submoduleSpanInduction_2 pp (by omega)
      (by rw [map_mul, valuationEqOne_49 e valuationInProof_88, vp, one_mul]) π.2 (fun e => hAlgebraMapNeZero_2 (Subtype.ext e)) ((s.lt_one_iff_lt_one (x := π)).1 isUnitInProof_122)
      (fun x hx h => (s ⟨x, hx⟩ π).1 (valuationBound ⟨x, hx⟩ ((s.lt_one_iff_lt_one (x := ⟨x, hx⟩)).2 h)))
      (by simpa using (s.eq_iff (r := z) (s := π ^ o (none, c₁))).1 (by simpa using aevalMembership))
      fun h => by have := Nat.le_of_dvd starIdentitySubEqAddNeg h; have := isBigOInProof (none, c₁); omega
    rw [yz]
    exact ⟨N, s', k1Impl, k2Impl, k3, fun a η D i _ => k4 a η D i⟩
  have f1 := submoduleGtSum_8 wt (fun i O => y i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y i : ℂ) ≤ O.valuation (π : ℂ) ^ (2 * a))
    (fun i => Height.logHeight₁ (y i) / Module.finrank ℚ k / (2 * a : ℕ)) (k := k) fun i => by
      by_cases y0Impl : y i = 0
      · exact submoduleInProof_279 (div_nonneg (div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          fun O h => h.1 y0Impl
      · exact prodLeProdPowLePowLeftLe ((wt k).2.2.1 (y i) (2 * a) y0Impl (by omega)) (fun O h => h.2) le_rfl
  have f2 := submoduleGtSum_8 wt _ _ fun c₀ => submoduleGtSum_8 wt _ _ fun c₁ => submoduleGtSum_8 wt _ _ fun o : elimAddCases g r M → Fin E =>
    cls c₀ c₁ (fun x => o x) fun x => (o x).2.le
  rw [← Finset.sum_div, ← Finset.sum_div, ← ht] at f1
  rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, hq₀, Fintype.card_fun,
    Fintype.card_fin, hq, smul_smul, smul_smul, mul_assoc q₀, hn, nsmul_eq_mul] at f2
  refine prodLeProdPowLePowLeftLe (submoduleInProof_114 wt ((wt k).2.1 M M0) (submoduleInProof_114 wt f1 f2 fun _ _ h => h) fun O ⟨p, pp, vp⟩ h => ?_) (fun _ h => h) ?_
  · refine ((O.valuation_le_one_iff _).2 (natCast_mem O M)).lt_or_eq.imp_right fun v => or_iff_not_imp_left.2 fun hn => ?_
    exact evalEqFderiv O p pp vp v h fun i y0Impl π isUnitInProof_122 => not_le.1 fun le => hn ⟨i, y0Impl, π, isUnitInProof_122, le⟩
  · have := addBound_191 (n := n) (w := m * W) (P := P) h00Impl A2 a1 (by omega)
    have := Real.log_le_self w2Impl
    have : ht y / (2 * a : ℕ) ≤ ht y / A / 2 := by
      rw [div_div]; exact div_le_div_of_nonneg_left h00Impl (by positivity) (by push_cast; linarith)
    linarith
end OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
end
