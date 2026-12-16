import P.SiegelModularVarieties.LieNormalizers.StatementEqProofType
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 matrixInProof_49 CardSubalgebraCondition Dv Bd CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialInProof_26 padicIntDistinct CardInrIdentityCondition AnalyticOnNhdSubfieldCondition mvPolynomialEqLam ArithmeticSubmoduleMatrixCondition finrankBound AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition finSuccEquivIdentity aMembership_5)
variable {g r M m n : ℕ}
open NumberField
open SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition (PbImpl)

theorem xMemO_9 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : IsAlgebraicValuationCondition O σ) {x : ℂ} (hx : IsAlgebraic ℚ x) (m : σ x ∈ O) :
    x ∈ O := by
  by_contra n
  have x0 : x ≠ 0 := fun e => n (e ▸ zero_mem O)
  have a := O.mem_nonunits_iff.1 (O.inv_mem_nonunits_iff.2 (.inr n))
  have b := O.valuation.map_add_lt (h _ hx.inv ((O.valuation_le_one_iff _).1 a.le)) a
  rw [sub_add_cancel, map_inv₀, ← O.mem_nonunits_iff, O.inv_mem_nonunits_iff] at b
  exact b.elim ((map_ne_zero σ).2 x0) (· m)
def R1Impl {k : snocLast} (y y' : elimAddCases g r M × elimAddCases g r M → k) (i : toLexInProof g M × Finset (elimAddCases g r M) × elimAddCases g r M) (O : ValuationSubring ℂ) :
    Prop := O.valuation (M : ℂ) = 1 ∧ ExpConditionInlCondition i.2.1 ∧ y (i.2.2, none, i.1) ≠ y' (i.2.2, none, i.1) ∧
  (∀ c, (y' (c, none, i.1) : ℂ) ∈ O) ∧ (∀ c ∈ i.2.1, O.valuation (y' (c, none, i.1) : ℂ) = 1) ∧
  (∀ c, O.valuation ((y (c, none, i.1) : ℂ) - y' (c, none, i.1)) ≤
    O.valuation ((y (i.2.2, none, i.1) : ℂ) - y' (i.2.2, none, i.1))) ∧ ∃ σ, IsAlgebraicValuationCondition O σ ∧ ∀ j, σ (y j) = y' j
theorem existsHaveIExistsMax (M0 : 0 < M) {T T' : Pt (g + r)} {k : snocLast} {y y' : elimAddCases g r M × elimAddCases g r M → k} (hy : MvPolynomialAevalCondition M T k y)
    (hy' : MvPolynomialAevalCondition M T' k y') (off : ∃ c, OptimalSubvarieties.co M T' (none, c) ≠ 0) (ne : rtImpl (OptimalSubvarieties.co M T') ≠ rtImpl (OptimalSubvarieties.co M T))
    {O : ValuationSubring ℂ} (valuationInProof_88 : O.valuation (M : ℂ) = 1) (mv : NotInPrimeSubalgebraCondition (rtImpl (OptimalSubvarieties.co M T)) (rtImpl (OptimalSubvarieties.co M T')) O)
    (genIdentity : ValuationCondition_3 M T' O) (oneLtValuation : ¬ DimFinrankCondition M ⊥ T' O) : ∃ i, R1Impl y y' i O := by
  classical
  haveI : Nonempty (toLexInProof g M) := ⟨fun _ => ⟨0, M0⟩⟩
  choose c hc using fun o => Finite.exists_max fun c => O.valuation (OptimalSubvarieties.co M T' (o, c))
  have d0 : O.valuation (OptimalSubvarieties.co M T' (none, c none)) ≠ 0 := fun e => by
    obtain ⟨c', h⟩ := off
    exact h ((map_eq_zero _).1 (le_zero_iff.1 (e ▸ hc none c')))
  have top : ∀ o, O.valuation (OptimalSubvarieties.co M T' (o, c o)) = O.valuation (OptimalSubvarieties.co M T' (none, c none)) := by
    rintro (_ | p)
    · rfl
    by_contra n
    refine oneLtValuation ⟨Pi.single p 1, c, fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; simp [idealSpan_2], hc, ?_⟩
    rwa [Finset.prod_eq_single p (fun q _ hq => by rw [Pi.single_eq_of_ne hq, zpow_zero]) (by simp), Pi.single_eq_same,
      zpow_one, map_div₀, Ne, div_eq_one_iff_eq d0]
  have v : ∀ x, O.valuation (y' (x, none, c none) : ℂ) =
      O.valuation (OptimalSubvarieties.co M T' x) / O.valuation (OptimalSubvarieties.co M T' (none, c none)) := fun x => by rw [hy'.2.2, rtImpl, map_div₀]
  obtain ⟨σ, s1, s2⟩ := mv
  have s3Impl : ∀ j, σ (y j) = y' j := fun j => by rw [hy.2.2, hy'.2.2, s2]
  obtain ⟨c₁, valuationBound⟩ := Finite.exists_max fun x => O.valuation ((y (x, none, c none) : ℂ) - y' (x, none, c none))
  obtain ⟨U₀, u1, primrecGtUnpair⟩ := SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.existsInjInjective_3 M0 (fun x => O.valuation (y' ((none, x), none, c none) : ℂ) = 1) fun b =>
    (genIdentity b).imp fun x h => ⟨h.1, by rw [v, le_antisymm (hc none x) (h.2 _), div_self d0]⟩
  refine ⟨(c none, Finset.univ.filter fun x => O.valuation (y' (x, none, c none) : ℂ) = 1, c₁), valuationInProof_88,
    ⟨⟨U₀, u1, fun x h => Finset.mem_filter.2 ⟨Finset.mem_univ _, primrecGtUnpair x h⟩⟩,
      fun o => ⟨c o, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [v, top, div_self d0]⟩⟩⟩, fun e => ne ?_,
    fun x => (O.valuation_le_one_iff _).1 ?_, fun x h => (Finset.mem_filter.1 h).2, valuationBound, σ, s1, s3Impl⟩
  · have eq : ∀ x, OptimalSubvarieties.co M T x / OptimalSubvarieties.co M T (none, c none) = OptimalSubvarieties.co M T' x / OptimalSubvarieties.co M T' (none, c none) := fun x => by
      have := valuationBound x
      rw [show y (c₁, none, c none) = _ from e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero, hy.2.2,
        hy'.2.2] at this
      exact this
    have d' := (map_ne_zero _).1 d0
    have d : OptimalSubvarieties.co M T (none, c none) ≠ 0 := fun z => by
      have := eq (none, c none)
      rw [z, div_zero, div_self d'] at this
      exact zero_ne_one this
    funext j
    rw [rtImpl, rtImpl, ← div_div_div_cancel_right₀ d', ← eq, ← eq, div_div_div_cancel_right₀ d]
  · rw [v]; exact div_le_one_of_le₀ ((hc x.1 x.2).trans_eq (top _)) zero_le

set_option maxHeartbeats 600000 in
theorem uniformPointsAevalIff (SubringSubtypeCondition : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (h0 : submoduleField) : LieConditionCondition := by
  intro lw hC h1 uniformPoints_3 aevalIff_3 hJImpl wt hM _ g
  refine PrimesPminLogPminData.mono (lw g) fun M M0 lw r => ?_
  classical
  obtain ⟨m, I, hI⟩ := existsEquivFinElim g r M
  obtain ⟨C, c, hC⟩ := hC g r M m lw
  obtain ⟨N₀, diag⟩ := nLeLieTCondition SubringSubtypeCondition l g r
  obtain ⟨c', 𝒯, valuationLtOne, -⟩ := lw.2.1 g (.inl rfl)
  have submoduleInProof_8 := hM g r M c' 𝒯 valuationLtOne
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (toLexInProof g M × Finset (elimAddCases g r M) × elimAddCases g r M) = n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (elimAddCases g r M) = q := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := (PbImpl.const (M + 1 + N₀)).add ((PbImpl.const (n + 1)).mul
    (((((PbImpl.const 2).mul PbImpl.idImpl).mul (PbImpl.const (n * (m * (q + 6))))).add (PbImpl.const 2)).pow c))
  refine ⟨2 * e, fun A A2 => ?_⟩
  obtain ⟨a, a2, a1, top⟩ := powBoundInProof_337 A2
  replace top := top e _ (he a a2)
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * (q + 6))) + 2 = P := ⟨_, rfl⟩
  simp only [hP] at top
  push_cast at top
  have finsuppStrictBound : (0 : ℝ) ≤ (P : ℝ) ^ c := by positivity
  have w1Impl : (0 : ℝ) ≤ n * (P : ℝ) ^ c := by positivity
  have w2Impl : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have submoduleExpSym : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  obtain ⟨B, hC⟩ := hC P (by omega)
  refine ⟨B, fun 𝔲 T T' k _ y y' hu hy hy' => ?_⟩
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
