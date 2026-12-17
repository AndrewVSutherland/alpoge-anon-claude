import P.PadicFrobeniusMethod.WeightSupportedMatrices.MulVecInjectiveOfIsUnitOneMulVec
import P.PadicFrobeniusMethod.WeightSupportedMatrices.DegreeEqZeroIffHasAntidiagonal

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.hMap_17
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.PadicFrobenius.K PureShimura.L PureShimura.PowerSeriesExpansions.Q Filter Topology
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open Lie (IsUnitCondition)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : submoduleInProof_7} {E : frameInProof s D} {q c : FlipCondition s.s.N ℂ} {x y : MatrixMvPolynomialCondition D.n ℝ} {Z a z : MatrixMvPolynomialCondition s.s.N ℂ} {Λ : ChevalleyGroups.LtImpl s.l}
  {U : CoeffConstantZeroCondition D.n} {t : MatrixMvPolynomialCondition D.n ℤ} {N M : ℕ} {θ : FlipCondition D.n ℚ} {K : IntermediateField ℚ ℂ} {g : matrixInProof_3.DomIsDomainIsUnitSubringData C s.s K N} {ξ : g.R →+* ℂ}
open W (PowLePowRightOneLeTwoCondition)
open MvPowerSeriesSliceCondition (hsCard addIdentity_46 mvPolynomialIdentity_67 oneNeZeroMono)

theorem gMemA (ch : PureShimura.N.EqvSymCondition) (p : matrixInProof_9 s E 0 y) (e : E *ᵥ comapIdentity y = coeffEqF s)
    (h : ∀ Z, SubmoduleCondition s.H s.μ ⊤ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (ex s.H Z *ᵥ a) i = 0) : a = 0 := by
  have G := valuationLtOne s
  have h : ∀ Z, SubmoduleCondition s.H s.μ ⊤ Z → matrixInProof_40 s.H s.μ ℂ *ᵥ ex s.H Z *ᵥ a = 0 := fun Z l => funext fun i => by
    rw [matrixInProof_40, mulVec_diagonal]; split_ifs with b <;> simp [h Z l i, *]
  have lo : ∀ v, SubmoduleCondition s.H s.μ ⊤ (matrixInProof_40 s.H s.μ ℂ *ᵥ v) := fun v => matrixMulVecDiagonal (by rw [mulVec_mulVec, weightProjectionIdempotent]) fun _ _ => trivial
  have pm : ∀ v : MatrixMvPolynomialCondition s.s.N ℂ, submoduleInProof_32 s.H {w | w ⬝ᵥ s.μ ≤ -1} v → matrixInProof_40 s.H s.μ ℂ *ᵥ v = v := fun v b => matrixEqZ (Λ := ⊤) fun i e =>
    ⟨le_antisymm (b i e) (abs_le.1 (G.w i)).1, trivial⟩
  have du : ∀ u, (∀ Z, SubmoduleCondition s.H s.μ ⊤ Z → ad s.H.L ℂ Z *ᵥ u = 0) → ad s.H.L ℂ u * matrixInProof_40 s.H s.μ ℂ = 0 ∧
      matrixInProof_40 s.H (-s.μ) ℂ * ad s.H.L ℂ u = 0 := fun u b => by
    have c : ad s.H.L ℂ u * matrixInProof_40 s.H s.μ ℂ = 0 := Matrix.ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, mulVecDotProductEq, b _ (lo _), neg_zero, zero_mulVec]
    exact ⟨c, transpose_eq_zero.1 (((isUnit_iff_isUnit_det _).2 G.k).mul_left_eq_zero.1 (by
      rw [transpose_mul, mul_assoc, matrixIdentity_273, ← mul_assoc, mulIdentity_13, neg_mul, mul_assoc, c, mul_zero, neg_zero]))⟩
  have mulIdentity_9 : arithmeticInProof_3 s.H s.μ ℂ = matrixInProof_40 s.H (-s.μ) ℂ - matrixInProof_40 s.H s.μ ℂ := by
    rw [arithmeticInProof_3, matrixInProof_40, matrixInProof_40, diagonal_sub]
    refine congrArg _ (funext fun i => ?_)
    have := abs_le.1 (G.w i)
    rcases (by omega : s.H.wt i ⬝ᵥ s.μ = -1 ∨ s.H.wt i ⬝ᵥ s.μ = 0 ∨ s.H.wt i ⬝ᵥ s.μ = 1) with b | b | b <;> simp [b]
  have h0 := h 0 fun _ b => (b rfl).elim
  rw [valueNeZero_15, one_mulVec] at h0
  have h1 : ∀ Z, SubmoduleCondition s.H s.μ ⊤ Z → matrixInProof_40 s.H s.μ ℂ *ᵥ ad s.H.L ℂ Z *ᵥ a = 0 ∧ ad s.H.L ℂ Z *ᵥ ad s.H.L ℂ Z *ᵥ a = 0 := fun Z l => by
    have b := h Z l
    have b' := h _ (negNeZeroLowIdentity l)
    rw [← pm _ ((TwoFamGenSymData.lo l).valuationStrictBound ((TwoFamGenSymData.lo l).valuationStrictBound (T := {w | w ⬝ᵥ s.μ ≤ 1}) (U := {w | w ⬝ᵥ s.μ ≤ 0}) (x := a) (fun i _ => (abs_le.1 (G.w i)).2)
      fun u (b : u ⬝ᵥ s.μ = -1) v (c : v ⬝ᵥ s.μ ≤ 1) => (add_dotProduct u v s.μ).trans_le (by omega))
      fun u (b : u ⬝ᵥ s.μ = -1) v (c : v ⬝ᵥ s.μ ≤ 0) => (add_dotProduct u v s.μ).trans_le (by omega))]
    simp only [ex, matrixMapNegEq, neg_sq, add_mulVec, mulVec_add, one_mulVec, h0, neg_mulVec, mulVec_neg, smul_mulVec, mulVec_smul,
      Ring.inverse_eq_inv'] at b b'
    rw [pow_two, ← mulVec_mulVec] at b b'
    exact ⟨by linear_combination (norm := module) (2 : ℂ)⁻¹ • (b - b'), by linear_combination (norm := module) b + b'⟩
  have h2 : ∀ Z', SubmoduleCondition s.H s.μ ⊤ Z' → ∀ Z, SubmoduleCondition s.H s.μ ⊤ Z → ad s.H.L ℂ Z *ᵥ ad s.H.L ℂ Z' *ᵥ a = 0 := fun Z' l' Z l => by
    have b := (h1 _ (lowIdentity_11 l l')).2
    rw [addIdentity_2, add_mulVec, add_mulVec, mulVec_add, mulVec_add, (h1 Z l).2, (h1 Z' l').2, L.arithmeticEqMvPolynomial Z' Z, G.differentiableOnIdentity l' l, valueEqZero, zero_mulVec] at b
    linear_combination (norm := module) (2 : ℂ)⁻¹ • b
  have h3 : matrixInProof_40 s.H (-s.μ) ℂ *ᵥ a = 0 := G.matrixInProof_78 fun v => by
    obtain ⟨b, b'⟩ := du _ (h2 _ (lo v))
    have := traceIdentity (L := s.H.L) (ad s.H.L ℂ (matrixInProof_40 s.H s.μ ℂ *ᵥ v) *ᵥ a) G.h
    rw [G.submoduleMvPolynomialEq, mulIdentity_9, mul_sub, b, sub_zero, trace_mul_comm, b', trace_zero, mulVecDotProductEq, neg_dotProduct, vecMulTransposeDotProductMulVecEq, neg_neg, mulVecDotProductEq, G.submoduleMvPolynomialEq, mulIdentity_9,
      sub_mulVec, h0, sub_zero, mulVec_neg, dotProduct_neg, neg_eq_zero, traceIdentityTraceMulCommEq, mulVec_mulVec, ← matrixIdentity_273, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, weightProjectionIdempotent] at this
    rwa [traceIdentityTraceMulCommEq]
  have a0 : submoduleInProof_32 s.H {w | w ⬝ᵥ s.μ = 0} a := fun i b => by
    have := congrFun (show arithmeticInProof_3 s.H s.μ ℂ *ᵥ a = 0 by rw [mulIdentity_9, sub_mulVec, h0, h3, sub_zero]) i
    simpa [arithmeticInProof_3, mulVec_diagonal, b] using this
  have h4 : ∀ Z, SubmoduleCondition s.H s.μ ⊤ Z → ad s.H.L ℂ Z *ᵥ a = 0 := fun Z l => (pm _ ((TwoFamGenSymData.lo l).valuationStrictBound a0
    fun u (b : u ⬝ᵥ s.μ = -1) v (c : v ⬝ᵥ s.μ = 0) => (add_dotProduct u v s.μ).trans_le (by omega))).symm.trans (h1 Z l).1
  obtain ⟨S, u⟩ := (matrixMvPolynomial_5.1 p).2.1
  refine (u.mvPolynomialSubring a).symm.trans ((u.ker _).2 fun x m => ?_)
  obtain ⟨l, b⟩ := chartImpl ch p e m
  generalize E *ᵥ D.co y x = Z at l b
  have b := matrixMulVecDiagonal (Λ := ⊤) (cardLeMinpoly.1 (matrixMvPolynomial_5.1 (matrixIff_9.2 b)).2.2) fun _ _ => trivial
  have b : ad s.H.L ℂ a *ᵥ (coeffEqF s - (ex s.H (-Z) * E) *ᵥ comapIdentity x) = 0 := by
    rw [← matrixEqZ (μ := -s.μ) (Λ := ⊤) fun i e => ⟨a0.ad.valuationStrictBound (U := {w | w ⬝ᵥ (-s.μ) = -1}) (T := {w | w ⬝ᵥ (-s.μ) = -1}) (fun i e => (b i e).1)
      (fun u (b : _ = _) v (c : _ = _) => show _ = _ by rw [add_dotProduct, c, dotProduct_neg, b]; rfl) i e, trivial⟩, mulVec_mulVec,
      (du a h4).2, zero_mulVec]
  rw [mulVec_sub, coeffEqF, mulVec_smul, mulVecDotProductEq, G.submoduleMvPolynomialEq, mulIdentity_9, sub_mulVec, h0, h3, sub_zero, neg_zero, smul_zero, zero_sub, neg_eq_zero,
    ← mulVec_mulVec, ← show ex s.H (-Z) *ᵥ a = a by simp [ex, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h4 _ (negNeZeroLowIdentity l)],
    ← MvPolynomialIsHomogeneousCondition.colIdentity (G.submoduleIsUnitIffIsUnitDet (negNeZeroLowIdentity l)).1.2, (mulVec_injective_of_isUnit (G.submoduleIsUnitIffIsUnitDet (negNeZeroLowIdentity l)).1.1).eq_iff' (mulVec_zero _)] at b
  rw [Dt.ofRealIdentity_2, u.as, mulVecDotProductEq, b, neg_zero, mulVec_zero]
theorem castZeroZeroMulVec (p : matrixInProof_9 s E 0 y) : GeneralPositionMatrixCondition_2 s ⊤ 0 y ⊤ E := by
  have z : zeroLocusGt (0 : MatrixMvPolynomialCondition D.n ℤ) = 0 := funext fun _ => Int.cast_zero
  obtain ⟨S, u⟩ := (matrixMvPolynomial_5.1 p).2.1
  refine ⟨⟨⟨p.1, fun _ _ _ _ => trivial, L.yMemSubmodule⟩, trivial, fun _ _ => by rw [z, valueEqZero, zero_mulVec], fun a _ h b _ => h b trivial, 0,
    trivial, fun _ _ => trivial⟩, p, Set.ext fun v => ⟨fun _ _ _ => trivial, fun _ => ⟨_, ⟨by
      rw [show (fun i => ((0 : MatrixMvPolynomialCondition D.n ℤ) i : ℂ)) = 0 from funext fun _ => Int.cast_zero, valueEqZero, zero_mulVec], fun x _ => ?_⟩, u.mvPolynomialSubring v⟩⟩⟩
  rw [pi_eq_sum_univ' (D.pm x *ᵥ _)]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, L.yMemSubmodule, funext fun j => by
    simp only [comapIdentity, Pi.single_apply]; split_ifs <;> simp⟩)
section
variable {X a b : ℝ} {i j : ℕ} (h : 2 ≤ X)
include h
theorem aLePow_13 (u : a ≤ X ^ i) (l : i ≤ j) : a ≤ X ^ j := u.trans (pow_le_pow_right₀ (by linarith) l)
theorem linearMapAddApply (u : a ≤ X ^ i) (v : b ≤ X ^ j) : a + b ≤ X ^ (i + j + 1) := by
  have := aLePow_13 h u (Nat.le_add_right i j)
  have := aLePow_13 h v (Nat.le_add_left j i)
  rw [pow_succ]; nlinarith [pow_pos (show 0 < X by linarith) (i + j)]
omit h in
theorem powMemS (a0 : 0 ≤ a) (u : a ≤ X ^ i) : a ^ j ≤ X ^ (i * j) := pow_mul X i j ▸ pow_le_pow_left₀ a0 u j
end
theorem ackBound (c₁ c₂ c₃ : ℕ) : ∃ c : ℕ, 0 < c ∧ ∀ (X a : ℝ) (B n : ℕ), 2 ≤ X → 0 ≤ a → a + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    (a + (B + n + (B + 3 * n ^ 2 + 2) ^ c₂ : ℕ) + 2) ^ c₃ ≤ X ^ c :=
  ⟨_, Nat.succ_pos _, fun X a B n h a0 u v w => aLePow_13 h (powMemS (by positivity) ((show _ = a + 2 + (B + n + (B + (n ^ 2 + n ^ 2 + n ^ 2) + 2) ^ c₂) by
    push_cast; ring).trans_le (linearMapAddApply h (u.trans_eq (pow_one X).symm) (linearMapAddApply h (linearMapAddApply h (v.trans_eq (pow_one X).symm) w) (powMemS (by positivity)
      (linearMapAddApply h (linearMapAddApply h (v.trans_eq (pow_one X).symm) (linearMapAddApply h (linearMapAddApply h (powMemS n.cast_nonneg w) (powMemS n.cast_nonneg w)) (powMemS n.cast_nonneg w)))
        (h.trans_eq (pow_one X).symm))))))) (Nat.le_succ _)⟩
open MvPowerSeries in
theorem sMemEval {S : EvenAevalIdentityValuationData} (cardDistinct : SpecialClosureComplexity.PlaceGenusCondition S) (finsuppLapply_3 : SpecialClosureComplexity.subalgebraInProof_28) (primeInProof : FrameSubmoduleSubmoduleCondition) (condInr : MatrixConditionSubringCondition) (fl : SubmoduleMatrixCondition_7) (mvPowerSeriesDegree : MvPowerSeriesDegreeCondition) (cr : InvariantKernel.PlaceValuationIdentityCondition D)
    (g : matrixInProof_3.DomIsDomainIsUnitSubringData (S.C D) s.s K N) (fd : FiniteDimensional ℚ K) (c₁ : ℕ) : ∃ c₂ : ℕ, ∀ ξ y (E : frameInProof s D) k η U t Λ
    (q c : FlipCondition s.s.N ℂ) (B n : ℕ) θ (X : ℝ),
    g.subringInProof_3 ξ y E → (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → GeneralPositionMatrixCondition_2 s U t y Λ (q * E) → D.MatrixSubmoduleCondition U B → IsUnitCondition s.H.L q → AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q →
    DenEqvCondition D D n θ → algebraicIndependentEqZero θ y = y → E * idealEqFinrank θ = c * E → Module.finrank ℚ k + η + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    ∃ W W' Z : MatrixMvPolynomialCondition s.s.N (MvPowerSeries (Fin (matrixIdentity_10 s Λ)) ℂ), SubmoduleCondition s.H s.μ ⊤ W ∧ SubmoduleCondition s.H s.μ ⊤ W' ∧ SubmoduleCondition s.H s.μ Λ Z ∧
      (∀ i, (W i).constantCoeff = 0) ∧ Function.Injective (of fun a k => coeff (Finsupp.single k 1) (Z a)).mulVec ∧
      AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (ex s.H (-W') * c.map MvPowerSeries.C * ex s.H W) ∧
      ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → TrdegGeneralTypeCondition (X ^ c₂) ((W i).coeff ν) ∧ TrdegGeneralTypeCondition (X ^ c₂) ((W' i).coeff ν) := by
  obtain ⟨c₃, cardDistinct⟩ := cardDistinct D cr
  obtain ⟨c₂, finsuppLapply_3⟩ := finsuppLapply_3 D cr
  obtain ⟨c₄, c0, nu⟩ := ackBound c₁ c₂ c₃
  choose ce condInr using fun d => condInr d 3
  choose cjImpl mvPowerSeriesDegree using fun d => mvPowerSeriesDegree D _ s K N g d 3 fd
  refine ⟨∑ d ∈ Finset.range (s.s.N + 1), c₄ * (ce d + 1) * cjImpl d,
    fun ξ y E k η U t Λ q c B n θ X on hi ho A de q1Impl q2Impl hk f e x1 x2Impl powBoundInProof_2 => ?_⟩
  obtain ⟨I, ψ, ψ', W, W', Z, m, m', hI, l, inj, f1, f2, hR⟩ := fl D _ s K N g ξ y E Λ q c n θ on q1Impl q2Impl hk f e
  obtain ⟨w1Impl, w2Impl, -⟩ := primeInProof D s U t y Λ _ A
  obtain ⟨n0, hf⟩ := modelMulZeroNe on
  have hValuePos_3 := ho.1
  have mvPolynomialInProof : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have logLeSubmodule : 2 ≤ X := by linarith
  have injectiveNeSubmatrix : X ≤ X ^ c₄ := le_self_pow₀ (by linarith) c0.ne'
  have nu := nu X _ B n logLeSubmodule (add_nonneg mvPolynomialInProof hValuePos_3) x1 x2Impl powBoundInProof_2
  have p := hk.1
  have cardDistinct := cardDistinct y k η U θ (B + n + (B + 3 * n ^ 2 + 2) ^ c₂) B n ((B + 3 * n ^ 2 + 2) ^ c₂) g.i g.i
  rw [← w2Impl] at cardDistinct
  have key : ∀ o (ν : _ →₀ ℕ), ν.degree ≤ 3 → TrdegGeneralTypeCondition ((X ^ c₄) ^ (ce (matrixIdentity_10 s Λ) + 1)) ((Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f) o).coeff ν) := fun o ν d => by
    classical
    let J : Option (Fin (matrixIdentity_10 s Λ)) → _ := (·.elim o fun i => .inl (I i))
    obtain ⟨P, P0, colIdentityMemValuationSubring, BinaryPolynomialImpl, subIff⟩ := cardDistinct (fun i => .X (J (finSuccEquiv _ i))) hi ho (submoduleSpanInduction A.1.1) de hk.2.1 ⟨p, (isUnit_det_of_right_inverse
      (mulEqOne_3 hk)).ne_zero, let ⟨_, _, _, _, ⟨A, a⟩, B, b⟩ := addIff_2.1 hk; ⟨A, B, a, b⟩⟩ (finsuppLapply_3 y U B _ A.1.1 de A.1.2.2.2.2 (by positivity)
      (dvd_mul_right _ _)) le_rfl fun i => ⟨by rw [MvPolynomial.totalDegree_X]; omega, fun μ => by
        rw [MvPolynomial.coeff_X']; split_ifs <;> simp only [abs_one, abs_zero] <;> omega⟩
    have r := hR (.X (.inl g.i) * .X (.inr g.i) * P.rename fun i => J (finSuccEquiv _ i)) fun Z w l L => L.2.mono fun z h => by
      show MvPolynomial.eval _ _ = 0
      rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_rename, mul_eq_zero, or_iff_not_imp_left]
      intro b
      have := subIff _ (w1Impl ⟨_, rightNeZeroOfMulMatrixIff l z, h⟩) (div_ne_zero_iff.1 (left_ne_zero_of_mul b)).1 (div_ne_zero_iff.1 (right_ne_zero_of_mul b)).1
      simp only [MvPolynomial.aeval_X] at this
      exact this
    have u : ∀ {ψ W}, BaseIntNotPairCases (d := matrixIdentity_10 s Λ) s g ξ ψ W → ψ (g.f g.i) ≠ 0 := fun m e => by simpa [e, hf, n0] using m.pt.1 (g.f g.i)
    simp only [map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, Function.comp, mul_eq_zero, u m, u m', false_or,
      MvPolynomial.aeval_rename] at r
    obtain ⟨a, a0, ha⟩ := ho.2
    refine hsCard (condInr _ _ (fun i => ξ (g.f (I i))) _ (P.rename (finSuccEquiv _)) (logLeSubmodule.trans injectiveNeSubmatrix) ((map_ne_zero_iff _
      (MvPolynomial.rename_injective _ (Equiv.injective _))).2 P0) (((Nat.cast_le.2 (P.totalDegree_rename_le _)).trans colIdentityMemValuationSubring).trans nu)
      (fun μ => ?_) (fun i => hsCard ⟨_, mul_ne_zero a0 n0, (ha _).2, by
        rw [hf, mul_assoc, mul_div_cancel₀ _ n0]; exact (ha _).2⟩ (by linarith)) ?_ ν d) (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
    · obtain ⟨μ, rfl⟩ := Finsupp.mapDomain_surjective (finSuccEquiv _).surjective μ
      rw [MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _)]; exact PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mono (BinaryPolynomialImpl μ) nu
    · rw [MvPolynomial.aeval_rename, ← r]
      refine congrArg (MvPolynomial.aeval · P) (funext fun i => ?_)
      simp only [Function.comp]
      cases finSuccEquiv _ i
      exacts [rfl, (hI _).symm]
  have b : ((X ^ c₄) ^ (ce (matrixIdentity_10 s Λ) + 1)) ^ cjImpl (matrixIdentity_10 s Λ) ≤ X ^ ∑ d ∈ Finset.range (s.s.N + 1), c₄ * (ce d + 1) * cjImpl d := by
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact pow_le_pow_right₀ (by linarith) (Finset.single_le_sum (f := fun d => c₄ * (ce d + 1) * cjImpl d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le ((Finite.card_subtype_le _).trans_eq (Nat.card_fin _)))))
  have mvPowerSeriesDegree := fun ψ W => mvPowerSeriesDegree (matrixIdentity_10 s Λ) _ ξ ψ W ((logLeSubmodule.trans injectiveNeSubmatrix).trans (le_self_pow₀ (by linarith) (ce (matrixIdentity_10 s Λ)).succ_ne_zero)) ((g.all ξ).1 ⟨y, E, on⟩)
  exact ⟨W, W', Z, m.low.1, m'.low.1, l, m.low.2, inj, f1, f2, fun i ν d => ⟨hsCard (mvPowerSeriesDegree _ _ m (fun j => key (.inl j)) i ν d) b,
    hsCard (mvPowerSeriesDegree _ _ m' (fun j => key (.inr j)) i ν d) b⟩⟩
theorem submoduleEqM {A : Type} [CommRing A] (G : TwoFamGenSymData s.H s.μ A) {k : FlipCondition s.s.N A} {Z Z' : MatrixMvPolynomialCondition s.s.N A} (a : DerivationSubmoduleDiagonalCondition s.H ⊤ k) (l : SubmoduleCondition s.H s.μ ⊤ Z)
    (l' : SubmoduleCondition s.H s.μ ⊤ Z') (f : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (ex s.H (-Z) * k)) (f' : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (ex s.H (-Z') * k)) : Z = Z' := by
  have n : ∀ {Z : MatrixMvPolynomialCondition s.s.N A}, SubmoduleCondition s.H s.μ ⊤ Z → SubmoduleCondition s.H s.μ ⊤ (-Z) := fun l i e => l i (neg_ne_zero.1 e)
  have b : SubmoduleCondition s.H s.μ ⊤ (-Z + Z') := submoduleInProof_32.add (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ (⊤ : ChevalleyGroups.LtImpl s.l)}) (n l) l'
  have := G.matrixEqZero_33 (aIdentityAddMem (k := ex s.H (-Z + Z')) f' (analyticAtGtDet (addMemIsUnitNonsingInvIff (G.submoduleIsUnitIffIsUnitDet (n l')) a)).isRegular (by
    rwa [← mul_assoc, ← G.addEqMul b (n l'), add_neg_cancel_right]))
  rwa [G.addIdentity_65 b, mulVec_add, G.matrixEqZero_42, matrixEqZ b, zero_add, neg_add_eq_zero] at this

theorem affineHeightImpl (ch : PureShimura.N.EqvSymCondition) : MvPolynomialFiniteDimensional := by
  intro S cardDistinct finsuppLapply_3 ta _ primeInProof valuationLtIsAlgebraic gt condInr fl mvPowerSeriesDegree li D G _ cr
  have existsCastSubmatrix := G.addGtCard.2.2.2
  obtain ⟨c₁, ta⟩ := ta D
  choose c₂ co using fun g => sMemEval (s := G.tosubmoduleInProof_7) cardDistinct finsuppLapply_3 primeInProof condInr fl mvPowerSeriesDegree cr g existsCastSubmatrix.fin.2.1 c₁
  obtain ⟨c₃, b3Impl⟩ := (existsCastSubmatrix.fin.1.image c₂).bddAbove
  obtain ⟨c₄, li⟩ := li G.tosubmoduleInProof_7 fun a h => by
    obtain ⟨g, -, ξ, E, on⟩ := existsCastSubmatrix.gen D.y₀ (mem_connectedComponentIn D.mem)
    obtain ⟨n, l, f, e, -⟩ := oneLtLog (matrixInProof_248 (s := G.tosubmoduleInProof_7) on)
    have a := (valuationLtOne _).existsCharZeroIsAlgClosed.submoduleIsUnitIffIsUnitDet l
    exact gMemA ch (matrixInProof_249 (matrixInProof_248 on) (isAlgebraicValuation a).1 (insertDistinct f (analyticAtGtDet a))) (by
      rw [← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (analyticAtGtDet a), one_mulVec]) h
  refine ⟨(c₃ + 1) * c₄ + 0 + 1, fun g hg ξ y E k η U t B on hi ho ge de tb => ?_⟩
  have p := matrixInProof_248 (s := G.tosubmoduleInProof_7) on
  obtain ⟨q, q1Impl, q2Impl, Λ, A⟩ := valuationLtIsAlgebraic D _ E y p U t ge
  have q1Impl := submonoidAddMem q1Impl
  obtain ⟨θ, n, n1, T⟩ := ta y p.1 t B tb (polynomialNeEval ge)
  obtain ⟨f, c, c1, c2, e, hc⟩ := polynomialMvPolynomial T p (polynomialNeEval ge)
  have hValuePos_3 := ho.1
  have mvPolynomialInProof : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have constantZeroImpl : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have n1 : (n : ℝ) ≤ (Module.finrank ℚ k + η + B + 2) ^ c₁ :=
    (show (n : ℝ) ≤ (B + 2) ^ c₁ by exact_mod_cast n1).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  obtain ⟨W, _, Z, w1Impl, -, z1Impl, w2Impl, z2Impl, f1, -, h1⟩ := co g ξ y E k η U t Λ q c B n θ _ on hi ho A de q1Impl.1 q2Impl T.1 f e (by linarith)
    (by linarith) n1
  obtain ⟨V, V', Y, v1, v2, y1Impl, v3, y2, f2, f3Impl, h2⟩ := co g ξ y E k η ⊤ 0 ⊤ c c 1 n θ _ on hi ho (castZeroZeroMulVec (matrixInProof_249 p c1 c2))
    ⟨one_pos, fun a => ⟨a, trivial, fun _ _ => by simp⟩⟩ c1 c2 T.1 f e (by linarith) (by push_cast; linarith) n1
  have logLeSubmodule : (2 : ℝ) ≤ Module.finrank ℚ k + η + B + 2 := by linarith
  generalize (Module.finrank ℚ k + η + B + 2 : ℝ) = X at h1 h2 logLeSubmodule ⊢
  have b := aLePow_13 logLeSubmodule le_rfl ((b3Impl ⟨g, hg, rfl⟩).trans c₃.le_succ)
  have hMap_6 := logLeSubmodule.trans (le_self_pow₀ (by linarith) c₃.succ_ne_zero)
  have c0 : ∀ {d Λ q} {W Z : MatrixMvPolynomialCondition G.s.N (MvPowerSeries (Fin d) ℂ)}, IsUnitCondition G.H.L q → AddSubgroupMonoEqZeroOfNegEqZeroOf G.H G.μ q → SubmoduleCondition G.H G.μ Λ Z →
      (∀ i, (W i).constantCoeff = 0) → AddSubgroupMonoEqZeroOfNegEqZeroOf G.H G.μ (ex G.H (-Z) * q.map MvPowerSeries.C * ex G.H W) →
      ∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0 := fun {d Λ q W Z} a b l w f i => ⟨w i, by
    have G' := (valuationLtOne G.tosubmoduleInProof_7).map (MvPowerSeries.C (σ := Fin d))
    have f := kerRange f MvPowerSeries.constantCoeff
    rw [Matrix.map_mul, Matrix.map_mul, G'.expIdentity_6, G'.expIdentity_6, show _ ∘ W = 0 from funext w, valueNeZero_15, mul_one] at f
    exact congrFun (submoduleEqM (Z := MvPowerSeries.constantCoeff ∘ Z) (Z' := 0) (valuationLtOne _) (coeffGt a) (fun i e => ⟨(l i fun z => e (by simp [z])).1, trivial⟩)
      (fun _ e => (e rfl).elim) f (by rwa [neg_zero, valueNeZero_15, one_mul])) i⟩
  have G' := (valuationLtOne G.tosubmoduleInProof_7).map (MvPowerSeries.C (σ := Fin (matrixIdentity_10 G.tosubmoduleInProof_7 ⊤)))
  obtain rfl := submoduleEqM G' (addMemIsUnitNonsingInvIff (aevalIdentity_7 (coeffGt c1) _) (G'.submoduleIsUnitIffIsUnitDet v1)) y1Impl v2 (mul_assoc _ _ (ex G.H V) ▸ f2) (mul_assoc _ _ (ex G.H V) ▸ f3Impl)
  obtain ⟨L, l1, l2Impl⟩ := (li _ Λ q W Z hMap_6 q1Impl.1 w1Impl z1Impl (c0 q1Impl.1 q2Impl z1Impl w2Impl f1) z2Impl f1 fun i ν d => hsCard (h1 i ν d).1 b).1
  have analyticAtInProof := (li _ ⊤ c V Y hMap_6 c1 v1 y1Impl (c0 c1 c2 y1Impl v3 f2) y2 f2 fun i ν d => hsCard (h2 i ν d).1 b).2 rfl
    fun i ν d => hsCard (h2 i ν d).2 b
  rw [← pow_mul] at analyticAtInProof l1
  refine ⟨![c - 1, L], Fin.forall_fin_two.2 ⟨fun i j => ?_, fun i j => hsCard (l1 i j) (aLePow_13 logLeSubmodule le_rfl (Nat.le_succ _))⟩, fun z => by
    rw [mulVecIff gt A q1Impl.1, hc, l2Impl]; exact Fin.forall_fin_two (p := fun l => ![c - 1, L] l *ᵥ z = 0).symm⟩
  refine hsCard (sub_eq_add_neg (c i j) _ ▸ addIdentity_46 (B' := 0) (analyticAtInProof i j) (mvPolynomialIdentity_67 (oneNeZeroMono ⟨?_, fun σ => ?_⟩ le_rfl)))
    ((add_zero (X ^ _)).symm ▸ linearMapAddApply logLeSubmodule le_rfl (pow_zero X).ge) <;> rw [one_apply] <;> split_ifs <;>
    simp [isIntegral_one, isIntegral_zero]

end PureShimura.PowerSeriesExpansions.hMap_17
