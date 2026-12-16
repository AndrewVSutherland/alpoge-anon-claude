import P.PureShimuraVarieties.AdicGaloisImages.ForAllDataValuationSubringCondition
import P.SpecialClosureComplexity.AdicRootDecompositions.ArithmeticAction

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.CardPiConstApprLtTheory
open Matrix IsUltrametricDist PureShimura.E.IsRegularIsAdicCompleteCondition PureShimura.L

theorem intermediateFieldEqTop_3 {K E F : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] (f : E →ₗ[K] F) :
    ∃ g : F →ₗ[K] E, ∀ x, f (g (f x)) = f x := by
  obtain ⟨a, ha⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨b, hb⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  exact ⟨a ∘ₗ b, fun x => congrArg Subtype.val ((LinearMap.congr_fun ha _).trans (LinearMap.congr_fun hb (f.rangeRestrict x)))⟩
theorem degreeEqPow {K E F G : Type} [NontriviallyNormedField K] [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace K E]
    [NormedAddCommGroup F] [NormedSpace K F] [NormedAddCommGroup G] [NormedSpace K G] [FiniteDimensional K F] [FiniteDimensional K G]
    (Φ : E →ₗ[K] F) (Λ : F →ₗ[K] G) (h : ∀ D, Λ D = 0 → ∃ e, Φ e = D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ D, ∃ e, ‖e‖ ≤ C * ‖D‖ ∧ ‖D - Φ e‖ ≤ C * ‖Λ D‖ := by
  obtain ⟨P, p⟩ := intermediateFieldEqTop_3 Λ
  obtain ⟨Q, q⟩ := intermediateFieldEqTop_3 Φ
  obtain ⟨a, a0, ha⟩ := (Q ∘ₗ (.id - P ∘ₗ Λ)).toContinuousLinearMap.bound
  obtain ⟨b, b0Impl, hb⟩ := P.toContinuousLinearMap.bound
  refine ⟨1 + a + b, by linarith, fun D => ⟨Q (D - P (Λ D)), (ha D).trans (by gcongr; linarith), ?_⟩⟩
  obtain ⟨e, k⟩ := h (D - P (Λ D)) (by rw [map_sub, p, sub_self])
  rw [← k, q, k, sub_sub_cancel]
  exact (hb _).trans (by gcongr; linarith)
theorem normLeR_11 {A : Type} [SeminormedAddCommGroup A] [IsUltrametricDist A] {a b : A} {r : ℝ} (p : ‖a‖ ≤ r) (q : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (norm_add_le_max a b).trans (max_le p q)
theorem triImpl {𝔸 : Type} [NormedRing 𝔸] [IsUltrametricDist 𝔸] {A B a b : 𝔸} {ε η : ℝ} (l : ε ≤ η) (s : η * η ≤ ε) (p : ‖A - 1 - a‖ ≤ ε)
    (q : ‖B - 1 - b‖ ≤ ε) (p' : ‖a‖ ≤ η) (q' : ‖b‖ ≤ η) : ‖A * B - 1 - (a + b)‖ ≤ ε := by
  rw [show A * B - 1 - (a + b) = A - 1 - a + (B - 1 - b) + (A - 1 - a + a) * (B - 1 - b + b) by noncomm_ring]
  exact normLeR_11 (normLeR_11 p q) ((norm_mul_le _ _).trans ((mul_le_mul (normLeR_11 (p.trans l) p') (normLeR_11 (q.trans l) q') (norm_nonneg _)
    ((norm_nonneg _).trans p')).trans s))

variable {l : ℕ} [Fact l.Prime] {n : ℕ} {L : LieLattice n} {T : FlipCondition n ℚ_[l]}
theorem vEqZero (N : adjoinFiniteDimensional n ℚ_[l]) (s : ∀ x ∈ N, T *ᵥ x ∈ N) (h : ∃ a, T *ᵥ a - a ∉ N) : ∃ (d : ℕ) (β : (Fin d → ℚ_[l]) →ₗ[ℚ_[l]] MatrixMvPolynomialCondition n ℚ_[l]),
    d < Module.finrank ℚ_[l] (MatrixMvPolynomialCondition n ℚ_[l] ⧸ N) ∧ (∀ t, T *ᵥ β t = β t ∧ ‖β t‖ ≤ sumAddTsumNatAdd l ^ 2 * ‖t‖) ∧ ∀ y, T *ᵥ y = y → ∃ t, y - β t ∈ N := by
  obtain ⟨W, w⟩ : ∃ W : adjoinFiniteDimensional n ℚ_[l], ∀ y, y ∈ W ↔ T *ᵥ y = y := ⟨LinearMap.eqLocus T.mulVecLin .id, fun _ => Iff.rfl⟩
  obtain ⟨a, ha⟩ := (N.mkQ ∘ₗ W.subtype).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  have e := (Module.finBasis ℚ_[l] (LinearMap.range (N.mkQ ∘ₗ W.subtype))).equivFun
  obtain ⟨C, -, c⟩ := (W.subtype ∘ₗ a ∘ₗ e.symm.toLinearMap).toContinuousLinearMap.bound
  obtain ⟨k, hk⟩ := (evalEqZero_8 (l := l) C (pow_pos (tendstoGtAtTop (l := l)) 2)).exists
  refine ⟨_, (l : ℚ_[l]) ^ k • W.subtype ∘ₗ a ∘ₗ e.symm.toLinearMap, Submodule.finrank_lt fun t => ?_,
    fun t => ⟨(w _).1 (W.smul_mem _ (Subtype.prop _)), ?_⟩,
    fun y p => ⟨((l : ℚ_[l]) ^ k)⁻¹ • e ((N.mkQ ∘ₗ W.subtype).rangeRestrict ⟨y, (w y).2 p⟩), ?_⟩⟩
  · obtain ⟨x, h⟩ := h
    obtain ⟨y, p⟩ := t.ge (Submodule.mem_top (x := N.mkQ x))
    replace p : y.1 - x ∈ N := (Submodule.Quotient.eq N).1 p
    exact h (by simpa [mulVec_sub, (w _).1 y.2] using sub_mem p (s _ p))
  · rw [LinearMap.smul_apply, norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (c t) (by positivity)).trans (mul_assoc _ C _ ▸ mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))
  · rw [map_smul, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ analyticAtInProof), one_smul, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
    exact (Submodule.Quotient.eq N).1 (congrArg Subtype.val (LinearMap.congr_fun ha
      ((N.mkQ ∘ₗ W.subtype).rangeRestrict ⟨y, (w y).2 p⟩))).symm
theorem commuteIdentity (hT : MvPolynomialIsHomogeneousCondition L T) {y : MatrixMvPolynomialCondition n ℚ_[l]} (h : ‖y‖ ≤ sumAddTsumNatAdd l ^ 2) (f : T *ᵥ y = y) : adjugateMatrix L (factorialInProof_137 (ad L _ y)) ∧
    (factorialInProof_137 (ad L _ y))⁻¹ = factorialInProof_137 (-ad L _ y) ∧ factorialInProof_137 (ad L _ y) * factorialInProof_137 (-ad L _ y) = 1 ∧ Commute (factorialInProof_137 (ad L _ y)) T :=
  have k := (normBoundInProof_93 L y).trans h
  have a := adjugateMatrixEqFactorial L k fun x => (mulIdentity_3 y x).symm
  ⟨a.1, a.2, factorialEqOne_7 k, commuteFactorial k ((hT y).trans (by rw [f])).symm⟩

theorem countableSubmodule : ForAllDataValuationSubringCondition_3 := by
  classical
  intro n L l _ 𝔥 T ⟨J, hJImpl⟩ hT _ hh ha
  obtain ⟨d, β, hd, b1Impl, b2Impl⟩ := vEqZero _ (submoduleMemIInfMem L hT hh) ha
  obtain ⟨K, K1, A⟩ := degreeEqPow (matrixInProof_14 L ℚ_[l] ∘ₗ β.coprod (inlEqMvPolynomial L 𝔥 ⊓ LinearMap.eqLocus T.mulVecLin .id).subtype)
    (LinearMap.prod (LinearMap.pi fun i => LinearMap.mulRight ℚ_[l] (ad L _ (Pi.single i 1)) - LinearMap.mulLeft ℚ_[l] (ad L _ (Pi.single i 1)) -
      matrixInProof_14 L _ ∘ₗ toFunMapAdd_7 (Pi.single i 1)) (LinearMap.mulRight ℚ_[l] T - LinearMap.mulLeft ℚ_[l] T)) fun D z => by
    obtain ⟨y, e⟩ := existsIsUnitTraceLinearMap hJImpl (δ := D) (AdicIndexBounds.WeilRestrictionEmbeddings.natDegreeNeEval _ (by simp [valueEqZero]) (fun x y p q => by
      rw [mulVec_add, addIdentity_2, addIdentity_2, p, q]; noncomm_ring) fun i t => by
        rw [mulVec_smul, matrixMapSmulEq, matrixMapSmulEq, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
        exact congrArg _ (sub_eq_zero.1 (congrFun (congrArg Prod.fst z) i)).symm)
    subst e
    have f : T *ᵥ y = y := injectiveLieAlgebra hJImpl (hT.1.mul_right_cancel ((hT.2 y).symm.trans (sub_eq_zero.1 (congrArg Prod.snd z)).symm))
    obtain ⟨t, m⟩ := b2Impl y f
    exact ⟨(t, ⟨_, m, show T *ᵥ _ = _ by rw [mulVec_sub, f, (b1Impl t).1]; rfl⟩), congrArg (ad L _) (add_sub_cancel _ _)⟩
  have p0 := valuePos_161 (l := l)
  have p1 := (oneStrictBound_20 (l := l)).le
  obtain ⟨δ₀, d0, d1⟩ : ∃ δ₀, 0 < δ₀ ∧ K * (K * δ₀) = sumAddTsumNatAdd l ^ 2 * sumAddTsumNatAdd l := ⟨sumAddTsumNatAdd l ^ 2 * sumAddTsumNatAdd l / K / K, by positivity, by field_simp⟩
  have p2 : sumAddTsumNatAdd l ^ 2 ≤ 1 := pow_le_one₀ p0.le p1
  have d2 : K * δ₀ ≤ sumAddTsumNatAdd l ^ 2 := (le_mul_of_one_le_left (by positivity) K1).trans (d1.trans_le (mul_le_of_le_one_right (by positivity) p1))
  have prodEvalIdentity {t} (h : ‖t‖ ≤ 1) : ‖β t‖ ≤ sumAddTsumNatAdd l ^ 2 := (b1Impl t).2.trans (mul_le_of_le_one_right (by positivity) h)
  have cardGtPts {t t' τ} (hOneBound_28 : τ ≤ 1) (h : ‖t‖ ≤ τ) (h' : ‖t'‖ ≤ τ) : ‖ad L _ (β (t - t'))‖ ≤ ‖t - t'‖ ∧
      ‖factorialInProof_137 (-ad L _ (β t')) * factorialInProof_137 (ad L _ (β t)) - 1 - ad L _ (β (t - t'))‖ ≤ τ * ‖t - t'‖ := by
    have k := (normBoundInProof_93 L _).trans ((b1Impl (t - t')).2.trans (mul_le_of_le_one_left (norm_nonneg _) p2))
    have := factorialLeNorm (mul_le_of_le_one_right (by positivity) hOneBound_28) ((normBoundInProof_93 L _).trans ((b1Impl t').2.trans (by gcongr)))
      ((normBoundInProof_93 L _).trans ((b1Impl t).2.trans (by gcongr)))
    rw [← subIdentity, ← map_sub, inv_pow, inv_mul_cancel_left₀ (by positivity)] at this
    exact ⟨k, this.trans (mul_le_mul_of_nonneg_left k ((norm_nonneg _).trans h))⟩
  have I (g) (g1 : MvPolynomialIsHomogeneousCondition L g) (g2 : Commute g T) (continuousLinearMapInProof : ‖g - 1‖ ≤ δ₀) (m : ℕ) : ∃ t z h, ‖t‖ ≤ K * δ₀ ∧ MvPolynomialIsHomogeneousCondition L z ∧ Commute z T ∧
      ‖z - 1‖ ≤ sumAddTsumNatAdd l ^ m * δ₀ ∧ ‖h‖ ≤ 1 ∧ (∀ a ∈ 𝔥, h *ᵥ a ∈ 𝔥) ∧ g = factorialInProof_137 (ad L _ (β t)) * z * h := by
    induction m with
    | zero => exact ⟨0, g, 1, by rw [norm_zero]; positivity, g1, g2, by simpa using continuousLinearMapInProof, normLeOneInProof_16, by simp, by simp [valueEqZero, factorialEqOne_5]⟩
    | succ m ih =>
      obtain ⟨t, z, h, t1, z1Impl, z2Impl, powMemAddSubmonoid, h1, h2, e⟩ := ih
      rw [pow_succ', mul_assoc]
      have δ0 : 0 < sumAddTsumNatAdd l ^ m * δ₀ := by positivity
      have naturalInProof_38 : K * (sumAddTsumNatAdd l ^ m * δ₀) ≤ K * δ₀ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left d0.le (pow_le_one₀ p0.le p1)) (by positivity)
      generalize sumAddTsumNatAdd l ^ m * δ₀ = δ at *
      obtain ⟨⟨s, w, w1Impl, w2Impl⟩, a1, a2⟩ := A (z - 1)
      obtain ⟨s1, submoduleExpSym : ‖w‖ ≤ _⟩ := norm_prod_le_iff.1 (a1.trans (mul_le_mul_of_nonneg_left powMemAddSubmonoid (by positivity)))
      have n1 : K * δ₀ * (K * δ) ≤ sumAddTsumNatAdd l ^ 2 * (sumAddTsumNatAdd l * δ) := le_of_eq (by linear_combination δ * d1)
      have n2Impl := n1.trans (mul_le_of_le_one_left (by positivity) p2)
      have toNNRealSubmodule : K * δ * (K * δ) ≤ K * δ₀ * (K * δ) := by gcongr
      have powBoundInProof_3 : sumAddTsumNatAdd l * δ ≤ K * δ := by gcongr; exact p1.trans K1
      have t2 := normLeR_11 t1 (s1.trans naturalInProof_38)
      have submoduleInProof_20 := submoduleExpSym.trans (naturalInProof_38.trans d2)
      have hValuationEqMax := (normBoundInProof_93 L w).trans submoduleExpSym
      obtain ⟨x1, -, -, x2Impl⟩ := commuteIdentity hT.2 (prodEvalIdentity (t1.trans (d2.trans p2))) (b1Impl t).1
      obtain ⟨y1Impl, -, hRLeY, y2⟩ := commuteIdentity hT.2 (y := -β (t + s)) (norm_neg (β _) ▸ prodEvalIdentity (t2.trans (d2.trans p2))) (by rw [mulVec_neg, (b1Impl _).1])
      obtain ⟨u1, -, wittVector, primrecGtUnpair⟩ := commuteIdentity hT.2 (y := -w) (norm_neg w ▸ submoduleInProof_20) (by rw [mulVec_neg]; exact congrArg _ w2Impl)
      rw [matrixMapNegEq] at y1Impl y2 hRLeY u1 primrecGtUnpair wittVector
      rw [neg_neg] at hRLeY wittVector
      obtain ⟨c1, c2⟩ := cardGtPts (d2.trans p2) t1 t2
      rw [sub_add_cancel_left, norm_neg] at c1 c2
      refine ⟨t + s, factorialInProof_137 (-ad L _ (β (t + s))) * factorialInProof_137 (ad L _ (β t)) * z * factorialInProof_137 (-ad L _ w), factorialInProof_137 (ad L _ w) * h, t2,
        ((MvPolynomialIsHomogeneousCondition.mul y1Impl.1.2 x1.1.2).mul z1Impl).mul u1.1.2, ((y2.mul_left x2Impl).mul_left z2Impl).mul_left primrecGtUnpair, ?_,
        (nlImpl (factorialLeOne_2 (hValuationEqMax.trans (naturalInProof_38.trans d2))) h).trans h1, fun a m => ?_, ?_⟩
      · have k : ‖z - 1 - ad L _ (β s + w)‖ ≤ sumAddTsumNatAdd l * δ := a2.trans (le_trans (mul_le_mul_of_nonneg_left (norm_prod_le_iff.2
          ⟨(pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ δ * (K * δ))).2 fun i => ?_, ?_⟩) (by positivity))
          (mul_assoc K δ _ ▸ toNNRealSubmodule.trans n2Impl))
        · have := triImpl powBoundInProof_3 (toNNRealSubmodule.trans n2Impl) (c2.trans ((by gcongr : _ ≤ K * δ₀ * (K * δ)).trans n2Impl)) k (c1.trans s1)
            ((normBoundInProof_93 L _).trans (normLeR_11 ((b1Impl s).2.trans ((mul_le_of_le_one_left (norm_nonneg _) p2).trans s1)) submoduleExpSym))
          rw [← addIdentity_2, map_neg, neg_add_cancel_left] at this
          simpa only [add_neg_cancel, sub_zero] using triImpl powBoundInProof_3 (toNNRealSubmodule.trans n2Impl) this ((factorialLeNorm_2 (A := -ad L _ w)
            (norm_neg (ad L _ w) ▸ hValuationEqMax.trans (naturalInProof_38.trans d2))).trans (by
              rw [norm_neg, inv_pow, inv_mul_le_iff₀ (by positivity), sq ‖_‖]
              exact (mul_self_le_mul_self (norm_nonneg _) hValuationEqMax).trans (toNNRealSubmodule.trans n1))) hValuationEqMax (norm_neg (ad L _ w) ▸ hValuationEqMax)
        · change ‖(z - 1) * ad L _ (Pi.single i 1) - ad L _ (Pi.single i 1) * (z - 1) - ad L _ ((z - 1) *ᵥ Pi.single i 1)‖ ≤ _
          rw [show (z - 1) * ad L _ (Pi.single i 1) - ad L _ (Pi.single i 1) * (z - 1) - ad L _ ((z - 1) *ᵥ Pi.single i 1) =
            ad L _ ((z - 1) *ᵥ Pi.single i 1) * (z - 1) by rw [sub_mulVec, one_mulVec, subIdentity, sub_mul z, z1Impl]; noncomm_ring]
          exact (norm_mul_le _ _).trans (mul_le_mul ((normBoundInProof_93 L _).trans ((normBoundInProof_103 _ _).trans (by simpa [Pi.norm_single] using powMemAddSubmonoid)))
            (powMemAddSubmonoid.trans (le_mul_of_one_le_left δ0.le K1)) (norm_nonneg _) δ0.le)
        · change ‖(z - 1) * T - T * (z - 1)‖ ≤ _
          rw [(z2Impl.sub_left (Commute.one_left T)).eq, sub_self, norm_zero]; positivity
      · rw [← mulVec_mulVec]
        refine factorialMemV_2 (hValuationEqMax.trans (naturalInProof_38.trans d2)) 𝔥 (fun v p => ?_) _ (h2 a m)
        rw [mulVecDotProductEq]; exact neg_mem ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 w1Impl v) p)
      · simp only [← mul_assoc]
        rw [mul_eq_one_comm.1 hRLeY, one_mul, mul_assoc _ _ (factorialInProof_137 (ad L _ w)), wittVector, mul_one, e]
  obtain ⟨s₀, s1, s2, s3Impl⟩ := Metric.finite_approx_of_totallyBounded ((isCompact_closedBall (0 : FlipCondition n ℚ_[l]) 1).totallyBounded.subset
    (s₁ := {g | adjugateMatrix L g ∧ Commute g T}) fun g m => mem_closedBall_zero_iff.2 ((normLeHouse zero_le_one).2 m.1.2.1)) δ₀ d0
  refine ⟨s2.toFinset.card, fun m => ⟨(s2.toFinset ×ˢ Finset.univ).image fun p : _ × (Fin d → Fin (l ^ m)) =>
    p.1 * factorialInProof_137 (ad L _ (β fun i => (p.2 i : ℕ))), Finset.card_image_le.trans ?_, fun g g1 g2 => ?_⟩⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : l.Prime).pos (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨u, m₀, wittVector⟩ := Set.mem_iUnion₂.1 (s3Impl ⟨g1, g2⟩)
  obtain ⟨u1, primrecGtUnpair⟩ := s1 m₀
  have u4 := mul_nonsing_inv u ((isUnit_iff_isUnit_det u).1 u1.1.1)
  have hNLeT_2 := (normLeHouse zero_le_one).2 u1.2.2
  obtain ⟨t, z, h, t1, -, -, powMemAddSubmonoid, h1, h2, e⟩ := I (u⁻¹ * g) ((MvPolynomialIsHomogeneousCondition.fderivIdentity u1.1.2 u4).mul g1.1.2) (Commute.mul_left
    (Commute.units_inv_left (u := ⟨u, u⁻¹, u4, mul_eq_one_comm.1 u4⟩) primrecGtUnpair) g2) (by
      rw [← mul_eq_one_comm.1 u4, ← mul_sub]; exact (nlImpl hNLeT_2 _).trans (mem_ball_iff_norm.1 wittVector).le) m
  replace t1 := t1.trans (d2.trans p2)
  replace powMemAddSubmonoid := powMemAddSubmonoid.trans (mul_le_of_le_one_right (by positivity) ((le_mul_of_one_le_left d0.le K1).trans (d2.trans p2)))
  choose a a1 using fun i => show ∃ a : Fin (l ^ m), ‖t i - (a : ℕ)‖ ≤ sumAddTsumNatAdd l ^ m from ⟨⟨_, PadicInt.appr_lt
    ⟨t i, (norm_le_pi_norm t i).trans t1⟩ m⟩, powIdentity_308 (l := l) m ▸ (PadicInt.norm_le_pow_iff_mem_span_pow _ m).2 (PadicInt.appr_spec m _)⟩
  have a2 : ‖fun i => ((a i : ℕ) : ℚ_[l])‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => normLeOneInProof_12 _
  have a3 : ‖t - fun i => ((a i : ℕ) : ℚ_[l])‖ ≤ sumAddTsumNatAdd l ^ m := (pi_norm_le_iff_of_nonneg (by positivity)).2 a1
  obtain ⟨x1, x2Impl, -, -⟩ := commuteIdentity hT.2 (prodEvalIdentity a2) (b1Impl _).1
  obtain ⟨c1, c2⟩ := cardGtPts le_rfl t1 a2
  have o {y : FlipCondition n ℚ_[l]} (h : ‖y - 1‖ ≤ sumAddTsumNatAdd l ^ m) : ‖y‖ ≤ 1 := sub_add_cancel y 1 ▸ normLeR_11 (h.trans (pow_le_one₀ p0.le p1)) normLeOneInProof_16
  have c3Impl := normLeR_11 (c2.trans ((one_mul _).trans_le a3)) (c1.trans a3)
  rw [sub_add_cancel] at c3Impl
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product (s2.mem_toFinset.2 m₀) (Finset.mem_univ a)),
    ⟨⟨u1.1.1.mul x1.1.1, MvPolynomialIsHomogeneousCondition.mul u1.1.2 x1.1.2⟩, (normLeHouse zero_le_one).1 ((nlImpl ((normLeHouse zero_le_one).2 u1.2.1) _).trans ((normLeHouse zero_le_one).2 x1.2.1)),
      (normLeHouse zero_le_one).1 ?_⟩, ?_⟩ <;> rw [Matrix.mul_inv_rev]
  · exact (finrankEqProd hNLeT_2 _).trans ((normLeHouse zero_le_one).2 x1.2.2)
  · rw [x2Impl, mul_assoc, e, mul_assoc, ← mul_assoc]
    exact matrixInProof_687 (o c3Impl) ((finrankEqProd h1 z).trans (o powMemAddSubmonoid)) (matrixInProof_606 _ c3Impl) (matrixInProof_687 (o powMemAddSubmonoid) h1 (matrixInProof_606 _ powMemAddSubmonoid) (matrixInProof_588 _ _ h2))

theorem logLeFinrank : BinaryPolynomialTopCondition := InfDistCondition countableSubmodule
end PureShimura.SpecialClosureComplexity.CardPiConstApprLtTheory
