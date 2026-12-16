import P.SpecialClosureComplexity.AuxiliaryModularForms.SubmoduleSystem

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.SpecialClosureComplexity PureShimura.E PureShimura.E.TraceCompCommExtIffMulVecTheory PureShimura.Top.U Module PureShimura.AdelicGaloisAction IsUltrametricDist Filter Topology
open PureShimura.E.IsRegularIsAdicCompleteCondition hiding algebraMapIdentity_2 mapMatrixIdentity
open scoped PureShimura.E.IsRegularIsAdicCompleteCondition Nat
open W (PrimeMatrixCondition aevalIff_2 IsStarProjectionCondition)
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {g g' A : FlipCondition n ℚ_[l]} {η : ℝ}
theorem normStrictBound_3 (e : η ≤ 1) (a : ‖g - 1‖ < η) (b : ‖g' - 1‖ < η) : ‖g * g' - 1‖ < η := by
  rw [show g * g' - 1 = g * (g' - 1) + (g - 1) by noncomm_ring]
  exact (norm_add_le_max _ _).trans_lt (max_lt ((nlImpl (unfoldInl (a.trans_le e)).choose_spec.2.1 _).trans_lt b) a)
theorem subringMembership_11 (e : η ≤ 1) (a : ‖g - 1‖ < η) : ∃ g', g * g' = 1 ∧ ‖g‖ ≤ 1 ∧ ‖g'‖ ≤ 1 ∧ ‖g' - 1‖ < η := by
  obtain ⟨g', i, b, c⟩ := unfoldInl (a.trans_le e)
  refine ⟨g', i, b, c, ?_⟩
  rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
  exact (finrankEqProd c _).trans_lt a
theorem gIdentity_52 {β : FlipCondition n ℚ} (d : β.det ≠ 0) (i : idealEqFinrank ℚ_[l] β * g = 1) : idealEqFinrank ℚ_[l] β⁻¹ = g := by
  rw [← mul_one (idealEqFinrank _ β⁻¹), ← i, ← mul_assoc, ← map_mul, nonsing_inv_mul _ d.isUnit, map_one, one_mul]
theorem normLePow_48 {R : ℝ} (h : ‖g‖ ≤ R) (k : ℕ) : ‖g ^ k‖ ≤ R ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact matrixEqN
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih h (norm_nonneg _) ((norm_nonneg _).trans ih))
abbrev matrixInProof_7 (A : FlipCondition n ℚ_[l]) (s : ℚ_[l]) : FlipCondition n ℚ_[l] := IsNilpotent.exp (s • A)
theorem addEqMul (h : IsNilpotent A) (s t : ℚ_[l]) : matrixInProof_7 A s * matrixInProof_7 A t = matrixInProof_7 A (s + t) := by
  rw [matrixInProof_7, matrixInProof_7, matrixInProof_7, add_smul, IsNilpotent.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t) (h.smul s) (h.smul t)]
theorem oneIdentity : matrixInProof_7 A 0 = 1 := by rw [matrixInProof_7, zero_smul, IsNilpotent.exp_zero]
theorem subfieldEqTop (h : IsNilpotent A) : (∀ s v, A *ᵥ v = 0 → matrixInProof_7 A s *ᵥ v = v) ∧ ∃ c : ℕ,
    (∀ s, ‖s‖ ≤ ‖(l : ℚ_[l])‖ ^ c → ‖matrixInProof_7 A s - 1‖ < 1) ∧ ∀ (B : ℕ) s, ‖s‖ ≤ l ^ B → ‖matrixInProof_7 A s‖ ≤ l ^ (c * (B + 1)) := by
  obtain ⟨N, z⟩ := h
  have e : ∀ s, matrixInProof_7 A s = ∑ i ∈ Finset.range (N + 1), s ^ i • (i ! : ℚ)⁻¹ • A ^ i := fun s => by
    rw [matrixInProof_7, IsNilpotent.exp_eq_sum (k := N + 1) (by rw [smul_pow, pow_succ A, z, zero_mul, smul_zero])]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_pow, smul_comm]
  have addBound_2 : Continuous (matrixInProof_7 A) := by
    rw [show matrixInProof_7 A = _ from funext e]
    exact continuous_finset_sum _ fun i _ => (continuous_pow i).smul continuous_const
  obtain ⟨r, submoduleSubsetSpan, b⟩ := Metric.continuousAt_iff.1 (addBound_2.continuousAt (x := 0)) 1 one_pos
  obtain ⟨c, hc⟩ := eventually_atTop.1 (evalEqZero_8 (l := l) 1 submoduleSubsetSpan)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ i ∈ Finset.range (N + 1), ‖(i ! : ℚ)⁻¹ • A ^ i‖) (ExistsSubsetImageFiniteAndNonsingTheory.expLeY (l := l))
  have l1 := (ExistsSubsetImageFiniteAndNonsingTheory.expLeY (l := l)).le
  refine ⟨fun s v q => ?_, c + k + N, fun s q => ?_, fun B s q => ?_⟩
  · rw [e, Finset.sum_range_succ', add_mulVec, sum_mulVec, Finset.sum_eq_zero fun i _ => by
      rw [pow_succ A, ← smul_mul_assoc, ← smul_mul_assoc, ← mulVec_mulVec, q, mulVec_zero]]
    simp
  · rw [← oneIdentity (A := A), ← dist_eq_norm]
    exact b ((dist_zero_right s).trans_lt (q.trans_lt ((mul_one _).symm.trans_lt (hc _ (by omega)))))
  · rw [e]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i u => (norm_smul_le _ _).trans ((mul_le_mul
      ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) q i)) ((Finset.single_le_sum (f := fun i => ‖(i ! : ℚ)⁻¹ • A ^ i‖)
        (fun _ _ => norm_nonneg _) u).trans hk.le) (norm_nonneg _) (by positivity)).trans ?_)
    rw [← pow_mul, ← pow_add]
    have := Finset.mem_range.1 u
    exact pow_le_pow_right₀ l1 (by nlinarith [Nat.mul_le_mul_left B (Nat.le_of_lt_succ this)])
theorem normLePow (B c : ℕ) {s : ℚ_[l]} (h : ‖s‖ ≤ l ^ B) : ∃ i ∈ Finset.range (l ^ (B + c)), ‖(i : ℚ_[l]) / l ^ B - s‖ ≤ ‖(l : ℚ_[l])‖ ^ c := by
  have p := pow_pos (tendstoGtAtTop (l := l)) B
  let x : ℤ_[l] := ⟨l ^ B * s, by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]; exact inv_mul_le_one_of_le₀ h (by positivity)⟩
  refine ⟨x.appr (B + c), Finset.mem_range.2 (PadicInt.appr_lt x _), ?_⟩
  have := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (PadicInt.appr_spec (B + c) x)
  rw [matrixZMod, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast, pow_add, norm_sub_rev] at this
  rw [div_sub' (pow_ne_zero B analyticAtInProof), norm_div, norm_pow, div_le_iff₀' p]
  exact this
variable {D₀ D : Dt} {M : ℕ} {ε : FlipCondition D.n ℚ_[l]}
theorem existsUnivFilter_3 {g} (h : g ∈ (detNeAlgebraMap l D M).topologicalClosure) {O : Set (FlipCondition D.n ℚ_[l])} (o : O ∈ 𝓝 g) : ∃ α ∈ subfieldInProof_2 D l M, idealEqFinrank ℚ_[l] α ∈ O :=
  let ⟨_, a, α, b, c⟩ := mem_closure_iff_nhds.1 h O o
  ⟨α, b, c ▸ a⟩
theorem aMemRange_2 {g} (h : ∀ η > 0, ∃ α ∈ subfieldInProof_2 D l M, subringInProof_13 η (canonicalHeights_3 α) g) : g ∈ (detNeAlgebraMap l D M).topologicalClosure :=
  Metric.mem_closure_iff.2 fun η e => let ⟨α, m, d⟩ := h η e
    ⟨_, ⟨α, m, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact (normIff_3 e).2 d⟩
theorem lamIdentity_54 (valuationLePow : GaloisActionOnPoints.ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.AnalyticOnNhdMetricCondition) (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (notBallCountable : SubfieldExplicitInequalities D) (M0 : 0 < M) (c : M.Coprime l) {h : MatrixMvPolynomialCondition D.n ℚ_[l]}
    (t : rangeIdentity_2 D.L h = ⊤) : ∃ lam ∈ (detNeAlgebraMap l D M).topologicalClosure, ∃ mvPolynomialInProof_1020 e, 0 < e ∧ lam * mvPolynomialInProof_1020 = 1 ∧
      ∀ i, ∀ v ∈ wt D.L h i, lam *ᵥ v = ((l : ℚ_[l]) ^ e) ^ i • v := by
  obtain ⟨η, e, H⟩ := ContinuousOnPiNormIntLeOneTheory.idealMembership_2 D l (D.subMembership (3 * M)) (IsRegularIsAdicCompleteCondition.subMembershipLePow (dvd_mul_right 3 M)) (submoduleMembership_51 valuationLePow notBallCountable (by positivity) (dvd_mul_right 3 M))
  have e' := lt_min e one_pos
  have n1 : ∀ g, Lie.IsUnitCondition D.L g → ‖g - 1‖ < min η 1 → g ∈ (detNeAlgebraMap l D M).topologicalClosure := fun g a d => aMemRange_2 fun η' p =>
    let ⟨γ, m, d'⟩ := H g a ((normIff_3 e).1 (d.trans_le (min_le_left _ _))) η' p
    ⟨_, subfieldMembership ExistsSubsetImageFiniteAndNonsingTheory.mvPolynomialPolynomial (IsRegularIsAdicCompleteCondition.subMembershipLePow (dvd_mul_left M 3) m), d'⟩
  have n2Impl : ∀ g, Lie.IsUnitCondition D.L g → subringInProof_13 (min η 1) g 1 → ∃ g' ∈ (detNeAlgebraMap l D M).topologicalClosure, g * g' = 1 := fun g a d =>
    let ⟨g', i, _, _, d'⟩ := subringMembership_11 (min_le_right _ _) ((normIff_3 e').2 d)
    ⟨g', n1 g' ⟨.of_mul_eq_one _ (mul_eq_one_comm.1 i), MvPolynomialIsHomogeneousCondition.fderivIdentity a.2 i⟩ d', i⟩
  obtain ⟨a, sp, ha⟩ := idealMemAdjoin (K := ℚ_[l]) D.mem h
  obtain ⟨s, as, hs⟩ := submoduleEqPow t (analyticAtInProof (l := l))
  obtain ⟨s', -, hs'⟩ := submoduleEqPow t (inv_ne_zero (analyticAtInProof (l := l)))
  have i : s * s' = 1 := bEqC t fun k w m => by
    rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ analyticAtInProof, _root_.one_zpow, one_smul,
      one_mulVec]
  obtain ⟨τ, m, j, v, w, j0Impl, -, avImpl, subringInProof_25, natDegreeBound, mulIdentity_9, e1, -⟩ := inlSubgroup fractionRingAlgebraMap l2Impl D l M s a M0 c ⟨.of_mul_eq_one _ i, as⟩ sp (fun b hb =>
    ⟨by obtain ⟨k, hk⟩ := (ha b hb).1; rw [hs 0 b (bMemSubmodule t k hk), zpow_zero, one_smul], (ha b hb).2⟩) _ e'
  obtain ⟨v', hCardEqBy_5, lieLeNorm⟩ := n2Impl v avImpl natDegreeBound
  obtain ⟨w', hHwHu, submoduleInProof_59⟩ := n2Impl w subringInProof_25 mulIdentity_9
  have := mul_mem hCardEqBy_5 (mul_mem (mul_mem (show canonicalHeights_3 τ ∈ (detNeAlgebraMap l D M).topologicalClosure from subset_closure ⟨τ, m, rfl⟩)
    (n1 v avImpl ((normIff_3 e').2 natDegreeBound))) hHwHu)
  rw [e1, mul_assoc _ w, submoduleInProof_59, mul_one, ← mul_assoc, mul_eq_one_comm.1 lieLeNorm, one_mul] at this
  refine ⟨_, this, s' ^ j, j, j0Impl, pow_mul_pow_eq_one j i, fun k w m => ?_⟩
  clear this e1 j0Impl
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← mulVec_mulVec, hs k w m, mulVec_smul, ih, smul_smul, pow_succ', _root_.mul_zpow]
set_option maxHeartbeats 800000 in
theorem sig (mulBoundInProof : E.DerivationCondition) (notBallCountable : SubfieldExplicitInequalities D) (o : ExistsSubsetImageFiniteAndNonsingTheory.SubringLamCondition D M ε) (M0 : 0 < M) (maxLeMaxRightMap : 3 ∣ M * l) {Z : MatrixMvPolynomialCondition D.n ℚ_[l]} {lam mvPolynomialInProof_1020}
    (cl : lam ∈ (detNeAlgebraMap l D M).topologicalClosure) (i : lam * mvPolynomialInProof_1020 = 1) (f : ∀ v, ε *ᵥ v = 0 → lam *ᵥ v = v ∧ ad D.L _ Z *ᵥ v = 0)
    (nil : IsNilpotent (ad D.L _ Z)) : ∃ c : ℕ, ∀ B : ℕ, ∀ η > 0, η ≤ 1 → ∃ α₀ ∈ subfieldCanonicalHeights D M ε, ∃ A : Finset (FlipCondition D.n ℚ),
      A.card ≤ l ^ (c * (B + 1)) ∧ (∀ β ∈ A, β ∈ subfieldInProof_2 D l M ∧ MvPolynomialIsHomogeneousCondition_2 (l ^ (c * (B + 1))) β ∧ ∃ s κ, ‖s‖ ≤ l ^ B ∧ ‖κ - 1‖ < η ∧
        idealEqFinrank _ β = κ * (matrixInProof_7 (ad D.L _ Z) s * lam ^ (2 * D.n * B)) ∧ ∀ v, ε *ᵥ v = 0 → idealEqFinrank _ β *ᵥ v = κ *ᵥ v) ∧
      ∀ s : ℚ_[l], ∀ α ∈ subfieldInProof_2 D l M, ‖s‖ ≤ l ^ B → subringInProof_13 1 (canonicalHeights_3 α * matrixInProof_7 (ad D.L _ Z) s) 1 → ∃ γ ∈ D.subMembership 3, ∃ β ∈ A, α * α₀ = SubgroupZModCondition.isAlgebraicIff γ.1 * β := by
  classical
  obtain ⟨e1, c, e2, e3Impl⟩ := subfieldEqTop nil
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max ‖lam‖ ‖mvPolynomialInProof_1020‖) (ExistsSubsetImageFiniteAndNonsingTheory.expLeY (l := l))
  refine ⟨c + k * (2 * D.n) + 1, fun B η p p1 => ?_⟩
  have condInr : ∀ s, matrixInProof_7 (ad D.L _ Z) s * matrixInProof_7 (ad D.L _ Z) (-s) = 1 := fun s => by rw [addEqMul nil, add_neg_cancel, oneIdentity]
  have ei' := fun s => mul_eq_one_comm.1 (condInr s)
  have hContinuousAtEqCompContinuousOn := pow_mem cl (2 * D.n * B)
  have hPowMulPowEqOneIdentity := pow_mul_pow_eq_one (2 * D.n * B) i
  have hPowIdentityIdentity_4 := fun v u => powIdentity_42 (f v u).1 (2 * D.n * B)
  have basisLinearEquiv := normLePow_48 (max_lt_iff.1 hk).1.le (2 * D.n * B)
  have hMaxLtIffIdentity := normLePow_48 (max_lt_iff.1 hk).2.le (2 * D.n * B)
  generalize lam ^ (2 * D.n * B) = Λ at hContinuousAtEqCompContinuousOn hPowMulPowEqOneIdentity hPowIdentityIdentity_4 basisLinearEquiv
  generalize mvPolynomialInProof_1020 ^ (2 * D.n * B) = Λ' at hPowMulPowEqOneIdentity hMaxLtIffIdentity
  have closedBallMembership : ∀ a g b : FlipCondition D.n ℚ_[l], a * g * b = 1 → {x | ‖a * x * b - 1‖ < η} ∈ 𝓝 g := fun a g b e =>
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (show ‖a * g * b - 1‖ < η by rwa [e, sub_self, norm_zero])
  obtain ⟨α₀, a1, a2⟩ := existsUnivFilter_3 hContinuousAtEqCompContinuousOn ((biInter_finset_mem (Finset.range (l ^ (B + c)))).2 fun (j : ℕ) _ => closedBallMembership (matrixInProof_7 (ad D.L _ Z) (-(j / l ^ B))) Λ
    (Λ' * matrixInProof_7 (ad D.L _ Z) (j / l ^ B)) (by rw [mul_assoc, ← mul_assoc Λ, hPowMulPowEqOneIdentity, one_mul, ei']))
  replace a2 := Set.mem_iInter₂.1 a2
  choose β b1Impl b2Impl using fun s => existsUnivFilter_3 (aMemRange_2 (matrixMapSmulEq (L := D.L) (-s) Z ▸ mulBoundInProof D l M (-s • Z) notBallCountable M0 o.isRelPrimeBind (matrixMapSmulEq (L := D.L) (-s) Z ▸
    nil.smul _))) (closedBallMembership 1 _ (matrixInProof_7 (ad D.L _ Z) s) (by rw [one_mul, ei']))
  simp only [Set.mem_setOf_eq, one_mul] at a2 b2Impl
  have valuationLePow : ∀ x y : FlipCondition D.n ℚ_[l], ‖x‖ ≤ l ^ (c * (B + 1)) → ‖y‖ ≤ (l ^ k) ^ (2 * D.n * B) →
      ‖x‖ * ‖y‖ ≤ l ^ ((c + k * (2 * D.n) + 1) * (B + 1)) := fun x y u v => (mul_le_mul u v (norm_nonneg _) (by positivity)).trans (by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (ExistsSubsetImageFiniteAndNonsingTheory.expLeY (l := l)).le (by nlinarith [Nat.zero_le (k * D.n)]))
  refine ⟨α₀, ?_, (Finset.range (l ^ (B + c))).image fun j : ℕ => β (j / l ^ B) * α₀, Finset.card_image_le.trans
    ((Finset.card_range _).trans_le (Nat.pow_le_pow_right ExistsSubsetImageFiniteAndNonsingTheory.mvPolynomialPolynomial (by nlinarith [Nat.zero_le (k * D.n), Nat.zero_le (k * D.n * B)]))),
    fun _ u => ?_, fun s α u v w => ?_⟩
  · have := a2 0 (Finset.mem_range.2 (mvPolynomialPolynomial _))
    rw [Nat.cast_zero, zero_div, neg_zero, oneIdentity, one_mul, mul_one] at this
    obtain ⟨κ', j, q, q', -⟩ := subringMembership_11 p1 this
    have f1 : Λ * (1 - ε) = 1 - ε := ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans (hPowIdentityIdentity_4 _ (by
      rw [mulVec_mulVec, mul_sub, mul_one, o.pl.1.1, sub_self, zero_mulVec]))
    have e : idealEqFinrank _ α₀ * Λ' * (1 - ε) = (1 - ε) * idealEqFinrank _ α₀ := by
      rw [o.mvPolynomialNeAeval a1, mul_assoc]
      exact congrArg _ ((congrArg _ f1).symm.trans (by rw [← mul_assoc, mul_eq_one_comm.1 hPowMulPowEqOneIdentity, one_mul]))
    have e' : κ' * _ * idealEqFinrank ℚ_[l] α₀⁻¹ = κ' * _ * idealEqFinrank ℚ_[l] α₀⁻¹ := congrArg (κ' * · * idealEqFinrank ℚ_[l] α₀⁻¹) e
    rw [← mul_assoc κ', mul_eq_one_comm.1 j, one_mul, mul_assoc κ', mul_assoc (1 - ε), ← map_mul,
      mul_nonsing_inv _ a1.2.1.choose_spec.2.1.isUnit, map_one, mul_one] at e'
    exact (ExistsSubsetImageFiniteAndNonsingTheory.subfieldIff_3 o.pl).2 ⟨a1, (congrArg norm e).ge.trans (normLeOneInProof_6 q (ExistsSubsetImageFiniteAndNonsingTheory.castAddNeNatAdd_2 o.pl)), (congrArg norm e').trans_le (normLeOneInProof_6 q' (ExistsSubsetImageFiniteAndNonsingTheory.castAddNeNatAdd_2 o.pl))⟩
  · obtain ⟨j, u', rfl⟩ := Finset.mem_image.1 u
    clear u
    have constantCoeffEqAdd : ‖(j : ℚ_[l]) / l ^ B‖ ≤ l ^ B := by
      rw [norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
      exact mul_le_of_le_one_left (by positivity) (norm_natCast_le_one _ j)
    have mulIdentity_16 := normStrictBound_3 p1 (b2Impl (j / l ^ B)) (a2 j u')
    have m := ExistsSubsetImageFiniteAndNonsingTheory.mulIdentity_96 (b1Impl (j / l ^ B)) a1
    generalize (j : ℚ_[l]) / l ^ B = s at constantCoeffEqAdd mulIdentity_16 m
    obtain ⟨κ', jjImpl, q, q', -⟩ := subringMembership_11 p1 mulIdentity_16
    have e : idealEqFinrank _ (β s * α₀) = idealEqFinrank _ (β s) * matrixInProof_7 (ad D.L ℚ_[l] Z) s * (matrixInProof_7 (ad D.L ℚ_[l] Z) (-s) * idealEqFinrank _ α₀ * (Λ' * matrixInProof_7 (ad D.L _ Z) s)) * (matrixInProof_7 (ad D.L ℚ_[l] Z) (-s) * Λ) := by
      simp only [map_mul, mul_assoc, ← mul_assoc (matrixInProof_7 (ad D.L ℚ_[l] Z) s), condInr, one_mul, mul_eq_one_comm.1 hPowMulPowEqOneIdentity, mul_one]
    refine ⟨m, (ExistsSubsetImageFiniteAndNonsingTheory.detIff m).2 ⟨?_, ?_⟩, -s, _, (norm_neg s).trans_le constantCoeffEqAdd, mulIdentity_16, e, fun v z => by
      rw [e, ← mulVec_mulVec, ← mulVec_mulVec v, hPowIdentityIdentity_4 v z, e1 _ v (f v z).2]⟩
    · exact e ▸ (nlImpl q _).trans ((norm_mul_le _ _).trans (valuationLePow _ _ (e3Impl B _ ((norm_neg s).trans_le constantCoeffEqAdd)) basisLinearEquiv))
    · rw [gIdentity_52 (g := Λ' * matrixInProof_7 (ad D.L _ Z) s * κ') m.2.1.choose_spec.2.1 (by
        rw [e, mul_assoc, mul_assoc _ Λ, mul_assoc Λ', ← mul_assoc Λ, hPowMulPowEqOneIdentity, one_mul, ← mul_assoc (matrixInProof_7 (ad D.L ℚ_[l] Z) (-s)) _ κ', ei', one_mul, jjImpl])]
      exact (finrankEqProd q' _).trans ((norm_mul_le _ _).trans ((mul_comm _ _).trans_le (valuationLePow _ _ (e3Impl B _ constantCoeffEqAdd) hMaxLtIffIdentity)))
  · obtain ⟨j, j1Impl, j2Impl⟩ := normLePow B c v
    obtain ⟨κ', jjImpl, -, -, q⟩ := subringMembership_11 le_rfl ((b2Impl (j / l ^ B)).trans_le p1)
    have d := (b1Impl (j / l ^ B)).2.1.choose_spec.2.1
    have := normStrictBound_3 le_rfl (normStrictBound_3 le_rfl ((normIff_3 one_pos).2 w) (e2 _ j2Impl)) q
    rw [mul_assoc (canonicalHeights_3 α), addEqMul nil, add_sub_cancel, mul_assoc, ← gIdentity_52 d ((mul_assoc _ _ _).symm.trans jjImpl)] at this
    obtain ⟨γ, g1, g2⟩ := (ExistsSubsetImageFiniteAndNonsingTheory.normIffSubMembership (a := 1) o.isRelPrimeBind (ExistsSubsetImageFiniteAndNonsingTheory.mulIdentity_96 u (ExistsSubsetImageFiniteAndNonsingTheory.arithmeticActionEqPow (b1Impl (j / l ^ B))))).1 ((normLeHouse (by positivity)).2 fun a b => by
      rw [pow_one, ← _root_.zpow_neg_one (l : ℝ), Padic.norm_le_pow_iff_norm_lt_pow_add_one, neg_add_cancel, zpow_zero, map_mul]
      exact (normIff_3 one_pos).1 this a b)
    refine ⟨γ, IsRegularIsAdicCompleteCondition.subMembershipLePow (by rwa [pow_one]) g1, _, Finset.mem_image_of_mem _ j1Impl, ?_⟩
    rw [show SubgroupZModCondition.isAlgebraicIff γ.1 = _ from g2, mul_assoc, ← mul_assoc _ _ α₀, nonsing_inv_mul _ d.isUnit, one_mul]
end PureShimura.E7
