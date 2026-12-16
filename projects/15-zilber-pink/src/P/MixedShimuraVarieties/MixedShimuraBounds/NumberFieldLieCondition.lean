import P.MixedShimuraVarieties.MixedShimuraBounds.TransitionMap
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.PureShimuraVarieties.LieLattices.ScalarColumnImage

set_option autoImplicit false
noncomputable section
namespace MixedShimura.NumberFieldFinrankCondition_4
open MvPolynomial PureShimura SubmoduleFinAttributeCandData
open SiegelModularVarieties (IdealIndRenameBindData Pt)
open SiegelModularVarieties.F (ClosedConditionDimCondition_2 mvPolynomialIsHomogeneous_3)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast rtImpl ht logDiscr_2 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition closedBallMembership mulDivMulLeftEq subNeIffGt)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {κ κ' : Type}

def NumberFieldLieCondition_3 : Prop := ∀ g, SiegelModularVarieties.PrimesPminLogPminData fun M => ∀ r, ∃ c : ℕ, ∀ (T : Pt (g + r)) (k : snocLast) [NumberField k] y, MvPolynomialAevalCondition M T k y →
  ∃ (𝔥 : SiegelModularVarieties.Lie (g + r)) (N : ℕ), OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 T ∧ 𝔥 ≤ closedBallMembership ⊥ T ∧ OptimalSubvarieties.TotalDegreeCondition 𝔥 N ∧ (N : ℝ) ≤ (finrank ℚ k + ht y + 2) ^ c
theorem monoImp_2 (l : OptimalSubvarieties.submoduleFrame) (h : OptimalSubvarieties.ThetaGaloisOrbits.SubringNumberFieldCondition_2) : NumberFieldLieCondition_3 := fun g => OptimalSubvarieties.PrimesPminLogPminData.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p =>
  (h T k y p).elim fun N u => ⟨_, N, (OptimalSubvarieties.ThetaGaloisOrbits.lieBound l OptimalSubvarieties.ThetaGaloisOrbits.subInProof_68 p.1).1, le_rfl, u⟩
theorem monoImp_4 (l : OptimalSubvarieties.submoduleFrame) (h : OptimalSubvarieties.ThetaGaloisOrbits.NumberFieldLieCondition_2) : NumberFieldLieCondition_3 := fun g => OptimalSubvarieties.PrimesPminLogPminData.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p => by
  obtain ⟨𝔥, N, a, b, c⟩ := h T k y p
  refine ⟨𝔥, N, a, le_inf (fun A m => ?_) fun A m => (OptimalSubvarieties.ThetaGaloisOrbits.aevalIff_7 l).2 (a.2.1 A m), c⟩
  rw [OptimalSubvarieties.lieInProof_2, sup_eq_left.2 (show OptimalSubvarieties.detNeAlgebraMap g ⊥ ≤ OptimalSubvarieties.subDep T from LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, (rfl : S = 0), rfl⟩; simp))]
  exact (LieSubalgebra.mem_normalizer_iff _ _).2 fun B n => b A m B (((l.extInProof_3 g r).2.2 T p.1).2.1 𝔥 a.2.2 n)
theorem submoduleSubmoduleInclusion_2 (l : OptimalSubvarieties.submoduleFrame) {𝔲 : OptimalSubvarieties.Sub r} (hu : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲) {p T : Pt (g + r)} (pm : p ∈ OptimalSubvarieties.detEqUniv g r) (subgroupInProof : T ∈ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) p)
    {𝔥 : SiegelModularVarieties.Lie (g + r)} (a1 : OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 T) (a2 : 𝔥 ≤ closedBallMembership ⊥ T) :
    OptimalSubvarieties.IntegralIdentityLogCondition (OptimalSubvarieties.detNeAlgebraMap g 𝔲 ⊔ 𝔥) T ∧ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲 ⊔ 𝔥) T = OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.lieInProof_2 𝔲 p) p := by
  have le : OptimalSubvarieties.detNeAlgebraMap g ⊥ ≤ OptimalSubvarieties.detNeAlgebraMap g 𝔲 := LieSubalgebra.lieSpan_mono fun _ ⟨S, x, e⟩ => ⟨S, bot_le (a := 𝔲) x, e⟩
  obtain ⟨u1, primrecGtUnpair, -⟩ := OptimalSubvarieties.ThetaGaloisOrbits.finrankLtMinpolyIdentity l hu (a1.inlEqMvPolynomial l) ((OptimalSubvarieties.submoduleSubmoduleInclusion a2 T).trans ((OptimalSubvarieties.ThetaGaloisOrbits.submoduleSubmoduleInclusion_7 l OptimalSubvarieties.ThetaGaloisOrbits.subInProof_68 subgroupInProof.1).trans
    (OptimalSubvarieties.submoduleSubmoduleInclusion (sup_le_sup_left le _) T)))
  rw [← OptimalSubvarieties.ThetaGaloisOrbits.submoduleSubmoduleIdentity_7 l hu pm subgroupInProof]
  exact ⟨a1.up le_sup_right u1.2.1, primrecGtUnpair.antisymm (OptimalSubvarieties.submoduleSubmoduleInclusion (sup_le ((((l.extInProof_3 g r).2.2 T subgroupInProof.1).2.1 𝔥 a1.2.2).trans le_sup_right)
    le_sup_left) T)⟩

theorem neIffMulNeZeroIff {a a' : κ → ℂ} {b b' : κ' → ℂ} (h : IdealIndRenameBindData a a') (h' : IdealIndRenameBindData b b') :
    IdealIndRenameBindData (fun i : κ × κ' => a i.1 * b i.2) fun i => a' i.1 * b' i.2 := by
  obtain ⟨⟨s, s0, rfl⟩, t, t0, rfl⟩ := And.intro h h'
  exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => mul_mul_mul_comm _ _ _ _⟩
theorem symplecticGroupSymplecticDet (σ : ℂ ≃+* ℂ) {a a' : κ → ℂ} {b b' : κ' → ℂ} (h : IdealIndRenameBindData (fun i => σ (a i)) a') (h' : IdealIndRenameBindData (fun i => σ (b i)) b') :
    IdealIndRenameBindData (fun i : κ × κ' => σ (a i.1 * b i.2)) fun i => a' i.1 * b' i.2 := by simpa only [map_mul] using neIffMulNeZeroIff h h'
theorem neIffMulDivMulRight {a : κ → ℂ} {b : κ' → ℂ} (h : a ≠ 0) (h' : b ≠ 0) {P : ℂ → Prop}
    (u : ∀ i, P (rtImpl (fun i : κ × κ' => a i.1 * b i.2) i)) : (∀ i, P (rtImpl a i)) ∧ ∀ i, P (rtImpl b i) := by
  obtain ⟨⟨s, s0⟩, t, t0⟩ := And.intro (Function.ne_iff.1 h) (Function.ne_iff.1 h')
  exact ⟨fun i => (mul_div_mul_right _ _ t0).subst (u ((i.1, t), (i.2, t))), fun i => (mul_div_mul_left _ _ s0).subst (u ((s, i.1), (s, i.2)))⟩
theorem valuationSubringSymmApplyApply {ξ finiteIndexInProof : κ → ℂ} {O : ValuationSubring ℂ} (h : NotInPrimeSubalgebraCondition ξ finiteIndexInProof O) (e : κ' → κ) : NotInPrimeSubalgebraCondition (ξ ∘ e) (finiteIndexInProof ∘ e) O := by
  obtain ⟨σ, s, rfl⟩ := h
  exact ⟨σ, s, rfl⟩
theorem symmApplyApplySurjective {ξ finiteIndexInProof : κ → ℂ} {O : ValuationSubring ℂ} (h : NotInPrimeSubalgebraCondition ξ finiteIndexInProof O) : NotInPrimeSubalgebraCondition finiteIndexInProof ξ O := by
  obtain ⟨σ, s, rfl⟩ := h
  refine ⟨σ.symm, fun a al m => ?_, funext fun i => (σ.symm_apply_apply _).symm⟩
  have hIsAlgebraicIdentity := SiegelModularVarieties.hPowIdentity_8.isAlgebraicAdjoin_6 (σ.symm : ℂ →+* ℂ) al
  obtain ⟨b, rfl⟩ := σ.surjective a
  rw [RingHom.coe_coe, σ.symm_apply_apply] at hIsAlgebraicIdentity
  rw [σ.symm_apply_apply, Valuation.map_sub_swap]
  refine s b hIsAlgebraicIdentity (by_contra fun n => ?_)
  have u := not_le.1 (mt (O.valuation_le_one_iff b).1 n)
  have v : O.valuation b⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ u
  have w := O.valuation.map_add_lt (s _ hIsAlgebraicIdentity.inv ((O.valuation_le_one_iff _).1 v.le)) v
  rw [sub_add_cancel, map_inv₀, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 fun e : b = 0 => n (e ▸ zero_mem O))))] at w
  exact w.not_ge ((O.valuation_le_one_iff _).2 m)
theorem logDiscrIdentity (σ : ℂ ≃+* ℂ) {K k k₃ : snocLast} [NumberField k] {ξ : κ → ℂ} (hk : k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ))
    (h1 : ∀ a ∈ K, σ a ∈ k₃) (h2 : ∀ i, σ (ξ i) ∈ k₃) : ∃ (k' : snocLast) (_ : NumberField k') (_ : NumberField (k ⊔ k' : snocLast)),
      logDiscr_2 k' = logDiscr_2 k ∧ (finrank ℚ (k ⊔ k' : snocLast) : ℝ) ≤ finrank ℚ k ^ 2 ∧ (∀ a ∈ k, σ a ∈ k') ∧ k' ≤ k₃ := by
  have e := k.equivMap (σ : ℂ →+* ℂ).toRatAlgHom
  haveI := e.toLinearEquiv.finiteDimensional
  haveI : NumberField (k.map (σ : ℂ →+* ℂ).toRatAlgHom) := {}
  refine ⟨_, this, {}, by rw [logDiscr_2, logDiscr_2, NumberField.discr_eq_discr_of_algEquiv _ e, e.toLinearEquiv.finrank_eq], ?_,
    fun a m => ⟨a, m, rfl⟩, IntermediateField.map_le_iff_le_comap.2 (hk.trans_le (sup_le h1
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h2))))⟩
  exact_mod_cast (IntermediateField.finrank_sup_le _ _).trans_eq (by rw [← e.toLinearEquiv.finrank_eq, sq])
theorem degEqZero (k : snocLast) [NumberField k] {x : κ → ℂ} (h : ∀ i, rtImpl x i ∈ k) : SiegelModularVarieties.F.IntermediateFieldFiniteDimensional ⊥ (finrank ℚ k) x := by
  let L : IntermediateField (⊥ : Subfield ℂ) ℂ := k.toSubfield.toIntermediateField fun a => bot_le (a := k.toSubfield) a.2
  haveI : FiniteDimensional ℚ L := (inferInstance : FiniteDimensional ℚ k)
  exact ⟨L, Module.Finite.of_restrictScalars_finite ℚ _ _, Nat.le_of_dvd Module.finrank_pos
    (Dvd.intro_left _ (Module.finrank_mul_finrank ℚ (⊥ : Subfield ℂ) L)), fun i j => h (j, i)⟩

theorem coeffEqEval [Fintype κ] [Fintype κ'] {μ : Type} {P : MvPolynomial (κ × κ') ℂ} {d : ℕ} (h : P.IsHomogeneous d) (ι : P.support → μ)
    (c : κ') : ∃ F : MvPolynomial ((μ ⊕ κ' × κ') ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) d ∧
      ∀ (a : μ → ℂ) x y, (∀ m, a (ι m) = P.coeff m) →
        aeval (Sum.elim (Sum.elim a (rtImpl y)) x) F = (y c)⁻¹ ^ d * eval (fun i => x i.1 * y i.2) P := by
  refine ⟨∑ m, X (.inl (.inl (ι m))) * ∏ e, (X (.inr e.1) * X (.inl (.inr (e.2, c)))) ^ m.1 e,
    IsWeightedHomogeneous.sum _ _ _ fun m _ => ?_, fun a x y e => ?_⟩
  · rw [← h (mem_support_iff.1 m.2), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← zero_add (∑ _, _)]
    exact (isWeightedHomogeneous_X ℤ _ _).mul (IsWeightedHomogeneous.prod _ _ _ fun e _ =>
      ((isWeightedHomogeneous_X ℤ _ (Sum.inr e.1)).mul (isWeightedHomogeneous_X ℤ _ (Sum.inl (Sum.inr (e.2, c))))).pow (m.1 e))
  · rw [← OptimalSubvarieties.mvPolynomialIdentity_2 h, eval_eq', ← Finset.sum_coe_sort P.support]
    simp only [map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, e, rtImpl, Pi.smul_apply, smul_eq_mul,
      div_eq_inv_mul, mul_left_comm (x _)]
theorem ringHomBound [Fintype κ] [Fintype κ'] {A A' : Type} {X : Set A} {X' : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {K : snocLast} {V}
    (h : SiegelModularVarieties.F.ClosedImpl (X ×ˢ X') (mvPolynomialIsHomogeneous_3 (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) K) V) : ∃ (μ : Type) (_ : Fintype μ)
    (a : μ → K) (𝒢 : Finset (MvPolynomial ((μ ⊕ κ' × κ') ⊕ κ) ℤ)),
      (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) ∧ ∀ y ∈ X', θ' y ≠ 0 →
      {T | (T, y) ∈ V} = {T ∈ X | ∀ F ∈ 𝒢, aeval (Sum.elim (Sum.elim (fun i => (a i : ℂ)) (rtImpl (θ' y))) (θ T)) F = 0} := by
  classical
  obtain ⟨𝒯, degreeEqSum_2, rfl⟩ := h
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (κ × κ') ℂ) {P : MvPolynomial (κ × κ') ℂ |
    (∃ k, P.IsHomogeneous k) ∧ (∀ m, P.coeff m ∈ K) ∧ (fun x : A × A' => eval (fun i => θ x.1 i.1 * θ' x.2 i.2) P) ∈ 𝒯}).1
      (IsNoetherian.noetherian _)
  choose d hd using fun P : s => (s1 P.2).1
  choose F f1 f2 using fun p : s × κ' => coeffEqEval (μ := Σ P : s, P.1.support) (hd p.1) (fun m => ⟨p.1, m⟩) p.2
  refine ⟨Σ P : s, P.1.support, inferInstance, fun i => ⟨_, (s1 i.1.2).2.1 i.2⟩, Finset.univ.image F,
    Finset.forall_mem_image.2 fun p _ => ⟨_, f1 p⟩, fun y m n => Set.ext fun T => and_congr (and_iff_left m)
      ⟨fun u => Finset.forall_mem_image.2 fun p _ => (f2 p _ _ _ fun _ => rfl).trans (mul_eq_zero_of_right _ (u _ (s1 p.1.2).2.2)),
        fun u f hf => ?_⟩⟩
  obtain ⟨k, P, p1, p2, rfl⟩ := degreeEqSum_2 hf
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  have : Submodule.span _ ↑s ≤ RingHom.ker (eval fun i : κ × κ' => θ T i.1 * θ' y i.2) := Submodule.span_le.2 fun Q q =>
    (mul_eq_zero.1 ((f2 (⟨Q, q⟩, c) _ _ _ fun _ => rfl).symm.trans (u _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))).resolve_left
      (pow_ne_zero _ (inv_ne_zero hc))
  exact this (s2.le (Submodule.subset_span ⟨⟨k, p1⟩, p2, hf⟩))

theorem mvPolynomialLeFinrank {A : Type} {θ : A → κ → ℂ} {P J : A → Prop} {C X : ℝ} {c : ℕ} (logLeSubmodule : 2 ≤ X) (h : ∀ F : Finset A, (∀ p ∈ F, P p) →
    (∀ p ∈ F, ∀ q ∈ F, IdealIndRenameBindData (θ p) (θ q) → p = q) → C * ((X ^ 2) ^ c) ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < F.card → ∃ p ∈ F, J p)
    (S : Finset (κ × κ → ℂ)) (hS : ∀ a ∈ S, ∃ p, P p ∧ ¬ J p ∧ rtImpl (θ p) = a) : (S.card : ℝ) ≤ |C| * X := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, a1⟩
  · simpa using mul_nonneg (abs_nonneg C) (zero_le_two.trans logLeSubmodule)
  haveI : Nonempty A := ⟨(hS a₀ a1).choose⟩
  choose! f pairIdentity f1 f2 using hS
  have := mt (h (S.image f) (Finset.forall_mem_image.2 pairIdentity) (Finset.forall_mem_image.2 fun a ha => Finset.forall_mem_image.2
    fun a' ha' e => by rw [show a = a' by rw [← f2 a ha, ← f2 a' ha', mulDivMulLeftEq e]])) fun ⟨_, h, jp⟩ =>
      (Finset.mem_image.1 h).elim fun a u => f1 a u.1 (u.2 ▸ jp)
  rw [Finset.card_image_of_injOn fun a ha a' ha' e => by rw [← f2 a ha, e, f2 a' ha'], not_lt] at this
  refine this.trans (mul_le_mul (le_abs_self C) ((Real.rpow_le_rpow (by positivity)
    (pow_le_pow_right₀ (by nlinarith) (Nat.le_succ c)) (by positivity)).trans_eq ?_) (by positivity) (abs_nonneg C))
  rw [← pow_mul, Real.pow_rpow_inv_natCast (by linarith) (by omega)]

theorem subMembershipLeAck {h h' R β U P : ℝ} (h0 : 0 ≤ h') (intermediateFieldFrame : 0 ≤ R) (hValuePos_27 : 0 ≤ β) (U0Impl : 0 ≤ U) (colIdentityMemValuationSubring : 1 ≤ P) (e : 14 * P ^ 4 * β = h + h' + R)
    (e1 : R ≤ P * β + U) (e2 : h' ≤ P * (R + β + U)) (e3Impl : h ≤ P * (R + P * β + U + P * h')) : h ≤ 14 * P ^ 4 * U := by
  have P0 : 0 ≤ P := by linarith
  have up : ∀ x, 0 ≤ x → x ≤ P * x := fun x u => le_mul_of_one_le_left u colIdentityMemValuationSubring
  have matrixIdentity_5 : ∀ {x y}, x ≤ y → P * x ≤ P * y := fun u => mul_le_mul_of_nonneg_left u P0
  have s0 := up (β + U) (by linarith)
  have a0 : P * β + U ≤ P * (β + U) := by linarith [up U U0Impl]
  have a2 : h' ≤ P * (2 * (P * (β + U))) := e2.trans (matrixIdentity_5 (by linarith))
  have a3 := e3Impl.trans (matrixIdentity_5 (show _ ≤ 4 * (P * (P * (P * (β + U)))) by linarith [matrixIdentity_5 a2, matrixIdentity_5 s0, matrixIdentity_5 (matrixIdentity_5 s0)]))
  linarith [matrixIdentity_5 s0, matrixIdentity_5 (matrixIdentity_5 s0), matrixIdentity_5 (matrixIdentity_5 (matrixIdentity_5 s0))]
theorem ackBound {h h' hM R s σ δ n C EqvSymCondition matrixInProof_81 algebraMapInProof continuousGtFderiv caImpl lamIdentity lL W P Y Z : ℝ} (h0 : 0 ≤ h) (h1 : 0 ≤ h') (h2 : 0 ≤ hM) (intermediateFieldFrame : 0 ≤ R) (n0 : 0 ≤ n)
    (naturalInProof_38 : 1 ≤ δ) (analyticAtInProof : 0 ≤ lamIdentity) (l1 : 0 ≤ lL) (a0 : 0 ≤ caImpl) (ContainsSpecialLinearPtsCondition : 0 ≤ Y) (hSBound_13 : s ≤ δ) (DerivationMvPowerSeriesCondition : δ ^ 2 ≤ Z) (ZY : δ * Y ≤ W * Z)
    (hP : P = 1 + |EqvSymCondition| + |matrixInProof_81| + |algebraMapInProof| + n ^ 3 * (1 + 4 * |C|) + n) (hσ : σ ≤ (1 + 4 * |C|) / (14 * P ^ 4))
    (e1 : R ≤ continuousGtFderiv * δ ^ 2 + (s * lamIdentity + n ^ 3 * ((h + h' + R) * σ + s * (lL + Y))))
    (e2 : h' ≤ matrixInProof_81 * (R + ((h + h' + R) / (14 * P ^ 4) + Y) + δ ^ 2)) (e4 : hM ≤ algebraMapInProof * (h' + 1))
    (e3Impl : h ≤ EqvSymCondition * (R + n * ((h + h' + R) / (14 * P ^ 4) + Y) + δ + (caImpl + hM))) :
    n * δ + h + 2 ≤ (n + 14 * P ^ 4 * (|continuousGtFderiv| + lamIdentity + n ^ 3 * (lL + W) + (n + 1) * W + 1 + caImpl + |algebraMapInProof|) + 2) * Z := by
  have b1Impl := abs_nonneg EqvSymCondition
  have b2Impl := abs_nonneg matrixInProof_81
  have b3Impl := abs_nonneg algebraMapInProof
  have b4Impl : 0 ≤ n ^ 3 * (1 + 4 * |C|) := by positivity
  have colIdentityMemValuationSubring : 1 ≤ P := by linarith
  have SubmoduleMatrixCondition_2 : δ ≤ Z := by nlinarith
  have hValuePos_27 : 0 ≤ (h + h' + R) / (14 * P ^ 4) := by positivity
  have a1 := mul_le_mul (le_abs_self continuousGtFderiv) DerivationMvPowerSeriesCondition (by positivity) (abs_nonneg _)
  have a2 := mul_le_mul_of_nonneg_right (hSBound_13.trans SubmoduleMatrixCondition_2) analyticAtInProof
  have a3 := mul_le_mul_of_nonneg_left hσ (show 0 ≤ n ^ 3 * (h + h' + R) by positivity)
  have a4Impl : n ^ 3 * (s * (lL + Y)) ≤ n ^ 3 * ((lL + W) * Z) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have ackBound_2 : Y ≤ W * Z := (le_mul_of_one_le_left ContainsSpecialLinearPtsCondition naturalInProof_38).trans ZY
  have ackBound_3 := mul_le_mul_of_nonneg_left ackBound_2 n0
  have a7 := e4.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have u : ∀ x, 0 ≤ x → x ≤ x * Z := fun x u => le_mul_of_one_le_right u (by linarith)
  have ackBound_5 : 0 ≤ n ^ 3 * ((lL + W) * Z) := mul_nonneg (by positivity) (by nlinarith)
  rw [show n ^ 3 * (h + h' + R) * ((1 + 4 * |C|) / (14 * P ^ 4)) = n ^ 3 * (1 + 4 * |C|) * ((h + h' + R) / (14 * P ^ 4)) by ring] at a3
  have e := mul_div_cancel₀ (h + h' + R) (show 14 * P ^ 4 ≠ 0 by positivity)
  generalize (h + h' + R) / (14 * P ^ 4) = β at *
  have c1 := mul_le_mul_of_nonneg_right (show n ^ 3 * (1 + 4 * |C|) ≤ P by linarith) hValuePos_27
  have c2 := mul_le_mul_of_nonneg_right (show n ≤ P by linarith) hValuePos_27
  have c3Impl := mul_le_mul_of_nonneg_right (show |algebraMapInProof| ≤ P by linarith) h1
  have ofNatCond := mul_nonneg n0 ContainsSpecialLinearPtsCondition
  have ofNatCond_2 := u _ (abs_nonneg continuousGtFderiv)
  have dvdRflAlg := abs_nonneg continuousGtFderiv
  have := subMembershipLeAck (U := (|continuousGtFderiv| + lamIdentity + n ^ 3 * (lL + W) + (n + 1) * W + 1 + caImpl + |algebraMapInProof|) * Z) h1 intermediateFieldFrame hValuePos_27
    (by linarith [u _ analyticAtInProof, u _ a0, u _ b3Impl]) colIdentityMemValuationSubring e (by linarith [u _ a0, u _ b3Impl])
    (e2.trans (mul_le_mul ((le_abs_self _).trans (by linarith)) (by linarith [u _ analyticAtInProof, u _ a0, u _ b3Impl]) (by positivity) (by linarith)))
    (e3Impl.trans (mul_le_mul ((le_abs_self _).trans (by linarith)) (by linarith [u _ analyticAtInProof, u _ a0, u _ b3Impl]) (by positivity) (by linarith)))
  linarith [mul_le_mul_of_nonneg_left SubmoduleMatrixCondition_2 n0]
end MixedShimura.NumberFieldFinrankCondition_4
