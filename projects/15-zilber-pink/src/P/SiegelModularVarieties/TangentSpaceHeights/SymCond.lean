import P.SiegelThetaBounds.ThetaMapImages.StatementEqProofType
import P.SiegelThetaBounds.ThetaNullValues.OddIsLeft
import P.SiegelModularVarieties.ThetaValueFields.IsIntegralDistinct

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MonoidSymTheory
open Filter Topology Matrix Complex SiegelModularVarieties OptimalSubvarieties.ThetaGaloisOrbits
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_13 submoduleInProof_11)
open SiegelModularVarieties.GaloisOrbitLemmas (CardSubalgebraCondition Bd)
open SiegelModularVarieties.GaloisOrbitLemmas.R (symIdentity_2)
variable {g r M m G : ℕ}

def submoduleInProof_100 (G : ℕ) : submoduleInProof_9 G →L[ℂ] Fin G → Fin G → ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun v i j => sym v i j
    map_add' := fun v w => funext₂ fun i j => by
      simp only [sym, of_apply, Pi.add_apply]; split_ifs <;> rfl
    map_smul' := fun c v => funext₂ fun i j => by
      simp only [sym, of_apply, Pi.smul_apply]; split_ifs <;> rfl }

theorem analyticAtGtSym_6 (v : submoduleInProof_9 G) (i j) : AnalyticAt ℂ (fun v => sym v i j) v :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ((submoduleInProof_100 G).analyticAt v) i) j

theorem continuousGtSym {G' : ℕ} (f : Fin G' → Fin G) : Continuous fun v : submoduleInProof_9 G => isTranscendenceBasisEqTrdeg ((sym v).submatrix f f) :=
  continuous_pi fun _ => continuous_iff_continuousAt.2 fun v => (analyticAtGtSym_6 v _ _).continuousAt

theorem mulMembershipEqToR (l2Impl : TendstoFilterCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) {γ : submoduleAddSubmonoid (g + r)} (hγ : baseVarInProof γ) {T} (h : T ∈ detEqUniv g r) :
    (den γ.1 T).det ≠ 0 ∧ arithmeticActionImpl γ.1 T ∈ detEqUniv g r ∧ (∃ γ₀ : submoduleAddSubmonoid g, rankLeMinpoly (arithmeticActionImpl γ.1 T) = arithmeticActionImpl γ₀.1 (rankLeMinpoly T)) ∧
      ∀ i j, (ssImpl (arithmeticActionImpl γ.1 T) i j).im = (ssImpl T i j).im := by
  obtain ⟨a1, -, a2, -⟩ := prodEqMul g r
  obtain ⟨b1Impl, b2Impl, b3Impl, -⟩ := maxLeMaxRightMap g r
  obtain ⟨p, γ₀, -, -, e, -⟩ := a2 γ hγ
  obtain ⟨α, hα, b, c, hc, e'⟩ := ((a1 ℚ).1 _).1 p
  obtain rfl : derivationInProof γ₀.1 = α := by rw [← ((a1 ℚ).2.2 α hα b c).1, ← e', e]; rfl
  have k := (b2Impl _ h.2 (morGt T) _ (b1Impl T h).2.1).2.2.2.2 _ hα b c hc
  rw [show mvPolynomialEqAeval (submatrix T _ _) _ _ = T from (b1Impl T h).1, ← e', ← (l2Impl _).1, ← (l2Impl _).1] at k
  obtain ⟨c1, c2, -, c3Impl, -⟩ := b2Impl _ (ThetaGaloisAction.arithmeticActionIdentity_16 l2Impl γ₀ h.2).1 (toR (derivationInProof γ₀.1) * morGt T + matrixInProof_4 b) (ssImpl T + matrixInProof_12 (matrixInProof_4 c +
    (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (toR (derivationInProof γ₀.1) * morGt T))) ((b1Impl T h).2.1.add (((hc.map _).add (IsSymm.smul (by
      simp [IsSymm, bkImpl, transpose_sub, transpose_mul, Matrix.mul_assoc, neg_add_eq_sub]) _)).map _))
  rw [← k] at c1 c2 c3Impl
  exact ⟨by rw [b3Impl γ hγ, ← e]; exact (((l2Impl g).2.1 γ₀).2 _ h.2).1, c1, ⟨γ₀, c2⟩, fun i j => by simp [c3Impl, matrixInProof_12]⟩

theorem aevalIdentity (l2Impl : TendstoFilterCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (b1Impl : B1Impl) {𝒯} (b : OffMonoBaseVarTData g r M 𝒯) :
    submonoidInProof_5 (subgroupInProof_5 g r M) {v | sym v ∈ detEqUniv g r} fun v => OptimalSubvarieties.co M (sym v) := by
  have analyticAtGtPolynomial : AnalyticOnNhd ℂ (fun v => OptimalSubvarieties.co M (sym v)) {v : submoduleInProof_9 (g + r) | sym v ∈ detEqUniv g r} := fun v hvImpl =>
    analyticAt_pi_iff.2 fun k => (((b1Impl g r).1 _ hvImpl).2.2.1 _).comp_of_eq ((submoduleInProof_100 _).analyticAt v) rfl
  have cs := fun v => ((j2Impl (g + r)).2.1 v).1
  have subIsSymm := fun v => ((j2Impl (g + r)).2.1 v).2
  refine ⟨?_, analyticAtGtPolynomial, fun v hvImpl h => ((b.off _ hvImpl).2 none).elim fun c hc => hc (congrFun h _), fun γ hγ v hvImpl => ?_,
    fun v hvImpl v' hv' p => (b.sep _ hvImpl _ hv' p).imp fun γ h => ⟨h.1, (cs v').symm.trans (congrArg isTranscendenceBasisEqTrdeg h.2)⟩,
    fun v hvImpl w s e => (cs w).symm.trans (congrArg isTranscendenceBasisEqTrdeg (b.imm _ hvImpl _ s (subIsSymm w) fun k => ?_)), ?_⟩
  · convert (hValuationSubringGtPowerSeries g).1.preimage (continuousGtSym (Fin.castAdd r)) using 1
    ext v
    simp only [Set.mem_preimage, submoduleInProof_11, detEqUniv, Set.mem_ofPred_eq, subIsSymm, true_and, symIdentity_2 ((subIsSymm v).submatrix _)]
  · obtain ⟨p, q⟩ := (b.mem γ).1 hγ
    obtain ⟨a1, a2, -⟩ := mulMembershipEqToR l2Impl prodEqMul maxLeMaxRightMap p hvImpl
    simp only [Set.mem_ofPred_eq, submoduleInProof_13, symIdentity_2 a2.1]
    exact ⟨a1, a2, q _ hvImpl⟩
  · have := (hasDerivAt_pi.1 ((analyticAtGtPolynomial v hvImpl).differentiableAt.hasFDerivAt.hasLineDerivAt w) k).deriv
    simp only [show ∀ t : ℂ, sym (v + t • w) = sym v + t • sym w from fun t =>
      ((submoduleInProof_100 _).map_add _ _).trans (congrArg _ ((submoduleInProof_100 _).map_smul t w)), e] at this
    exact this
  · rintro v hvImpl _ ⟨s, s0, rfl⟩
    obtain ⟨⟨U, hU, h1⟩, h2⟩ := b.off _ hvImpl
    choose c hc using h2
    obtain ⟨K, k1Impl, k2Impl, k3⟩ := local_compact_nhds (eventually_all.2 fun k : {k // OptimalSubvarieties.co M (sym v) k ≠ 0} =>
      (continuousAt_apply k.1 (s • OptimalSubvarieties.co M (sym v))).eventually_ne (mul_ne_zero s0 k.2))
    obtain ⟨K', a1, a2, a3⟩ := b.proper K k3 fun x hx => ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun c hc =>
      k2Impl hx ⟨_, Finset.prod_ne_zero_iff.1 h1 c hc⟩⟩, fun o => ⟨c o, k2Impl hx ⟨_, hc o⟩⟩⟩
    refine ⟨isTranscendenceBasisEqTrdeg '' K', Set.forall_mem_image.2 fun T hT => show sym (isTranscendenceBasisEqTrdeg T) ∈ _ from (symIdentity_2 (a1 hT).1).symm ▸ a1 hT,
      a2.image (continuous_pi fun p => by unfold isTranscendenceBasisEqTrdeg; fun_prop), mem_of_superset k1Impl ?_⟩
    rintro _ hy v' hv' ⟨t, -, rfl⟩
    obtain ⟨γ, hγ, T, hT, e⟩ := a3 _ hv' t hy
    exact ⟨γ, hγ, _, ⟨T, hT, rfl⟩, by rw [submoduleInProof_13, symIdentity_2 (a1 hT).1, ← e, cs]⟩

def matrixInProof_73 (v : Bool → submoduleInProof_9 (g + r)) : submoduleInProof_9 (subgroupEquiv g r) := isTranscendenceBasisEqTrdeg (boundedDegreeMembership (sym (v false)) (sym (v true)))

theorem symIdentity_40 (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (v : Bool → submoduleInProof_9 (g + r)) : sym (matrixInProof_73 v) = boundedDegreeMembership (sym (v false)) (sym (v true)) :=
  symIdentity_2 ((IsSymm.fromBlocks ((j2Impl _).2.1 _).2 transpose_zero ((j2Impl _).2.1 _).2).submatrix _)

theorem matrixEqSym_2 (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (v : Bool → submoduleInProof_9 (g + r)) (j) : tj j (matrixInProof_73 v) = sym (v j) := by
  rw [tj, symIdentity_40 j2Impl]
  ext a b
  cases j <;> simp [ixImpl, boundedDegreeMembership]

theorem analyticAtMatrix_3 (v : Bool → submoduleInProof_9 (g + r)) : AnalyticAt ℂ matrixInProof_73 v := analyticAt_pi_iff.2 fun p => by
  have := fun j a b => (analyticAtGtSym_6 (v j) a b).comp_of_eq (analyticAt_pi_iff.1 (analyticAt_id (z := v)) j) rfl
  change AnalyticAt ℂ (fun v : Bool → submoduleInProof_9 (g + r) => fromBlocks (sym (v false)) 0 0 (sym (v true))
    ((elimBoxEq g r g r).symm p.1.1) ((elimBoxEq g r g r).symm p.1.2)) v
  generalize (elimBoxEq g r g r).symm p.1.1 = a, (elimBoxEq g r g r).symm p.1.2 = b
  cases a <;> cases b
  exacts [this _ _ _, analyticAt_const, analyticAt_const, this _ _ _]

theorem coreConditionCoeffMembership_3 {N : ℕ} {A B : matrixSymplecticGroup (g + r) ℤ} (h : CoreCondition N (rootMultiplicityEqD A B) 1) :
    CoreCondition N (coeffMembership A) 1 ∧ CoreCondition N (coeffMembership B) 1 := by
  let e : idealMvPowerSeries_2 (g + r) ⊕ idealMvPowerSeries_2 (g + r) ≃ idealMvPowerSeries_2 (subgroupEquiv g r) :=
    (Equiv.sumSumSumComm _ _ _ _).trans ((elimBoxEq g r g r).sumCongr (elimBoxEq g r g r))
  have k : ∀ i j, (N : ℤ) ∣ fromBlocks A 0 0 B i j - fromBlocks 1 0 0 1 i j := fun i j => by
    have : (N : ℤ) ∣ fromBlocks A 0 0 B (e.symm (e i)) (e.symm (e j)) - (1 : matrixSymplecticGroup _ ℤ).submatrix e e i j := h _ _
    rwa [e.symm_apply_apply, e.symm_apply_apply, submatrix_one_equiv, ← fromBlocks_one] at this
  rw [← submatrix_one (α := ℤ) _ (Sum.map_injective.2 ⟨Fin.castAdd_injective g r, Fin.castAdd_injective g r⟩)]
  exact ⟨fun i j => k (.inl _) (.inl _), fun i j => k (.inr _) (.inr _)⟩

theorem symDistinct (l2Impl : TendstoFilterCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (hCardBound_3 : LieCondition) {Γ : Subgroup (submoduleAddSubmonoid (g + r))}
    (h : ∀ γ ∈ Γ, baseVarInProof γ) : ∃ φ : (Bool → Γ) →* submoduleAddSubmonoid (subgroupEquiv g r), Function.Injective φ ∧
      (∀ γ, (φ γ).1 = rootMultiplicityEqD (γ false).1.1 (γ true).1.1) ∧ ∀ γ (v : Bool → submoduleInProof_9 (g + r)), (∀ j, sym (v j) ∈ detEqUniv g r) →
        (den (φ γ).1 (sym (matrixInProof_73 v))).det ≠ 0 ∧ submoduleInProof_13 (φ γ) (matrixInProof_73 v) = matrixInProof_73 fun j => submoduleInProof_13 (γ j) (v j) := by
  choose δ d1 d2 d3 using fun γ : Bool → Γ => (hCardBound_3 g r g r).2.1 _ _ (h _ (γ false).2) (h _ (γ true).2)
  refine ⟨MonoidHom.mk' δ fun a b => Subtype.ext ?_, fun a b e => ?_, d2, fun γ v hvImpl => ⟨?_, ?_⟩⟩
  · change _ = (δ a).1 * (δ b).1
    simp only [d2, rootMultiplicityEqD, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
    rfl
  · have := fromBlocks_inj.1 ((reindex _ _).injective ((d2 a).symm.trans ((congrArg Subtype.val e).trans (d2 b))))
    exact funext fun j => Subtype.ext (Subtype.ext (j.rec this.1 this.2.2.2))
  · rw [symIdentity_40 j2Impl]
    exact (mulMembershipEqToR l2Impl prodEqMul maxLeMaxRightMap (d1 γ) (((hCardBound_3 g r g r).1 _ _).1.2 ⟨hvImpl _, hvImpl _⟩)).1
  · have := fun j => symIdentity_2 (mulMembershipEqToR l2Impl prodEqMul maxLeMaxRightMap (h _ (γ j).2) (hvImpl j)).2.1.1
    simp only [submoduleInProof_13, symIdentity_40 j2Impl, MonoidHom.mk'_apply, d3 γ _ (hvImpl _) _ (hvImpl _)]
    simp only [matrixInProof_73, this]

theorem matrixEqFinitePlace {𝒯} (b : OffMonoBaseVarTData g r M 𝒯) (hT : ∀ U ∈ 𝒯, U.card = 4 ^ g) : ∃ C : ℕ, ∀ T ∈ detEqUniv g r,
    ∀ (P : elimAddCases g r M → Prop) (β : ℝ), 1 ≤ β → (∃ U ∈ 𝒯, ∀ c ∈ U, P (none, c)) → (∀ o, ∃ c, P (o, c)) →
    (∀ c, P c → ∀ c', ‖OptimalSubvarieties.co M T c'‖ ≤ Real.exp β * ‖OptimalSubvarieties.co M T c‖) → ∀ i j, |(ssImpl T i j).im| ≤ C * β := by
  obtain ⟨C, H⟩ := b.matrixEqFinitePlace
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine ⟨k * 4 ^ g, fun T h P β hβ ⟨U, hU, h1⟩ h2 h3 i j => ?_⟩
  replace h3 := fun c hc => (pi_norm_le_iff_of_nonneg (by positivity)).2 (h3 c hc)
  have e := le_self_pow₀ (Real.one_le_exp (zero_le_one.trans hβ)) (show 4 ^ g ≠ 0 by positivity)
  refine (H T h U hU (Real.exp β ^ 4 ^ g) (le_trans (by linarith [Real.add_one_le_exp β]) e) ?_
    (fun o => (h2 o).elim fun c hc => (h3 _ hc).trans (mul_le_mul e (norm_le_pi_norm (fun c => OptimalSubvarieties.co M T (o, c)) c)
      (norm_nonneg _) (by positivity))) i j).trans ?_
  · rw [← hT U hU, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c hc => h3 _ (h1 c hc)
  · rw [Real.log_pow, Real.log_exp, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (by positivity)

theorem aIdentity {A : Matrix (Fin r) (Fin r) ℝ} (h : A.IsSymm) {b t : ℝ} (hb : ∀ i j, |A i j| ≤ b) (ht : r * b < t) :
    (A + t • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  refine .of_dotProduct_mulVec_pos (h.add (isSymm_one.smul t)) fun x hx => ?_
  have h1 : 0 < x ⬝ᵥ x := dotProduct_star_self_pos_iff.2 hx
  have h2 : -(r * b * (x ⬝ᵥ x)) ≤ x ⬝ᵥ A *ᵥ x := by
    have : -(r * b * (x ⬝ᵥ x)) = ∑ i, ∑ j, (-(b / 2) * (x i * x i) + -(b / 2) * (x j * x j)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, dotProduct]
      ring
    rw [this]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    obtain ⟨a1, a2⟩ := abs_le.1 (hb i j)
    nlinarith [mul_nonneg (sub_nonneg.2 a1) (sq_nonneg (x i + x j)), mul_nonneg (sub_nonneg.2 a2) (sq_nonneg (x i - x j))]
  rw [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  nlinarith [mul_pos (sub_pos.2 ht) h1]

theorem cNePolynomial {I : submoduleSubmoduleZMod g r M m} {C X : ℕ} {t} {s : Fin m → ℂ} (h : Is I C X s t) (hC : 0 < C) (hz : s I.z ≠ 0) {β : ℝ}
    (hβ : 0 ≤ β) (hs : ∀ i, ‖s i‖ ≤ Real.exp β) (j : Bool) : ∃ (U : Finset (elimAddCases g r M)) (μ : ℝ), ExpConditionInlCondition U ∧ 0 ≤ μ ∧
      (∀ c ∈ U, s (cond j I.u' I.u c) ≠ 0 ∧ -((Fintype.card (elimAddCases g r M) + 1) * β + μ / C) ≤
        Real.log ‖s (cond j I.u' I.u c)‖ + μ * (inlIdentity c.1 ⬝ᵥ inlIdentity c.1 : ℚ) ∧ -((Fintype.card (elimAddCases g r M) + 1) * β +
          X * |Real.log ‖s I.z‖|) ≤ Real.log ‖s (cond j I.u' I.u c)‖) ∧ ∀ c, s (cond j I.u' I.u c) ≠ 0 →
      Real.log ‖s (cond j I.u' I.u c)‖ + μ * (inlIdentity c.1 ⬝ᵥ inlIdentity c.1 : ℚ) ≤ (Fintype.card (elimAddCases g r M) + 1) * β + μ / C := by
  classical
  have l : ∀ i, s i ≠ 0 → Real.log ‖s i‖ ≤ β := fun i h => (Real.log_le_iff_le_exp (norm_pos_iff.2 h)).2 (hs i)
  have lm : ∀ {a b : ℂ}, a ≠ 0 → b ≠ 0 → Real.log ‖a * b‖ = Real.log ‖a‖ + Real.log ‖b‖ := fun a b => by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 a) (norm_ne_zero_iff.2 b)]
  have K := mul_nonneg (Fintype.card (elimAddCases g r M)).cast_nonneg hβ
  have K' := mul_nonneg X.cast_nonneg (abs_nonneg (Real.log ‖s I.z‖))
  obtain ⟨U, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · obtain ⟨i, e⟩ : ∃ i, s i * ∏ c ∈ U, s (cond j I.u' I.u c) = 1 := j.rec ⟨_, h.2.1⟩ ⟨_, h.2.2.1⟩
    have n := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one e)
    refine ⟨U, 0, h.1, le_rfl, fun c hc => ⟨n c hc, ?_⟩, fun c hc => by linarith [l _ hc, zero_div (C : ℝ)]⟩
    have e1 := lm (left_ne_zero_of_mul_eq_one e) (right_ne_zero_of_mul_eq_one e)
    rw [e, norm_one, Real.log_one, norm_prod, Real.log_prod fun c hc => norm_ne_zero_iff.2 (n c hc),
      ← Finset.add_sum_erase _ _ hc] at e1
    have e2 := ((Finset.sum_le_card_nsmul (U.erase c) _ _ fun c hc => l _ (n c (Finset.mem_of_mem_erase hc))).trans
      (nsmul_le_nsmul_left hβ (Finset.card_le_univ _))).trans_eq (nsmul_eq_mul _ _)
    constructor <;> linarith [l _ (left_ne_zero_of_mul_eq_one e), zero_div (C : ℝ)]
  · obtain ⟨-, h1, hX, -, h2, h3, h4, ⟨U, h5, h6Impl⟩, -, N, h7⟩ := h
    simp only [show ∀ c, s (cond j I.u' I.u c) = s (I.u c) from fun c => j.rec rfl (h2 c)]
    have a1 : (1 : ℝ) ≤ a (none, c₁) := Nat.one_le_cast.2 h1
    have k : ∀ c ∉ Z, s (I.u c) ≠ 0 ∧ |a (none, c₁) * Real.log ‖s (I.u c)‖ - a c * Real.log ‖s I.z‖| ≤ β :=
      fun c hc => by
        obtain ⟨e1, e2⟩ := h4 c hc
        have n1 := left_ne_zero_of_mul_eq_one e2
        have n2Impl := right_ne_zero_of_mul_eq_one e2
        have e3Impl := lm (pow_ne_zero (a c) hz) n1
        have e4 := lm n1 n2Impl
        rw [← e1, norm_pow, norm_pow, Real.log_pow, Real.log_pow] at e3Impl
        rw [e2, norm_one, Real.log_one] at e4
        exact ⟨ne_zero_pow h1.ne' (e1 ▸ mul_ne_zero (pow_ne_zero _ hz) n1),
          abs_le.2 ⟨by linarith [l _ n2Impl], by linarith [l _ n1]⟩⟩
    have d := fun c (hc : c ∈ U) => Finset.disjoint_left.1 h6Impl hc
    obtain z | z := le_total 0 (Real.log ‖s I.z‖)
    · refine ⟨U, 0, h5, le_rfl, fun c hc => ⟨(k c (d c hc)).1, ?_⟩, fun c hc => by linarith [l _ hc, zero_div (C : ℝ)]⟩
      have := le_of_mul_le_mul_left (a := (a (none, c₁) : ℝ)) (b := -β) (c := Real.log ‖s (I.u c)‖) (by
        nlinarith [(abs_le.1 (k c (d c hc)).2).1, mul_nonneg (a c).cast_nonneg z]) (by linarith)
      constructor <;> linarith [zero_div (C : ℝ)]
    · have C0 : (0 : ℝ) < C := Nat.cast_pos.2 hC
      have k' : ∀ c ∉ Z, |Real.log ‖s (I.u c)‖ + N * -Real.log ‖s I.z‖ * (inlIdentity c.1 ⬝ᵥ inlIdentity c.1 : ℚ)| ≤
          β + N * -Real.log ‖s I.z‖ / C := fun c hc => by
        have e : |(a c : ℝ) - N * a (none, c₁) * (inlIdentity c.1 ⬝ᵥ inlIdentity c.1 : ℚ)| ≤ N / C :=
          (le_div_iff₀' C0).2 (by exact_mod_cast h7 c hc)
        refine (le_mul_of_one_le_left (abs_nonneg _) (a1.trans (le_abs_self _))).trans ?_
        refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (k c hc).2 (((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_right e (abs_nonneg _))).trans_eq (by rw [abs_of_nonpos z, div_mul_eq_mul_div]))))
        rw [← abs_mul]
        congr 1
        ring
      exact ⟨U, _, h5, mul_nonneg N.cast_nonneg (neg_nonneg.2 z), fun c hc => ⟨(k c (d c hc)).1, by
        linarith [(abs_le.1 (k' c (d c hc))).1], le_trans (by linarith) (le_of_mul_le_mul_left
          (a := (a (none, c₁) : ℝ)) (b := -(β + X * |Real.log ‖s I.z‖|)) (by
            have := mul_le_mul_of_nonpos_right (Nat.cast_le.2 (hX c)) z
            have := mul_nonneg (sub_nonneg.2 a1) (add_nonneg hβ K')
            rw [abs_of_nonpos z] at this ⊢
            linarith [(abs_le.1 (k c (d c hc)).2).1]) (by linarith))⟩, fun c hc => by linarith [(abs_le.1 (k' c fun h => hc (h3 c h))).2]⟩

theorem finitePlaceEqFinrank (maxLeMaxRightMap : MorGtIsSymmCondition) (b1Impl : B1Impl) {𝒯} (b : OffMonoBaseVarTData g r M 𝒯) (hT : ∀ U, U ∈ 𝒯 ↔ CardSubalgebraCondition U) : ∃ C C' : ℕ, 0 < C ∧
    ∀ (I : submoduleSubmoduleZMod g r M m) X t (s : Fin m → ℂ) (β t' : ℝ) (j : Bool) c₀, ∀ T ∈ detEqUniv g r, Is I C X s t → s I.z ≠ 0 → 1 ≤ β →
      (∀ i, ‖s i‖ ≤ Real.exp β) → OptimalSubvarieties.co M T c₀ ≠ 0 → F.totalDegreeEqAeval (OptimalSubvarieties.co M) c₀ T = s ∘ cond j I.u' I.u → C' * β ≤ t' →
      ((ssImpl T).map im + t' • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  obtain ⟨C, H⟩ := matrixEqFinitePlace b fun U hU => ((hT U).1 hU).1
  refine ⟨8 * (r * C) + 1, 2 * (r * C) * (Fintype.card (elimAddCases g r M) + 1) + 1, Nat.succ_pos _,
    fun I X t s β t' j c₀ T h hI hz hβ hs h0 e ht => ?_⟩
  obtain ⟨U, μ, ⟨⟨U₀, u1, primrecGtUnpair⟩, wittVector⟩, hμ, u4, hNLeT_2⟩ := cNePolynomial hI (Nat.succ_pos _) hz (zero_le_one.trans hβ) hs j
  have subIsSymm := ((maxLeMaxRightMap g r).1 T h).2.1.add (isSymm_one.smul (-(Complex.I * (μ / Real.pi : ℝ))))
  obtain ⟨a1, a2, a3, a4Impl, -⟩ := (maxLeMaxRightMap g r).2.1 (rankLeMinpoly T) h.2 (morGt T) _ subIsSymm
  generalize mvPolynomialEqAeval _ _ _ = T' at a1 a2 a3 a4Impl
  have n : ∀ c, ‖OptimalSubvarieties.co M T' c‖ = ‖OptimalSubvarieties.co M T c₀‖ * (‖s (cond j I.u' I.u c)‖ *
      Real.exp (μ * (inlIdentity c.1 ⬝ᵥ inlIdentity c.1 : ℚ))) := fun c => by
    rw [← mul_assoc, ← norm_mul, ← show _ = s (cond j I.u' I.u c) from congrFun e c, F.totalDegreeEqAeval, mul_div_cancel₀ _ h0,
      (((b1Impl g r).1 T h).2.2.2 M c).1, (((b1Impl g r).1 T' a1).2.2.2 M c).1, a2, a3, a4Impl, add_mulVec, dotProduct_add,
      add_div, ThetaGaloisAction.addEqMul, ← mul_assoc, norm_mul, ThetaGaloisAction.expIdentity_10, smul_mulVec, one_mulVec, dotProduct_smul,
      show (fun j => (inlIdentity c.1 j : ℂ)) ⬝ᵥ (fun j => (inlIdentity c.1 j : ℂ)) = (((inlIdentity c.1 ⬝ᵥ inlIdentity c.1 : ℚ) : ℝ) : ℂ) by
        simp [dotProduct]]
    congr 2
    simp only [smul_eq_mul, neg_mul, mul_assoc, ← ofReal_mul, div_ofNat_im, neg_im, I_mul_im, ofReal_re]
    field_simp
  obtain ⟨γ, hγ⟩ : ∃ γ, (Fintype.card (elimAddCases g r M) + 1) * β + μ / (8 * (r * C) + 1 : ℕ) = γ := ⟨_, rfl⟩
  have q : 0 ≤ μ / (8 * (r * C) + 1 : ℕ) := by positivity
  have K := mul_nonneg (Fintype.card (elimAddCases g r M)).cast_nonneg (zero_le_one.trans hβ)
  have := aIdentity (subIsSymm.map im) (t := μ / Real.pi + t') (a4Impl ▸ H T' a1 (· ∈ U) (γ + γ) (by linarith) ⟨U₀, (hT _).2 u1, primrecGtUnpair⟩ wittVector
    fun c hc c' => by
      rw [n, n, mul_left_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases h' : s (cond j I.u' I.u c') = 0
      · rw [h', norm_zero, zero_mul]; positivity
      rw [← Real.exp_log (norm_pos_iff.2 h'), ← Real.exp_log (norm_pos_iff.2 (u4 c hc).1)]
      simp only [← Real.exp_add, Real.exp_le_exp]
      linarith [(u4 c hc).2.1, hNLeT_2 c' h']) (by
      have q1Impl : μ / 4 ≤ μ / Real.pi := div_le_div_of_nonneg_left hμ Real.pi_pos Real.pi_le_four
      have q2Impl := mul_div_cancel₀ μ (show ((8 * (r * C) + 1 : ℕ) : ℝ) ≠ 0 by positivity)
      rw [← hγ]
      generalize μ / (8 * (r * C) + 1 : ℕ) = y at q q2Impl
      push_cast at ht q2Impl
      linarith)
  convert this using 1
  ext a b
  simp only [Matrix.add_apply, map_apply, Matrix.smul_apply, one_apply, add_im]
  split_ifs <;> simp [-ofReal_div]

theorem both {𝒯} (b : OffMonoBaseVarTData g r M 𝒯) (hT : ∀ U, U ∈ 𝒯 ↔ CardSubalgebraCondition U) : ∃ C' : ℝ,
    ∀ (I : submoduleSubmoduleZMod g r M m) C X t (s : Fin m → ℂ) (β β' : ℝ) (j : Bool) c₀, ∀ T ∈ detEqUniv g r, Is I C X s t → 0 < C →
      s I.z ≠ 0 → 1 ≤ β → (∀ i, ‖s i‖ ≤ Real.exp β) → OptimalSubvarieties.co M T c₀ ≠ 0 →
      F.totalDegreeEqAeval (OptimalSubvarieties.co M) c₀ T = s ∘ cond j I.u' I.u → |Real.log ‖s I.z‖| ≤ β' →
      ∀ i i', |(ssImpl T i i').im| ≤ C' * (β + X * β') := by
  obtain ⟨C', H⟩ := matrixEqFinitePlace b fun U hU => ((hT U).1 hU).1
  refine ⟨C' * (Fintype.card (elimAddCases g r M) + 2), fun I C X t s β β' j c₀ T h hI hC hz hβ hs h0 e hl => ?_⟩
  obtain ⟨U, μ, ⟨⟨U₀, u1, primrecGtUnpair⟩, wittVector⟩, -, u4, -⟩ := cNePolynomial hI hC hz (zero_le_one.trans hβ) hs j
  have n : ∀ c, ‖OptimalSubvarieties.co M T c‖ = ‖OptimalSubvarieties.co M T c₀‖ * ‖s (cond j I.u' I.u c)‖ := fun c => by
    rw [← norm_mul, ← show _ = s (cond j I.u' I.u c) from congrFun e c, F.totalDegreeEqAeval, mul_div_cancel₀ _ h0]
  have K := mul_nonneg (Fintype.card (elimAddCases g r M)).cast_nonneg (zero_le_one.trans hβ)
  have K1 := mul_le_mul_of_nonneg_left hl X.cast_nonneg
  have K2 := mul_nonneg X.cast_nonneg ((abs_nonneg _).trans hl)
  have subgroupInProof_7 := mul_nonneg (Fintype.card (elimAddCases g r M)).cast_nonneg K2
  rw [mul_assoc]
  refine H T h (· ∈ U) _ (by linarith) ⟨U₀, (hT _).2 u1, primrecGtUnpair⟩ wittVector fun c hc c' => ?_
  rw [n c, n c', mul_left_comm (Real.exp _), ← Real.exp_log (norm_pos_iff.2 (u4 c hc).1), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left ((hs _).trans (Real.exp_le_exp.2 (by linarith [(u4 c hc).2.2])))
    (norm_nonneg _)

end OptimalSubvarieties.MonoidSymTheory
