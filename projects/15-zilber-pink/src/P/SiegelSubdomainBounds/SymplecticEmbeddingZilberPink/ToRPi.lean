import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.LowOnePoint
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.ToRTraceAdd
import P.SiegelModularVarieties.LieNormalizers.Term

set_option autoImplicit false
noncomputable section
namespace SymplecticEmbeddingZilberPink.U
open Matrix SubdomainZilberPink SymplecticEmbeddingZilberPink.B
open SiegelModularVarieties (Pt matrixSymplecticGroup submoduleAddSubmonoid idealMvPowerSeries_2 arithmeticActionImpl existsSurjectiveMapRingHom pNeEval ofRealIdentity toR SubringIsHomogeneousOneData coefficientNormImpl TendstoFilterCondition ModelSequenceOfBlowupsCondition SubmoduleIsHomogeneousCondition mvPolynomialInProof_18 NumberFieldFinrankCondition_7 matrixInProof_33)
open PureShimura (LieLattice ad isKillingDistinct pts ArithmeticActionCondition_2)
open SubdomainZilberPink.artinLSeries.N (mulSumProdUnivTwo cardIdentity_2 cardIdentityEqOne_2 cardIdentityIdentity_4 mapMulTraceIdentityEq cardIdentitySymplecticGroup arithmeticActionIdentity_77 intermediateFieldAdjoin_4 matrixIdentity_653 valueNonneg_239)
open SubdomainZilberPink.artinLSeries.N renaming ad → cjImpl
variable {g n m : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}

theorem den {κ : Type} [Fintype κ] (A : κ → matrixSymplecticGroup g ℚ) :
    ∃ (D : ℤ) (C : κ → matrixSymplecticGroup g ℤ), (D : ℝ) ≠ 0 ∧ ∀ k, cardIdentity_2 (C k) = (D : ℝ) • toR (A k) := by
  obtain ⟨D, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : κ × idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => A p.1 p.2.1 p.2.2
  choose c hc using h
  exact ⟨D, fun k => of fun i j => c (k, i, j), Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero D.2), fun k =>
    Matrix.ext fun i j => by simpa [cardIdentity_2, toR] using congrArg (Rat.cast : ℚ → ℝ) (hc (k, i, j))⟩

theorem mulIdentity_51 (δ ε : submoduleAddSubmonoid g) (Y) : cjImpl (δ * ε) Y = cjImpl δ (cjImpl ε Y) := by
  rw [cardIdentityIdentity_4, cardIdentityIdentity_4, cardIdentityIdentity_4]
  simp only [_root_.mul_inv_rev, Submonoid.coe_mul, map_mul, mul_assoc]

theorem yIdentity_47 (Y : matrixSymplecticGroup g ℝ) : cjImpl 1 Y = Y := by
  rw [cardIdentityIdentity_4, inv_one, Submonoid.coe_one, map_one, mul_one, one_mul]

open scoped MatrixOrder in
theorem mulLeTrace {P : Matrix (Fin n) (Fin n) ℝ} (h : P.PosDef) :
    ∃ C : ℝ, ∀ X, (P * X).PosSemidef → ∀ i, (P * X) i i ≤ C * X.trace := by
  obtain ⟨c, c0, H⟩ := SiegelModularVarieties.ThetaGaloisAction.sumBound_22 h.inv
  refine ⟨c⁻¹, fun X p i => (le_inv_mul_iff₀ c0).2 ?_⟩
  obtain ⟨B, e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.nonneg
  conv_rhs => rw [← nonsing_inv_mul_cancel_left P X ((isUnit_iff_isUnit_det _).1 h.isUnit), e, ← mul_assoc,
    trace_mul_comm]
  rw [e, mul_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => (mul_le_mul_of_nonneg_left ((sq (B k i)).ge.trans
    (Finset.single_le_sum (fun j _ => sq_nonneg (B k j)) (Finset.mem_univ i))) c0.le).trans (H (B k))

theorem index {G A : Type} [Group G] (H : Subgroup G) (f : G → A) (h : (Set.range f).Finite)
    (k : ∀ a b, f a = f b → a * b⁻¹ ∈ H) : H.FiniteIndex := by
  have := h.to_subtype
  have := Finite.of_injective (fun q : G ⧸ H => (⟨f q.out⁻¹, _, rfl⟩ : Set.range f)) fun p q e => by
    rw [← p.out_eq', ← q.out_eq']
    exact QuotientGroup.eq.2 (inv_inv q.out ▸ k _ _ (Subtype.ext_iff.1 e))
  exact H.finiteIndex_of_finite_quotient

variable {c : UniformlyEncardCondition L J₀ g m}

theorem polynomialMvPolynomial (l1 : coefficientNormImpl) {τ x} (h : c.subringMvPolynomial_3 τ x) (u) :
    ofRealIdentity τ * continuousLinearMapProj_2 ℝ c u * ofRealIdentity τ = -continuousLinearMapProj_2 ℝ c ((1 + (2 : ℝ) • ad L ℝ x ^ 2) *ᵥ u) := by
  have a := ((l1 g).1 τ h.1.1).1
  rw [h.2] at a ⊢
  rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, map_add, map_smul, ← matrixIdentity_208,
    ← smul_right_inj (two_ne_zero' ℝ), smul_neg, smul_add, smul_sub, ← mul_smul_comm 2 _ (continuousLinearMapProj_2 ℝ c _),
    ← smul_mul_assoc 2 (continuousLinearMapProj_2 ℝ c _), ← matrixIdentity_208, two_smul, two_smul]
  linear_combination (norm := noncomm_ring) a * continuousLinearMapProj_2 ℝ c u + continuousLinearMapProj_2 ℝ c u * a

theorem tendstoGtAtTop_2 (l1 : coefficientNormImpl) {τ x} (h : c.subringMvPolynomial_3 τ x) (w) : ofRealIdentity τ * lowOnePoint ℝ c w * ofRealIdentity τ = -lowOnePoint ℝ c w := by
  have a := ((l1 g).1 τ h.1.1).1
  rw [h.2] at a ⊢
  rw [← show lowOnePoint ℝ c w * c.matrixInProof_73 x = c.matrixInProof_73 x * _ from ((commuteInProof_5 c w x).smul_right 2).add_right (commuteInProof_14 c w _), mul_assoc, a,
    mul_neg_one]

theorem idealIdentityIdentity_17 {γ} (h : ArithmeticActionCondition_2 L J₀ γ) (x) : (1 + (2 : ℝ) • ad L ℝ (idealIdentity ℝ γ *ᵥ x) ^ 2) * idealIdentity ℝ γ =
    idealIdentity ℝ γ * (1 + (2 : ℝ) • ad L ℝ x ^ 2) := by
  rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, sq, sq, mul_assoc, ← idealIdentityIdentity_3 h, ← mul_assoc,
    ← idealIdentityIdentity_3 h, mul_assoc]

theorem aevalIdentity_2 (logLeMul : ModelSequenceOfBlowupsCondition) (x w) : SubringIsHomogeneousOneData (continuousLinearMapProj_2 ℝ c x + lowOnePoint ℝ c w) := by
  obtain ⟨s, a, b⟩ := (logLeMul g).2.1
  exact (b _).1 (Submodule.span_mono (Set.image_mono fun A h => (a A).2 (toSubringInProof_3 c logLeMul A h)) ((toRMemSubmodule c _).2 ⟨x, w, rfl⟩))

theorem norm (l1 : coefficientNormImpl) (logLeMul : ModelSequenceOfBlowupsCondition) (p : J₀ ∈ pts L) : ∃ C : ℝ, ∀ γ, ArithmeticActionCondition_2 L J₀ γ → ∀ τ, c.subringMvPolynomial_3 τ (idealIdentity ℝ γ *ᵥ J₀) → ∀ i,
    mulSumProdUnivTwo (ofRealIdentity τ) (continuousLinearMapProj_2 ℝ c (idealIdentity ℝ γ *ᵥ Pi.single i 1)) (continuousLinearMapProj_2 ℝ c (idealIdentity ℝ γ *ᵥ Pi.single i 1)) ≤ C := by
  obtain ⟨C, H⟩ := mulLeTrace p.2
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin n) (Fin n) ℝ, ∀ u v, u ⬝ᵥ T *ᵥ v = (continuousLinearMapProj_2 ℝ c u * continuousLinearMapProj_2 ℝ c v).trace :=
    ⟨of fun i j => (toR (c.ρ i) * toR (c.ρ j)).trace, fun u v => by
      rw [castInProof_3, castInProof_3, Finset.sum_mul_sum]
      simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec,
        Finset.mul_sum, of_apply, smul_eq_mul, toR, mul_assoc, mul_comm (v _)]⟩
  have subIsSymm := (conjTranspose_eq_transpose_of_trivial _).symm.trans p.2.1
  refine ⟨C * ((isKillingDistinct L ℝ)⁻¹ * T).trace, fun γ a τ o i => ?_⟩
  have k : ∀ u v, u ⬝ᵥ (-(isKillingDistinct L ℝ * (1 + (2 : ℝ) • ad L ℝ J₀ ^ 2)) * (idealIdentity ℝ γ⁻¹ * ((isKillingDistinct L ℝ)⁻¹ * T * idealIdentity ℝ γ))) *ᵥ v =
      mulSumProdUnivTwo (ofRealIdentity τ) (continuousLinearMapProj_2 ℝ c (idealIdentity ℝ γ *ᵥ u)) (continuousLinearMapProj_2 ℝ c (idealIdentity ℝ γ *ᵥ v)) := fun u v => by
    rw [mulSumProdUnivTwo, polynomialMvPolynomial l1 o, neg_mul (continuousLinearMapProj_2 ℝ c _), trace_neg, ← hT, mulVec_mulVec u, idealIdentityIdentity_17 a, ← subIsSymm,
      transpose_neg, transpose_mul, matrixCastEq, neg_mul, neg_mulVec, dotProduct_neg, mul_assoc, ← mul_assoc (isKillingDistinct L ℝ),
      show isKillingDistinct L ℝ * idealIdentity ℝ γ⁻¹ = (idealIdentity ℝ γ)ᵀ * isKillingDistinct L ℝ by
        conv_lhs => rw [← idealIdentityIdentity_4 a, mul_assoc, (idealIdentityIdentity γ).1, mul_one], mul_assoc, mul_assoc _ T,
      mul_nonsing_inv_cancel_left _ _ (detNeZero p).isUnit, ← mul_assoc, ← transpose_mul, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, mulVec_mulVec v]
  have := H _ (.of_dotProduct_mulVec_nonneg (mvPolynomialIdentity_4 fun u v => by
    rw [conjTranspose_eq_transpose_of_trivial, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, k, k, mulSumProdUnivTwo, mulSumProdUnivTwo,
      mul_assoc, trace_mul_comm, ← mul_assoc]) fun u => (valueNonneg_239 l1 o.1.1 (by simpa using aevalIdentity_2 (c := c) logLeMul _ 0)).trans_eq
        (k u u).symm) i
  rw [trace_mul_comm, mul_assoc _ (idealIdentity ℝ γ), (idealIdentityIdentity γ).1, mul_one] at this
  rw [← k, mulVec_single_one, single_one_dotProduct]
  exact this

theorem idealIdentityArithmeticAction (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (red : SubmoduleIsHomogeneousCondition) (s4Impl : mvPolynomialInProof_18) (cardGt : NumberFieldFinrankCondition_7) (pt : FamIsAlgClosedCondition) : ForAllDataSubgroupCondition_2 := by
  intro g n m L J₀ c p Γ a hΓ ha
  have o : ∀ γ : Γ, c.subringMvPolynomial_3 (a γ c.τ₀) (idealIdentity ℝ γ.1 *ᵥ J₀) := fun γ => ha γ _ _ (memMatrixMembership c l1)
  have sg : ∀ (δ : submoduleAddSubmonoid g), ∀ τ ∈ pNeEval g, arithmeticActionImpl δ.1 τ ∈ pNeEval g := fun δ τ s => by
    rw [(l2Impl g).1]; exact (((l2Impl g).2.2.2 _ ((l2Impl g).2.1 _).1).2 _ s).1
  refine ⟨?_, ?_⟩
  · obtain ⟨r, tendstoGtAtTop, red⟩ := red g
    obtain ⟨r', r1, s4Impl⟩ := s4Impl g r tendstoGtAtTop
    obtain ⟨B, cardGt⟩ := cardGt (idealMvPowerSeries_2 g) r' r1
    obtain ⟨D, C, D0Impl, hC⟩ := den (Sum.elim c.ρ c.z)
    obtain ⟨N, hN⟩ := norm (c := c) l1 logLeMul p
    choose δ hδ using fun γ => red _ (o γ).1.1
    obtain ⟨F, f1, f2⟩ : ∃ F : Γ → Fin n ⊕ Fin m → matrixSymplecticGroup g ℤ,
        (∀ γ i, matrixInProof_33 (F γ (.inl i)) = (D : ℝ) • cjImpl (δ γ) (continuousLinearMapProj_2 ℝ c (idealIdentity ℝ γ.1 *ᵥ Pi.single i 1))) ∧
          ∀ γ k, matrixInProof_33 (F γ (.inr k)) = (D : ℝ) • cjImpl (δ γ) (lowOnePoint ℝ c (Pi.single k 1)) :=
      ⟨fun γ k => (δ γ).1 * Sum.elim (fun i => ∑ j, γ.1.1 j i • C (.inl j)) (fun k => C (.inr k)) k * (δ γ)⁻¹.1,
        fun γ i => by
          rw [← map_smul, cardIdentityIdentity_4, mulVec_single_one, castInProof_3, Finset.smul_sum]
          refine (map_mul cardIdentity_2 _ _).trans (congrArg (· * _) ((map_mul cardIdentity_2 _ _).trans (congrArg _
            ((map_sum cardIdentity_2 _ _).trans (Finset.sum_congr rfl fun j _ => ?_)))))
          rw [map_zsmul, hC, ← Int.cast_smul_eq_zsmul ℝ, smul_comm]
          rfl, fun γ k => by
          rw [← map_smul, cardIdentityIdentity_4, lowOnePoint, Fintype.linearCombination_apply_single, one_smul]
          exact (map_mul cardIdentity_2 _ _).trans (congrArg (· * _) ((map_mul cardIdentity_2 _ _).trans (congrArg _ (hC (.inr k)))))⟩
    have g1 : ∀ γ v, cjImpl (δ γ) (continuousLinearMapProj_2 ℝ c (idealIdentity ℝ γ.1 *ᵥ v)) = ∑ i, (v i / D) • matrixInProof_33 (F γ (.inl i)) := fun γ v => by
      simp only [f1, smul_smul, div_mul_cancel₀ _ D0Impl, ← map_smul, ← mulVec_smul, ← map_sum, ← mulVec_sum,
        ← pi_eq_sum_univ']
    have g2 : ∀ γ w, cjImpl (δ γ) (lowOnePoint ℝ c w) = ∑ i, (w i / D) • matrixInProof_33 (F γ (.inr i)) := fun γ v => by
      simp only [f2, smul_smul, div_mul_cancel₀ _ D0Impl, ← map_smul, ← map_sum, ← pi_eq_sum_univ']
    have s1 : ∀ x, SubringIsHomogeneousOneData (continuousLinearMapProj_2 ℝ c x) := fun x => by simpa using aevalIdentity_2 (c := c) logLeMul x 0
    have s2 : ∀ w, SubringIsHomogeneousOneData (lowOnePoint ℝ c w) := fun w => by simpa using aevalIdentity_2 (c := c) logLeMul 0 w
    obtain ⟨ν, hν⟩ := ((Set.finite_range fun k => (-lowOnePoint ℝ c (Pi.single k 1) * lowOnePoint ℝ c (Pi.single k 1)).trace).insert
      N).insert 1 |>.bddAbove
    have valuationLePow : ∀ γ k i j, |(F γ k i j : ℝ)| ≤ B * (D * (D * ν)) := fun γ k => by
      have s := (o γ).1.1
      have d := mul_self_pos.2 D0Impl
      refine cardGt _ _ _ (Set.range (F γ)) (s4Impl _ (hδ γ)).1 (mul_assoc (D : ℝ) _ _ ▸ mul_pos d
        (one_pos.trans_le (hν (.inl rfl)))) ?_ _ ⟨k, rfl⟩ ?_
      · rintro _ ⟨j | j, rfl⟩ <;> simp only [f1, f2, transpose_smul, smul_mul_assoc, mul_smul_comm, trace_smul,
          smul_eq_mul, ← mul_assoc (D : ℝ)] <;> refine mul_le_mul_of_nonneg_left ?_ d.le
        · rw [matrixIdentity_653 l1 (sg _ _ s) (cardIdentitySymplecticGroup _ (s1 _)), arithmeticActionIdentity_77 l2Impl _ s, mapMulTraceIdentityEq]
          exact (hN _ (hΓ _ γ.2) _ (o γ) j).trans (hν (.inr (.inl rfl)))
        · rw [matrixIdentity_653 l1 (sg _ _ s) (cardIdentitySymplecticGroup _ (s2 _)), arithmeticActionIdentity_77 l2Impl _ s, mapMulTraceIdentityEq, mulSumProdUnivTwo, tendstoGtAtTop_2 l1 (o γ)]
          exact hν (.inr (.inr ⟨j, rfl⟩))
      · obtain k | k := k <;> simp only [f1, f2, transpose_smul, smul_mul_assoc, mul_smul_comm] <;>
          refine Submodule.smul_mem _ _ ?_
        · rw [intermediateFieldAdjoin_4 l1 (sg _ _ s) (cardIdentitySymplecticGroup _ (s1 _)), arithmeticActionIdentity_77 l2Impl _ s, ← map_mul, ← map_mul, polynomialMvPolynomial l1 (o γ), map_neg,
            mulVec_mulVec, show _ * idealIdentity ℝ γ.1 = _ from idealIdentityIdentity_17 (hΓ _ γ.2) J₀, ← mulVec_mulVec, g1]
          exact neg_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩))
        · rw [intermediateFieldAdjoin_4 l1 (sg _ _ s) (cardIdentitySymplecticGroup _ (s2 _)), arithmeticActionIdentity_77 l2Impl _ s, ← map_mul, ← map_mul, tendstoGtAtTop_2 l1 (o γ), map_neg, g2]
          exact neg_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩))
    obtain ⟨b, hb⟩ := exists_nat_ge (B * (D * (D * ν)))
    have lieLeNorm : ∀ (ε : submoduleAddSubmonoid g) Y, cjImpl ε⁻¹ (cjImpl ε Y) = Y := fun ε Y => by rw [← mulIdentity_51, inv_mul_cancel, yIdentity_47]
    let H : Subgroup Γ :=
      { carrier := {γ | ∃ ε, (∀ v, cjImpl ε (continuousLinearMapProj_2 ℝ c v) = continuousLinearMapProj_2 ℝ c (idealIdentity ℝ γ.1 *ᵥ v)) ∧ ∀ w, cjImpl ε (lowOnePoint ℝ c w) = lowOnePoint ℝ c w}
        one_mem' := ⟨1, fun v => by rw [yIdentity_47, Subgroup.coe_one, idealIdentityEqOne, one_mulVec], fun _ => yIdentity_47 _⟩
        mul_mem' := fun ⟨ε, a, b⟩ ⟨ε', a', b'⟩ => ⟨ε * ε', fun v => by
          rw [mulIdentity_51, a', a, Subgroup.coe_mul, idealIdentityIdentity_2, mulVec_mulVec], fun w => by rw [mulIdentity_51, b', b]⟩
        inv_mem' := fun {γ} ⟨ε, a, b⟩ => ⟨ε⁻¹, fun v => by
          rw [← lieLeNorm ε (continuousLinearMapProj_2 ℝ c (_ *ᵥ _)), a, mulVec_mulVec, Subgroup.coe_inv, (idealIdentityIdentity γ.1).1, one_mulVec],
          fun w => (congrArg _ (b w).symm).trans (lieLeNorm _ _)⟩ }
    refine ⟨H, index H F ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.Finite.pi' fun _ =>
      Set.finite_Icc (-b : ℤ) b).subset (by
        rintro _ ⟨γ, rfl⟩ k i j
        exact abs_le.1 (by exact_mod_cast (valuationLePow γ k i j).trans hb))) fun γ γ' e => ⟨(δ γ)⁻¹ * δ γ', fun v => ?_,
          fun w => by rw [mulIdentity_51, g2, ← e, ← g2, lieLeNorm]⟩, fun γ ⟨ε, e1, e2⟩ => ⟨ε, Subgroup.subset_closure fun A h => ?_,
            fun τ h => ?_⟩⟩
    · rw [Subgroup.coe_mul, idealIdentityIdentity_2, ← mulVec_mulVec, ← lieLeNorm (δ γ) (continuousLinearMapProj_2 ℝ c (_ *ᵥ _)), g1, e, ← g1, mulVec_mulVec,
        Subgroup.coe_inv, (idealIdentityIdentity γ'.1).1, one_mulVec, mulIdentity_51]
    · obtain ⟨x, w, rfl⟩ := (addIff_7 c A).1 h
      refine ⟨_, (addIff_7 c _).2 ⟨idealIdentity ℚ γ.1 *ᵥ x, w, rfl⟩, ?_⟩
      change cardIdentity_2 _ * toR _ = toR _ * cardIdentity_2 _
      rw [toRIdentity_4, toRIdentity_4, toRIdentity_6, toRIdentity_6, toRIdentity_8, show (fun i => ((idealIdentity ℚ γ.1 *ᵥ x) i : ℝ)) = idealIdentity ℝ γ.1 *ᵥ fun i => x i from
        funext fun i => by simp [mulVec, dotProduct], ← e1]
      conv_rhs => rw [← e2, ← map_add, cardIdentityIdentity_4, mul_assoc, cardIdentityEqOne_2, mul_one]
    · obtain ⟨x, -, q⟩ := pt g n m L J₀ c p τ h
      refine (l1 g).2.1 (ha γ _ _ q).1.1 (sg _ _ h.1) ?_
      rw [(ha γ _ _ q).2, arithmeticActionIdentity_77 l2Impl _ h.1, q.2, cardEqAdd, cardEqAdd, map_add, map_smul, e1, e2]
      rfl
  · obtain ⟨r, tendstoGtAtTop, H⟩ := SiegelModularVarieties.ThetaGaloisAction.sumBound_22 p.2
    choose b hb using fun j => exists_nat_ge
      ((-(isKillingDistinct L ℝ * (1 + (2 : ℝ) • ad L ℝ J₀ ^ 2)) : Matrix _ _ ℝ) j j / r)
    refine .of_finite_image (f := fun γ : Γ => γ.1.1) ((Set.Finite.pi' fun _ => Set.Finite.pi' fun j =>
      Set.finite_Icc (-b j : ℤ) (b j)).subset ?_) fun _ _ _ _ e => Subtype.ext (Units.ext e)
    rintro _ ⟨γ, h, rfl⟩ i j
    have e : idealIdentity ℝ γ.1 *ᵥ J₀ = J₀ := injectiveMatrix_4 c ((o γ).2.symm.trans ((congrArg ofRealIdentity (h _ (memMatrixMembership c l1).1)).trans (memMatrixMembership c l1).2))
    have t := idealIdentityIdentity_17 (hΓ _ γ.2) J₀
    have := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)) tendstoGtAtTop.le).trans
      (H (idealIdentity ℝ γ.1 *ᵥ Pi.single j 1))
    rw [e] at t
    rw [mulVec_mulVec, neg_mul, mul_assoc, t, ← mul_assoc, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      mulVec_mulVec, mul_neg, ← mul_assoc, ← mul_assoc, idealIdentityIdentity_4 (hΓ _ γ.2), mulVec_single_one, mulVec_single_one,
      dotProduct_single_one, ← le_div_iff₀' tendstoGtAtTop] at this
    have k : γ.1.1 i j ^ 2 ≤ b j := by exact_mod_cast show ((γ.1.1 i j : ℤ) : ℝ) ^ 2 ≤ b j from this.trans (hb j)
    exact abs_le.1 ((Int.le_self_sq _).trans ((sq_abs _).trans_le k))

end SymplecticEmbeddingZilberPink.U
