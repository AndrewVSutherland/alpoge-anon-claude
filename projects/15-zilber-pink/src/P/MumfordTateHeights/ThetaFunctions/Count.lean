import P.MumfordTateHeights.ThetaFunctions.TraceTraceSingleMul

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.MumfordTateBounds.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem up {x y : ℝ} {a : ℕ} (hx : 2 ≤ x) (h0 : 0 ≤ y) (h : y ≤ x ^ a) (c : ℕ) :
    (y + 2) ^ c ≤ x ^ ((a + 2) * c) := by
  rw [pow_mul, pow_add]
  have := one_le_pow₀ (n := a) (one_le_two.trans hx)
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hx 2) (zero_le_one.trans this)
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem countImpl {ι α : Type} [Fintype ι] [Nonempty α] (P : ℕ) (Φ : (ι → ℤ) → α → Prop)
    (h : ∀ d p q, Φ d p → Φ d q → p = q) : ∃ S : Finset α, S.card ≤ (2 * P + 1) ^ Fintype.card ι ∧
      ∀ d p, (∀ i, |(d i : ℝ)| ≤ P) → Φ d p → p ∈ S := by
  classical
  refine ⟨(Fintype.piFinset fun _ => Finset.Icc (-P : ℤ) P).image fun d => Classical.epsilon (Φ d),
    Finset.card_image_le.trans (le_of_eq ?_), fun d p h1 h2 => Finset.mem_image.2 ⟨d,
      Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast h1 i)),
      h d _ _ (Classical.epsilon_spec ⟨p, h2⟩) h2⟩⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
  congr 1
  omega

theorem cenImpl (h1 : coefficientNormImpl) (h3 : SubmoduleFinrankCondition) (h4 : ModelSequenceOfBlowupsCondition) (d1 : StdIntermediateFieldCondition) (z2Impl : ThetaFunctions.DerivationMvPowerSeriesCondition) (liftExistsNatGe : MvPolynomialTotalDegreeCondition_6) {c : ℝ} (hc : 0 < c) :
    ∃ a : ℕ, ∀ (𝔫 : Lie g) τ (X : ℕ) (x : ℝ), X + 2 ≤ x → MatrixIsSymmHermiteHermiteData c τ → SubSubmoduleCondition 𝔫 τ → MatrixSubmoduleCondition (mulEqDiagonal 𝔫) X →
    ∃ (𝔷 : Lie g) (D : ℕ), SubSubmoduleCondition 𝔷 τ ∧ (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) ∧
      (∀ Y, SubringIsHomogeneousOneData Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ submoduleInProof_2 𝔷) ∧ MatrixSubmoduleCondition (mulEqDiagonal 𝔷) D ∧ D ≤ x ^ a := by
  obtain ⟨κ, H⟩ := liftExistsNatGe g c hc
  obtain ⟨b, Z⟩ := z2Impl (idealMvPowerSeries_2 g)
  obtain ⟨-, ⟨𝔰, s1, s2⟩, -, s3Impl, -⟩ := h4 g
  refine ⟨(((κ + 2) * b + 2) * b + 2) * κ, fun 𝔫 τ X x hx r n d => ?_⟩
  obtain ⟨𝔷, z1Impl, powMemAddSubmonoid⟩ := s3Impl (mulEqDiagonal 𝔫)
  have n' : SubSubmoduleCondition (𝔰 ⊓ 𝔷) τ := ⟨r.1, fun A hA => (s1 A).1 hA.1, fun A hA => (submoduleIdentity_4 h4 _ _).ge
    ⟨((h3 g).2.2 𝔰).2.2.1 _ ((s2 _).2 ((h1 g).1 τ r.1).2.1) _ (toRMemSubmodule hA.1), (powMemAddSubmonoid _).2 fun B hB => by
      have k := (powMemAddSubmonoid _).1 (toRMemSubmodule hA.2)
      linear_combination (norm := noncomm_ring) ofRealIdentity τ * k B hB - k B hB * ofRealIdentity τ -
        mulIdentity_32 k (n.2.2 B hB)⟩⟩
  obtain ⟨-, a1, a2⟩ := Z ((X + 2) ^ κ) (by positivity)
  obtain ⟨D, b1Impl, b2Impl⟩ := (H _ τ n').2 _ (by positivity) ((Z (((X + 2) ^ κ + 2) ^ b)
    (by positivity)).2.2 𝔰.toSubmodule 𝔷.toSubmodule (by
      convert a1 _ (d1 g).1 using 1
      refine Set.ext fun A => (s1 A).trans ?_
      change _ ↔ Aᵀ * derivationInProof _ + derivationInProof _ * A = 0
      rw [← zero_sub, derivationIdentity_5, oneApplyCastInjectiveEq, show derivationInProof (0 : matrixSymplecticGroup g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
        zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, SubringIsHomogeneousOneData]) (by
      convert (a2 𝔫.toSubmodule ⊥ ((H 𝔫 τ n).1 X r d) fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
      exact Set.ext fun A => (z1Impl A).trans (forall₂_congr fun B _ => sub_eq_zero.symm))).2.1
  have x2Impl : 2 ≤ x := le_trans (le_add_of_nonneg_left X.cast_nonneg) hx
  exact ⟨_, D, n', fun A hA B hB => ((z1Impl B).1 hB.2 A hA).symm, fun Y y1Impl y2 => (submoduleIdentity_4 h4 _ _).ge
    ⟨(s2 Y).2 y1Impl, (powMemAddSubmonoid Y).2 y2⟩, b1Impl, b2Impl.trans (up x2Impl (by positivity) (up x2Impl (by positivity)
      (up x2Impl (by positivity) (pow_le_pow_left₀ (by positivity) hx κ) b) b) κ)⟩

theorem xLeMul (h3 : SubmoduleFinrankCondition) (h5 : LieSubmoduleCondition) {𝔩 lieInProof_138 : Lie g} {τ τ' N v} (h : SubSubmoduleCondition 𝔩 τ) (h' : SubSubmoduleCondition lieInProof_138 τ')
    (p : AddSubmonoidFormIsHomogeneousData 𝔩 N v) (p' : AddSubmonoidFormIsHomogeneousData lieInProof_138 N v) : 𝔩 ≤ lieInProof_138 := fun A hA => (((h3 g).2.2 lieInProof_138).2.1 A).1
  (((submoduleInProof_2 lieInProof_138).smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne')).1
    (((h5 g 𝔩 τ h).2.2.2.2.2 N v p).2.1 _ (toRMemSubmodule hA) ▸ ((h5 g lieInProof_138 τ' h').2.2.2.2.2 N v p').1 _))

theorem submoduleMembership_48 {γ : submoduleAddSubmonoid g} {𝔩 lieInProof_138 : Lie g} (h : numberFieldHeight (derivationInProof γ.1) 𝔩 lieInProof_138) {Y} (hY : Y ∈ submoduleInProof_2 𝔩) :
    matrixInProof_33 γ.1 * Y * matrixInProof_33 γ⁻¹.1 ∈ submoduleInProof_2 lieInProof_138 :=
  submoduleIff (P := (submoduleInProof_2 lieInProof_138).comap (LinearMap.mulRight ℝ (matrixInProof_33 γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixInProof_33 γ.1)))
    (fun A hA => by
      have := toRMemSubmodule ((h A).1 hA)
      rwa [← mulEqOne_9, toRIdentity_2, toRIdentity_2, toRDerivation, toRDerivation] at this) hY

theorem arithmeticActionInProof_6 (h2 : TendstoFilterCondition) {γ : submoduleAddSubmonoid g} {𝔩 lieInProof_138 : Lie g} (h : numberFieldHeight (derivationInProof γ.1) 𝔩 lieInProof_138) {t τ} (hτ : τ ∈ pNeEval g)
    (p : IntermediateFieldMatrixSubmoduleData 𝔩 t τ) : IntermediateFieldMatrixSubmoduleData lieInProof_138 (γ.1 * t * γ⁻¹.1) (arithmeticActionImpl γ.1 τ) := by
  have i1Impl : derivationInProof γ⁻¹.1 * derivationInProof γ.1 = 1 := by rw [← mulIdentity_12, mulInvRoot, oneIdentity_5]
  have i2Impl := mul_eq_one_comm.1 i1Impl
  have i3Impl := mulEqOne_13 γ
  simp only [numberFieldHeight, ← mulEqOne_9] at h
  rw [IntermediateFieldMatrixSubmoduleData, mulIdentity_12, mulIdentity_12, toRIdentity h2 γ hτ]
  refine ⟨(h _).1 p.1, fun A' hA e => ?_⟩
  obtain ⟨A, rfl⟩ : ∃ A, A' = derivationInProof γ.1 * A * derivationInProof γ⁻¹.1 := ⟨derivationInProof γ⁻¹.1 * A' * derivationInProof γ.1, by
    rw [mul_assoc, mul_assoc, i2Impl, mul_one, ← mul_assoc, i2Impl, one_mul]⟩
  have := p.2 A ((h A).2 hA) (by
    simpa only [← mul_assoc, i1Impl, one_mul, show ∀ x, x * derivationInProof γ⁻¹.1 * derivationInProof γ.1 = x from fun x => by
      rw [mul_assoc, i1Impl, mul_one]] using congrArg (fun x => derivationInProof γ⁻¹.1 * x * derivationInProof γ.1) e)
  rw [toRIdentity_2, toRIdentity_2, toRDerivation, toRDerivation]
  linear_combination (norm := noncomm_ring) matrixInProof_33 γ.1 * (this + ofRealIdentity τ * i3Impl * toR A - toR A * i3Impl * ofRealIdentity τ) *
    matrixInProof_33 γ⁻¹.1

theorem existsMvPolynomialAeval (h1 : coefficientNormImpl) (h5 : LieSubmoduleCondition) (h10Impl : LieValuationPrimesCondition) {𝔫 𝔷 : Lie g} {τ D v} (h : valuationPrimes 𝔫 τ) (hz : SubSubmoduleCondition 𝔷 τ)
    (hc : ∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A)
    (hm : ∀ Y, SubringIsHomogeneousOneData Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ submoduleInProof_2 𝔷) (p : AddSubmonoidFormIsHomogeneousData 𝔷 D v) :
    (D : ℝ) • ofRealIdentity τ - eNNRealIdentity (matrixInProof_33 v) (ofRealIdentity τ) ∈ submoduleInProof_2 𝔫 := by
  obtain ⟨A, a1, a2⟩ := (h5 g 𝔫 τ h.1).2.2.2.2.1
  obtain ⟨-, q0, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨q1Impl, q2Impl, q3Impl, -⟩ : (∀ Y, eNNRealIdentity (matrixInProof_33 v) Y ∈ submoduleInProof_2 𝔷) ∧ (∀ Y ∈ submoduleInProof_2 𝔷, eNNRealIdentity (matrixInProof_33 v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (eNNRealIdentity (matrixInProof_33 v) Y * Z).trace = (Y * eNNRealIdentity (matrixInProof_33 v) Z).trace) ∧ _ := q D v p
  have m := hm (ofRealIdentity τ - A) (by
    have s1 : _ = _ := ((h1 g).1 τ h.1.1).2.1
    have s2 : _ = _ := submoduleIffLinearMap h.1.2.1 a1
    rw [SubringIsHomogeneousOneData, transpose_sub]
    linear_combination (norm := noncomm_ring) s1 - s2) fun B hB => (a2 _ (toRMemSubmodule hB)).1
  have k : ∀ Z ∈ submoduleInProof_2 𝔷, (A * Z).trace = 0 := fun Z hZImpl => traceEqZero_4 (fun B hB => by
    rw [trace_mul_comm]
    refine traceEqZero_4 (fun C hC => ?_) a1
    rw [← toRIdentity_2, toREqTrace, Rat.cast_eq_zero]
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ B))).2 ?_
      (((h10Impl g 𝔫 τ).2 h).2.1 C hC)
    rintro _ ⟨a, ha, b, -, rfl⟩
    change (B * (a * b - b * a)).trace = 0
    rw [← traceIdentity_7, hc a ha B hB, sub_self, zero_mul, trace_zero]) hZImpl
  have := q0 _ (sub_mem (q1Impl (ofRealIdentity τ)) (Submodule.smul_mem _ (D : ℝ) m)) fun Z hZImpl => by
    rw [sub_mul, trace_sub, q3Impl, q2Impl Z hZImpl, mul_smul_comm, smul_mul_assoc, sub_mul, smul_sub, trace_sub,
      trace_smul _ (A * Z), k Z hZImpl, smul_zero, sub_zero, sub_self]
  rw [sub_eq_zero.1 this, ← smul_sub, sub_sub_cancel]
  exact Submodule.smul_mem _ _ a1

theorem t3Impl (h1 : coefficientNormImpl) (h2 : TendstoFilterCondition) (h3 : SubmoduleFinrankCondition) (h4 : ModelSequenceOfBlowupsCondition) (h5 : LieSubmoduleCondition) (h9Impl : LieSubmoduleSubmoduleCondition) (h10Impl : LieValuationPrimesCondition) (h12 : SymplecticGroupSubDepCondition)
    (s4Impl : mvPolynomialInProof_18) (cardGt : NumberFieldFinrankCondition_7) (leCiSupBddAboveRangeLe : LieDerivationCondition) (d1 : StdIntermediateFieldCondition) (z2Impl : ThetaFunctions.DerivationMvPowerSeriesCondition) (liftExistsNatGe : MvPolynomialTotalDegreeCondition_6) (ta : IntermediateFieldCountableCondition_2) (tb : IntermediateFieldAlgebraicCondition_3) : SpanBoundArithmeticActionCondition :=
    fun g c hc => by
  obtain ⟨a, Ha⟩ := cenImpl (g := g) h1 h3 h4 d1 z2Impl liftExistsNatGe hc
  obtain ⟨C1, H1⟩ := ta g c hc
  obtain ⟨C2Impl, H2⟩ := leCiSupBddAboveRangeLe g c hc
  obtain ⟨c', hc', w⟩ := s4Impl g c hc
  obtain ⟨fEqFinrank, H3Impl⟩ := cardGt (idealMvPowerSeries_2 g) c' hc'
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (max C1 C2Impl) (max fEqFinrank 1)) (one_lt_two (α := ℝ))
  simp only [max_lt_iff] at hk
  let ι := Option ((idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) × idealMvPowerSeries_2 g × idealMvPowerSeries_2 g ⊕ (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) × idealMvPowerSeries_2 g × idealMvPowerSeries_2 g ⊕ idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)
  refine ⟨(k + (a + 1) * 2 + 2) * Fintype.card ι, fun τ X Y r => ?_⟩
  obtain ⟨S, S1, S2Impl⟩ := countImpl ((X + Y + 2) ^ (k + (a + 1) * 2)) (fun (d : ι → ℤ) (p : Pt g) =>
    ∃ 𝔩, SubSubmoduleCondition 𝔩 p ∧ AddSubmonoidFormIsHomogeneousData 𝔩 X (of fun i j => d (some (.inr (.inl (i, j))))) ∧
      IntermediateFieldMatrixSubmoduleData 𝔩 (of fun i j => d (some (.inr (.inr (i, j))))) p ∧ (d none : ℝ) ≠ 0 ∧
      (d none : ℝ) • ofRealIdentity p - eNNRealIdentity (matrixInProof_33 (of fun i j => d (some (.inl (i, j))))) (ofRealIdentity τ) ∈ submoduleInProof_2 𝔩) (by
    rintro d p q ⟨𝔩, p1, p2, p3Impl, primrecGtPair, primrecGt⟩ ⟨lieInProof_138, q1Impl, q2Impl, q3Impl, -, q5⟩
    obtain rfl := le_antisymm (xLeMul h3 h5 p1 q1Impl p2 q2Impl) (xLeMul h3 h5 q1Impl p1 q2Impl p2)
    refine tb g 𝔩 _ q p q1Impl ⟨p1.1, ((submoduleInProof_2 𝔩).smul_mem_iff primrecGtPair).1 ?_⟩ q3Impl p3Impl
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem primrecGt q5)
  refine ⟨S, S1.trans ?_, fun 𝔫 t τ' γ h d hw p hY r' => ?_⟩
  · rw [pow_mul _ (_ + 2), pow_add _ _ 2]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.one_le_pow (k + (a + 1) * 2) (X + Y + 2) (by omega)
    have := Nat.mul_le_mul_left ((X + Y + 2) ^ (k + (a + 1) * 2))
      (Nat.pow_le_pow_left (Nat.le_add_left 2 (X + Y)) 2)
    omega
  have xNeZeroIsHomogeneousXNotMem : (0 : ℝ) ≤ X := X.cast_nonneg
  have ContainsSpecialLinearPtsCondition : (0 : ℝ) ≤ Y := Y.cast_nonneg
  obtain ⟨𝔷, D, z1Impl, powMemAddSubmonoid, finCasesExacts, connInProof, connInProof_2⟩ := Ha 𝔫 τ X (X + Y + 2) (by linarith) r h.1 d
  obtain ⟨v, idealSpan⟩ := ((h5 g 𝔷 τ z1Impl).2.2.2.1 D).1 connInProof
  obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨𝔩, cjImpl⟩ := a1 𝔫
  obtain ⟨-, a3, a4Impl⟩ := a2 _ _ cjImpl
  have n' := (a4Impl τ' hw.1).1 ((h9Impl g 𝔫 τ h.1).2.1 τ' hw).1
  rw [← (h2 g).1] at n'
  obtain ⟨v', b1Impl, b2Impl⟩ := H2 𝔩 _ X r' n' (a3 γ rfl X d)
  have p' := arithmeticActionInProof_6 h2 cjImpl hw.1 p
  refine S2Impl (fun o => o.elim D (Sum.elim (fun i => (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v) i.1 i.2)
    (Sum.elim (fun i => v' i.1 i.2) fun i => (γ.1 * t * γ⁻¹.1) i.1 i.2))) _ ?_
    ⟨𝔩, n', ⟨d.1, b2Impl⟩, p', by simpa using connInProof.1.ne', ?_⟩
  · have x1 : (1 : ℝ) ≤ X + Y + 2 := by linarith
    have e1 := le_self_pow₀ x1 a.succ_ne_zero
    have e2 := connInProof_2.trans (pow_le_pow_right₀ x1 a.le_succ)
    have e3Impl := le_self_pow₀ (x1.trans e1) two_ne_zero
    have fin : ∀ {s C y : ℝ}, s ≤ C * y → C < 2 ^ k → 0 ≤ y → y ≤ ((X + Y + 2) ^ (a + 1)) ^ 2 →
        s ≤ ((X + Y + 2) ^ (k + (a + 1) * 2) : ℕ) := fun h0 h1 h2 h3 => h0.trans (by
      push_cast
      rw [pow_add _ k, pow_mul]
      exact mul_le_mul (h1.le.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) h3 h2
        (by positivity))
    rintro (_ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · exact fin (by simp) hk.2.2 D.cast_nonneg (e2.trans e3Impl)
    · refine fin ?_ hk.1.1 (sq_nonneg _) (pow_le_pow_left₀ D.cast_nonneg e2 2)
      have := H1 𝔫 𝔷 τ τ' γ D v r h.1 z1Impl powMemAddSubmonoid hw r' idealSpan j.1 j.2 i.1 i.2
      rwa [← transpose_transpose γ⁻¹.1, ← mulIdentity_130, ← mulMemP, singleEqMatrix] at this
    · exact fin (b1Impl i j) hk.1.2 (sq_nonneg _) (pow_le_pow_left₀ xNeZeroIsHomogeneousXNotMem (le_trans (by linarith) e1) 2)
    · have u := (isUnit_iff_isUnit_det _).1 ((h1 g).1 _ r'.1).2.2.1.isUnit
      have s : _ = _ := submoduleIffLinearMap n'.2.1 (toRMemSubmodule p'.1)
      have s' := p'.2 _ p'.1 rfl
      rw [toRDerivation] at s s'
      have e : (matrixInProof_33 (γ.1 * t * γ⁻¹.1))ᵀ * matrixInProof_17 (arithmeticActionImpl γ.1 τ') =
          -(matrixInProof_17 (arithmeticActionImpl γ.1 τ') * matrixInProof_33 (γ.1 * t * γ⁻¹.1)) := by
        rw [matrixInProof_17]
        linear_combination (norm := noncomm_ring) -(s * ofRealIdentity (arithmeticActionImpl γ.1 τ')) - J (Fin g) ℝ * s'
      refine fin (H3Impl _ _ (Y + 1) {γ.1 * t * γ⁻¹.1} (w _ r').1 (by linarith) (fun B hB => ?_) _ rfl ?_ i j)
        hk.2.1 (by linarith) (le_trans (by linarith) (e1.trans e3Impl))
      · rw [hB, e, trace_mul_comm, neg_mul, mul_neg, mul_assoc (matrixInProof_17 _), nonsing_inv_mul_cancel_left _ _ u,
          ← mulIdentity_21, trace_neg, ← toRDerivation, toREqTrace, derivationEqTrace, ← mul_assoc, trace_mul_comm]
        simp only [← mul_assoc, mulInvRoot, one_mul, show ∀ x, x * γ⁻¹.1 * γ.1 = x from fun x => by
          rw [mul_assoc, mulInvRoot, mul_one]]
        exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl)
      · rw [mul_assoc _ _ (matrixInProof_17 _), e, mul_neg, nonsing_inv_mul_cancel_left _ _ u]
        exact neg_mem (Submodule.subset_span ⟨_, rfl, rfl⟩)
  · change ((D : ℤ) : ℝ) • _ - eNNRealIdentity (matrixInProof_33 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v)) _ ∈ _
    rw [mulIdentity_21, mulMemP, show matrixInProof_33 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ) = kroneckerMap (· * ·) (matrixInProof_33 γ.1)
      (matrixInProof_33 γ⁻¹.1)ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _, mulIdentity_130, transpose_transpose,
      toRIdentity h2 γ hw.1, ← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub, Int.cast_natCast]
    refine submoduleMembership_48 cjImpl ?_
    simpa only [smul_sub, sub_add_sub_cancel] using add_mem (Submodule.smul_mem _ (D : ℝ) hw.2)
      (existsMvPolynomialAeval h1 h5 h10Impl h z1Impl powMemAddSubmonoid finCasesExacts idealSpan)

theorem powBoundInProof_1939 (h4 : ModelSequenceOfBlowupsCondition) (h9Impl : LieSubmoduleSubmoduleCondition) (h11Impl : LieSubmoduleSubmoduleCondition_3) (z2Impl : ThetaFunctions.DerivationMvPowerSeriesCondition) (liftExistsNatGe : MvPolynomialTotalDegreeCondition_6) {c : ℝ} (hc : 0 < c) :
    ∃ κ : ℕ, ∀ (𝔫 : Lie g) τ τ₁ X N₁, MatrixIsSymmHermiteHermiteData c τ₁ → SubSubmoduleCondition 𝔫 τ → 𝔫 ≤ subDep τ → τ₁ ∈ submoduleSubmodule 𝔫 τ → MatrixSubmoduleCondition (mulEqDiagonal 𝔫) X →
      EncArrTopEncData τ₁ N₁ → ∃ N, EncArrTopEncData τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, H⟩ := liftExistsNatGe g c hc
  obtain ⟨b, Z⟩ := z2Impl (idealMvPowerSeries_2 g)
  refine ⟨(((κ + 2) * b + κ + 2) * b + κ + 2) * κ, fun 𝔫 τ τ₁ X N₁ r n hm hw d ⟨𝔨, ⟨a1, a2⟩, d'⟩ => ?_⟩
  have n1 := ((h9Impl g 𝔫 τ n).2.1 τ₁ hw).1
  have key : ∀ x ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule,
      ∀ y ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule, ∃ a ∈ 𝔫, ∃ b ∈ 𝔨 ⊓ 𝔫.normalizer,
        ∃ b' ∈ 𝔨 ⊓ 𝔫.normalizer, x * y - y * x = a + (b * b' - b' * b) := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨_, sub_mem (add_mem (𝔫.lie_mem ha ha') ((𝔫.mem_normalizer_iff b).1 hb.2 a' ha'))
      ((𝔫.mem_normalizer_iff b').1 hb'.2 a ha), b, hb, b', hb', ?_⟩
    simp only [Ring.lie_def]
    noncomm_ring
  let 𝔥 : Lie g := { 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
      exact Submodule.mem_sup.2 ⟨a, ha, _, (𝔨 ⊓ 𝔫.normalizer).lie_mem hb hb', e.symm⟩ }
  have ad : IntegralIdentityLogCondition 𝔥 τ := ⟨n.1, fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have s1 : _ = _ := n.2.1 a ha
    have s2 : _ = _ := a1.2.1 b hb.1
    rw [SubringIsHomogeneousOneData, transpose_add]
    linear_combination (norm := noncomm_ring) s1 + s2, sub_sub_cancel (ofRealIdentity τ₁) (ofRealIdentity τ) ▸ sub_mem
      (submoduleBound (lieInProof_138 := 𝔥) (fun _ h => Submodule.mem_sup_right h) ((submoduleIdentity_4 h4 _ _).ge
        ⟨a1.2.2, ((h4 g).2.2.1 𝔫 _).2 n1.2.2⟩))
      (submoduleBound (lieInProof_138 := 𝔥) (fun _ h => Submodule.mem_sup_left h) hw.2)⟩
  have xNeZeroIsHomogeneousXNotMem : (0 : ℝ) ≤ X := X.cast_nonneg
  have inlInr_2 : (0 : ℝ) ≤ N₁ := N₁.cast_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X + N₁ + 2 := ⟨_, rfl⟩
  have x2Impl : 2 ≤ x := by linarith
  have x1 := one_le_two.trans x2Impl
  have normEqCastGt := fun a => pow_nonneg (zero_le_one.trans x1) a
  have finsuppAntidiagIffDegree : ∀ {U : Set (matrixSymplecticGroup g ℚ)} {y : ℝ} {e a a' : ℕ}, ThetaFunctions.MatrixDerivationCondition U ((y + 2) ^ e) → 0 ≤ y →
      (y + 2) ^ e ≤ x ^ a → a ≤ a' → ThetaFunctions.MatrixDerivationCondition U (x ^ a') := fun h h0 h1 h2 =>
    (Z _ (by positivity)).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  have s1 := fun a => finsuppAntidiagIffDegree (a' := a + κ) ((H 𝔫 τ₁ n1).1 X r d) xNeZeroIsHomogeneousXNotMem
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ a)
  have s2 := finsuppAntidiagIffDegree ((H 𝔨 τ₁ ((h11Impl g τ₁).2.1 𝔨 a1).1).1 N₁ r d') inlInr_2
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ ((κ + 2) * b))
  have s3Impl := finsuppAntidiagIffDegree ((Z _ (normEqCastGt _)).2.2 𝔫.toSubmodule 𝔫.toSubmodule (s1 0) (s1 0)).2.2 (normEqCastGt _)
    (up x2Impl (normEqCastGt _) (by rw [zero_add]) b) (Nat.le_add_right _ κ)
  have s4Impl := finsuppAntidiagIffDegree ((Z _ (normEqCastGt _)).2.2 𝔨.toSubmodule 𝔫.normalizer.toSubmodule s2 (by
    convert s3Impl using 1
    exact Set.ext fun A => 𝔫.mem_normalizer_iff A)).2.1 (normEqCastGt _) (up x2Impl (normEqCastGt _) le_rfl b)
      (Nat.le_add_right _ κ)
  obtain ⟨N, b1Impl, b2Impl⟩ := (H 𝔥 τ ((h11Impl g τ).2.1 𝔥 ad).1).2 _ (normEqCastGt _)
    ((Z _ (normEqCastGt _)).2.2 𝔫.toSubmodule (𝔨 ⊓ 𝔫.normalizer).toSubmodule (s1 _) s4Impl).1
  refine ⟨N, ⟨𝔥, ⟨ad, fun x hx y hy => ?_⟩, b1Impl⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
    exact e ▸ add_mem (hm ha) (((h4 g).2.2.2.2 τ₁ hw.1).2 _ (sub_add_cancel (ofRealIdentity τ₁) (ofRealIdentity τ) ▸ add_mem
      (submoduleBound hm hw.2) ((h4 g).2.2.2.2 τ n.1).1.2.2) (a2 b hb.1 b' hb'.1))
  · exact_mod_cast hx ▸ b2Impl.trans (up x2Impl (normEqCastGt _) le_rfl κ)

theorem powBoundInProof_10 (fractionRingAlgebraMap : SubmoduleIsHomogeneousCondition) (h2 : TendstoFilterCondition) (h4 : ModelSequenceOfBlowupsCondition) (h9Impl : LieSubmoduleSubmoduleCondition) (h11Impl : LieSubmoduleSubmoduleCondition_3) (h12 : SymplecticGroupSubDepCondition) (z2Impl : ThetaFunctions.DerivationMvPowerSeriesCondition) (subgroupInProof_2 : subgroupInProof_6)
    (liftExistsNatGe : MvPolynomialTotalDegreeCondition_6) : PrimesSubCondition := fun g => by
  obtain ⟨c, hc, R⟩ := fractionRingAlgebraMap g
  obtain ⟨κ, H⟩ := powBoundInProof_1939 (g := g) h4 h9Impl h11Impl z2Impl liftExistsNatGe hc
  refine ⟨κ, fun 𝔫 τ τ₁ X N₁ n hm hw d x => ?_⟩
  obtain ⟨γ, r⟩ := R τ₁ hw.1
  have s := ((h2 g).2.1 γ).1
  obtain ⟨a1, a0, a2⟩ := h12 g _ s
  obtain ⟨𝔩, cjImpl⟩ := a1 𝔫
  obtain ⟨-, a3, a4Impl⟩ := a2 _ _ cjImpl
  obtain ⟨ackBound_2, -, -, ackBound_3, -⟩ := a4Impl τ n.1
  have u : IsUnit (derivationInProof γ.1).det := SymplecticGroup.symplectic_det s
  obtain ⟨N, b1Impl, b2Impl⟩ := H 𝔩 _ _ X N₁ r (ackBound_2 n) (fun A hA => by
    have e : derivationInProof γ.1 * ((derivationInProof γ.1)⁻¹ * (A * derivationInProof γ.1)) * (derivationInProof γ.1)⁻¹ = A := by
      rw [mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    exact e ▸ ((a0 τ n.1).1 _).1 (hm ((cjImpl _).2 (e.symm ▸ hA)))) (ackBound_3.subset ⟨τ₁, hw, ((h2 g).1 _ _).symm⟩)
    (a3 γ rfl X d) ((subgroupInProof_2 g γ τ₁).1 N₁ x)
  have := (subgroupInProof_2 g γ⁻¹ _).1 N b1Impl
  rw [(h2 g).1, ← (((h2 g).2.2.2 _ s).2 τ n.1).2.2 _ ((h2 g).2.1 γ⁻¹).1, ← mulIdentity_12, mulInvRoot, oneIdentity_5,
    ((h2 g).2.2.1 τ).1] at this
  exact ⟨N, this, b2Impl⟩

end SiegelModularVarieties.MumfordTateBounds.T
