import P.MumfordTateHeights.ThetaFunctions.Count

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.MumfordTateBounds.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem statement_eq_proof_type (h1 : coefficientNormImpl) (h5 : LieSubmoduleCondition) (h9Impl : LieSubmoduleSubmoduleCondition) {𝔩 𝔫 : Lie g} {τ} (h : 𝔩 ≤ 𝔫) (n : SubSubmoduleCondition 𝔩 τ) (n' : SubSubmoduleCondition 𝔫 τ)
    (hw : submoduleSubmodule 𝔩 τ = submoduleSubmodule 𝔫 τ) {A} (hA : A ∈ 𝔫) : ∃ B ∈ 𝔩, ofRealIdentity τ * toR (A - B) = toR (A - B) * ofRealIdentity τ := by
  obtain ⟨-, q0, ⟨N, hN, d⟩, -⟩ := h5 g 𝔩 τ n
  obtain ⟨m, A', hm, e⟩ := evalIff A
  obtain ⟨B, b1Impl, b2Impl⟩ := d A'
  have s := mul_ne_zero (show (N : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hN.ne') hm
  have b3Impl : ((N : ℚ) * m)⁻¹ • derivationInProof B ∈ 𝔩 := 𝔩.toSubmodule.smul_mem _ b1Impl
  have j1Impl := ((h1 g).1 τ n.1).1
  refine ⟨_, b3Impl, (sub_eq_zero.1 (q0 _ (sub_mem_comm_iff.1 (((h9Impl g 𝔫 τ n').2.2.2.1 𝔩 n).1.1 hw.ge
    ⟨mulMemSubmodule_2 n' (toRMemSubmodule (sub_mem hA (h b3Impl))), ?_⟩)) fun Z hZImpl => ?_)).symm⟩
  · generalize toR _ = C
    change ofRealIdentity τ * (ofRealIdentity τ * C - C * ofRealIdentity τ) + (ofRealIdentity τ * C - C * ofRealIdentity τ) * ofRealIdentity τ = 0
    linear_combination (norm := noncomm_ring) j1Impl * C - C * j1Impl
  · rw [traceIdentity_7]
    refine traceEqZero_4 (fun Y hY => ?_) (mulMemSubmodule_2 n hZImpl)
    rw [← toRIdentity_2, toREqTrace, Rat.cast_eq_zero, ← smul_eq_zero_iff_right s, ← trace_smul,
      ← smul_mul_assoc, smul_sub, smul_inv_smul₀ s, mul_smul, ← e, b2Impl Y hY]

theorem mulIdentity_565 (h4 : ModelSequenceOfBlowupsCondition) {τ : Pt g} (h : τ ∈ pNeEval g) {C A} (hC : ofRealIdentity τ * toR C = toR C * ofRealIdentity τ)
    (hA : A ∈ subDep τ) : A * C = C * A := by
  obtain ⟨𝔷, z1Impl, z2Impl⟩ := (h4 g).2.2.2.1 {C}
  exact (z1Impl A).1 (((h4 g).2.2.2.2 τ h).2 𝔷 ((z2Impl _).2 fun B hB => hB ▸ hC) hA) C rfl

theorem impLieMem (h1 : coefficientNormImpl) (traceInProof_7 : SubmoduleFinrankCondition) (h4 : ModelSequenceOfBlowupsCondition) (h5 : LieSubmoduleCondition) (h9Impl : LieSubmoduleSubmoduleCondition) (h10Impl : LieValuationPrimesCondition) (h11Impl : LieSubmoduleSubmoduleCondition_3) : MinpolyIdentitySubDepCondition :=
    fun g τ hτ => by
  obtain ⟨m1, prodEqMul⟩ := (h4 g).2.2.2.2 τ hτ
  have n := ((h11Impl g τ).2.1 _ m1).1
  have j1Impl := ((h1 g).1 τ hτ).1
  refine ⟨(h5 g _ τ n).2.2.1.imp fun N d => ⟨_, ⟨m1, fun A a B b => (subDep τ).lie_mem a b⟩, d⟩,
    fun 𝔥 ⟨a1, a2⟩ => ?_, ((h10Impl g _ τ).1 n).imp fun 𝔩 h => ⟨h.2.1, h.1, h.2.2.1⟩,
    fun 𝔩 h A => statement_eq_proof_type h1 h5 h9Impl h.2.1 h.1.1 n h.2.2, fun 𝔫 p hm n' => ?_⟩
  · rw [sd, minpolyIdentity, minpolyIdentity, show submoduleInProof_2 𝔥 ⊓ normLeSingle τ = submoduleInProof_2 (subDep τ) ⊓ normLeSingle τ from le_antisymm (fun Y hY => ⟨?_, hY.2⟩)
      (inf_le_inf_right _ (submoduleBound (prodEqMul 𝔥 a1.2.2)))]
    have k : ofRealIdentity τ * Y - Y * ofRealIdentity τ ∈ submoduleInProof_2 (subDep τ) := submoduleIff (P := (submoduleInProof_2 (subDep τ)).comap (LinearMap.mulRight ℝ Y -
      LinearMap.mulLeft ℝ Y)) (fun A hA => submoduleIff (P := (submoduleInProof_2 (subDep τ)).comap (LinearMap.mulLeft ℝ (toR A) -
        LinearMap.mulRight ℝ (toR A))) (fun B hB => by
          have := toRMemSubmodule (a2 A hA B hB)
          rwa [toRIdentity_5, toRIdentity_2, toRIdentity_2] at this) hY.1) a1.2.2
    have ha : ofRealIdentity τ * Y + Y * ofRealIdentity τ = 0 := hY.2
    have := mulMemSubmodule_2 n k
    rw [show ofRealIdentity τ * (ofRealIdentity τ * Y - Y * ofRealIdentity τ) - (ofRealIdentity τ * Y - Y * ofRealIdentity τ) * ofRealIdentity τ = -(4 • Y) by
      linear_combination (norm := noncomm_ring) 3 • (j1Impl * Y) + Y * j1Impl - 2 • (ofRealIdentity τ * ha), neg_mem_iff,
      ← Nat.cast_smul_eq_nsmul ℝ] at this
    exact ((submoduleInProof_2 _).smul_mem_iff (by simp)).1 this
  · obtain ⟨𝔩, l1, l2Impl, expLeNorm, logLeMul⟩ := (h10Impl g 𝔫 τ).1 n'
    refine le_antisymm l1 (fun A hA => (Submodule.span_le (p := 𝔩.toSubmodule)).2 ?_ (p hA)) ▸ l2Impl
    rintro _ ⟨A, hA, A', hA', rfl⟩
    obtain ⟨B, b1Impl, b2Impl⟩ := statement_eq_proof_type h1 h5 h9Impl l1 l2Impl.1 n' expLeNorm hA'
    rw [show A * A' - A' * A = A * B - B * A by
      linear_combination (norm := noncomm_ring) mulIdentity_565 h4 hτ b2Impl (hm hA)]
    exact (𝔩.mem_normalizer_iff A).1 (logLeMul hA) B b1Impl

theorem subDep_3 (h4 : ModelSequenceOfBlowupsCondition) (h11Impl : LieSubmoduleSubmoduleCondition_3) (d1 : StdIntermediateFieldCondition) (z2Impl : ThetaFunctions.DerivationMvPowerSeriesCondition) (liftExistsNatGe : MvPolynomialTotalDegreeCondition_6) (impLieMem : MinpolyIdentitySubDepCondition) : DivisorsCardCondition_3 := fun g c hc => by
  obtain ⟨κ, H⟩ := liftExistsNatGe g c hc
  obtain ⟨b, Z⟩ := z2Impl (idealMvPowerSeries_2 g)
  obtain ⟨-, ⟨𝔰, s1, -⟩, -, s3Impl, s4Impl⟩ := h4 g
  refine ⟨(((b + 1 + 2) * b + b + 2) * b + κ + 2) * κ, fun 𝔩 τ N X r h d hX smImpl => ?_⟩
  obtain ⟨𝔢, e1, -⟩ := s3Impl (mulEqDiagonal (subDep τ))
  obtain ⟨𝔷, z1Impl, -⟩ := s3Impl (mulEqDiagonal 𝔢)
  obtain ⟨m1, -⟩ := s4Impl τ r.1
  have e2 : ∀ A, A ∈ 𝔢 ↔ ofRealIdentity τ * toR A = toR A * ofRealIdentity τ := fun A => (e1 A).trans
    ⟨fun h => (mulIdentity_32 (fun B hB => by rw [← toRIdentity_2, h B hB, toRIdentity_2]) m1.2.2).symm,
      fun h B hB => (mulIdentity_565 h4 r.1 h hB).symm⟩
  have key : ∀ x ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule,
      ∀ y ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule, x * y - y * x ∈ 𝔩 := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    rw [show (a + b) * (a' + b') - (a' + b') * (a + b) = a * a' - a' * a by
      linear_combination (norm := noncomm_ring) (e1 b).1 hb.2.1 a' (h.2.1 ha') -
        (e1 b').1 hb'.2.1 a (h.2.1 ha) + (z1Impl b).1 hb.2.2 b' hb'.2.1]
    exact 𝔩.lie_mem ha ha'
  let 𝔥 : Lie g := { 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule with
    lie_mem' := fun {x y} hx hy => Submodule.mem_sup_left (key x hx y hy) }
  have ad : IntegralIdentityLogCondition 𝔥 τ := ⟨r.1, fun x hx => (s1 x).1 (sup_le (a := 𝔩.toSubmodule)
    (b := (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule) (c := 𝔰.toSubmodule) (fun A hA => (s1 A).2 (h.1.1.2.1 A hA)) (fun A hA => hA.1) hx), submoduleBound (lieInProof_138 := 𝔥) (fun A hA => by
      obtain ⟨B, b1Impl, b2Impl⟩ := (impLieMem g τ r.1).2.2.2.1 𝔩 h A hA
      have := sub_mem hA (h.2.1 b1Impl)
      exact Submodule.mem_sup.2 ⟨B, b1Impl, A - B, ⟨(s1 _).2 (m1.2.1 _ this), (e2 _).2 b2Impl, (z1Impl _).2
        fun C hC => ((e1 C).1 hC _ this).symm⟩, add_sub_cancel _ _⟩) m1.2.2⟩
  have xNeZeroIsHomogeneousXNotMem := N.cast_nonneg.trans hX
  have x2Impl : 2 ≤ X + 2 := by linarith
  have x1 := one_le_two.trans x2Impl
  have normEqCastGt := fun a => pow_nonneg (zero_le_one.trans x1) a
  have finsuppAntidiagIffDegree : ∀ {U : Set (matrixSymplecticGroup g ℚ)} {y : ℝ} {a a' : ℕ}, ThetaFunctions.MatrixDerivationCondition U y → 0 ≤ y →
      y ≤ (X + 2) ^ a → a ≤ a' → ThetaFunctions.MatrixDerivationCondition U ((X + 2) ^ a') := fun h h0 h1 h2 =>
    (Z _ h0).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  replace smImpl : ThetaFunctions.MatrixDerivationCondition (mulEqDiagonal 𝔢) X := by
    convert smImpl using 1
    refine Set.ext fun A => (e2 A).trans ?_
    change _ ↔ -ofRealIdentity τ * toR A = toR A * -ofRealIdentity τ
    rw [neg_mul, mul_neg, neg_inj]
  have t1 : ThetaFunctions.MatrixDerivationCondition (mulEqDiagonal 𝔷) ((X + 2) ^ b) := by
    convert ((Z X xNeZeroIsHomogeneousXNotMem).2.2 𝔢.toSubmodule ⊥ smImpl fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (z1Impl A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have t2 : ThetaFunctions.MatrixDerivationCondition (mulEqDiagonal 𝔰) ((X + 2) ^ b) := by
    convert (Z X xNeZeroIsHomogeneousXNotMem).2.1 _ (d1 g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * derivationInProof _ + derivationInProof _ * A = 0
    rw [← zero_sub, derivationIdentity_5, oneApplyCastInjectiveEq, show derivationInProof (0 : matrixSymplecticGroup g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, SubringIsHomogeneousOneData]
  have t3Impl := finsuppAntidiagIffDegree ((Z _ (normEqCastGt _)).2.2 𝔢.toSubmodule 𝔷.toSubmodule (finsuppAntidiagIffDegree (a := 1) smImpl xNeZeroIsHomogeneousXNotMem (by linarith)
    (Nat.le_add_left 1 b)) (finsuppAntidiagIffDegree t1 (normEqCastGt _) le_rfl b.le_succ)).2.1 (by positivity) (up x2Impl (normEqCastGt _) le_rfl b)
    (Nat.le_add_right _ b)
  have univPiFinset := finsuppAntidiagIffDegree ((Z _ (normEqCastGt _)).2.2 𝔰.toSubmodule (𝔢 ⊓ 𝔷).toSubmodule (finsuppAntidiagIffDegree t2 (normEqCastGt _) le_rfl
    (Nat.le_add_left b _)) t3Impl).2.1 (by positivity) (up x2Impl (normEqCastGt _) le_rfl b) (Nat.le_add_right _ κ)
  obtain ⟨N', b1Impl, b2Impl⟩ := (H 𝔥 τ ((h11Impl g τ).2.1 𝔥 ad).1).2 _ (normEqCastGt _) ((Z _ (normEqCastGt _)).2.2 𝔩.toSubmodule
    (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule (finsuppAntidiagIffDegree ((H 𝔩 τ h.1.1).1 N r d) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ _)) univPiFinset).1
  exact ⟨N', ⟨𝔥, ⟨ad, fun x hx y hy => h.2.1 (key x hx y hy)⟩, b1Impl⟩, b2Impl.trans (up x2Impl (normEqCastGt _) le_rfl κ)⟩

theorem shift (d1 : StdIntermediateFieldCondition) {M : ℕ} (hM : 0 < M) {τ : Pt g} (h : τ ∈ pNeEval g) (a : idealMvPowerSeries_2 g → ℤ) :
    ∃ (c : toLexInProof g M) (ζ : ℂ), ζ ^ (8 * M ^ 2) = 1 ∧ (polynomialMvPolynomial τ fun i => (a i : ℚ) / M) = ζ * spanBound M τ c := by
  obtain ⟨t1, t2⟩ := (d1 g).2 τ h
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have M1Impl : (0 : ℤ) < M := Int.natCast_pos.2 hM
  obtain ⟨c, m, hc⟩ : ∃ (c : toLexInProof g M) (m : idealMvPowerSeries_2 g → ℤ), ∀ i, ((c i : ℕ) : ℤ) = a i + M * m i :=
    ⟨fun i => ⟨(a i % M).toNat, (Int.toNat_lt (Int.emod_nonneg _ M1Impl.ne')).2 (Int.emod_lt_of_pos _ M1Impl)⟩,
      fun i => -(a i / M), fun i => by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ M1Impl.ne'), Int.emod_def]; ring⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, ThetaFunctions.subringIdentity (-J (Fin g) ℤ) (ThetaFunctions.toSubmoduleInProof m) (fun i => ((a i : ℚ) / M : ℚ)) = z / M :=
    ⟨m ⬝ᵥ (-J (Fin g) ℤ) *ᵥ a, by
      simp only [ThetaFunctions.subringIdentity, ThetaFunctions.toSubmoduleInProof, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div,
        mul_div_assoc, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]⟩
  have e1 : ThetaFunctions.eeImpl (z / M / 2) ^ (8 * M ^ 2) = 1 := by
    rw [ThetaFunctions.eeImpl, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (4 * M * z)]
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    congr 1
    push_cast
    field_simp
    ring
  have e2 : ThetaFunctions.subringInProof_7 (-J (Fin g) ℤ) (ThetaFunctions.toSubmoduleInProof m) (intermediateFieldInProof_9 τ) (fun i => ((a i : ℚ) / M : ℚ)) =
      ThetaFunctions.eeImpl (z / M / 2) * spanBound M τ c := by
    rw [ThetaFunctions.subringInProof_7, hz, spanBound, ← t2]
    congr 2
    ext i
    have : ((c i : ℕ) : ℝ) = a i + M * m i := by exact_mod_cast hc i
    simp [ThetaFunctions.toSubmoduleInProof, this, add_div, M0]
  rw [← t2]
  obtain p | p := t1.mapsToIdentity m <;> rw [p] at e2
  · exact ⟨c, _, e1, e2⟩
  · exact ⟨c, -_, (Even.neg_pow ⟨4 * M ^ 2, by ring⟩ _).trans e1, by rw [neg_mul, ← e2, Pi.neg_apply, neg_neg]⟩

theorem univPiFinset (h2 : TendstoFilterCondition) (d1 : StdIntermediateFieldCondition) (f1 : ThetaFunctions.hcoordEach) : ArithmeticActionSpanBoundCondition := fun g M c 𝒯 b hM => by
  classical
  have MvPolynomialCondition_2 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (toLexInProof g M → toLexInProof g M)) ×ˢ
    Fintype.piFinset fun _ : toLexInProof g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, a4Impl⟩ := f1 k (toLexInProof g M × toLexInProof g M) (fun p => matrixIdentity_3 M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * spanBound M w.2 (w.1.1 p.2) / (w.1.2 p.1 * spanBound M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, padicAlgCl_21, v⟩ := m.val
      obtain ⟨π, ζ, z1Impl, -, z2Impl⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := z2Impl τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff MvPolynomialCondition_2.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 x2Impl using fun c : toLexInProof g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (spanBound M τ c) = κ / s * (ξ c / ζ (f c) * spanBound M (arithmeticActionImpl γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using z1Impl (f c)
        rw [x2Impl] at this
        rw [s2, show σ (spanBound M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), arithmeticActionImpl γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset MvPolynomialCondition_2 _).2 (by rw [div_pow, x1, z1Impl, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [matrixIdentity_3, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero padicAlgCl_21 s0)]
  exact ⟨k₁, ⟨m.src, a1, a2 hζ, fun c₀ c => a4Impl (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

end SiegelModularVarieties.MumfordTateBounds.T
