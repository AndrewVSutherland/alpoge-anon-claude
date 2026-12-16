import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.RatFuncEqTop

set_option autoImplicit false
noncomputable section
namespace SubdomainZilberPink.artinLSeries
open Matrix Complex SiegelModularVarieties
open SubdomainZilberPink.ColIdentityBallData (singleIdentity_8 coneImpl valuationStrictBound RelEvalCondition)
variable {m g : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}
namespace N

def mulSumProdUnivTwo (X Y Z : matrixSymplecticGroup g ℝ) : ℝ := (X * Y * X * Z).trace
theorem addIdentity_956 (X Y Z : matrixSymplecticGroup g ℝ) : mulSumProdUnivTwo X (Y + Z) (Y + Z) = mulSumProdUnivTwo X Y Y + 2 * mulSumProdUnivTwo X Z Y + mulSumProdUnivTwo X Z Z := by
  have : (X * Y * X * Z).trace = (X * Z * X * Y).trace := by
    rw [mul_assoc (X * Y), trace_mul_comm, ← mul_assoc]
  simp only [mulSumProdUnivTwo, mul_add, add_mul, trace_add, this]
  ring
theorem addGt_39 {Y Z : matrixSymplecticGroup g ℝ} (a : SubringIsHomogeneousOneData Y) (b : SubringIsHomogeneousOneData Z) (t : ℝ) : SubringIsHomogeneousOneData (Y + t • Z) := by
  unfold SubringIsHomogeneousOneData at *
  rw [transpose_add, transpose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_add_add_comm, ← smul_add, a, b,
    smul_zero, add_zero]
section
variable (l1 : coefficientNormImpl) {τ : Pt g} (h : τ ∈ pNeEval g) {Y Z : matrixSymplecticGroup g ℝ} (a : SubringIsHomogeneousOneData Y)
include l1 h a
theorem intermediateFieldAdjoin_4 : (matrixInProof_17 τ)⁻¹ * Yᵀ * matrixInProof_17 τ = ofRealIdentity τ * Y * ofRealIdentity τ := by
  have s := ((l1 g).1 τ h).1
  rw [show (matrixInProof_17 τ)⁻¹ = -(ofRealIdentity τ * J _ ℝ) from inv_eq_right_inv (by
    rw [matrixInProof_17, neg_mul_neg, mul_assoc, ← mul_assoc (ofRealIdentity τ), s, neg_one_mul, mul_neg, J_squared, neg_neg]), matrixInProof_17]
  unfold SubringIsHomogeneousOneData at a
  linear_combination (norm := noncomm_ring) ofRealIdentity τ * J (Fin g) ℝ * a * ofRealIdentity τ - ofRealIdentity τ * J_squared (Fin g) ℝ * Y * ofRealIdentity τ
theorem matrixIdentity_653 : (Yᵀ * matrixInProof_17 τ * Y * (matrixInProof_17 τ)⁻¹).trace = mulSumProdUnivTwo (ofRealIdentity τ) Y Y := by
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, intermediateFieldAdjoin_4 l1 h a, mulSumProdUnivTwo]
theorem valuePos_221 (n : Y ≠ 0) : 0 < mulSumProdUnivTwo (ofRealIdentity τ) Y Y := by
  have p := ((l1 g).1 τ h).2.2.1
  have := (p.inv.transpose.kronecker p).dotProduct_mulVec_pos (x := Y.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, matrixIdentity_653 l1 h a] at this
theorem valueNonneg_239 : 0 ≤ mulSumProdUnivTwo (ofRealIdentity τ) Y Y := by
  obtain rfl | n := eq_or_ne Y 0
  exacts [by simp [mulSumProdUnivTwo], (valuePos_221 l1 h a n).le]
theorem submatrixLeTrace (b : SubringIsHomogeneousOneData Z) : 2 * |(Z * Y).trace| ≤ mulSumProdUnivTwo (ofRealIdentity τ) Y Y + mulSumProdUnivTwo (ofRealIdentity τ) Z Z := by
  obtain ⟨s, c, -⟩ := (l1 g).1 τ h
  have k : SubringIsHomogeneousOneData (ofRealIdentity τ * Z * ofRealIdentity τ) := by
    unfold SubringIsHomogeneousOneData at *
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (ofRealIdentity τ)ᵀ * Zᵀ * c - (ofRealIdentity τ)ᵀ * b * ofRealIdentity τ + c * Z * ofRealIdentity τ
  have e : ofRealIdentity τ * (ofRealIdentity τ * Z * ofRealIdentity τ) * ofRealIdentity τ = Z := by
    linear_combination (norm := noncomm_ring) s * Z * ofRealIdentity τ * ofRealIdentity τ - Z * s
  have p := fun t => valueNonneg_239 l1 h (addGt_39 a k t)
  simp only [addIdentity_956] at p
  simp only [mulSumProdUnivTwo, mul_smul_comm, smul_mul_assoc, e, trace_smul, smul_eq_mul, trace_mul_comm Z (_ * _)] at p ⊢
  rcases abs_cases (Z * Y).trace with x | x <;> linarith [p 1, p (-1)]
end

def cardIdentity_2 : matrixSymplecticGroup g ℤ →+* matrixSymplecticGroup g ℝ := (Int.castRingHom ℝ).mapMatrix
theorem toREqCardIdentity (A : matrixSymplecticGroup g ℤ) : toR (derivationInProof A) = cardIdentity_2 A := by ext; simp [toR, derivationInProof, cardIdentity_2]
theorem cardIdentityEqOne_2 (δ : submoduleAddSubmonoid g) : cardIdentity_2 δ⁻¹.1 * cardIdentity_2 δ.1 = 1 := by
  rw [← map_mul, ← Submonoid.coe_mul, inv_mul_cancel]; exact map_one _
def ad (δ : submoduleAddSubmonoid g) : matrixSymplecticGroup g ℝ →ₐ[ℝ] matrixSymplecticGroup g ℝ :=
  .ofLinearMap (.mulRight ℝ (cardIdentity_2 δ⁻¹.1) ∘ₗ .mulLeft ℝ (cardIdentity_2 δ.1))
    ((congrArg (· * _) (mul_one _)).trans (mul_eq_one_comm.1 (cardIdentityEqOne_2 δ))) fun A B => (artinLSeries.D.coeffMemW (cardIdentityEqOne_2 δ) A B).symm
theorem cardIdentityIdentity_4 (δ : submoduleAddSubmonoid g) (Y : matrixSymplecticGroup g ℝ) : ad δ Y = cardIdentity_2 δ.1 * Y * cardIdentity_2 δ⁻¹.1 := rfl
theorem traceIdentity_78 (δ : submoduleAddSubmonoid g) (Y : matrixSymplecticGroup g ℝ) : (ad δ Y).trace = Y.trace := by
  rw [cardIdentityIdentity_4, trace_mul_comm, ← mul_assoc, cardIdentityEqOne_2, one_mul]
theorem mapMulTraceIdentityEq (δ : submoduleAddSubmonoid g) (X Y Z : matrixSymplecticGroup g ℝ) : mulSumProdUnivTwo (ad δ X) (ad δ Y) (ad δ Z) = mulSumProdUnivTwo X Y Z := by
  simp only [mulSumProdUnivTwo, ← map_mul, traceIdentity_78]
theorem cardIdentitySymplecticGroup (δ : submoduleAddSubmonoid g) {Y : matrixSymplecticGroup g ℝ} (a : SubringIsHomogeneousOneData Y) : SubringIsHomogeneousOneData (ad δ Y) := by
  have s := congrArg cardIdentity_2 (SymplecticGroup.mem_iff'.1 δ.2)
  rw [map_mul, map_mul, show cardIdentity_2 (J (Fin g) ℤ) = J (Fin g) ℝ from map_J _ _, show cardIdentity_2 δ.1ᵀ = (cardIdentity_2 δ.1)ᵀ from rfl] at s
  have i := mul_eq_one_comm.1 (cardIdentityEqOne_2 δ)
  have j := congrArg transpose i
  unfold SubringIsHomogeneousOneData at *
  rw [transpose_mul, transpose_one] at j
  rw [cardIdentityIdentity_4, transpose_mul, transpose_mul]
  generalize cardIdentity_2 δ⁻¹.1 = b at *
  generalize cardIdentity_2 δ.1 = r at *
  linear_combination (norm := noncomm_ring) bᵀ * a * b + bᵀ * Yᵀ * s * b + bᵀ * s * Y * b
    - bᵀ * Yᵀ * rᵀ * J (Fin g) ℝ * i - j * J (Fin g) ℝ * r * Y * b
theorem arithmeticActionIdentity_77 (l2Impl : TendstoFilterCondition) (δ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) : ofRealIdentity (arithmeticActionImpl δ.1 τ) = ad δ (ofRealIdentity τ) := by
  rw [(l2Impl g).1, (((l2Impl g).2.2.2 _ ((l2Impl g).2.1 δ).1).2 τ h).2.1, toREqCardIdentity, inv_eq_left_inv (cardIdentityEqOne_2 δ), cardIdentityIdentity_4]
variable (K : CardSubMembershipCondition Q g)
theorem cardIdentityEqSingle : ∃ (D : ℕ) (C : Fin m → matrixSymplecticGroup g ℤ), 0 < D ∧ ∀ i, cardIdentity_2 (C i) = (D : ℝ) • K.comapIffValuation ℝ (Pi.single i 1) := by
  let q := fun p : Fin m × idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => K.c p.1 p.2.1 p.2.2
  choose k hk using fun p => Finset.dvd_prod_of_mem (fun p => (q p).den) (Finset.mem_univ p)
  refine ⟨_, fun i => .of fun a b => k (i, a, b) * (q (i, a, b)).num,
    Finset.prod_pos fun p (_ : p ∈ Finset.univ) => (q p).den_pos, fun i => Matrix.ext fun a b => ?_⟩
  rw [hk (i, a, b), CardSubMembershipCondition.comapIffValuation, Fintype.linearCombination_apply_single, one_smul]
  change ((_ * _ : ℤ) : ℝ) = _ * (q (i, a, b) : ℝ)
  rw [Int.cast_mul, ← Rat.cast_intCast (q _).num, ← Rat.mul_den_eq_num]
  push_cast; ring
theorem liftEqEval (δ : submoduleAddSubmonoid g) (h : subalgebraInProof_3 m ℤ) (e : ∀ v, ad δ (K.comapIffValuation ℝ v) = K.comapIffValuation ℝ (atTopElim ℝ h *ᵥ v)) : K.Lift (derivationInProof δ.1) h 1 := fun v => by
  have c : ∀ v, toR (K.comapIffValuation ℚ v) = K.comapIffValuation ℝ fun i => v i := fun v => Matrix.ext fun _ _ => by
    simp [toR, CardSubMembershipCondition.comapIffValuation, Fintype.linearCombination_apply, Matrix.sum_apply]
  have t : ∀ A B : matrixSymplecticGroup g ℚ, toR (A * B) = toR A * toR B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℝ)
  refine Matrix.map_injective (Rat.cast_injective (α := ℝ)) ?_
  change toR _ = toR _
  rw [one_smul, t, t, c, c, toREqCardIdentity, show (fun i => ((atTopElim ℚ h *ᵥ v) i : ℝ)) = atTopElim ℝ h *ᵥ fun i => v i from
    funext fun i => by simp [atTopElim, mulVec, dotProduct], ← e, cardIdentityIdentity_4, mul_assoc, cardIdentityEqOne_2, mul_one]
end N
open N

theorem totalDegreeIffEval (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (alg : CharZeroFamCondition) (mapsToIdentity : AnalyticOnNhdMapsToCondition) : SubmoduleNontrivialCondition := by
  intro m g Q K N inlInr_2 z hz
  obtain ⟨-, q0, al, -⟩ := alg m g Q K
  obtain ⟨p1, p2, -⟩ := mapsToIdentity m g Q K
  have sp := fun v => ((al ℝ).2.1 v).1
  have tr := fun v w => (((al ℝ).2.1 v).2 w).2.1
  have polynomialMvPolynomial : ∀ z ∈ K.ElimInrCondition_2, ∀ v, ∃ w, ofRealIdentity (K.flipCondition z) * K.comapIffValuation ℝ v * ofRealIdentity (K.flipCondition z) = K.comapIffValuation ℝ w := fun z h v =>
    let ⟨_, _, _, _, e⟩ := (p1 z h.1).2.2.2
    ⟨_, by rw [(p2 z h).2.1, e, ← map_neg]⟩
  clear al p1 alg mapsToIdentity
  obtain ⟨D, C, D0Impl, hC⟩ := cardIdentityEqSingle K
  obtain ⟨N₂, hN⟩ := exists_nat_gt (∑ i, mulSumProdUnivTwo (ofRealIdentity (K.flipCondition z)) (K.comapIffValuation ℝ (Pi.single i 1)) (K.comapIffValuation ℝ (Pi.single i 1)))
  have g0Impl := K.pos
  refine ⟨2 * g * D ^ 2 * Q.det.natAbs ^ 2 * (N * (N₂ + 1)), by positivity, fun δ c ⟨z', hz', ez⟩ => ?_⟩
  choose X hX using c
  have eXImpl : cardIdentity_2 δ.1 = 1 + (2 * g * D ^ 2 * Q.det ^ 2 * (N * (N₂ + 1)) : ℝ) • cardIdentity_2 (.of X) := by
    rw [← sub_eq_iff_eq_add', ← map_one cardIdentity_2, ← map_sub]
    ext i j
    refine (congrArg (Int.cast : ℤ → ℝ) (hX i j)).trans ?_
    simp [cardIdentity_2]
  obtain ⟨V, hV⟩ : ∃ V : subalgebraInProof_3 m ℤ, ∀ i j, (Q * V) i j = -Q.det ^ 2 * (C i * ((.of X * C j - C j * .of X) * δ⁻¹.1)).trace :=
    ⟨-Q.det • (Q.adjugate * .of fun i j => (C i * ((.of X * C j - C j * .of X) * δ⁻¹.1)).trace), fun i j => by
      rw [Matrix.mul_smul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul]
      simp only [Matrix.smul_apply, of_apply, smul_eq_mul]; ring⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + (N * (N₂ + 1) : ℤ) • V := ⟨_, rfl⟩
  let y := (ad δ).toLinearMap ∘ₗ K.comapIffValuation ℝ - K.comapIffValuation ℝ ∘ₗ (atTopElim ℝ M).mulVecLin
  have hy : ∀ v, ad δ (K.comapIffValuation ℝ v) = y v + K.comapIffValuation ℝ (atTopElim ℝ M *ᵥ v) := fun v => (sub_add_cancel _ _).symm
  clear_value y
  have subIsSymm : ∀ v, SubringIsHomogeneousOneData (y v) := fun v => by simpa [hy] using addGt_39 (cardIdentitySymplecticGroup δ (sp v)) (sp (atTopElim ℝ M *ᵥ v)) (-1)
  have h0 : ∀ i j, (K.comapIffValuation ℝ (Pi.single i 1) * y (Pi.single j 1)).trace = 0 := fun i j => by
    have a := congrArg (Int.castRingHom ℝ) (hV i j)
    rw [map_mul, AddMonoidHom.map_trace] at a
    change _ = _ * (cardIdentity_2 _).trace at a
    have b : ∀ Y, ad δ Y = Y + (cardIdentity_2 δ.1 * Y - Y * cardIdentity_2 δ.1) * cardIdentity_2 δ⁻¹.1 := fun Y => by
      rw [sub_mul, mul_assoc Y, mul_eq_one_comm.1 (cardIdentityEqOne_2 δ), mul_one, add_sub_cancel, cardIdentityIdentity_4]
    rw [eq_sub_of_add_eq (hy _).symm, b, eXImpl, add_mul 1, mul_add (K.comapIffValuation ℝ _) 1, one_mul, mul_one, add_sub_add_left_eq_sub,
      mul_sub, mul_add (K.comapIffValuation ℝ _), trace_sub, trace_add, tr, tr, mulVec_mulVec, ← artinLSeries.D.mulIdentity_835, hM, mul_add Q, mul_one, Matrix.mul_smul Q]
    simp only [map_mul, map_sub, hC, mul_smul_comm, smul_mul_assoc, ← smul_sub, trace_smul, smul_eq_mul, eq_intCast,
      atTopElim, mulVec_single_one, single_one_dotProduct, col_apply, map_apply, Matrix.add_apply, Matrix.smul_apply] at a ⊢
    push_cast at a ⊢
    linear_combination 2 * g * (N * (N₂ + 1)) * a
  have h1 : ∀ w v, (K.comapIffValuation ℝ w * y v).trace = 0 := fun w v => by
    rw [pi_eq_sum_univ' v, map_sum, pi_eq_sum_univ' w, map_sum]
    simp only [map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum, trace_smul, h0,
      smul_zero, Finset.sum_const_zero]
  have h2 : ∀ v w, (y v * y w).trace = -2 * g * v ⬝ᵥ atTopElim ℝ (Q - Mᵀ * Q * M) *ᵥ w := fun v w => by
    have := traceIdentity_78 δ (K.comapIffValuation ℝ v * K.comapIffValuation ℝ w)
    rw [map_mul, hy, hy, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, trace_mul_comm _ (K.comapIffValuation ℝ _), h1,
      h1, tr, tr, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
    rw [show atTopElim ℝ (Q - Mᵀ * Q * M) = atTopElim ℝ Q - atTopElim ℝ (Mᵀ * Q * M) by ext; simp [atTopElim], artinLSeries.D.mulIdentity_835, artinLSeries.D.mulIdentity_835, sub_mulVec,
      dotProduct_sub, show atTopElim ℝ Mᵀ = (atTopElim ℝ M)ᵀ from rfl]
    linarith
  have s := (p2 z hz).1
  have s' := (p2 z' hz').1
  have e' : ofRealIdentity (K.flipCondition z') = ad δ (ofRealIdentity (K.flipCondition z)) := ez ▸ arithmeticActionIdentity_77 l2Impl δ s
  have h3 : ∀ w v, mulSumProdUnivTwo (ofRealIdentity (K.flipCondition z')) (K.comapIffValuation ℝ w) (y v) = 0 := fun w v =>
    (polynomialMvPolynomial z' hz' w).elim fun u e => by rw [mulSumProdUnivTwo, e, h1]
  have h4 : ∀ i, mulSumProdUnivTwo (ofRealIdentity (K.flipCondition z')) (y (Pi.single i 1)) (y (Pi.single i 1)) < N₂ := fun i => by
    refine lt_of_le_of_lt ?_ ((Finset.single_le_sum (fun i _ => valueNonneg_239 l1 s (sp _)) (Finset.mem_univ i)).trans_lt hN)
    rw [← mapMulTraceIdentityEq δ (ofRealIdentity (K.flipCondition z)), ← e', hy, addIdentity_956, h3]
    linarith [valueNonneg_239 l1 s' (sp (atTopElim ℝ M *ᵥ Pi.single i 1))]
  have h5 : Q - Mᵀ * Q * M = 0 := Matrix.ext fun i j => by
    refine Int.eq_zero_of_abs_lt_dvd (m := N₂ + 1) ⟨N * (-(Vᵀ * Q * M + Q * V)) i j, ?_⟩ ?_
    · rw [show Q - Mᵀ * Q * M = (N * (N₂ + 1) : ℤ) • -(Vᵀ * Q * M + Q * V) by
        nth_rewrite 1 [hM]
        rw [transpose_add, transpose_one, transpose_smul, add_mul, add_mul, one_mul]
        nth_rewrite 1 [hM]
        simp only [mul_add, mul_one, mul_smul_comm, smul_mul_assoc]
        module, Matrix.smul_apply, smul_eq_mul]
      ring
    · have := submatrixLeTrace l1 s' (subIsSymm (Pi.single j 1)) (subIsSymm (Pi.single i 1))
      rw [h2, mulVec_single_one, single_one_dotProduct, col_apply, atTopElim, map_apply, abs_mul, abs_mul, abs_neg, abs_two,
        Nat.abs_cast] at this
      have g1 : (1 : ℝ) ≤ g := by exact_mod_cast g0Impl
      have : |(((Q - Mᵀ * Q * M) i j : ℤ) : ℝ)| < N₂ + 1 := by
        nlinarith [h4 i, h4 j, abs_nonneg (((Q - Mᵀ * Q * M) i j : ℤ) : ℝ)]
      exact_mod_cast this
  have h6Impl := liftEqEval K δ M fun v => by
    obtain ⟨u, e⟩ := polynomialMvPolynomial z hz v
    have a := congrArg (fun Y => (ad δ Y * y v).trace) e
    simp only [map_mul, ← e', hy, mul_add, add_mul, trace_add, h1, h2, h5] at a
    rw [hy, by_contra fun n : y v ≠ 0 => (valuePos_221 l1 s' (subIsSymm v) n).ne' (by
      have b := h3 (atTopElim ℝ M *ᵥ v) v
      rw [mulSumProdUnivTwo] at b ⊢
      rw [b] at a
      simpa [atTopElim] using a), zero_add]
  rw [sub_eq_zero] at h5
  have d := congrArg det h5
  rw [det_mul, det_mul, det_transpose, mul_right_comm, eq_comm, mul_eq_right₀ q0] at d
  obtain ⟨h, rfl⟩ := (isUnit_iff_isUnit_det M).2 (.of_mul_eq_one _ d)
  have t : ∀ δ : submoduleAddSubmonoid g, derivationInProof δ⁻¹.1 * derivationInProof δ.1 = 1 := fun δ => by
    refine (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans ?_
    rw [← Submonoid.coe_mul, inv_mul_cancel]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨h, ⟨h5.symm, Set.Subset.antisymm ?_ fun w hw => ⟨valuationStrictBound h⁻¹ w, ((p2 w hw).2.2.2.2 δ⁻¹ h⁻¹
    (artinLSeries.D.mulEqDet h6Impl (one_mul 1) (mul_eq_one_comm.1 (t δ)) (t δ) h.mul_inv)).1, ?_⟩⟩, fun i j => ?_, h6Impl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ((p2 w hw).2.2.2.2 δ h h6Impl).1
  · change atTopElim ℂ _ *ᵥ atTopElim ℂ _ *ᵥ w = w
    rw [mulVec_mulVec, ← artinLSeries.D.mulIdentity_835, h.mul_inv, artinLSeries.D.subalgebraEqOne, one_mulVec]
  · rw [hM, add_sub_cancel_left]
    exact (dvd_mul_right _ _).mul_right _

end SubdomainZilberPink.artinLSeries
