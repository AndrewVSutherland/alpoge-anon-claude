import P.SiegelSubdomainBounds.SubdomainZilberPink.TermStabilizer
import P.SiegelSubdomainBounds.SubdomainZilberPink.EigenvectorUnitaryPosSemidef
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.SubgroupArithmeticActionSpanBound
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SubdomainZilberPink.submoduleInProof_10
open Matrix Complex SiegelModularVarieties SubdomainZilberPink.BijectiveFderivCondition Filter Topology Metric
variable {g : ℕ}

instance instMulActionInProof (g : ℕ) : MulAction (submoduleAddSubmonoid g) (pNeEval g) where
  smul γ τ := ⟨arithmeticActionImpl γ.1 τ.1, arithmeticActionMembership γ τ.2⟩
  one_smul _ := Subtype.ext arithmeticActionEqEval
  mul_smul a b τ := Subtype.ext (arithmeticActionIdentity a b τ.2)
def existsDetNatAbs (τ σ : Pt g) : ℂ := (-I • (τ - grpOver σ)).det
def nonnegativeInProof (τ : Pt g) : ℝ := √(2 ^ g * (τ.map im).det)
def finrankIdentity (τ : Pt g) : matrixSymplecticGroup g ℂ := fromCols (matrixInProof_37 τ) (matrixInProof_37 (grpOver τ))
theorem nonnegativeEqDet {τ : Pt g} (h : τ ∈ pNeEval g) : 0 < nonnegativeInProof τ ∧ nonnegativeInProof τ * nonnegativeInProof τ = 2 ^ g * (τ.map im).det :=
  have p : 0 < 2 ^ g * (τ.map im).det := mul_pos (by positivity) h.2.det_pos
  ⟨Real.sqrt_pos.2 p, Real.mul_self_sqrt p.le⟩
theorem nonnegativeIdentity_21 {τ : Pt g} (h : τ ∈ pNeEval g) : existsDetNatAbs τ τ = (nonnegativeInProof τ * nonnegativeInProof τ : ℝ) := by
  have e : -I • (τ - grpOver τ) = ofRealHom.mapMatrix ((2 : ℝ) • τ.map im) := by
    ext i j
    apply Complex.ext <;> simp [grpOver, two_mul]
  rw [existsDetNatAbs, e, ← RingHom.map_det, det_smul, Fintype.card_fin, (nonnegativeEqDet h).2]
  rfl
theorem evalEqZero {a b : Pt g} {s t : ℂ} {A B : matrixSymplecticGroup g ℂ} (ha : A * matrixInProof_37 a = s • matrixInProof_37 a) (hb : B * matrixInProof_37 b = t • matrixInProof_37 b)
    (hA : (J (Fin g) ℂ * A)ᵀ = J (Fin g) ℂ * A) (h : aᵀ = a) :
    (matrixInProof_37 a)ᵀ * ((2 : ℂ)⁻¹ • (-(J (Fin g) ℂ * B) + -(J (Fin g) ℂ * A))) * matrixInProof_37 b = (2⁻¹ * (s - t)) • (b - a) := by
  have e : (matrixInProof_37 a)ᵀ * (J (Fin g) ℂ * matrixInProof_37 b) = b - a := by
    simp [matrixInProof_37, J, transpose_fromRows, fromBlocks_mul_fromRows, fromCols_mul_fromRows, h, sub_eq_neg_add]
  have e1 : (matrixInProof_37 a)ᵀ * (J (Fin g) ℂ * A) = -(s • ((matrixInProof_37 a)ᵀ * J (Fin g) ℂ)) := by
    rw [← hA, ← transpose_mul, Matrix.mul_assoc, ha, Matrix.mul_smul, transpose_smul, transpose_mul, J_transpose,
      Matrix.mul_neg, smul_neg]
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_neg, e1]
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, hb, Matrix.mul_smul, e]
  module
theorem matrixIdentity_1113 (τ : Pt g) : (matrixInProof_37 τ).map (starRingEnd ℂ) = matrixInProof_37 (grpOver τ) := by
  ext (i | i) j <;> simp [matrixInProof_37, grpOver, one_apply, apply_ite (starRingEnd ℂ)]
theorem grpOverIdentity_11 (τ : Pt g) : grpOver (grpOver τ) = τ := Matrix.ext fun _ _ => Complex.conj_conj _
theorem toCEqMatrix {τ : Pt g} (h : τ ∈ pNeEval g) : toC (ofRealIdentity τ) * matrixInProof_37 τ = I • matrixInProof_37 τ ∧
    toC (ofRealIdentity τ) * matrixInProof_37 (grpOver τ) = -I • matrixInProof_37 (grpOver τ) ∧ toC (matrixInProof_17 τ) = -(J (Fin g) ℂ * toC (ofRealIdentity τ)) ∧
    (J (Fin g) ℂ * toC (ofRealIdentity τ))ᵀ = J (Fin g) ℂ * toC (ofRealIdentity τ) := by
  obtain ⟨-, -, h1, -, h2⟩ := (coefficientNormInProof_2 g).1 τ h
  have e : toC (ofRealIdentity τ) * matrixInProof_37 τ = I • matrixInProof_37 τ := (h2 _).2 rfl
  have hJImpl : (J (Fin g) ℝ).map ofRealHom = J (Fin g) ℂ := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite ofReal]
  have e3Impl : toC (matrixInProof_17 τ) = -(J (Fin g) ℂ * toC (ofRealIdentity τ)) := by
    rw [← hJImpl]
    exact (Matrix.map_neg _ (map_neg ofRealHom) _).trans (congrArg Neg.neg (Matrix.map_mul (f := ofRealHom)))
  refine ⟨e, ?_, e3Impl, neg_injective ?_⟩
  · have := congrArg (·.map (starRingEnd ℂ)) e
    simp only [Matrix.map_mul] at this
    rw [show (toC (ofRealIdentity τ)).map (starRingEnd ℂ) = toC (ofRealIdentity τ) from Matrix.ext fun _ _ => conj_ofReal _, matrixIdentity_1113] at this
    rw [this, ← matrixIdentity_1113]
    ext i j
    simp
  · rw [← transpose_neg, ← e3Impl]
    exact congrArg toC (show (matrixInProof_17 τ)ᵀ = matrixInProof_17 τ from h1.1.eq)
theorem finrankIdentityEqNorm {τ σ : Pt g} (h : τ ∈ pNeEval g) (h' : σ ∈ pNeEval g) :
    ‖(finrankIdentity σ).det‖ * |DDImpl (matrixInProof_17 τ) (matrixInProof_17 σ)| * ‖(finrankIdentity τ).det‖ = ‖existsDetNatAbs τ σ‖ * ‖existsDetNatAbs τ σ‖ := by
  obtain ⟨a1, a2, a3, -⟩ := toCEqMatrix h
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩ := toCEqMatrix h'
  have s1 : σᵀ = σ := h'.1
  have s2 : (grpOver σ)ᵀ = grpOver σ := h'.1.map _
  have e0 : ofRealHom.mapMatrix ((2 : ℝ)⁻¹ • (matrixInProof_17 τ + matrixInProof_17 σ)) = (2 : ℂ)⁻¹ • (toC (matrixInProof_17 τ) + toC (matrixInProof_17 σ)) := by
    ext i j
    simp [toC, mul_add]
  have e1 : (starRingEnd ℂ).mapMatrix (finrankIdentity σ) = fromCols (matrixInProof_37 (grpOver σ)) (matrixInProof_37 σ) := by
    rw [RingHom.mapMatrix_apply, finrankIdentity, fromCols_map, matrixIdentity_1113, matrixIdentity_1113, grpOverIdentity_11]
  have e2 : ((starRingEnd ℂ).mapMatrix (finrankIdentity σ))ᵀ * ofRealHom.mapMatrix ((2 : ℝ)⁻¹ • (matrixInProof_17 τ + matrixInProof_17 σ)) * finrankIdentity τ =
      fromBlocks (-I • (τ - grpOver σ)) 0 0 ((starRingEnd ℂ).mapMatrix (-I • (τ - grpOver σ))) := by
    rw [e0, e1, a3, b3Impl, finrankIdentity, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, evalEqZero b2Impl a1 b4Impl s2, evalEqZero b2Impl a2 b4Impl s2,
      evalEqZero b1Impl a1 b4Impl s1, evalEqZero b1Impl a2 b4Impl s1, sub_self, sub_self, mul_zero, zero_smul, zero_smul,
      show 2⁻¹ * (-I - I) = -I by ring, show 2⁻¹ * (I - -I) = I by ring]
    congr 1
    ext i j
    simp [grpOver]
  have e3Impl := congrArg (fun A => ‖A.det‖) e2
  simp only [det_mul, det_transpose, ← RingHom.map_det, det_fromBlocks_zero₂₁, norm_mul, Complex.norm_conj] at e3Impl
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  exact e3Impl
theorem matrixLeCard_12 {τ σ : Pt g} (h : τ ∈ pNeEval g) (h' : σ ∈ pNeEval g) : 1 ≤ DDImpl (matrixInProof_17 τ) (matrixInProof_17 σ) ∧
    (DDImpl (matrixInProof_17 τ) (matrixInProof_17 σ) ≤ 1 → matrixInProof_17 τ = matrixInProof_17 σ) ∧ (∀ v, v ⬝ᵥ matrixInProof_17 σ *ᵥ v ≤ 4 * DDImpl (matrixInProof_17 τ) (matrixInProof_17 σ) ^ 2 * (v ⬝ᵥ matrixInProof_17 τ *ᵥ v)) ∧
    ∀ κ, 1 ≤ κ → (∀ v, v ⬝ᵥ matrixInProof_17 σ *ᵥ v ≤ κ * (v ⬝ᵥ matrixInProof_17 τ *ᵥ v)) → DDImpl (matrixInProof_17 τ) (matrixInProof_17 σ) ≤ κ ^ Fintype.card (idealMvPowerSeries_2 g) :=
  ddImpl ((coefficientNormInProof_2 g).1 τ h).2.2.1 ((coefficientNormInProof_2 g).1 σ h').2.2.1 ((coefficientNormInProof_2 g).1 τ h).2.2.2.1 ((coefficientNormInProof_2 g).1 σ h').2.2.2.1
abbrev comapInProof_2 (x y : pNeEval g) : ℝ := matrixZMod (fun x y : pNeEval g => existsDetNatAbs x.1 y.1) (fun x => nonnegativeInProof x.1) x y
theorem comapEqMatrix (x y : pNeEval g) : comapInProof_2 x y ^ 2 = DDImpl (matrixInProof_17 x.1) (matrixInProof_17 y.1) ∧ 1 ≤ comapInProof_2 x y := by
  have f : ∀ τ ∈ pNeEval g, ‖(finrankIdentity τ).det‖ = nonnegativeInProof τ * nonnegativeInProof τ := fun τ h => by
    have e := finrankIdentityEqNorm h h
    rw [DDImpl, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero, ((coefficientNormInProof_2 g).1 τ h).2.2.2.1, abs_one, mul_one, nonnegativeIdentity_21 h,
      Complex.norm_real, Real.norm_of_nonneg (mul_self_nonneg _)] at e
    exact (mul_self_inj (norm_nonneg _) (mul_self_nonneg _)).1 e
  have e := finrankIdentityEqNorm x.2 y.2
  have p := (nonnegativeEqDet x.2).1
  have q := (nonnegativeEqDet y.2).1
  have d := (matrixLeCard_12 x.2 y.2).1
  rw [f _ x.2, f _ y.2, abs_of_nonneg (zero_le_one.trans d)] at e
  have e2 : comapInProof_2 x y ^ 2 = DDImpl (matrixInProof_17 x.1) (matrixInProof_17 y.1) := by
    rw [comapInProof_2, matrixZMod, div_pow, div_eq_iff (by positivity), sq, ← e]
    ring
  exact ⟨e2, (one_le_sq_iff₀ (div_nonneg (norm_nonneg _) (mul_pos p q).le)).1 (d.trans_eq e2.symm)⟩
theorem surjectiveEqMatrix (γ : submoduleAddSubmonoid g) : Function.Surjective (toR (derivationInProof γ.1)).mulVec ∧ ∀ τ ∈ pNeEval g, ∀ v,
    (toR (derivationInProof γ.1) *ᵥ v) ⬝ᵥ matrixInProof_17 (arithmeticActionImpl γ.1 τ) *ᵥ (toR (derivationInProof γ.1) *ᵥ v) = v ⬝ᵥ matrixInProof_17 τ *ᵥ v := by
  obtain ⟨h1, h2, -, h4⟩ := zmultiplesInProof g
  have hJImpl : (J (Fin g) ℚ).map (Rat.castHom ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have e := congrArg (·.map (Rat.castHom ℝ)) (SymplecticGroup.mem_iff'.1 (h2 γ).1)
  simp only [Matrix.map_mul, hJImpl] at e
  replace e : (toR (derivationInProof γ.1))ᵀ * J (Fin g) ℝ * toR (derivationInProof γ.1) = J (Fin g) ℝ := e
  have u := SymplecticGroup.symplectic_det (SymplecticGroup.mem_iff'.2 e)
  refine ⟨fun v => ⟨(toR (derivationInProof γ.1))⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩, fun τ h v => ?_⟩
  rw [← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, matrixInProof_17, matrixInProof_17, h1,
    ((h4 _ (h2 γ).1).2 τ h).2.1]
  conv_rhs => rw [← e]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, nonsing_inv_mul _ u, Matrix.mul_one]

def DenDetCondition (g : ℕ) : Prop := ∀ γ : submoduleAddSubmonoid g, ∀ τ ∈ pNeEval g,
  ‖(den γ.1 τ).det‖ ^ 2 * ((arithmeticActionImpl γ.1 τ).map im).det = (τ.map im).det
theorem cardEqLinearMap (hP : DenDetCondition g) (Δ : Subgroup (submoduleAddSubmonoid g)) :
    ContDiffPosOutBoundedContinuousData (fun x y : pNeEval g => existsDetNatAbs x.1 y.1) (fun (δ : Δ) x => (den δ.1.1 x.1).det) fun x => nonnegativeInProof x.1 := by
  have pos : ∀ (x : pNeEval g) v, 0 ≤ v ⬝ᵥ matrixInProof_17 x.1 *ᵥ v := fun x v =>
    ((coefficientNormInProof_2 g).1 _ x.2).2.2.1.posSemidef.dotProduct_mulVec_nonneg v
  have cmp : ∀ (x y : pNeEval g) v, v ⬝ᵥ matrixInProof_17 y.1 *ᵥ v ≤ 4 * comapInProof_2 x y ^ 4 * (v ⬝ᵥ matrixInProof_17 x.1 *ᵥ v) ∧
      v ⬝ᵥ matrixInProof_17 x.1 *ᵥ v ≤ 4 * comapInProof_2 x y ^ 4 * (v ⬝ᵥ matrixInProof_17 y.1 *ᵥ v) := fun x y v => by
    rw [show comapInProof_2 x y ^ 4 = (comapInProof_2 x y ^ 2) ^ 2 by ring, (comapEqMatrix x y).1]
    exact ⟨(matrixLeCard_12 x.2 y.2).2.2.1 v, addCommPosDefEq (matrixInProof_17 y.1) (matrixInProof_17 x.1) ▸ (matrixLeCard_12 y.2 x.2).2.2.1 v⟩
  refine ⟨fun x => (nonnegativeEqDet x.2).1, fun γ δ x => ?_, fun γ x => ?_, fun x => nonnegativeIdentity_21 x.2, fun x y h => ?_,
    ⟨16 ^ Fintype.card (idealMvPowerSeries_2 g), 4 * Fintype.card (idealMvPowerSeries_2 g), fun γ x y => ?_⟩, fun y => ?_⟩
  · exact (congrArg det ((((zmultiplesInProof g).2.1 δ.1).2 x.1 x.2).2 γ.1)).trans (det_mul _ _)
  · refine (mul_self_inj (mul_nonneg (nonnegativeEqDet (γ • x).2).1.le (norm_nonneg _)) (nonnegativeEqDet x.2).1.le).1 ?_
    rw [mul_mul_mul_comm, (nonnegativeEqDet (γ • x).2).2, (nonnegativeEqDet x.2).2, ← hP γ.1 x.1 x.2]
    show 2 ^ g * ((arithmeticActionImpl γ.1.1 x.1).map im).det * _ = _
    ring
  · refine (comapEqMatrix x y).2.lt_of_ne fun e => h (Subtype.ext ((coefficientNormInProof_2 g).2.1 x.2 y.2 ?_))
    have := congrArg (J (Fin g) ℝ * ·) ((matrixLeCard_12 x.2 y.2).2.1 (by rw [← (comapEqMatrix x y).1, ← e, one_pow]))
    simpa only [matrixInProof_17, mul_neg, ← Matrix.mul_assoc, J_squared, neg_mul, one_mul, neg_neg] using this
  · have a1 := (comapEqMatrix x y).2
    have a2 := (comapEqMatrix (γ • x) y).2
    have a3 := one_le_pow₀ (n := 4) (one_le_mul_of_one_le_of_one_le a1 a2)
    have a4Impl := (matrixLeCard_12 (γ • y).2 y.2).2.2.2 (16 * (comapInProof_2 x y * comapInProof_2 (γ • x) y) ^ 4) (by linarith) fun v => by
      obtain ⟨w, rfl⟩ := (surjectiveEqMatrix γ.1).1 v
      have b1Impl := (cmp (γ • x) y (toR (derivationInProof γ.1.1) *ᵥ w)).1
      rw [show _ ⬝ᵥ matrixInProof_17 (γ • x).1 *ᵥ _ = _ from (surjectiveEqMatrix γ.1).2 x.1 x.2 w] at b1Impl
      rw [show _ ⬝ᵥ matrixInProof_17 (γ • y).1 *ᵥ _ = _ from (surjectiveEqMatrix γ.1).2 y.1 y.2 w]
      exact b1Impl.trans ((mul_le_mul_of_nonneg_left (cmp x y w).2 (by positivity)).trans_eq (by ring))
    rw [← (comapEqMatrix _ _).1, mul_pow 16, ← pow_mul] at a4Impl
    exact (le_self_pow₀ (comapEqMatrix _ _).2 two_ne_zero).trans a4Impl
  · have hp := ((coefficientNormInProof_2 g).1 _ y.2).2.2.1
    obtain ⟨C, hC⟩ := (Set.finite_range fun p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => (matrixInProof_17 y.1)⁻¹ p.1 p.1 + 4 * matrixInProof_17 y.1 p.2 p.2).bddAbove
    refine summableGtPow (fun (δ : Δ) (p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) => δ.1.1 p.1 p.2)
      (fun γ δ e => Subtype.ext (Subtype.ext (Matrix.ext fun i j => congrFun e (i, j)))) _ C 4 (fun γ => (comapEqMatrix _ _).2)
      fun γ p => ?_
    have b1Impl := (cmp (γ • y) y (toR (derivationInProof γ.1.1) *ᵥ Pi.single p.2 1)).1
    rw [show _ ⬝ᵥ matrixInProof_17 (γ • y).1 *ᵥ _ = _ from (surjectiveEqMatrix γ.1).2 y.1 y.2 _, single_dotProduct, one_mul,
      mulVec_single_one (matrixInProof_17 y.1), col_apply] at b1Impl
    have b2Impl := sumBound_7 hp (toR (derivationInProof γ.1.1) *ᵥ Pi.single p.2 1) p.1
    have b3Impl : (toR (derivationInProof γ.1.1) *ᵥ Pi.single p.2 1) p.1 = γ.1.1 p.1 p.2 := by simp [toR, derivationInProof]
    have b4Impl := one_le_pow₀ (n := 4) (comapEqMatrix (γ • y) y).2
    have pointSubmoduleLePow := mul_le_mul_of_nonneg_right (hC ⟨p, rfl⟩) (zero_le_one.trans b4Impl)
    have phiInProof := le_mul_of_one_le_right (hp.inv.diag_pos (i := p.1)).le b4Impl
    rw [b3Impl] at b2Impl
    show _ ≤ C * comapInProof_2 (γ • y) y ^ 4
    linarith

theorem differentiableAtInProof_11 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ι → E → ℂ) {u : ι → ℝ} (hu : Summable u) {c : E}
    (h : ∀ᶠ x in 𝓝 c, ∀ i, DifferentiableAt ℂ (f i) x ∧ ‖f i x‖ ≤ u i) : DifferentiableAt ℂ (fun x => ∑' i, f i x) c := by
  obtain ⟨r, tendstoGtAtTop, hr⟩ := Metric.eventually_nhds_iff_ball.1 h
  have r1 := half_pos tendstoGtAtTop
  have b := fun x hx => hr x (ball_subset_ball (half_le_self tendstoGtAtTop.le) hx)
  refine (hasFDerivAt_tsum_of_isPreconnected ((hu.add hu).div_const (r / 2)) isOpen_ball
    (convex_ball c (r / 2)).isPreconnected (fun i x hx => (b x hx i).1.hasFDerivAt) (fun i x hx => ?_)
    (mem_ball_self r1) (hu.of_norm_bounded fun i => (b c (mem_ball_self r1) i).2) (mem_ball_self r1)).differentiableAt
  have s := ball_half_subset x hx
  exact norm_fderiv_le_div_of_mapsTo_ball (fun y hy => (hr y (s hy) i).1.differentiableWithinAt)
    (fun y hy => (dist_le_norm_add_norm _ _).trans (add_le_add (hr y (s hy) i).2 (b x hx i).2)) r1
def subIsSymm (x : Fin g → Fin g → ℂ) : Pt g := of fun i j => 2⁻¹ * (x i j + x j i)
theorem smulSndEq {x : Fin g → Fin g → ℂ} (h : of x ∈ pNeEval g) : subIsSymm x = of x := Matrix.ext fun i j => by
  have : x j i = x i j := h.1.apply i j
  simp only [subIsSymm, of_apply, this]
  ring
theorem continuousInProof_75 : Continuous (subIsSymm (g := g)) := continuous_matrix fun i j => by
  simp only [subIsSymm, of_apply]
  fun_prop
theorem mvPolynomialIdentity_88 {c : Fin g → Fin g → ℂ} (h : subIsSymm c ∈ pNeEval g) : ∀ᶠ x in 𝓝 c, subIsSymm x ∈ pNeEval g := by
  have hc : Continuous fun z : (Fin g → Fin g → ℂ) × (Fin g → ℝ) => z.2 ⬝ᵥ (subIsSymm z.1).map im *ᵥ z.2 :=
    continuous_snd.dotProduct (((continuousInProof_75.comp continuous_fst).matrix_map continuous_im).matrix_mulVec continuous_snd)
  filter_upwards [(isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ (subIsSymm x).map im *ᵥ v) fun v hvImpl => (hc.tendsto (c, v)).eventually_const_lt
      (h.2.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨v, hvImpl⟩))] with x hx
  have s : (subIsSymm x).IsSymm := Matrix.ext fun i j => by simp only [subIsSymm, transpose_apply, of_apply, add_comm]
  refine ⟨s, PosDef.of_dotProduct_mulVec_pos (s.map im) fun v hvImpl => ?_⟩
  have n := norm_pos_iff.2 hvImpl
  have := hx (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 n)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 n)).1 this)
def pm (γ : matrixSymplecticGroup g ℤ) (σ τ : Pt g) : ℂ := (-I • ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ +
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ - grpOver σ * den γ τ)).det
theorem arithmeticActionIdentity_168 (γ : submoduleAddSubmonoid g) (σ : Pt g) {τ : Pt g} (h : τ ∈ pNeEval g) : pm γ.1 σ τ = existsDetNatAbs (arithmeticActionImpl γ.1 τ) σ * (den γ.1 τ).det := by
  rw [existsDetNatAbs, ← det_mul, Matrix.smul_mul, Matrix.sub_mul, arithmeticActionImpl,
    nonsing_inv_mul_cancel_right _ _ (((zmultiplesInProof g).2.1 γ).2 τ h).1.isUnit, pm]
theorem differentiableGt_15 (γ : matrixSymplecticGroup g ℤ) (σ : Pt g) : Differentiable ℂ fun x => pm γ σ (subIsSymm x) := by
  simp only [pm, den, det_apply', Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, subIsSymm, of_apply,
    smul_eq_mul]
  fun_prop

structure SubgroupArithmeticActionDenToCData (Δ : Subgroup (submoduleAddSubmonoid g)) (k : ℕ) (f : Pt g → ℂ) : Prop where
  differentiableAtGtTop : DifferentiableOnMatrixCondition f
  inv : ∀ γ ∈ Δ, ∀ τ ∈ pNeEval g, f (arithmeticActionImpl γ.1 τ) = (den γ.1 τ).det ^ k * f τ
  bdd : ∃ C : ℝ, ∀ τ ∈ pNeEval g, ‖f τ‖ * nonnegativeInProof τ ^ k ≤ C
variable {Δ : Subgroup (submoduleAddSubmonoid g)} {k l : ℕ} {f f' : Pt g → ℂ}
theorem SubgroupArithmeticActionDenToCData.const (c : ℂ) : SubgroupArithmeticActionDenToCData Δ 0 fun _ => c :=
  ⟨differentiableOn_const _, fun _ _ _ _ => by simp, ‖c‖, fun _ _ => by simp⟩
theorem SubgroupArithmeticActionDenToCData.mul (h : SubgroupArithmeticActionDenToCData Δ k f) (h' : SubgroupArithmeticActionDenToCData Δ l f') : SubgroupArithmeticActionDenToCData Δ (k + l) fun τ => f τ * f' τ := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  refine ⟨h.differentiableAtGtTop.mul h'.differentiableAtGtTop, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C * C', fun τ t => ?_⟩
  have := (nonnegativeEqDet t).1
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hC τ t) (hC' τ t) (by positivity) (le_trans (by positivity) (hC τ t))
theorem SubgroupArithmeticActionDenToCData.intermediateFieldGt (h : SubgroupArithmeticActionDenToCData Δ k f) (h' : SubgroupArithmeticActionDenToCData Δ k f') : SubgroupArithmeticActionDenToCData Δ k fun τ => f τ - f' τ := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  refine ⟨h.differentiableAtGtTop.sub h'.differentiableAtGtTop, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C + C', fun τ t => ?_⟩
  have := mul_le_mul_of_nonneg_right (norm_sub_le (f τ) (f' τ)) (pow_pos (nonnegativeEqDet t).1 k).le
  linarith [hC τ t, hC' τ t]
theorem SubgroupArithmeticActionDenToCData.pow (h : SubgroupArithmeticActionDenToCData Δ k f) (n : ℕ) : SubgroupArithmeticActionDenToCData Δ (k * n) fun τ => f τ ^ n := by
  induction n with
  | zero => simpa only [pow_zero, mul_zero] using SubgroupArithmeticActionDenToCData.const 1
  | succ n ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul h

def arithmeticActionDen (Δ : Subgroup (submoduleAddSubmonoid g)) (k : ℕ) (σ τ : Pt g) : ℂ := ∑' δ : Δ, (existsDetNatAbs (arithmeticActionImpl δ.1.1 τ) σ * (den δ.1.1 τ).det)⁻¹ ^ k
theorem continuousNonnegative : Continuous (nonnegativeInProof (g := g)) :=
  Real.continuous_sqrt.comp (continuous_const.fun_mul (continuous_id.matrix_map continuous_im).matrix_det)
theorem continuousGt_37 (σ : Pt g) : Continuous fun τ => existsDetNatAbs τ σ :=
  Continuous.matrix_det (A := fun τ : Pt g => -I • (τ - grpOver σ)) (by fun_prop)
theorem continuousNonnegative_2 {σ : Pt g} (hσ : σ ∈ pNeEval g) (h0 : ∀ δ : Δ, ∀ τ ∈ pNeEval g, pm δ.1.1 σ τ ≠ 0)
    (h : ∀ R : ℝ, ∃ u : Δ → ℝ, Summable u ∧ ∀ τ ∈ pNeEval g, ‖existsDetNatAbs τ σ‖ / (nonnegativeInProof τ * nonnegativeInProof σ) ≤ R → ∀ δ : Δ,
      ‖(pm δ.1.1 σ τ)⁻¹ ^ k‖ * (nonnegativeInProof τ * nonnegativeInProof σ) ^ k ≤ u δ) : DifferentiableOnMatrixCondition (arithmeticActionDen Δ k σ) := fun c hc => by
  have c1 : subIsSymm c ∈ pNeEval g := by
    rw [smulSndEq hc]
    exact hc
  have n1 : Continuous fun x : Fin g → Fin g → ℂ => nonnegativeInProof (subIsSymm x) * nonnegativeInProof σ := (continuousNonnegative.comp' continuousInProof_75).fun_mul continuous_const
  have n2Impl := mul_pos (nonnegativeEqDet c1).1 (nonnegativeEqDet hσ).1
  have toNNRealSubmodule : Tendsto (fun x => ‖existsDetNatAbs (subIsSymm x) σ‖ / (nonnegativeInProof (subIsSymm x) * nonnegativeInProof σ)) (𝓝 c) (𝓝 (‖existsDetNatAbs (subIsSymm c) σ‖ / (nonnegativeInProof (subIsSymm c) * nonnegativeInProof σ))) :=
    (((continuousGt_37 σ).comp' continuousInProof_75).norm.tendsto c).div (n1.tendsto c) n2Impl.ne'
  obtain ⟨u, hu, h1⟩ := h (‖existsDetNatAbs (subIsSymm c) σ‖ / (nonnegativeInProof (subIsSymm c) * nonnegativeInProof σ) + 1)
  have d := differentiableAtInProof_11 (fun (δ : Δ) x => (pm δ.1.1 σ (subIsSymm x))⁻¹ ^ k) (hu.div_const ((nonnegativeInProof (subIsSymm c) * nonnegativeInProof σ / 2) ^ k)) (c := c) (by
    filter_upwards [mvPolynomialIdentity_88 c1, toNNRealSubmodule.eventually_le_const (lt_add_one _),
      (n1.tendsto c).eventually_const_le (half_lt_self n2Impl)] with x x1 x2Impl powBoundInProof_2 δ
    refine ⟨((differentiableGt_15 δ.1.1 σ x).fun_inv (h0 δ _ x1)).fun_pow k, (le_div_iff₀ (pow_pos (half_pos n2Impl) k)).2 ?_⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos n2Impl).le powBoundInProof_2 k) (norm_nonneg _)).trans (h1 _ x1 x2Impl δ))
  have e : ∀ x, of x ∈ pNeEval g → arithmeticActionDen Δ k σ (of x) = ∑' δ : Δ, (pm δ.1.1 σ (subIsSymm x))⁻¹ ^ k := fun x hx =>
    tsum_congr fun δ => by rw [smulSndEq hx, arithmeticActionIdentity_168 δ.1 σ hx]
  exact d.differentiableWithinAt.congr e (e c hc)
theorem atTopInProof_30 (hP : DenDetCondition g) (Δ : Subgroup (submoduleAddSubmonoid g)) (y : pNeEval g) : ∀ᶠ k in atTop, SubgroupArithmeticActionDenToCData Δ k (arithmeticActionDen Δ k y.1) := by
  have K := cardEqLinearMap hP Δ
  obtain ⟨m, hm⟩ := K.summableGtExp y
  obtain ⟨m', hm'⟩ := K.isBoundedAtImInftyGtModularForm y
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop m'] with k k1Impl k2Impl
  refine ⟨continuousNonnegative_2 y.2 (fun δ τ t => ?_) fun R => (hm R).imp fun u h => ⟨h.1, fun τ t b δ => ?_⟩,
    fun γ u τ t => K.castGtNeSec k y ⟨τ, t⟩ ⟨γ, u⟩, (hm' k k2Impl).imp fun C h τ t => h ⟨τ, t⟩⟩
  · rw [arithmeticActionIdentity_168 δ.1 y.1 t]
    exact mul_ne_zero (K.hNeInProof ⟨_, arithmeticActionMembership δ.1 t⟩ y) (K.valueNeZero_11 δ ⟨τ, t⟩)
  · rw [arithmeticActionIdentity_168 δ.1 y.1 t]
    exact h.2 k k1Impl ⟨τ, t⟩ b δ

theorem totalDegreeEqAeval_2 (hP : DenDetCondition g) (Δ : Subgroup (submoduleAddSubmonoid g)) {y : Pt g} (hy : y ∈ pNeEval g) {T : Set (Pt g)} (hT : T.Finite) :
    (∀ t ∈ T, t ∈ pNeEval g ∧ ∀ δ ∈ Δ, arithmeticActionImpl δ.1 y ≠ t) → ∃ k f, SubgroupArithmeticActionDenToCData Δ k f ∧ f y ≠ 0 ∧ ∀ t ∈ T, f t = 0 := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨0, _, .const 1, one_ne_zero, nofun⟩
  | @insert t T _ _ ih =>
    intro h
    obtain ⟨⟨t1, t2⟩, h⟩ := Set.forall_mem_insert.1 h
    obtain ⟨k, f, f1, f2, f3Impl⟩ := ih h
    obtain ⟨e, e0, he⟩ := (cardEqLinearMap hP Δ).totalDegreeEqAeval_2 ⟨y, hy⟩ ⟨t, t1⟩ fun δ x => t2 δ.1 δ.2 (congrArg Subtype.val x)
    obtain ⟨m, m1, prodEqMul, maxLeMaxRightMap⟩ := (he.and ((tendsto_id.const_mul_atTop' e0).eventually
      ((atTopInProof_30 hP Δ ⟨y, hy⟩).and (atTopInProof_30 hP Δ ⟨t, t1⟩)))).exists
    exact ⟨_, _, (((SubgroupArithmeticActionDenToCData.const (arithmeticActionDen Δ (e * m) t t)).mul prodEqMul).intermediateFieldGt ((SubgroupArithmeticActionDenToCData.const (arithmeticActionDen Δ (e * m) y t)).mul maxLeMaxRightMap)).mul f1,
      mul_ne_zero m1 f2, Set.forall_mem_insert.2 ⟨mul_eq_zero_of_left (sub_eq_zero.2 (mul_comm _ _)) _,
        fun x hx => mul_eq_zero_of_right _ (f3Impl x hx)⟩⟩

end SubdomainZilberPink.submoduleInProof_10
