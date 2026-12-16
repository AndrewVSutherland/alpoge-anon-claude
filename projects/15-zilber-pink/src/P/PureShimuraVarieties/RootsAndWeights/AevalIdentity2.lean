import P.PureShimuraVarieties.RootsAndWeights.StarOneStar

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.MinusculeWeights.S
open Matrix Complex PureShimura.L PureShimura.LT.M
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 subgroupInProof_4)
open InvariantKernel (matrixInProof_8 matrixZModIdentity CommuteIsHomogeneousCondition)
open LT.A (valuationSubringArithmeticAction valuationSubringInProof)
open Top.U (subIffIdeal mvPolynomialInProof_5)
variable {D : Dt} {J : MatrixMvPolynomialCondition D.n ℝ} {E : dualNumber} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : valuationSubringArithmeticAction → ι → ℤ}
  {𝔪 : Submodule ℂ (PrimrecConstCondition ι)} {ρ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] PrimrecConstCondition ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → FlipCondition m ℚ} {ψ a : FlipCondition m ℚ}
  {z : FlipCondition m ℝ} {n : valuationSubringArithmeticAction → ℤ} {K : SchemeBranchSmoothCurveIntegralData E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : valuationSubringArithmeticAction → PrimrecConstCondition ι} {c : FlipCondition m ℂ}

theorem linearIndependentIdentity (R : subringInProof_27 D J E h ν 𝔪 ρ) {Y : valuationSubringArithmeticAction → PrimrecConstCondition ι} (d : δ ≠ 0) (e : ∀ σ τ, (∀ x ∈ E, σ x = τ x) → Y σ = Y τ)
    (b : ∀ σ, mvPolynomialIdentity_20 σ.symm (Y σ) ∈ 𝔪) (s : ∀ σ, (Y (grpOver σ))ᵀ * (diagonal fun p => σ (δ * h p)) +
      (diagonal fun p => σ (δ * h p)) * Y σ = 0) : ∃ x, ∀ σ, natDegreeNeEval_2 ρ σ x = Y σ := by
  have cm := R.mem.2.1
  have := cm.1
  obtain ⟨F, _, hF⟩ := finiteDimensionalIffStar E
  obtain ⟨K⟩ := toSubfieldFinBasis F
  choose x u v using fun σ => R.lift _ (b σ)
  refine ⟨∑ t, K.s t ∘ x (K.s t), fun σ => ?_⟩
  obtain ⟨t, a⟩ := K.evalEqFderiv σ
  have c : ∀ σ τ x, (∀ x ∈ E, σ x = τ x) → natDegreeNeEval_2 ρ σ x = natDegreeNeEval_2 ρ τ x := fun σ τ x k => by simp only [singleIdentity_55, matrixSumMemEq (R.existsNeZeroInjective _) k]
  have y : natDegreeNeEval_2 ρ (K.s t) (K.s t ∘ x (K.s t)) = Y (K.s t) := by rw [natDegreeNeEval_2, xIdentity_34, u, yIdentity_28]
  rw [show natDegreeNeEval_2 ρ σ _ = ∑ t, natDegreeNeEval_2 ρ σ (K.s t ∘ x (K.s t)) by
    simp only [singleIdentity_55, Finset.sum_apply, Finset.sum_smul]; exact Finset.sum_comm, Finset.sum_eq_single
    (f := fun t => natDegreeNeEval_2 ρ σ (K.s t ∘ x (K.s t))) t (fun t' _ n =>
      (congrArg (mvPolynomialIdentity_20 σ) ((v _ ((K.s t').trans σ.symm)).resolve_left fun k => n (SchemeBranchSmoothCurveIntegralData.submoduleEqM fun w m =>
        (σ.symm_apply_eq.1 (k w ((hF w).1 m).1 ((hF w).1 m).2)).trans (a w m)))).trans (map_zero _)) (by simp)]
  rcases valuationSubringInProof.starIdentity (σ := K.s t) (ρ := σ) cm fun b u v => (a b ((hF b).2 ⟨u, v⟩)).symm with k | k
  · rw [c _ _ _ k, e _ _ k, y]
  · rw [c σ (grpOver (K.s t)) _ k, e σ (grpOver (K.s t)) k]
    have := add_right_cancel ((y ▸ grpOverEqZero_2 R δ (K.s t) (K.s t ∘ x (K.s t))).trans (s (K.s t)).symm)
    refine Matrix.ext fun p q => mul_right_cancel₀ ((K.s t).map_ne_zero_iff.2 (mul_ne_zero d (R.mem.2.2.2 p).2.2)) ?_
    simpa only [mul_diagonal, transpose_apply] using congrFun₂ this q p
section
variable (k : submoduleSubmonoidEnd J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) {H : Dt} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {J' : MatrixMvPolynomialCondition H.n ℝ} {submoduleInProof_681 : Submodule ℂ (PrimrecConstCondition ι)}
  (R : subringInProof_27 H J' E h ν submoduleInProof_681 (ρ ∘ₗ (matrixInProof_8 φ).mulVecLin))
include k
theorem matrixGt_4 (x) : Q β (fun σ => natDegreeNeEval_2 (ρ ∘ₗ (matrixInProof_8 φ).mulVecLin) σ x) (matrixZModIdentity ϱ (matrixInProof_8 φ *ᵥ x)) := (k.matrixInProof_4 _).congr fun σ => by
  rw [natDegreeNeEval_2, natDegreeNeEval_2, matrixIdentity_169]; rfl
theorem commuteSubgroupEquiv (u : Q β X c) {P : valuationSubringArithmeticAction → PrimrecConstCondition ι → Prop} (e : ∀ σ τ Y, (∀ x ∈ E, σ x = τ x) → P τ Y → P σ Y)
    (b : ∀ t, P (K.s t) (X (K.s t))) (σ) : P σ (X σ) := by
  obtain ⟨t, d⟩ := K.evalEqFderiv σ
  rw [k.f.detEqFromCols u, matrixSumMemEq k.f.submoduleInProof_8 d, matrixSumMemEq k.f.lamBinEntropy d, ← k.f.detEqFromCols u]
  exact e _ _ _ d (b t)
include R
theorem commuteInProof_18 (b : c ∈ CommuteIsHomogeneousCondition ϱ a φ) : ∃ X, Q β X c ∧ ∀ σ, subgroupEquiv_3 submoduleInProof_681 (mvPolynomialIdentity_20 σ.symm (X σ)) :=
  (k.isAdicCompleteIdeal b.1).imp fun _ q => ⟨q, fun σ => (iffSubmoduleMemBot R).2 fun x => k.f.inj (q.mul (matrixGt_4 k x)) ((matrixGt_4 k x).mul q) (b.2 x) σ⟩
theorem cMembership_7 (q : Q β X c) (b : ∀ t, subgroupEquiv_3 submoduleInProof_681 (mvPolynomialIdentity_20 (K.s t).symm (X (K.s t)))) : c ∈ CommuteIsHomogeneousCondition ϱ a φ :=
  ⟨(k.aevalEqPolynomial_2 k.matrixInProof_10 q).symm, fun x => k.f.ext' (q.mul (matrixGt_4 k x)) ((matrixGt_4 k x).mul q) fun t => (iffSubmoduleMemBot R).1 (b t) x⟩
theorem inlEqMvPolynomial {G : FlipCondition m ℂ} (q : Q β X G) (s : Gᵀ * matrixInProof_8 ψ * G = matrixInProof_8 ψ)
    (b : ∀ t, ∃ G', G' * mvPolynomialIdentity_20 (K.s t).symm (X (K.s t)) = 1 ∧ ∀ Y ∈ submoduleInProof_681, mvPolynomialIdentity_20 (K.s t).symm (X (K.s t)) * Y * G' ∈ submoduleInProof_681) (x) :
    ∃ x', G * matrixZModIdentity ϱ (matrixInProof_8 φ *ᵥ x) = matrixZModIdentity ϱ (matrixInProof_8 φ *ᵥ x') * G := by
  choose W b1Impl b2Impl using b
  obtain ⟨G', X', q', e⟩ := k.f.submoduleGt_47 fun t => mvPolynomialIdentity_20 (K.s t) (W t)
  have i := k.f.ext' (q'.mul q) .ackMembership fun t => by simpa only [map_mul, yIdentity_28, map_one, e] using congrArg (mvPolynomialIdentity_20 (K.s t)) (b1Impl t)
  have i' := mul_eq_one_comm.1 i
  have it := congrArg transpose i'
  have u := (q.mul (matrixGt_4 k (φ := φ) x)).mul q'
  have w := k.equivPerm_3 (matrixInProof_8 φ *ᵥ x)
  rw [transpose_mul, transpose_one] at it
  have y : (G * matrixZModIdentity ϱ (matrixInProof_8 φ *ᵥ x) * G')ᵀ * matrixInProof_8 ψ * 1 + 1ᵀ * matrixInProof_8 ψ * (G * matrixZModIdentity ϱ (matrixInProof_8 φ *ᵥ x) * G') = subalgebraInProof_3 β (fun _ => 0) K := by
    rw [transpose_mul, transpose_mul, transpose_one, show subalgebraInProof_3 β (fun _ => 0) K = 0 by simp [subalgebraInProof_3]]
    generalize matrixZModIdentity ϱ (matrixInProof_8 φ *ᵥ x) = r at w
    linear_combination (norm := noncomm_ring) G'ᵀ * w * G' + G'ᵀ * rᵀ * s * G' - G'ᵀ * rᵀ * Gᵀ * matrixInProof_8 ψ * i' + G'ᵀ * s * r * G' -
      it * matrixInProof_8 ψ * G * r * G'
  rw [k.psImpl, subalgebraIdentity_6 .ackMembership u, subalgebraIdentity_6 u .ackMembership, subalgebraIdentity_9] at y
  have cg : ∀ σ τ : valuationSubringArithmeticAction, (∀ x ∈ E, σ x = τ x) → _ = _ := fun σ τ d => (k.f.detEqFromCols u σ).trans ((by
    rw [matrixSumMemEq k.f.submoduleInProof_8 d, matrixSumMemEq k.f.lamBinEntropy d] : _ = _).trans (k.f.detEqFromCols u τ).symm)
  have := notIsEmptyIffMem R
  refine (linearIndependentIdentity R (δ := δ) (left_ne_zero_of_mul (k.finrankStrictBound (.refl ℂ) (Classical.arbitrary ι))) cg (commuteSubgroupEquiv k u
    (P := fun σ Y => mvPolynomialIdentity_20 σ.symm Y ∈ submoduleInProof_681) (fun σ τ Y d y => ?_) fun t => by
      simpa only [map_mul, e, natDegreeNeEval_2, yIdentity_46] using b2Impl t _ (R.ran _)) fun σ => ?_).imp fun x' v => by
    rw [k.f.ext (matrixGt_4 k x') u v, mul_assoc _ G', i, mul_one]
  · obtain ⟨w, y, -⟩ := R.lift _ y
    rw [← yIdentity_28 τ Y, ← y, ← xIdentity_34 τ w, ← natDegreeNeEval_2, singleIdentity_55]
    simp only [← matrixSumMemEq (R.existsNeZeroInjective _) d, ← singleIdentity_55]
    rw [natDegreeNeEval_2, yIdentity_46]; exact R.ran _
  · obtain ⟨t, d⟩ := K.evalEqFderiv σ
    have := congrArg (fun Y => (γ.map (K.s t))ᴴ * Y * γ.map (K.s t)) y
    rw [cg _ _ d, cg (grpOver σ) (grpOver (K.s t)) fun x m => congrArg star (d x m), funext fun p => d _ (k.contDiffAtInProof p)]
    simpa only [k.f.subalgebraIdentity_14, mul_one, transpose_one, one_mul] using this
variable {U : Finset ι} {e g : FlipCondition m ℂ} (q : Q β (fun _ => inlGtInr U) e)
include q
theorem comapIdentityIdentity_38 (u : ∀ σ C, subgroupEquiv_3 submoduleInProof_681 C → inlGtInr U * C * inlGtInr U * ringHomEqSupport (ν σ) = ringHomEqSupport (ν σ) * (inlGtInr U * C * inlGtInr U)) (y : c ∈ CommuteIsHomogeneousCondition ϱ a φ) :
    e * c * e * matrixZModIdentity ϱ (comapIdentity J) = matrixZModIdentity ϱ (comapIdentity J) * (e * c * e) := by
  obtain ⟨w, castIdentity⟩ := k.castIdentity
  obtain ⟨X, v, y⟩ := commuteInProof_18 k R y
  replace v := (q.mul v).mul q
  have b := k.f.ext (v.mul k.qjImpl) (k.qjImpl.mul v) fun σ => by
    have := congrArg (mvPolynomialIdentity_20 σ) (u σ _ (y σ))
    simp only [map_mul, yIdentity_28, diagonalIdentityApplyIteEq, diagonalIdentityTraceEq] at this
    generalize inlGtInr U * X σ * inlGtInr U = Y at this
    ext p p'
    replace this := congrFun₂ this p p'
    simp only [ringHomEqSupport, ← diagonal_smul, mul_diagonal, diagonal_mul, Pi.smul_apply, smul_eq_mul] at this ⊢
    push_cast; linear_combination -2 * I * this
  rw [padicAlgCl_2, two_smul, map_add, map_add, elimGt_2, mul_add, add_mul, k.aevalEqPolynomial_2 castIdentity v, add_left_inj, mul_add, add_mul, ← two_smul ℂ,
    ← two_smul ℂ] at b
  exact smul_right_injective _ two_ne_zero b
theorem mulIdentity_755 (v : Q β X g) (s : ∀ c ∈ CommuteIsHomogeneousCondition ϱ a φ, e * c * e * g = g * (e * c * e)) (t C) (y : subgroupEquiv_3 submoduleInProof_681 C) :
    inlGtInr U * C * inlGtInr U * mvPolynomialIdentity_20 (K.s t).symm (X (K.s t)) = mvPolynomialIdentity_20 (K.s t).symm (X (K.s t)) * (inlGtInr U * C * inlGtInr U) := by
  obtain ⟨c, X', v', b⟩ := k.f.submoduleGt_47 (Pi.single t (mvPolynomialIdentity_20 (K.s t) C))
  have := s c (cMembership_7 k R v' fun t' => by
    rw [b]
    obtain rfl | d := eq_or_ne t' t
    · rwa [Pi.single_eq_same, yIdentity_46]
    · rw [Pi.single_eq_of_ne d, map_zero]; exact fun _ _ => by rw [zero_mul, mul_zero])
  replace v' := (q.mul v').mul q
  simpa only [map_mul, b, Pi.single_eq_same, yIdentity_46, diagonalIdentityApplyIteEq] using congrArg (mvPolynomialIdentity_20 (K.s t).symm)
    (k.f.inj (v'.mul v) (v.mul v') this (K.s t))
omit R in
theorem existsMulIdentityMatrix_2 (s2 : g * (1 - e) = 1 - e) (s : ∀ c ∈ CommuteIsHomogeneousCondition ϱ a φ, e * c * e * g = g * (e * c * e)) : ∃ X, Q β X g := by
  have e1 := k.f.ext (q.mul q) q fun _ => mulIdentity_484 U
  have e3Impl := k.aevalEqPolynomial_2 k.matrixInProof_10 q
  have c1 := s 1 ⟨by rw [one_mul, mul_one], fun _ => by rw [one_mul, mul_one]⟩
  have c2 := s _ ⟨rfl, fun x => k.aevalEqPolynomial_2 k.matrixInProof_10 (k.matrixInProof_4 _)⟩
  rw [mul_one, e1] at c1
  rw [mul_assoc e, e3Impl, ← mul_assoc e, e1] at c2
  exact k.isAdicCompleteIdeal (by linear_combination (norm := noncomm_ring) s2 * matrixInProof_8 a - matrixInProof_8 a * s2 - c2 + matrixInProof_8 a * c1 - e3Impl * g + e3Impl)
omit R q in
theorem detEqOne_10 (v : Q β X g) (s : ∀ p ∈ Algebra.adjoin ℂ {matrixInProof_8 a}, p * p = p → (1 - p + p * g).det = 1) (t) :
    (mvPolynomialIdentity_20 (K.s t).symm (X (K.s t))).det = 1 := by
  obtain ⟨p, b⟩ := k.f.starRingEndEqPadicAlgCl k.pr k.matrixInProof_10 (k.f.mk' (c := γ.map (K.s t) * β.map (K.s t)) fun t' => ⟨if t' = t then 1 else 0, by
    rw [← Matrix.mul_assoc, k.f.factorialBoundIdentity]; split_ifs with d <;> simp [d]⟩) fun t' => ⟨if t' = t then 1 else 0, by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (β.map _), k.f.factorialBoundIdentity, k.f.factorialBoundIdentity]; split_ifs <;> simp_all⟩
  have := s _ (by rw [b]; exact Polynomial.aeval_mem_adjoin_singleton ℂ _) (show γ.map (K.s t) * β.map (K.s t) * _ = _ by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (β.map _), k.f.ackMembership, Matrix.one_mul])
  rw [k.f.det v] at this
  exact ((K.s t).symm.toRingHom.map_det (X (K.s t))).symm.trans (by rw [this, map_one])
omit q in
theorem matrixIdentity_782 {G : FlipCondition m ℂ} {Γ : PrimrecConstCondition ι → PrimrecConstCondition ι} (v : Q β X g) (genInProof_25 : Q β (fun σ => Γ (X σ)) G) (s : gᵀ * matrixInProof_8 ψ * g = matrixInProof_8 ψ)
    (o : ∀ (σ : valuationSubringArithmeticAction) Y, Γ (mvPolynomialIdentity_20 σ Y) = mvPolynomialIdentity_20 σ (Γ Y)) (y : ∀ t g', g'ᵀ * diagonal h * mvPolynomialIdentity_20 (K.s t).symm (X (K.s t)) = diagonal h →
      (Γ g')ᵀ * diagonal h * mvPolynomialIdentity_20 (K.s t).symm (Γ (X (K.s t))) = diagonal h) : Gᵀ * matrixInProof_8 ψ * G = matrixInProof_8 ψ := by
  rw [k.psImpl, subalgebraIdentity_6 v v] at s
  rw [k.psImpl, subalgebraIdentity_6 genInProof_25 genInProof_25]
  refine Finset.sum_congr rfl fun t _ => congrArg (fun Y : PrimrecConstCondition ι => (β.map (K.s t))ᴴ * Y * β.map (K.s t)) ?_
  have b := congrArg (fun Y => (γ.map (K.s t))ᴴ * Y * γ.map (K.s t)) s
  have d : (diagonal fun p => K.s t (δ * h p)) = K.s t δ • mvPolynomialIdentity_20 (K.s t) (diagonal h) := by
    rw [diagonalIdentity_8, ← diagonal_smul]; exact congrArg _ (funext fun p => map_mul _ _ _)
  have := notIsEmptyIffMem R
  have tr : ∀ (σ : valuationSubringArithmeticAction) (Y : PrimrecConstCondition ι), mvPolynomialIdentity_20 σ Yᵀ = (mvPolynomialIdentity_20 σ Y)ᵀ := fun _ _ => rfl
  simp only [k.f.subalgebraIdentity_14, d, mul_smul_comm, smul_mul_assoc] at b ⊢
  have := congrArg (mvPolynomialIdentity_20 (K.s t)) (y t (mvPolynomialIdentity_20 (K.s t).symm (X (grpOver (K.s t)))) (by
    simpa only [map_mul, yIdentity_46, tr] using congrArg (mvPolynomialIdentity_20 (K.s t).symm) (smul_right_injective _ (left_ne_zero_of_mul
      ((map_mul _ _ _).symm.trans_ne (k.finrankStrictBound (K.s t) (Classical.arbitrary ι)))) b)))
  simp only [o, map_mul, tr, yIdentity_28] at this
  rw [this]
end
theorem mvPolynomialIdentity_268 (σ : valuationSubringArithmeticAction) (Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ)) (Y : PrimrecConstCondition ι) :
    Ψ.map (MvPolynomial.aeval fun i => Y.map σ i.1 i.2) = (Ψ.map (MvPolynomial.aeval fun i => Y i.1 i.2)).map σ := by
  ext p q
  simpa only [Matrix.map_apply, RingHom.coe_coe] using (polynomialIdentity_3 (σ : ℂ →+* ℂ) (fun i => Y i.1 i.2) (Ψ p q)).symm
theorem aevalIdentity : MatrixAnalyticOnNhdCondition := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M H H' φ φ' J' labOfApply submoduleInProof_681 submoduleInProof_686 U U' e R' R u r => by
  obtain ⟨K, γ, α, δ, k⟩ := subfieldInProof_5 M
  obtain ⟨e', (r' : subringInProof_35 β _ e')⟩ := k.f.mulIdentity_172 (diagonalApplyExacts U')
  have q := matrixGt_27 r'
  obtain ⟨e1, e2, -⟩ := k.mulIdentity_351 r'
  obtain ⟨u1, primrecGtUnpair, wittVector, u4⟩ := u.sub
  obtain ⟨matrixMvPolynomial_41, g0Impl⟩ := u.ext
  obtain ⟨Ψ, hΨ⟩ := k.f.mvPolynomialGt_34 matrixMvPolynomial_41
  extract_lets Γ at g0Impl
  replace hΨ : ∀ g X, Q β X g → Q β (fun σ => Γ (X σ)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := hΨ
  have o : ∀ (σ : valuationSubringArithmeticAction) Y, Γ (mvPolynomialIdentity_20 σ Y) = mvPolynomialIdentity_20 σ (Γ Y) := fun σ Y => by simp only [Γ, ← zeroEqMatrixEq, mvPolynomialIdentity_268]
  clear_value Γ
  refine ⟨e', injectiveMatrix_9 ((ofRealIdentity_7 _ _).trans (k.f.ext (q.mul (matrixGt_27 r)) q fun _ => ?_)), fun b y => ?_, ⟨e1, e2, cMembership_7 k R q fun t => by
    rwa [diagonalIdentityApplyIteEq], fun x y => R.inj x fun σ => u4 _ (R.ran _) ?_⟩, fun c => comapIdentityIdentity_38 k R q u.iso, Ψ, fun g G hG s1 s2 s3Impl s4Impl cardGt => ?_⟩
  · rw [inlGtInr, inlGtInr, diagonal_mul_diagonal]
    refine congrArg _ (funext fun p => ?_)
    by_cases d : p ∈ U' <;> simp [d, @u1 p]
  · obtain ⟨X, v, y⟩ := commuteInProof_18 k R' y
    exact k.f.ext (v.mul q) (q.mul v) fun σ => by simpa only [map_mul, yIdentity_28, diagonalIdentityApplyIteEq] using congrArg (mvPolynomialIdentity_20 σ) (wittVector _ (y σ))
  · simpa only [map_mul, natDegreeNeEval_2, yIdentity_28, diagonalIdentityApplyIteEq, map_zero, RingEquiv.symm_symm] using congrArg (mvPolynomialIdentity_20 σ)
      (k.f.inj ((matrixGt_4 k x).mul q) .aevalIff y σ.symm)
  obtain ⟨X, v⟩ := existsMulIdentityMatrix_2 k q s2 s3Impl
  have genInProof_25 := hΨ g X v
  rw [← hG] at genInProof_25
  have y := fun t => g0Impl.2 (mvPolynomialIdentity_20 (K.s t).symm (X (K.s t))) (by
    simpa only [map_mul, map_sub, map_one, diagonalIdentityApplyIteEq] using congrArg (mvPolynomialIdentity_20 (K.s t).symm)
      (k.f.inj (v.mul (Q.ackMembership.intermediateFieldGt q)) (Q.ackMembership.intermediateFieldGt q) s2 (K.s t))) (mulIdentity_755 k R q v s3Impl t) (detEqOne_10 k v s4Impl t) (k.f.spec v cardGt _)
  simp only [o] at y
  have s := matrixIdentity_782 k R v genInProof_25 s1 o fun t => (y t).2.2.2
  have R₁ : subringInProof_27 D J E h ν 𝔪 (ρ ∘ₗ (matrixInProof_8 (1 : FlipCondition D.n ℚ)).mulVecLin) := by
    rw [show matrixInProof_8 (1 : FlipCondition D.n ℚ) = 1 from Top.U.mvPolynomialEqOne, mulVecLin_one, LinearMap.comp_id]; exact M.algebraMapEqSingle.1
  refine ⟨fun d => k.f.ext genInProof_25 .ackMembership fun σ => by rw [k.f.inj v .ackMembership d σ, g0Impl.1], k.f.ext' (genInProof_25.mul q) (v.mul q) fun t => by
    simpa only [map_mul, yIdentity_28, diagonalIdentityApplyIteEq] using congrArg (mvPolynomialIdentity_20 (K.s t)) (y t).1, s, fun c b => ?_, fun x => ?_,
    inlEqMvPolynomial k R genInProof_25 s fun t => (y t).2.2.1 _ R.mem.2.2.1.lie⟩
  · obtain ⟨X', v', b⟩ := commuteInProof_18 k R b
    exact k.f.ext' (v'.mul genInProof_25) (genInProof_25.mul v') fun t => by
      simpa only [map_mul, yIdentity_28] using congrArg (mvPolynomialIdentity_20 (K.s t)) ((y t).2.1 _ (b (K.s t)))
  · simpa only [show matrixInProof_8 (1 : FlipCondition D.n ℚ) = 1 from Top.U.mvPolynomialEqOne, one_mulVec] using inlEqMvPolynomial k R₁ genInProof_25 s (fun t => (y t).2.2.1 _
      fun Y b => M.algebraMapEqSingle.1.mem.2.2.1.lie _ ((R.lift Y b).elim fun x d => (congrArg (· ∈ 𝔪) d.1).mp (M.algebraMapEqSingle.1.ran _))) x
end PureShimura.MinusculeWeights.S
