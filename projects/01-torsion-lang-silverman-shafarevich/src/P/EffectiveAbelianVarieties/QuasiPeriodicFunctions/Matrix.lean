import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ExistsDotProduct
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.DotProductAddDifferentiableOn
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.Const

namespace subgroupInProof_3

open AlgebraicNumberSetting ChartsAndUniformization ThetaCharacteristics.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : snocLast} [NumberField M] {E : ℚ → AlgebraicNumbers} {θ : ZmultiplesCarrier n → AlgebraicNumbers}
  {Φ : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n ⧸ submoduleInProof_19 n)} {e : AlgebraicNumbers →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (ZmultiplesCarrier n)} {R : Finset (ZmultiplesCarrier n)} {F : V n → ℂ}
section
open Complex

theorem symDistinct_3 (h : subringMvPolynomial Ω) : ∃ J : V n → V n, (∀ a, mapsToIdentity Ω (J a) = Complex.I • mapsToIdentity Ω a) ∧
    (∀ a b, sym (J a) (J b) = sym a b ∧ sym (J a) b = sym (J b) a) ∧
      ∀ a ≠ 0, 0 < sym (J a) a := by
  obtain ⟨E, hE⟩ := h.algebraMapEqAeval
  choose J hJImpl using fun a => E.surjective (Complex.I • mapsToIdentity Ω a)
  rw [hE] at hJImpl
  have d := symIdentity_19 h.1
  have im : ∀ a b : V n, (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω b).im = a.1 ⬝ᵥ Ω.map im *ᵥ b.1 := fun a b => by
    rw [dotProductGt_2, ← mulVecDotProductGt_2]
    simp [mapsToIdentity, ofRealIdentity]
  refine ⟨J, hJImpl, fun a b => ?_, fun a ha => ?_⟩
  · have e₁ := d (J a) (J b)
    have e₂ := d (J a) b
    have e₃ := d (J b) a
    simp only [hJImpl, dotProduct_smul, smul_eq_mul] at e₁ e₂ e₃
    have : (sym (J a) (J b) : ℂ) = sym a b + Complex.I * (sym (J a) b - sym (J b) a) := by
      linear_combination -e₁ + Complex.I * e₂ - Complex.I * e₃ + d a b +
        (ofRealIdentity b.1 ⬝ᵥ mapsToIdentity Ω a - ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω b) * I_mul_I
    exact ⟨by simpa using congrArg Complex.re this, by simpa [sub_eq_zero] using (congrArg Complex.im this).symm⟩
  · have e₁ := congrArg Complex.re (d (J a) a)
    have e₂ := im (J a) (J a)
    simp only [hJImpl, dotProduct_smul, smul_eq_mul, add_re, I_mul_re, I_mul_im, ofReal_re, im] at e₁ e₂
    have p := fun x => h.2.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at p
    refine (add_nonneg (p a.1) (p (J a).1)).lt_of_ne' (fun q => ha ?_) |>.trans_eq (by linarith)
    have z : ∀ x : n → ℝ, x ⬝ᵥ Ω.map Complex.im *ᵥ x = 0 → x = 0 := fun x e => by_contra fun n =>
      (h.2.dotProduct_mulVec_pos n).ne' e
    have a1 := z a.1 (by linarith [p a.1, p (J a).1])
    have a2 := z (J a).1 (by linarith [p a.1, p (J a).1])
    refine Prod.ext a1 (funext fun i => ?_)
    have := (congrArg (fun v => (v i).im) (hJImpl a)).symm
    simpa [mapsToIdentity, a1, a2, ofRealIdentity, mulVec, dotProduct] using this

variable (Ω) in
noncomputable def matrixInProof_825 (T : V n → V n) : Matrix n n ℂ :=
  (Matrix.of fun j => mapsToIdentity Ω (T (Pi.single j 1, 0)))ᵀ

variable (Ω) in
noncomputable def matrixInProof_883 (T : V n → V n) : Matrix n n ℂ :=
  (Matrix.of fun j => mapsToIdentity Ω (T (0, Pi.single j 1)))ᵀ

omit [DecidableEq n] in
theorem bijectiveInProof_26 {T : V n →ₗ[ℝ] V n} (hs : ∀ a b, sym (T a) (T b) = sym a b) :
    Function.Bijective T := by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))
  exact ⟨this, LinearMap.injective_iff_surjective.1 this⟩

theorem matrixDistinct_2 (h : subringMvPolynomial Ω) {T₀ : V n →ₗ[ℝ] V n} (k : ∀ a b, sym (T₀ a) (T₀ b) = sym a b) :
    (matrixInProof_883 Ω T₀).det ≠ 0 ∧ subringMvPolynomial ((matrixInProof_883 Ω T₀)⁻¹ * matrixInProof_825 Ω T₀) ∧
      ∀ a, mapsToIdentity Ω (T₀ a) = matrixInProof_883 Ω T₀ *ᵥ mapsToIdentity ((matrixInProof_883 Ω T₀)⁻¹ * matrixInProof_825 Ω T₀) a := by
  obtain ⟨T, rfl⟩ : ∃ T : V n ≃ₗ[ℝ] V n, T₀ = T := ⟨.ofBijective T₀ (bijectiveInProof_26 k), rfl⟩
  replace k : ∀ a b, sym (T a) (T b) = sym a b := k
  obtain ⟨J, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := symDistinct_3 h
  obtain ⟨E, hE⟩ := h.algebraMapEqAeval
  let φ := T.trans E.toLinearEquiv
  have equivOfBijective_10 : ∀ a, φ a = mapsToIdentity Ω (T a) := fun a => congrFun hE _
  let K := fun a => T.symm (J (T a))
  have φK : ∀ a, φ (K a) = Complex.I • φ a := fun a => by rw [equivOfBijective_10, equivOfBijective_10, T.apply_symm_apply, j1Impl]
  have k' : ∀ a b, sym (T.symm a) b = sym a (T b) := fun a b => by
    rw [← k, T.apply_symm_apply]
  have k2Impl : ∀ a b, sym (K a) (K b) = sym a b ∧ sym (K a) b = sym (K b) a := fun a b =>
    ⟨by rw [k', T.apply_symm_apply, (j2Impl _ _).1, k], by rw [k', k', (j2Impl _ _).2]⟩
  have k3 : ∀ a ≠ 0, 0 < sym (K a) a := fun a ha => k' _ _ ▸ hValuationSubringGtPowerSeries _ (by simpa using ha)
  have e : ∀ a : V n, φ a = matrixInProof_825 Ω T.toLinearMap *ᵥ ofRealIdentity a.1 + matrixInProof_883 Ω T.toLinearMap *ᵥ ofRealIdentity a.2 :=
    fun a => by
      conv_lhs => rw [show a = ∑ i, a.1 i • (Pi.single i 1, 0) + ∑ i, a.2 i • (0, Pi.single i 1) by
        ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
      simp only [map_add, map_sum, map_smul]
      simp only [equivOfBijective_10]
      ext i
      simp [matrixInProof_825, matrixInProof_883, mulVec, dotProduct, ofRealIdentity, mul_comm]
  generalize matrixInProof_825 Ω T.toLinearMap = A, matrixInProof_883 Ω T.toLinearMap = N at e ⊢
  have c0 : ofRealIdentity (0 : n → ℝ) = 0 := CompOfRealCompContinuousTheory.valueEqZero_138
  have u : IsUnit N := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero N.mulVecLin).2
    fun v q => by
      have s : v = ofRealIdentity (fun i => (v i).re) + Complex.I • ofRealIdentity fun i => (v i).im := by
        ext i
        simp [ofRealIdentity, mul_comm Complex.I]
      generalize (fun i => (v i).re) = x, (fun i => (v i).im) = y at s
      subst s
      have z : (0, x) + K (0, y) = 0 := φ.map_eq_zero_iff.1 (by
        rw [map_add, φK, e, e]
        simpa [c0, mulVec_add, mulVec_smul] using q)
      have y0Impl : ((0, y) : V n) = 0 := by_contra fun m => (k3 _ m).ne' (by
        rw [eq_neg_of_add_eq_zero_right z]
        simp [sym])
      obtain rfl : y = 0 := congrArg Prod.snd y0Impl
      simp only [mulVecLin_apply, c0, smul_zero, add_zero] at q ⊢
      have : φ (0, x) = 0 := by rw [e, c0, mulVec_zero, zero_add, q]
      rw [show x = 0 from congrArg Prod.snd (φ.map_eq_zero_iff.1 this), c0])
  have u' := (isUnit_iff_isUnit_det _).1 u
  have p : ∀ a, N *ᵥ mapsToIdentity (N⁻¹ * A) a = φ a := fun a => by
    rw [mapsToIdentity, mulVec_add, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u', e]
  generalize N⁻¹ * A = W at p
  have w : ∀ x, K (0, W.map im *ᵥ x) = (x, -(W.map Complex.re *ᵥ x)) := fun x =>
    φ.injective (by
      rw [φK, ← p, ← p, ← mulVec_smul]
      congr 1
      ext i
      apply Complex.ext <;> simp [mapsToIdentity, ofRealIdentity, mulVec, dotProduct])
  have s1 : ∀ i j, (W i j).re = (W j i).re ∧ (W i j).im = (W j i).im := fun i j => by
    have := k2Impl (0, W.map im *ᵥ Pi.single i 1) (0, W.map im *ᵥ Pi.single j 1)
    simp only [w] at this
    simpa [sym, sub_eq_zero, neg_add_eq_zero] using this
  refine ⟨u'.ne_zero, ⟨Matrix.ext fun i j => Complex.ext (s1 j i).1 (s1 j i).2,
    .of_dotProduct_mulVec_pos (Matrix.ext fun i j => by simpa using (s1 j i).2) fun x hx => ?_⟩,
    fun a => (equivOfBijective_10 a).symm.trans (p a).symm⟩
  have := k3 (0, W.map im *ᵥ x) fun q => hx (by
    have := w x
    rw [q] at this
    have z : φ (K 0) = 0 := by rw [φK, map_zero, smul_zero]
    rw [φ.map_eq_zero_iff.1 z] at this
    exact (congrArg Prod.fst this).symm)
  rw [w] at this
  simpa [sym] using this

end

omit [Fintype n] [DecidableEq n] in
theorem addIdentity_71 (a b : ZmultiplesCarrier n) : existsEncArr (a + b) = existsEncArr a + existsEncArr b := by ext <;> simp [existsEncArr]

omit [DecidableEq n] in
theorem symIdentity_11 (a b : ZmultiplesCarrier n) : sym (existsEncArr a) (existsEncArr b) = subIsSymm a b := by simp [sym, subIsSymm, existsEncArr, dotProduct]

theorem denseRangeInProof_3 : DenseRange (existsEncArr : ZmultiplesCarrier n → V n) :=
  denseIsRat.mono fun _ => PadicAlgClRingAutTheory.xIdentity_7

theorem symIdentity_14 {T : ZmultiplesCarrier n ≃ₗ[ℚ] ZmultiplesCarrier n} (h : ∀ a b, subIsSymm (T a) (T b) = subIsSymm a b) :
    ∃ T' : V n →L[ℝ] V n, (∀ a, T' (existsEncArr a) = existsEncArr (T a)) ∧ ∀ a b, sym (T' a) (T' b) = sym a b := by
  let r : ZmultiplesCarrier n →ₗ[ℚ] V n := (AddMonoidHom.mk' existsEncArr addIdentity_71).toRatLinearMap
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T' := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => existsEncArr (T (b' i)))
  have e : ∀ a, T' (existsEncArr a) = existsEncArr (T a) := LinearMap.congr_fun (b'.ext
    (f₁ := (T'.toLinearMap.restrictScalars ℚ).comp r) (f₂ := r.comp T.toLinearMap) fun i => by
      have : existsEncArr (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [existsEncArr, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (existsEncArr (b' i)) = _
      rw [this, b.constr_basis]
      rfl)
  refine ⟨T', e, fun x y => denseRangeInProof_3.induction_on₂ (p := fun x y => sym (T' x) (T' y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y⟩
  rw [e, e, symIdentity_11, symIdentity_11, h]

end subgroupInProof_3
