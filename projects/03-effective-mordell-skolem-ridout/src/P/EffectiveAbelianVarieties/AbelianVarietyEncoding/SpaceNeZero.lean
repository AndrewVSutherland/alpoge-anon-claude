import P.EffectiveAbelianVarieties.RiemannForms.MulIdentityPeriodComplex
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.ComputableEvalIdentityCondition

namespace ExplicitAbelianVarieties

open Matrix AlgebraicNumberSetting ComplexTori ComplexTori.T ChartsAndUniformization ThetaCharacteristics.K subgroupInProof_3 subgroupInProof_3.J subgroupInProof_3.J.MatrixFrameConeData ThetaConstants ThetaConstants.repEqZero
open ExtBasisNsmulRightInjectiveTheory (powIdentity_2 subtypeMembership constantCoeffEqAdd)
open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : snocLast} {e : AlgebraicNumbers →+* ℂ}

open CategoryTheory in
theorem actionIdentity [NumberField K] {A : OverSpecGrpGaloisData K} {j : V (Fin g) →+ EncArrTopEncData A e} (t : subringInProof_7 A Ω j) :
    ∃ φ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' K) →* Module.End ℤ (EncArrTopEncData A e), J.ValuationMvPolynomialCondition Ω j φ ∧
      (∀ σ P, (φ σ P).xIdentity_2 = AllData.specMapImpl (σ.1 : ℂ →+* ℂ) ≫ P.xIdentity_2) ∧ ∀ (σ : RingAut ℂ) (γ : DualCondition K) B,
        (∀ z, σ (e z) = e (γ.1 z)) → PrImpl j φ B σ → SymCondition_5 j γ σ fun a b => B a b := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := AllData.Pt.map A (i := algebraMap K AlgebraicNumbers) e rfl
  have inj : Function.Injective io := AllData.injectiveInProof_3 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : EncArrTopEncData A e} (q : n • y = 0) : ∃ P, io P = y :=
    AllData.pIdentity_3 (AllData.isAlgebraicAlgebraicNumbers finInf) rfl z q
  have fx (σ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' K) →* Module.End ℤ (EncArrTopEncData A e) :=
    { toFun σ := (cjImpl A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => AllData.Pt.ext (by
        change AllData.specMapImpl (RingHom.id ℂ) ≫ P.xIdentity_2 = _
        simp [AllData.specMapImpl])
      map_mul' σ τ := LinearMap.ext fun P => AllData.Pt.ext (by
        change AllData.specMapImpl ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.xIdentity_2 =
          AllData.specMapImpl (σ.1 : ℂ →+* ℂ) ≫ AllData.specMapImpl (τ.1 : ℂ →+* ℂ) ≫ P.xIdentity_2
        simp [AllData.specMapImpl]) }
  have existsCastSubmatrix (σ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' K)) (ν : DualCondition K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := AllData.Pt.ext (by
    change AllData.specMapImpl (σ.1 : ℂ →+* ℂ) ≫ AllData.specMapImpl e ≫ _ =
      AllData.specMapImpl e ≫ AllData.specMapImpl (ν.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ _
    rw [← Category.assoc, ← Category.assoc, AllData.MvPolynomialAlgebraicNumbers.specMapIdentity_2, AllData.MvPolynomialAlgebraicNumbers.specMapIdentity_2]
    congr 2
    exact RingHom.ext q)
  have ga : J.ValuationMvPolynomialCondition Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.gEqInl _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := AllData.expLtMatrix P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := existsIsAlgClosureAlgebraicNumbers e (fx σ)
      rw [existsCastSubmatrix σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.FinrankIdentityCondition_2 (fx σ)⟩
  refine ⟨φ, ga, fun _ _ => rfl, fun σ γ B hσ h => ?_⟩
  have isHomogeneousIdentity : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  exact
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨MatrixFrameConeData.rangeIdentity_2 isHomogeneousIdentity, by rw [← ha, ← ha']; exact existsCastSubmatrix _ γ hσ P⟩ ⟨MatrixFrameConeData.rangeIdentity_2 isHomogeneousIdentity, by rw [← hb, ← hb']; exact existsCastSubmatrix _ γ hσ Q⟩

theorem dIdentity_11 {κ : Type} [Fintype κ] [DecidableEq κ] {r : Matrix κ κ ZModCarrier} {c : ZModCarrier} {E D : Matrix κ κ ℤ}
    (hr : IsUnit r) (inv : ComplexCondition r c E E) (h : ∀ n : ℕ+, ∃ R : Matrix κ κ ℤ, R.map (↑) = r.map (· n) ∧
      ∀ i k, (16 * n : ℤ) ∣ (Rᵀ * D * R) i k - 16 * ((c n).val * E i k)) : D = 16 • E := by
  refine ZModCarrier.injectiveRingHom (((isUnit_transpose _).2 hr).mul_left_cancel (hr.mul_right_cancel ?_))
  rw [show (16 • E).map ((↑) : ℤ → ZModCarrier) = 16 • E.map (↑) from map_nsmul (Int.castRingHom _).mapMatrix 16 E,
    Matrix.mul_smul, Matrix.smul_mul, inv]
  ext a b n
  obtain ⟨R, hR, h⟩ := h n
  have u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).2 ((dvd_mul_left _ _).trans (h a b))
  replace hR (a b) : r a b n = R a b := (congrFun₂ hR a b).symm
  simpa [mul_apply, hR] using u.symm

theorem symIdentity_37 {A : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K} {F : AlgebraicNumbersChartOpensComplex A e g} {χ E} (hχ : AlgebraicNumbersCondition_2 χ)
    (inv : ∀ s, ComplexCondition (F.law s) (χ s) E E) {j : V (Fin g) →+ EncArrTopEncData (comapIffValuation A) e} {φ} (ga : J.ValuationMvPolynomialCondition Ω j φ)
    (key : ∀ (σ : RingAut ℂ) (γ : DualCondition K) B, (∀ z, σ (e z) = e (γ.1 z)) → PrImpl j φ B σ →
      SymCondition_5 j γ σ fun a b => B a b) {T : (ComplexCarrier g → ℝ) →ₗ[ℝ] V (Fin g)} (gEqInl : Function.Surjective T)
    (hjT : ∀ x, j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ))) (zero : ∀ m : ComplexCarrier g → ℤ, j (T fun i => m i) = 0)
    (hsym : ∀ x y, sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y) (σ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' K)) :
    ∃ G, OpensDifferentiableAtToMulData Ω 1 G ∧ (∀ l, j l = 0 → algebraicIndependentEqZero 1 (16 • l) G = G) ∧ ∀ n : ℕ, n ≠ 0 →
      ∃ (U : V (Fin g) →ₗ[ℝ] V (Fin g)) (d : ℂ), ∀ a, j (n • a) = 0 → φ σ (j a) = j (U a) ∧
        σ.1 (intermediateFieldInProof Ω (4 • a)) = d * G (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b)) := by
  have isHomogeneousIdentity : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨s, hσ⟩ := existsIsAlgClosureAlgebraicNumbers e isHomogeneousIdentity
  obtain ⟨B, G, int, differentiableAtGtTop, law⟩ := MatrixFrameConeData.conj ga isHomogeneousIdentity
  have pair := key σ.1 s B hσ (MatrixFrameConeData.mapPowMapNsmul isHomogeneousIdentity int fun n n0 => (law n n0).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩)
  choose D hD using fun a b => int _ (zero (Pi.single a 1)) _ (zero (Pi.single b 1))
  replace hD (x y) : B (T x) (T y) = x ⬝ᵥ (of D).map (↑) *ᵥ y := by
    rw [← toBilin'_apply', show (of D).map _ = LinearMap.BilinForm.toMatrix' (B.comp T T) from ?_, toBilin'_toMatrix']
    · rfl
    ext a b
    have u (a : ComplexCarrier g) : (fun i => ((Pi.single a 1 : _ → ℤ) i : ℝ)) = Pi.single a 1 :=
      funext fun i => by simp [Pi.single_apply]
    simp [← hD, u]
  have statement_eq_proof_type : of D = 16 • E := dIdentity_11 ((Group.isUnit _).map F.law) (inv ⟨s.1, s.2⟩) fun n =>
    (matrixLaw (s := ⟨s.1, s.2⟩) hχ hσ hjT hsym hD pair n).imp fun _ h => h.2
  have eq (a b) : B a b = 16 * sym a b := by
    obtain ⟨x, rfl⟩ := gEqInl a
    obtain ⟨y, rfl⟩ := gEqInl b
    rw [hD, hsym, statement_eq_proof_type, show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from
      ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨G, (differentiableAtGtTop eq).1, (differentiableAtGtTop eq).2, fun n n0 => (law n n0).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem AlgebraicNumbersChartOpensComplex.spaceNeZero [NumberField K] {A : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K} (F : AlgebraicNumbersChartOpensComplex A e g) {χ E k}
    (hχ : AlgebraicNumbersCondition_2 χ) (hE : MatrixAlternatingPosDefComplexData F.complex E k) (k₀ : k ≠ 0)
    (inv : ∀ s, ComplexCondition (F.law s) (χ s) E E) : ∃ X : UniformlyEncardCondition g k _ _, F.ChartMvPolynomialChartAtSourceData X := by
  obtain ⟨Ω, N, C, mvPowerSeriesPderiv, hN, hP, hC⟩ := mulIdentity_43 F.periodComplex hE.alternating hE.positive
  have det := hE.positive.det_pos.ne'
  have cast (X : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) (R : Type) [CommRing R] : (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have hDetDistinct_2 : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨P, hper⟩ := mvPowerSeriesPderiv.algebraMapEqAeval
  let T : (ComplexCarrier g → ℝ) →ₗ[ℝ] V (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ mapsToIdentity Ω (T x) = F.period *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, mapsToIdentity]
    congr 3 <;> exact funext fun i => by simp [T, ofRealIdentity, mulVec, dotProduct]
  have submoduleSpanInProof_52 (m : ComplexCarrier g → ℤ) : T (fun i => m i) = weierstrassPIdentity ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, weierstrassPIdentity, mulVec, dotProduct]
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let j : V (Fin g) →+ EncArrTopEncData (comapIffValuation A) e := (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ mapsToIdentity Ω a) := by rw [← hper]; rfl
  have hjT (x) : j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)) := by rw [hj, hT]
  have zero (m : ComplexCarrier g → ℤ) : j (T fun i => m i) = 0 := (hjT _).trans ((F.kernel _).2 ⟨m, by simp⟩)
  have t : subringInProof_7 (comapIffValuation A) Ω j := ⟨F.dim_eq, mvPowerSeriesPderiv, ⟨fun a z => by
      obtain ⟨m, hm⟩ := (F.kernel _).1 ((hj a).symm.trans z)
      exact addSubgroupIff.2 ⟨_, (P.injective (by rw [hper]; exact inj (by rw [hT, hm]; simp))).trans (submoduleSpanInProof_52 m)⟩,
    C.det.natAbs, Int.natAbs_ne_zero.2 hDetDistinct_2, fun l hl => by
      obtain ⟨l, rfl⟩ := addSubgroupIff.1 hl
      have := zero (C.adjugate *ᵥ Sum.elim l.1 l.2)
      rw [submoduleSpanInProof_52, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, show weierstrassPIdentity _ = C.det • weierstrassPIdentity l by
        ext <;> simp [weierstrassPIdentity], map_zsmul] at this
      rwa [map_nsmul, natAbs_nsmul_eq_zero]⟩, _, F.parameter, F.exp, N,
    ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩, hN, hj⟩
  have hsym (x y) : sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum, Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J, fromBlocks_mulVec]
    simp [T, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have gEqInl : Function.Surjective T := (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp (mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 hDetDistinct_2)).isUnit))
  obtain ⟨φ, ga, mor, key⟩ := actionIdentity t
  have exp (l) : j (k • weierstrassPIdentity l) = 0 := by
    obtain ⟨E', hEImpl⟩ := hE.exponent
    have q : C * (E' * (Cᵀ * -J (Fin g) ℤ)) = k • 1 := (isRegular_of_isLeftRegular_det
      (IsRegular.of_ne_zero hDetDistinct_2).left).right (by
        beta_reduce
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hC, hEImpl, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul])
    have := zero ((E' * (Cᵀ * -J (Fin g) ℤ)) *ᵥ Sum.elim l.1 l.2)
    rwa [submoduleSpanInProof_52, mulVec_mulVec, q, smul_mulVec, one_mulVec, show weierstrassPIdentity _ = k • weierstrassPIdentity l by ext <;> simp [weierstrassPIdentity]] at this
  have rootIff := symIdentity_37 hχ inv ga key gEqInl hjT zero hsym
  clear_value j
  exact ⟨⟨Ω, j, φ, mvPowerSeriesPderiv, k₀, t.gEqInl, fun a z => addSubgroupIff.1 (t.ker.1 z), exp, rootIff⟩, ⟨N, hN, hj⟩, mor⟩

end ExplicitAbelianVarieties
