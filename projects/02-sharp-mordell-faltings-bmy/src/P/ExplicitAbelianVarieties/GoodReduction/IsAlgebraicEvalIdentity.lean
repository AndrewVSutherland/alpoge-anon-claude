import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.LogLeTowerConst
import P.ExplicitAbelianVarieties.GoodReduction.ComapSubmodule2
import P.ExplicitAbelianVarieties.GoodReduction.SymCondition
import P.ExplicitAbelianVarieties.GoodReduction.NumberFieldDimCondition

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : intermediateFieldAlgebraicClosure_2} {e : algebraicClosureInProof →+* ℂ}

open CategoryTheory in
theorem actionIdentity [NumberField K] {A : IrredInlCondition K}
    {j : FinInProof (Fin g) →+ IsAlgClosedValuationPrimesCondition.algebraMapAlgebraicClosure A e} (t : IsAlgClosedValuationPrimesCondition.MatrixDimKerPullbackData A Ω j) :
    ∃ φ : subgroupRingAut_3 (e '' K) →* Module.End ℤ (IsAlgClosedValuationPrimesCondition.algebraMapAlgebraicClosure A e),
      PermEquivPermPhaseData.MatrixEndKerQuotientAddGroupData Ω j φ ∧
      (∀ σ P, (φ σ P).specInProof_2 = specInProof_4 (σ.1 : ℂ →+* ℂ) ≫ P.specInProof_2) ∧
        ∀ (σ : RingAut ℂ) (γ : algebraicClosureInProof_2 K) B,
        (∀ z, σ (e z) = e (γ.1 z)) → PermEquivPermPhaseData.ExpCondition_16 j φ B σ →
          SymCondition_5 j γ σ fun a b => B a b := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := AdditiveOverSpecCarrier_2.toFunAdditive A (i := algebraMap K algebraicClosureInProof) e rfl
  have inj : Function.Injective io := injectiveInProof_10 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : IsAlgClosedValuationPrimesCondition.algebraMapAlgebraicClosure A e} (q : n • y = 0) : ∃ P, io P = y :=
    pIdentity_6
      (isAlgebraicAlgebraicClosure explicitBoundsAbelianVariety) rfl z q
  have fx (σ : subgroupRingAut_3 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : subgroupRingAut_3 (e '' K) →* Module.End ℤ (IsAlgClosedValuationPrimesCondition.algebraMapAlgebraicClosure A e) :=
    { toFun σ := (IsAlgClosedValuationPrimesCondition.explicitBoundsAbelianVariety_2 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => AdditiveOverSpecCarrier_2.ext (by
        change specInProof_4 (RingHom.id ℂ) ≫ P.specInProof_2 = _
        simp [specInProof_4])
      map_mul' σ τ := LinearMap.ext fun P => AdditiveOverSpecCarrier_2.ext (by
        change specInProof_4 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.specInProof_2 =
          specInProof_4 (σ.1 : ℂ →+* ℂ) ≫ specInProof_4 (τ.1 : ℂ →+* ℂ) ≫ P.specInProof_2
        simp [specInProof_4]) }
  have existsCastSubmatrix (σ : subgroupRingAut_3 (e '' K)) (ν : algebraicClosureInProof_2 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := AdditiveOverSpecCarrier_2.ext (by
    change specInProof_4 (σ.1 : ℂ →+* ℂ) ≫ specInProof_4 e ≫ _ =
      specInProof_4 e ≫ specInProof_4 (ν.1 : algebraicClosureInProof →+* algebraicClosureInProof) ≫ _
    rw [← Category.assoc, ← Category.assoc, specIdentity_4, specIdentity_4]
    congr 2
    exact RingHom.ext q)
  have ga : PermEquivPermPhaseData.MatrixEndKerQuotientAddGroupData Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := pIdentity_7 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := existsAlgebraicClosure e (fx σ)
      rw [existsCastSubmatrix σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.impMono_2 (fx σ)⟩
  refine ⟨φ, ga, fun _ _ => rfl, fun σ γ B hσ h => ?_⟩
  have isHomogeneousIdentity : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  exact
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by
        rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨PermEquivPermPhaseData.explicitBoundsMem isHomogeneousIdentity, by
        rw [← ha, ← ha']; exact existsCastSubmatrix _ γ hσ P⟩ ⟨PermEquivPermPhaseData.explicitBoundsMem isHomogeneousIdentity, by
          rw [← hb, ← hb']; exact existsCastSubmatrix _ γ hσ Q⟩

theorem dIdentity_11 {κ : Type} [Fintype κ] [DecidableEq κ] {r : Matrix κ κ ZModCarrier} {c : ZModCarrier}
    {E D : Matrix κ κ ℤ}
    (hr : IsUnit r) (inv : ComplexCondition r c E E) (h : ∀ n : ℕ+, ∃ R : Matrix κ κ ℤ,
      R.map (↑) = r.map (· n) ∧
      ∀ i k, (16 * n : ℤ) ∣ (Rᵀ * D * R) i k - 16 * ((c n).val * E i k)) : D = 16 • E := by
  refine ZModCarrier.injectiveRingHom (((isUnit_transpose _).2 hr).mul_left_cancel
    (hr.mul_right_cancel ?_))
  rw [show (16 • E).map ((↑) : ℤ → ZModCarrier) = 16 • E.map (↑) from map_nsmul
    (Int.castRingHom _).mapMatrix 16 E,
    Matrix.mul_smul, Matrix.smul_mul, inv]
  ext a b n
  obtain ⟨R, hR, h⟩ := h n
  have u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).2 ((dvd_mul_left _ _).trans (h a b))
  replace hR (a b) : r a b n = R a b := (congrFun₂ hR a b).symm
  simpa [mul_apply, hR] using u.symm

theorem symIdentity_37 {A : OverSpecGrpData K} {F : AlgebraicNumbersChartOpensComplex A e g} {χ E}
    (hχ : AlgebraicNumbersCondition_2 χ)
    (inv : ∀ s, ComplexCondition (F.law s) (χ s) E E) {j : FinInProof (Fin g) →+ IsAlgClosedValuationPrimesCondition.algebraMapAlgebraicClosure
      (IsAlgClosedValuationPrimesCondition.grpProper A) e} {φ} (ga : PermEquivPermPhaseData.MatrixEndKerQuotientAddGroupData Ω j φ)
    (key : ∀ (σ : RingAut ℂ) (γ : algebraicClosureInProof_2 K) B, (∀ z, σ (e z) = e (γ.1 z)) →
      PermEquivPermPhaseData.ExpCondition_16 j φ B σ →
      SymCondition_5 j γ σ fun a b => B a b) {T : (ComplexCarrier g → ℝ) →ₗ[ℝ] FinInProof (Fin g)}
        (gEqInl : Function.Surjective T)
    (hjT : ∀ x, j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ))) (zero : ∀ m : ComplexCarrier g → ℤ,
      j (T fun i => m i) = 0)
    (hsym : ∀ x y, explicitBounds (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y) (σ : subgroupRingAut_3 (e '' K)) :
    ∃ G, DifferentiableExpCondition Ω 1 G ∧ (∀ l, j l = 0 → expDifferentiable 1 (16 • l) G = G) ∧ ∀ n : ℕ,
      n ≠ 0 →
      ∃ (U : FinInProof (Fin g) →ₗ[ℝ] FinInProof (Fin g)) (d : ℂ), ∀ a, j (n • a) = 0 →
        φ σ (j a) = j (U a) ∧
        σ.1 (expInProof_6 Ω (4 • a)) = d * G (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ.1 (expInProof_3 (16 * explicitBounds a b)) = expInProof_3 (16 * explicitBounds
            (U a) (U b)) := by
  have isHomogeneousIdentity : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨s, hσ⟩ := existsAlgebraicClosure e isHomogeneousIdentity
  obtain ⟨B, G, int, differentiableAtGtTop, law⟩ := PermEquivPermPhaseData.expIdentity_65 ga isHomogeneousIdentity
  have pair := key σ.1 s B hσ (PermEquivPermPhaseData.expCondition_2 isHomogeneousIdentity int fun n n0 =>
    (law n n0).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩)
  choose D hD using fun a b => int _ (zero (Pi.single a 1)) _ (zero (Pi.single b 1))
  replace hD (x y) : B (T x) (T y) = x ⬝ᵥ (of D).map (↑) *ᵥ y := by
    rw [← toBilin'_apply', show (of D).map _ = LinearMap.BilinForm.toMatrix' (B.comp T T) from ?_,
      toBilin'_toMatrix']
    · rfl
    ext a b
    have u (a : ComplexCarrier g) : (fun i => ((Pi.single a 1 : _ → ℤ) i : ℝ)) = Pi.single a 1 :=
      funext fun i => by simp [Pi.single_apply]
    simp [← hD, u]
  have statement_eq_proof_type : of D = 16 • E := dIdentity_11 ((Group.isUnit _).map F.law) (inv ⟨s.1, s.2⟩) fun n =>
    (matrixLaw (s := ⟨s.1, s.2⟩) hχ hσ hjT hsym hD pair n).imp fun _ h => h.2
  have eq (a b) : B a b = 16 * explicitBounds a b := by
    obtain ⟨x, rfl⟩ := gEqInl a
    obtain ⟨y, rfl⟩ := gEqInl b
    rw [hD, hsym, statement_eq_proof_type, show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from
      ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨G, (differentiableAtGtTop eq).1, (differentiableAtGtTop eq).2, fun n n0 => (law n n0).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem AlgebraicNumbersChartOpensComplex.spaceNeZero [NumberField K] {A : OverSpecGrpData K} (F : AlgebraicNumbersChartOpensComplex A e g)
    {χ E k}
    (hχ : AlgebraicNumbersCondition_2 χ) (hE : MatrixAlternatingPosDefComplexData F.complex E k) (k₀ : k ≠ 0)
    (inv : ∀ s, ComplexCondition (F.law s) (χ s) E E) : ∃ X : UniformlyEncardCondition g k _ _, F.ChartMvPolynomialChartAtSourceData X := by
  obtain ⟨Ω, N, C, mvPowerSeriesPderiv, hN, hP, hC⟩ := mulIdentity_43 F.periodComplex hE.alternating hE.positive
  have det := hE.positive.det_pos.ne'
  have cast (X : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) (R : Type) [CommRing R] :
    (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have hDetDistinct_2 : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨P, hper⟩ := mvPowerSeriesPderiv.existsToFunMapAdd
  let T : (ComplexCarrier g → ℝ) →ₗ[ℝ] FinInProof (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ explicitBounds_3 Ω (T x) = F.period *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, explicitBounds_3]
    congr 3 <;> exact funext fun i => by simp [T, explicitBounds_5, mulVec, dotProduct]
  have submoduleSpanInProof_52 (m : ComplexCarrier g → ℤ) :
    T (fun i => m i) = explicitBounds_2 ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, explicitBounds_2, mulVec, dotProduct]
  have inj : Function.Injective N.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let j : FinInProof (Fin g) →+ IsAlgClosedValuationPrimesCondition.algebraMapAlgebraicClosure (IsAlgClosedValuationPrimesCondition.grpProper A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ explicitBounds_3 Ω a) := by rw [← hper]; rfl
  have hjT (x) : j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)) := by rw [hj, hT]
  have zero (m : ComplexCarrier g → ℤ) : j (T fun i => m i) = 0 := (hjT _).trans ((F.kernel _).2 ⟨m, by simp⟩)
  have t : IsAlgClosedValuationPrimesCondition.MatrixDimKerPullbackData (IsAlgClosedValuationPrimesCondition.grpProper A) Ω j := ⟨F.dim_eq, mvPowerSeriesPderiv, ⟨fun a z => by
      obtain ⟨m, hm⟩ := (F.kernel _).1 ((hj a).symm.trans z)
      exact addSubgroupIff_4.2 ⟨_, (P.injective (by
        rw [hper]; exact inj (by rw [hT, hm]; simp))).trans (submoduleSpanInProof_52 m)⟩,
    C.det.natAbs, Int.natAbs_ne_zero.2 hDetDistinct_2, fun l hl => by
      obtain ⟨l, rfl⟩ := addSubgroupIff_4.1 hl
      have := zero (C.adjugate *ᵥ Sum.elim l.1 l.2)
      rw [submoduleSpanInProof_52, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
        show explicitBounds_2 _ = C.det • explicitBounds_2 l by
        ext <;> simp [explicitBounds_2], map_zsmul] at this
      rwa [map_nsmul, natAbs_nsmul_eq_zero]⟩, _, F.parameter, F.exp, N,
    ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩, hN, hj⟩
  have hsym (x y) : explicitBounds (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum,
        Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [T, explicitBounds, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have gEqInl : Function.Surjective T :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp (mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 hDetDistinct_2)).isUnit))
  obtain ⟨φ, ga, mor, key⟩ := actionIdentity t
  have exp (l) : j (k • explicitBounds_2 l) = 0 := by
    obtain ⟨E', hEImpl⟩ := hE.exponent
    have q : C * (E' * (Cᵀ * -J (Fin g) ℤ)) = k • 1 := (isRegular_of_isLeftRegular_det
      (IsRegular.of_ne_zero hDetDistinct_2).left).right (by
        beta_reduce
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hC, hEImpl, Matrix.mul_smul, Matrix.smul_mul, mul_one,
          one_mul])
    have := zero ((E' * (Cᵀ * -J (Fin g) ℤ)) *ᵥ Sum.elim l.1 l.2)
    rwa [submoduleSpanInProof_52, mulVec_mulVec, q, smul_mulVec, one_mulVec,
      show explicitBounds_2 _ = k • explicitBounds_2 l by ext <;> simp [explicitBounds_2]] at this
  have rootIff := symIdentity_37 hχ inv ga key gEqInl hjT zero hsym
  clear_value j
  exact ⟨⟨Ω, j, φ, mvPowerSeriesPderiv, k₀, t.surjective, fun a z => addSubgroupIff_4.1 (t.ker.1 z), exp,
    rootIff⟩, ⟨N, hN, hj⟩, mor⟩

end ExplicitAbelianVarieties

end

section

open ExplicitBounds ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.NumberFieldFinrankCondition_18
    ExplicitBounds.ThetaFunctions ExplicitBounds.BotLtDvdMulTheory
namespace ExplicitAbelianVarieties

open Matrix Module NumberField Height

theorem existsRangeRingAut {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {B : ℕ}
    (hd : finrank ℚ L ≤ B)
    (hD : (discr L).natAbs ≤ B) : ∃ ω, NumberFieldLogHeightCondition_3 (B * 2 ^ B + 2 : ℕ) ω ∧
      (Set.range fun σ : RingAut ℂ => σ ω).encard ≤ B ∧ ∀ σ : RingAut ℂ, σ ω = ω → ∀ x,
        σ (i x) = i x := by
  obtain ⟨a, int, gen, c⟩ := isIntegralEqNorm hd hD
  refine ⟨i a, ⟨L, _, _, i, a, rfl,
    (div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).1 ((Arithmetic.GoodReductionImpl.logBound_171 int
    (by exact_mod_cast Nat.succ_pos _) c).trans (Real.log_le_self (Nat.cast_nonneg _)))⟩, ?_,
      fun σ e => ?_⟩
  · refine (Set.encard_le_encard (t := (· a) '' (Set.univ : Set (L →+* ℂ))) ?_).trans
      ((Set.encard_image_le _ _).trans ?_)
    · rintro _ ⟨σ, rfl⟩
      exact ⟨(σ : ℂ →+* ℂ).comp i, trivial, rfl⟩
    · rwa [Set.encard_univ, ENat.card_eq_coe_fintype_card, Embeddings.card, Nat.cast_le]
  have : ((σ : ℂ →+* ℂ).comp i).toRatAlgHom = i.toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic a), gen]
      rfl
    · rintro _ rfl
      exact e
  exact DFunLike.congr_fun this

theorem existsRingAutAlgebraicNumbers (e : algebraicClosureInProof →+* ℂ) (σ : RingAut ℂ) :
    ∃ γ : RingAut algebraicClosureInProof, ∀ z, e (γ z) = σ (e z) := by
  let _ := e.toAlgebra
  have : IsAlgClosure ℚ algebraicClosureInProof := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : Normal ℚ algebraicClosureInProof := IsAlgClosure.normal ℚ algebraicClosureInProof
  let τ : ℂ ≃ₐ[ℚ] ℂ := .ofRingEquiv (f := σ) (map_ratCast σ)
  exact ⟨(τ.restrictNormal algebraicClosureInProof).toRingEquiv, τ.restrictNormal_commutes algebraicClosureInProof⟩

variable {K : intermediateFieldAlgebraicClosure_2} {A : OverSpecGrpData K} {e : algebraicClosureInProof →+* ℂ} {g k N M : ℕ}

theorem AlgebraicNumbersChartOpensComplex.distBound_37 (F : AlgebraicNumbersChartOpensComplex A e g) (N₀ : N ≠ 0) {y} (hy : N • y = 0) :
    ∃ P : AlgebraMapCarrier_2 A, N • P = 0 ∧ AdditiveOverSpecCarrier.toFunAdditive A e rfl P = y := by
  obtain ⟨v, rfl⟩ := F.parameterExp.surj y
  obtain ⟨m, hm⟩ := (F.kernel _).1 ((F.exp.map_nsmul _ _).trans hy)
  refine ⟨F.torsion fun i => m i / N, ?_,
    (F.map_torsion _).trans (congrArg _ (smul_right_injective _ N₀ ?_))⟩
  · have := (F.complexCarrier 1 1 0 m).2 (by
      have : Subsingleton (ZMod (1 : ℕ+)) := ZMod.subsingleton_iff.2 rfl
      exact Subsingleton.elim _ _)
    simp only [Pi.zero_apply, Int.cast_zero, PNat.val_ofNat, Nat.cast_one, div_one] at this
    rw [show (fun _ : ComplexCarrier g => (0 : ℚ)) = 0 from rfl, map_zero, smul_zero] at this
    rw [← map_nsmul, this]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]
  · beta_reduce
    rw [hm, ← mulVec_smul]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]

theorem AlgebraicNumbersChartOpensComplex.finiteDimensionalEqBaseChange [NumberField K] (F : AlgebraicNumbersChartOpensComplex A e g) {X : UniformlyEncardCondition g k _ _}
    (c : F.ChartMvPolynomialChartAtSourceData X) {n b D : ℕ} (N₀ : N ≠ 0) (hb : finrank ℚ K ≤ b) (hg : g ≤ b)
    (hD : (N ^ (2 * b)).factorial * b + N ≤ D) (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n)
    (good : ∀ (w : heightOneSpectrum_2 K) (E : CharZeroIsAlgClosedCondition_7 w), n < E.p → RangePointsCondition A w) :
    ∃ (L : intermediateFieldAlgebraicClosure_2) (_ : NumberField L), finrank ℚ L ≤ D ∧
      (discr L).natAbs ≤ 3 ^ (BotLtDvdMulTheory.towerConstImpl D * (n * n.factorial + n + 1)) ∧
        ∀ σ : subgroupRingAut_2 (e '' K),
        (∀ x : L, σ.1 (e x) = e x) → ∀ y, N • y = 0 → X.action σ y = y := by
  have fin := nsmulAddMonoidHomInProof_2 explicitBoundsAbelianVariety
    (IsAlgClosedValuationPrimesCondition.grpProper A) N₀
  obtain ⟨L, _, -, deg, fix⟩ :=
    BotLtDvdMulTheory.yIdentity_2 (DistribMulAction.toAddMonoidEnd (algebraicClosureInProof_2 K)
    (AlgebraMapCarrier (IsAlgClosedValuationPrimesCondition.grpProper A))) fin
    ((explicitBoundsAbelianVariety _ (IsAlgClosedValuationPrimesCondition.grpProper A) _ N₀).2.le.trans
      (Nat.pow_le_pow_right N₀.bot_lt
      (Nat.mul_le_mul_left 2 (F.dim_eq.trans_le hg)))) (pIdentity_5 fin)
  replace deg := (deg.trans (Nat.mul_le_mul_left _ hb)).trans (le_self_add.trans hD)
  obtain ⟨S, out, size⟩ := unionEqNumberField K n
  refine ⟨L, ‹_›, deg, natAbsLeFactorial hK size (logLeTowerConst_2 deg S fun w hw hf γ i =>
    (fix γ).2 fun P =>
    i.elim (fun E _ => good w E (out w hw E)) γ i N P fun d => hf ?_), fun σ h y hy => ?_⟩
  · exact w.asIdeal.mem_of_dvd (Int.cast_dvd_cast _ _ (Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial N₀.bot_lt (le_add_self.trans hD)))) d
  obtain ⟨P, hP, rfl⟩ := F.distBound_37 N₀ hy
  obtain ⟨γ, hγ⟩ := existsRingAutAlgebraicNumbers e σ.1
  have q : (⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩ : explicitBoundsDimCondition K) • P =
    P :=
    (fix _).1 (fun z m => e.injective ((hγ z).trans (h ⟨z, m⟩))) P hP
  refine AdditiveOverSpecCarrier.ext ((c.2 σ _).trans ?_)
  conv_rhs => rw [← q]
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (specInProof_5 e) P.specInProof_2) =
    CategoryTheory.CategoryStruct.comp (specInProof_5 e)
      (CategoryTheory.CategoryStruct.comp (specInProof_5 (γ : algebraicClosureInProof →+* algebraicClosureInProof))
        P.specInProof_2)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ : algebraicClosureInProof →+* algebraicClosureInProof) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext hγ]

theorem UniformlyEncardCondition.evalIdentityIdentity_14 {C : Type} [AddCommGroup C] {Γ} (X : UniformlyEncardCondition g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M) (b)
    {x} (hx : X.map (M • x) = 0) :
    X.evalIdentity_10 b x = 0 ∨ ∃ (n : ℤ) (r : FactorialCarrier (Fin g) M),
      X.evalIdentity_10 b x = expInProof_3 (1 / M ^ 2) ^ n * intermediateFieldInProof_3 M X.Ω r := by
  obtain ⟨l, hl⟩ := X.integral _ hx
  obtain rfl : x = nNeValuation M l := by
    rw [nNeValuation, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)]
  unfold UniformlyEncardCondition.evalIdentity_10
  split_ifs
  · exact .inr (valuationIdentityIdentity_8 X.pNeEval _ b ▸ valuationIdentityEqPow X.pNeEval M₀ d l b)
  · exact .inl rfl

theorem UniformlyEncardCondition.evalIdentityEqLogHeight {C : Type} [AddCommGroup C] {Γ} (X : UniformlyEncardCondition g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M)
    {L : Type} [Field L] [NumberField L] (z : MatrixRootIntermediateFieldData g M L) (eq : z.Ω = X.Ω) (b₀ a) {x}
    (hx : X.map (M • x) = 0) : ∃ y, (intermediateFieldInProof_3 M X.Ω b₀)⁻¹ * X.evalIdentity_10 a x = z.i y ∧
      logHeight₁ y ≤ logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, infinitePlaceInProof, hκ⟩ := z.addSubgroupInProof_4
  rw [eq] at hκ
  rcases X.evalIdentityIdentity_14 M₀ d a hx with v | ⟨m, r, v⟩
  · exact ⟨0, by rw [v, mul_zero, map_zero], by simpa using logHeight_nonneg _⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← expIdentity_17,
      expIdentity_9 (t := 0) 1 (by push_cast; field_simp; ring), expEqOne])
  have zero : logHeight₁ ζ = 0 := (mul_eq_zero.1 ((logHeight₁_pow ζ (2 * M ^ 2)).symm.trans
    (by rw [one, logHeight₁_one]))).resolve_left (by positivity)
  refine ⟨ζ ^ m * (z.y r / z.y b₀), ?_, (logHeight₁_mul_le _ _).trans ?_⟩
  · rw [v, hκ, map_mul, map_zpow₀, hζ, map_div₀, ← mul_div_mul_left (z.i _) _ infinitePlaceInProof, mul_left_comm,
      inv_mul_eq_div]
    rfl
  · rw [logHeight₁_zpow, zero, mul_zero, zero_add]
    exact Real.log_le_log (mulHeight₁_pos _) (mulHeightBoundInProof _ _ _)

theorem UniformlyEncardCondition.isAlgebraicEvalIdentity {C : Type} [AddCommGroup C] {Γ} (X : UniformlyEncardCondition g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M)
    {c ε θ} (minpolyIdentity : AlgebraicClosureMatrixExpConstrData e X.Ω c ε θ) {b₀} (n₀ : intermediateFieldInProof_3 M X.Ω b₀ ≠ 0) (a) {m : ℕ}
      (m₀ : m ≠ 0) {x}
    (hx : X.map (m • x) = 0) : IsAlgebraic ℚ (((intermediateFieldInProof_3 M X.Ω b₀)⁻¹ • X.evalIdentity_10 a) x) := by
  have alg (y : algebraicClosureInProof) : IsAlgebraic ℚ (e y) :=
    ((AlgebraicClosure.isAlgebraic ℚ).1 y).algHom e.toRatAlgHom
  have polynomialMvPolynomial (j : ℕ) (r : FactorialCarrier (Fin g) j) : intermediateFieldInProof_3 j X.Ω r = c * e (θ (explicitBounds_9 r)) :=
    .trans (congrArg (expInProof_6 X.Ω) (by
      ext <;> simp [explicitBounds_4, explicitBounds_6,
        explicitBounds_9])) (minpolyIdentity.polynomialMvPolynomial (explicitBounds_9 r))
  have root (j : ℕ) : expInProof_3 (1 / (j : ℂ) ^ 2) = e (ε (1 / j ^ 2)) :=
    ((minpolyIdentity.ex _).trans (by simp)).symm
  rw [Pi.smul_apply, smul_eq_mul]
  rcases X.evalIdentityIdentity_14 (mul_ne_zero M₀ m₀) (d.mul_right m) a (x := x)
    (by rw [mul_smul, map_nsmul, hx, nsmul_zero]) with v | ⟨j, r, v⟩
  · rw [v, mul_zero]
    exact isAlgebraic_zero
  rw [polynomialMvPolynomial] at n₀
  rw [v, polynomialMvPolynomial M, polynomialMvPolynomial (M * m), root, mul_left_comm, inv_mul_eq_div,
    mul_div_mul_left _ _ (left_ne_zero_of_mul n₀),
    ← map_div₀, ← map_zpow₀, ← map_mul]
  exact alg _

end ExplicitAbelianVarieties

end
