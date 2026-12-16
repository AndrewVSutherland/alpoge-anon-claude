import P.EffectiveAbelianVarieties.ThetaValueIntegrality.ExistsNumberFieldFinrank
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.IsAdmissible

namespace ExplicitAbelianVarieties

open BotLtDvdMulTheory AlgebraicNumberSetting AllData ThetaCharacteristics.K Matrix Module NumberField Height

theorem vMemSubmodule (e : AlgebraicNumbers →+* ℂ) {ι : Type} {v : ι → AlgebraicNumbers} {S : Set (ι → AlgebraicNumbers)}
    (h : e ∘ v ∈ Submodule.span ℂ ((e ∘ ·) '' S)) : v ∈ Submodule.span AlgebraicNumbers S := by
  let _ := e.toAlgebra
  obtain ⟨π, hπ⟩ := (Algebra.linearMap AlgebraicNumbers ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 e.injective)
  have key (c : ℂ) (y : ι → AlgebraicNumbers) : π ∘ (c • e ∘ y) = π c • y := funext fun i =>
    (congrArg π (mul_comm _ _)).trans ((π.map_smul (y i) c).trans (mul_comm _ _))
  have all : ∀ c : ℂ, π ∘ (c • e ∘ v) ∈ Submodule.span AlgebraicNumbers S := by
    generalize e ∘ v = u at h
    induction h using Submodule.span_induction with
    | mem _ h => exact fun c => h.elim fun y q => q.2 ▸ key c y ▸ Submodule.smul_mem _ _ (Submodule.subset_span q.1)
    | zero => exact fun c => by convert Submodule.zero_mem _; ext; simp
    | add _ _ _ _ a b => exact fun c => by convert add_mem (a c) (b c); ext; simp [mul_add]
    | smul d u _ a => exact fun c => smul_smul c d u ▸ a _
  have := all (e 1)
  rwa [key, show π (e 1) = 1 from LinearMap.congr_fun hπ 1, one_smul] at this

open Polynomial in
theorem encEqA {K : Type} [Field K] [NumberField K] (i : K →+* AlgebraicNumbers) {B H : ℕ} (x : K)
    (hK : finrank ℚ K ≤ B)
    (low : logHeight₁ x ≤ (B * B : ℕ)) (hH : 3 ^ (B * B) = H) : ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ H ∧
      (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ aeval (i x) P = 0 := by
  have hd : finrank ℚ K ≤ H := hH ▸ hK.trans ((Nat.le_mul_self B).trans (Nat.lt_pow_self (by decide)).le)
  have hx : mulHeight₁ x ≤ H := by
    rw [mulHeight₁_eq_mulHeight, ← hH]
    exact mulHeightLePow (logHeight₁_eq_logHeight x ▸ low)
  obtain ⟨d, d₀, memPowIdealOfVarsIff, int⟩ := exists_nat_le_mulHeight₁ x
  have H₁ : (1 : ℝ) ≤ H := (one_le_mulHeight₁ x).trans hx
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg : (minpoly ℤ (d * x)).natDegree ≤ H := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← eq]
    exact (minpoly.natDegree_le _).trans hd
  refine ⟨(minpoly ℤ (d * x)).comp (C (d : ℤ) * X), fun z => ?_, natDegree_comp_le.trans ((Nat.mul_le_mul deg
    ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans_eq (mul_one _)), fun j => ?_, ?_⟩
  · have := congrArg (coeff · (minpoly ℤ (d * x)).natDegree) z
    simp only [comp_C_mul_X_coeff, (minpoly.monic int).coeff_natDegree] at this
    simp [d₀] at this
  · rw [comp_C_mul_X_coeff]
    rcases lt_or_ge H j with hj | hj
    · simp [coeff_eq_zero_of_natDegree_lt (deg.trans_lt hj)]
    have b := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (B := H * H) (x := d * x) (fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (memPowIdealOfVarsIff.trans hx) ((normLeMulHeight_2 φ x).trans hx) (norm_nonneg _) H.cast_nonneg) j
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (memPowIdealOfVarsIff.trans hx) _).trans (pow_le_pow_right₀ H₁ hj)) (by positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have := aeval_algHom_apply i.toIntAlgHom (d * x) (minpoly ℤ (d * x))
    rw [minpoly.aeval, map_zero, map_mul, map_natCast, aeval_def] at this
    rw [aeval_comp, map_mul, aeval_C, aeval_X, map_natCast, aeval_def]
    exact (congrArg (eval₂ · _ _) (RingHom.ext_int _ _)).trans this

theorem WittVectorMvPolynomialCondition.gEqZero_3 {g N M r : ℕ} {Ω} {F : V (Fin g) → ℂ} (hF : WittVectorMvPolynomialCondition N Ω r F) (h : subringMvPolynomial Ω)
    (hN : Even N) (M₀ : M ≠ 0) (hM : N * r ∣ M) (z : ∀ l : toLexInProof (Fin g) (N * M), F (nNeValuation M (SpanBoundArithmeticActionCondition.up l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.evalNeZero_3 h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  obtain ⟨a, ha⟩ := SpanBoundArithmeticActionCondition.polynomialIdentity (m := N * M) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show SpanBoundArithmeticActionCondition.up (0 : toLexInProof (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have p := congrFun (hF.period q) (nNeValuation M (SpanBoundArithmeticActionCondition.up a))
  rw [z, algebraicIndependentEqZero, show nNeValuation M (SpanBoundArithmeticActionCondition.up a) + _ = nNeValuation M l by
    rw [hq, nNeValuation, nNeValuation, SpanBoundArithmeticActionCondition.addIdentity_8, SpanBoundArithmeticActionCondition.symEq, smul_add, smul_smul]
    congr 2
    push_cast
    field_simp] at p
  exact mul_ne_zero (Complex.exp_ne_zero _) hl p

variable {K : snocLast} {A : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g k : ℕ} {F : AlgebraicNumbersChartOpensComplex A e g}
  {X : UniformlyEncardCondition g k (GaloisIsCommMonObjOfIsProperOfTheory.Pt A (e.comp (algebraMap K AlgebraicNumbers))) (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K))}

theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.expKer (c : F.ChartMvPolynomialChartAtSourceData X) : ValuationSubringRegularOnCondition F.exp.ker X.Ω k := by
  obtain ⟨N, hN, map⟩ := c.1
  have powEqU (m : ComplexCarrier g → ℤ) :
      mapsToIdentity X.Ω (weierstrassPIdentity (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, ThetaCharacteristics.K.mapsToIdentity]
    rfl
  refine ⟨X.pNeEval, N, hN, fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.pNeEval.algebraMapEqAeval
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, AddMonoidHom.mem_ker, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (powEqU (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (F.exp.map_nsmul _ _).trans ((congrArg (fun v => k • F.exp (N *ᵥ v)) (powEqU m)).symm.trans ?_)
    beta_reduce
    rw [← map, ← map_nsmul, X.exponent]

theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.actionIdentity_2 (c : F.ChartMvPolynomialChartAtSourceData X) {σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)} {γ : GaloisIsCommMonObjOfIsProperOfTheory.DualCondition K}
    (h : ∀ z, σ.1 (e z) = e (γ.1 z)) (P : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus A) :
    X.action σ (GaloisIsCommMonObjOfIsProperOfTheory.Pt.map A e rfl P) = GaloisIsCommMonObjOfIsProperOfTheory.Pt.map A e rfl (γ • P) := by
  refine GaloisIsCommMonObjOfIsProperOfTheory.Pt.ext ((c.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp (GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl e) P.xIdentity_2) =
    CategoryTheory.CategoryStruct.comp (GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl e)
      (CategoryTheory.CategoryStruct.comp (GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (γ.1 : AlgebraicNumbers →+* AlgebraicNumbers)) P.xIdentity_2)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ.1 : AlgebraicNumbers →+* AlgebraicNumbers) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext fun z => (h z).symm]

theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.isLocalRingIdentity (c : F.ChartMvPolynomialChartAtSourceData X) {ψ} (h : ∀ σ, X.ComplexCondition_3 σ ψ ψ) {x} (hx : X.map x = 0) {z : AlgebraicNumbers}
    (hz : e z = ψ (4 • x)) (s : GaloisIsCommMonObjOfIsProperOfTheory.DualCondition K) (fix : ∀ P : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus A, 4 ^ 2 • P = 0 → s • P = P) : s.1 z = z := by
  obtain ⟨σ, hγ⟩ := ComplexTori.T.existsHeightOneSpectrumAsIdeal e s.1
  have o : 4 ^ 2 • (16 : ℝ)⁻¹ • x = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  obtain ⟨P, hP, q⟩ := F.distBound_37 (N := 4 ^ 2) (by decide) (y := X.map ((16 : ℝ)⁻¹ • x)) (by rw [← map_nsmul, o, hx])
  let τ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hγ, s.2 x m]⟩
  have := h τ 4 ((16 : ℝ)⁻¹ • x) ((16 : ℝ)⁻¹ • x) (by decide) (by rw [o, hx]) (by
    rw [← q]
    exact (c.actionIdentity_2 (σ := τ) (γ := s) hγ P).trans (congrArg _ (fix P hP)))
  rw [show 16 * 4 = 4 * 4 ^ 2 by norm_num, mul_smul 4 (4 ^ 2), o, ← hz] at this
  exact e.injective ((hγ z).symm.trans this)

theorem algebraMapAlgebraicNumbers_2 [NumberField K] {n : ℕ} (hn : 2 ≤ n) (hK : ∀ z ∈ K, PrimeAlgebraicNumbersCondition_2 n z)
    (good : ∀ (w : GaloisIsCommMonObjOfIsProperOfTheory.MatrixSubmoduleArithmeticAction K) (E : GaloisIsCommMonObjOfIsProperOfTheory.RankMatrixCondition w), n < E.p → GaloisIsCommMonObjOfIsProperOfTheory.MvPolynomialSubtypeCondition A w) {z : AlgebraicNumbers}
    (h : ∀ s : GaloisIsCommMonObjOfIsProperOfTheory.DualCondition K, (∀ P : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus A, 4 ^ 2 • P = 0 → s • P = P) → s.1 z = z) : PrimeAlgebraicNumbersCondition_2 n z := by
  intro p _ ι γ lt fr
  let E : RankMatrixCondition (PadicAlgClNormedFieldTheory.isPrimeIffEval (ι.comp (algebraMap K AlgebraicNumbers))) := ⟨p, ι, fun _ => Iff.rfl⟩
  let s : GaloisIsCommMonObjOfIsProperOfTheory.DualCondition K := ⟨γ, fun z m => hK z m p ι γ lt fr⟩
  have nd : ¬ Dv (PadicAlgClNormedFieldTheory.isPrimeIffEval (ι.comp (algebraMap K AlgebraicNumbers))) (4 ^ 2 : ℕ) := fun d => by
    have : p ∣ 4 ^ 2 := Int.natCast_dvd_natCast.1 ((E.valuationIff_4 _).1 d)
    exact (hn.trans_lt lt).not_ge (Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow (n := 4) this))
  exact h s fun P => good _ ⟨p, ι, E.above⟩ lt s ⟨⟨p, ι, E.above⟩, fr⟩ _ P nd

open private MatrixLinearIndependentCondition.comapSubmodule MatrixLinearIndependentCondition.comapSubmoduleIff_5 from P.EffectiveAbelianVarieties.RiemannForms.OriginPoints in
open CategoryTheory in
theorem SpacePtsConditionCondition.DenMinpolyCondition.originPoints {m : ℕ} {C : SpacePtsConditionCondition g k m} {A' : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K} (h : C.DenMinpolyCondition A')
    (i : IsomorphicImpl A A') : C.DenMinpolyCondition A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨c, origin, points⟩ := h
  have mor : ∀ P : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus A, (φ P).xIdentity_2 = P.xIdentity_2 ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨MatrixLinearIndependentCondition.comapSubmodule c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [MatrixLinearIndependentCondition.comapSubmoduleIff_5 c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (MatrixLinearIndependentCondition.comapSubmoduleIff_5 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (MatrixLinearIndependentCondition.comapSubmoduleIff_5 c f _ y).2 ?_⟩
    have : P.xIdentity_2 = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end ExplicitAbelianVarieties
