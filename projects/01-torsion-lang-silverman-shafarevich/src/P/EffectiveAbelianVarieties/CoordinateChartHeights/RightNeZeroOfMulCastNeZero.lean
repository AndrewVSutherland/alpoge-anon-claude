import P.EffectiveAbelianVarieties.CoordinateChartHeights.NumberFieldRingHomCondition
import P.EffectiveAbelianVarieties.CoordinateChartHeights.ValuationCondition2
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.RangeGtIcc

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory ThetaCharacteristics.K CategoryTheory AlgebraicGeometry Matrix

variable {K : snocLast} {A A' : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g k : ℕ} {ι : Type}

private theorem MatrixLinearIndependentCondition.continuousDense (c : MatrixLinearIndependentCondition A.X ι) {σ U} {t : Fin g → _} {u : _ →+ Pt A σ}
    (x : OpensSurjSurjectiveData (U := U) t u) {y : (Fin g → ℂ) → ι → ℂ} (hy : Continuous y) (y₀ : ∀ z, y z ≠ 0) {D} (hD : Dense D)
    (h : ∀ z ∈ D, c.AevalIdentityCondition (u z).xIdentity_2 (y z)) (z : Fin g → ℂ) : c.AevalIdentityCondition (u z).xIdentity_2 (y z) := by
  let c' : ChartsAndUniformization.OverSpecOpensData A.X ι :=
    { U := c.domain, t := c.ratio, existsDifferentiableOnMetric := c.affine, cover := c.cover, one := c.matrixIdentityEqOne, inf := c.inf_eq,
      mul := c.ratio_mul, gen := c.generate }
  obtain ⟨-, j, hj, -⟩ := c'.existsRelativeInequalityAt (u z).xIdentity_2
  have key (i) : y z i = y z j * ev (u z).xIdentity_2 (c.domain j) (c.ratio j i) := by
    obtain ⟨o, d⟩ := x.differentiableAtGtTop (c.domain j) (c.ratio j i)
    refine Set.EqOn.of_subset_closure (f := fun w => y w i)
      (g := fun w => y w j * ev (u w).xIdentity_2 (c.domain j) (c.ratio j i)) (fun w hw => ?_) (by fun_prop)
      (((continuous_apply j).comp hy).continuousOn.mul d.continuousOn) Set.inter_subset_left
      (hD.open_subset_closure_inter o) hj
    obtain ⟨k₁, k₂⟩ := ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.chartImpl c' (h w hw.2) j
    exact k₂ (k₁.1 hw.1) i
  exact ⟨j, hj, Ne.isUnit fun n => y₀ z (funext fun i => by rw [key, n, zero_mul, Pi.zero_apply]), key⟩

private theorem AlgebraicNumbersChartOpensComplex.periodGt (F : AlgebraicNumbersChartOpensComplex A e g) :
    DenseRange fun q : ComplexCarrier g → ℚ => F.period *ᵥ fun i => (q i : ℂ) :=
  F.periodComplex.2.2.denseRange.comp (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)) (by fun_prop)

variable [NumberField K]

open private AlgebraicNumbersChartOpensComplex.coeffEqMvPolynomial BijectiveCondition.cEqOne AlgebraicNumbersChartOpensComplex.isOfFinAddOrderGt
  from P.EffectiveAbelianVarieties.RiemannForms.OriginPoints in
private theorem AlgebraicNumbersChartOpensComplex.exists_iso (F : AlgebraicNumbersChartOpensComplex A e g) (F' : AlgebraicNumbersChartOpensComplex A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : DualCondition K) (P : MatrixMvPolynomialMatrixZeroLocus A) (P' : MatrixMvPolynomialMatrixZeroLocus A') z w, IsOfFinAddOrder P → Pt.map A e rfl P = F.exp z →
      Pt.map A' e rfl P' = F'.exp (T z) → Pt.map A e rfl (s • P) = F.exp w → Pt.map A' e rfl (s • P') = F'.exp (T w)) :
    ∃ f : A.X ≅ A'.X, ∀ q : ComplexCarrier g → ℚ, (F.exp (F.period *ᵥ fun i => (q i : ℂ))).xIdentity_2 ≫ f.hom.left =
      (F'.exp (T (F.period *ᵥ fun i => (q i : ℂ)))).xIdentity_2 := by
  obtain ⟨a, ha⟩ := AlgebraicNumbersChartOpensComplex.coeffEqMvPolynomial F F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := AlgebraicNumbersChartOpensComplex.coeffEqMvPolynomial F' F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (BijectiveCondition.cEqOne F.periodComplex ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc, ← LinearMap.toMatrix'_comp]
    simp
  have linear := (iffMatrix F.periodComplex F'.periodComplex).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.existsTorsionCondition F' linear
  have value : ∀ q, Pt.map A' e rfl (φ (F.torsion q)) = F'.exp (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) := (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (Pt.map A' e rfl : MatrixMvPolynomialMatrixZeroLocus A' →+ _) := AllData.injectiveInProof_3 (ThetaConstants.repEqZero.comapIffValuation A') e rfl
  obtain ⟨f, ψ, hf, hψ⟩ := (linearUnit K A A' e g F F' a linear).2 unit fun s =>
    (AlgebraicNumbersChartOpensComplex.torsionIdentity hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
      have hs := (F.complexCarrier s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (AlgebraicNumbersChartOpensComplex.isOfFinAddOrderGt F N m) (F.map_torsion _) (value _)
        (hs ▸ F.map_torsion _)
  refine ⟨f, fun q => ?_⟩
  rw [← value, ← F.map_torsion, hφ, ← hψ]
  exact (Category.assoc _ _ _).trans
    (congrArg (specMapImpl e ≫ ·) (congrArg CommaMorphism.left (hf (F.torsion q))).symm)

open private MatrixLinearIndependentCondition.comapSubmodule MatrixLinearIndependentCondition.comapSubmoduleIff_5 from P.EffectiveAbelianVarieties.RiemannForms.OriginPoints in
private theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.mvPolynomialNeEqn [Fintype ι] {F : AlgebraicNumbersChartOpensComplex A e g} {X : UniformlyEncardCondition g k _ _}
    (cover : F.ChartMvPolynomialChartAtSourceData X) {ψ : ι → V (Fin g) → ℂ} (s : X.IsThetaGenEvalIdentityActionData ψ)
    (isAlgebraicAdjoin : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ c : MatrixLinearIndependentCondition A.X ι, ∀ a, c.AevalIdentityCondition (X.map a).xIdentity_2 fun i => ψ i (16 • a) := by
  obtain ⟨f, Λ, h⟩ := s.existsIsThetaCastSmulEqNsmul
  have tor := h.tor (e := e) isAlgebraicAdjoin
  obtain ⟨B, c, u, hu⟩ := tor.rangeIdentity_10 K fun σ hσ =>
    h.existsToRingHomPre s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((algebraMapAlgebraicNumbers K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.parameterExp.1, F'.parameterExp.2, F'.parameterExp.3, F'.parameterExp.4⟩
  obtain ⟨N, N₀, hN⟩ := cover.1
  obtain ⟨P, hP⟩ := X.pNeEval.algebraMapEqAeval
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have val (z) : F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (L.symm z) := (hT _).trans (congrArg u (by simp))
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (mapsToIdentity X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (val _).trans (congrArg u (L.symm_apply_apply _))⟩
  obtain ⟨φ, hφ⟩ := F.exists_iso F' (L.symm.trans T.symm.toLinearEquiv) (fun z => by
    obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _) fun γ Q Q' z w fin hQ hQ' hw => by
      obtain ⟨a, ha, ha'⟩ := rep z
      obtain ⟨b, hb, hb'⟩ := rep w
      obtain ⟨σ, hσ⟩ := ComplexTori.T.existsHeightOneSpectrumAsIdeal e γ.1
      obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
      rw [hb']
      refine (hu.overSpec (g := γ) hσ (hQ'.trans ha') _).2 (h.symIdentity_5 s
        (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
        (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) ?_)
      rw [← ha, ← hb, ← hQ, ← hw]
      exact cover.actionIdentity_2 hσ Q
  let c' : MatrixLinearIndependentCondition B.X ι := ⟨c.U, c.t, c.existsDifferentiableOnMetric, c.cover, c.one, c.inf, c.mul, c.gen⟩
  have all := (MatrixLinearIndependentCondition.comapSubmodule c' φ).continuousDense F.parameterExp (y := fun z => f (L.symm z))
    (h.embeds.differentiable.continuous.comp L.symm.toLinearMap.continuous_of_finiteDimensional)
    (fun z => h.embeds.ne_zero _) F.periodGt (by
      rintro _ ⟨q, rfl⟩
      rw [MatrixLinearIndependentCondition.comapSubmoduleIff_5, hφ, val]
      exact hu.co _)
  refine ⟨MatrixLinearIndependentCondition.comapSubmodule c' φ, fun a => ?_⟩
  obtain ⟨d, d₀, hd⟩ := h.value a
  have := all (L (mapsToIdentity X.Ω a))
  rw [L.symm_apply_apply, hd, MatrixLinearIndependentCondition.comapSubmoduleIff_5] at this
  rw [hN, MatrixLinearIndependentCondition.comapSubmoduleIff_5]
  exact (ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.smul c this).2 ⟨(Units.mk0 d d₀)⁻¹, (inv_smul_smul₀ d₀ _).symm⟩

theorem rightNeZeroOfMulCastNeZero : NumberFieldAlgebraicNumbersCondition_16 := by
  rintro K _ A e g F χ E k _ hχ hE k₀ inv N₀ ⟨n, rfl⟩
  have n₀ : n ≠ 0 := right_ne_zero_of_mul N₀
  have r₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨X, ⟨L, L₀, hL⟩, act⟩ := F.spaceNeZero hχ hE k₀ inv
  obtain ⟨Y, mvPowerSeriesPderiv, hact, hY⟩ := X.algebraMapDistinct_5 n₀
  have cover : F.ChartMvPolynomialChartAtSourceData Y := ⟨⟨((n : ℝ)⁻¹ : ℝ) • L, by rw [det_smul_of_tower]; simp [L₀, n₀], fun a => by
    rw [hY, hL, mvPowerSeriesPderiv, smulFstSmulSndEq, mulVec_smul, smul_mulVec]
    rfl⟩, hact ▸ act⟩
  have M₀ : 16 * (k * n) * (k * n) ≠ 0 := by positivity
  obtain ⟨B, κ, ω, infinitePlaceInProof, split, low⟩ := cover.rangeGtIcc M₀ (dvd_mul_right _ _)
  obtain ⟨m, -, ψ, s, hψ⟩ := UniformlyEncardCondition.existsOrbitLin M₀ dvd_rfl split infinitePlaceInProof (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨c, hc⟩ := cover.mvPolynomialNeEqn s fun i => (hψ i).isAlgebraicAdjoin
  obtain ⟨ker, exp⟩ := X.addSubgroupEqZero (u := fun z => F.exp (L *ᵥ z)) hL
  have up (x : V (Fin g)) : Y.map (n • x) = F.exp (L *ᵥ mapsToIdentity X.Ω x) := by
    rw [hY, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ r₀, hL]
  have level (x : V (Fin g)) : 16 • n • x = ((16 * n : ℕ) : ℝ) • x := by rw [Nat.cast_smul_eq_nsmul, mul_smul]
  refine ⟨m, ⟨⟨F.chartImpl, F.parameter, F.exp, X.Ω, L, c, fun l x => ψ l (((16 * n : ℕ) : ℝ) • x), F.dim_eq, F.parameterExp,
    X.pNeEval, L₀, k₀, ker, exp, fun l => ?_, fun l x hx => funext fun y => ?_, fun b => ?_, fun x => ?_⟩⟩⟩
  · obtain ⟨f, hf, val⟩ := (s.isTheta l).1
    refine ⟨fun z => f (((16 * n : ℕ) : ℂ) • z), by fun_prop, fun x => ?_⟩
    simp only [val, mvPowerSeriesPderiv, Prod.smul_fst, symEq_2, smulFstSmulSndEq, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_natCast]
    congr 2
    push_cast
    ring
  · have := congrFun ((s.isTheta l).2 _ ((up x).trans hx)) (((16 * n : ℕ) : ℝ) • y)
    rw [← this, level, algebraicIndependentEqZero, algebraicIndependentEqZero, smul_add, symIdentity_21, symIdentity_20]
    congr 2
    push_cast
    ring
  · obtain ⟨v, hvImpl⟩ := s.isOfFinOrderEqIntermediateField_2 (t := mvPolynomialEqAeval b) fun y hy => by
      obtain ⟨l, hl⟩ := X.integral _ ((hY y).symm.trans hy)
      rw [(inv_smul_eq_iff₀ r₀).1 hl, SpanBoundArithmeticActionCondition.wittVectorIdentity, smul_smul, symIdentity_21, symIdentity_20, symEqSub_2]
      generalize (SpanBoundArithmeticActionCondition.up b).1 ⬝ᵥ l.2 - (SpanBoundArithmeticActionCondition.up b).2 ⬝ᵥ l.1 = z
      exact ⟨z, by push_cast; field_simp⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨v, funext fun x => ?_⟩
    rw [valuationIdentityEqIntermediate X.pNeEval, ← mvPowerSeriesPderiv, hvImpl, Finset.sum_apply]
    rfl
  · have := hc (n • x)
    rwa [up, level] at this

end ExplicitAbelianVarieties
