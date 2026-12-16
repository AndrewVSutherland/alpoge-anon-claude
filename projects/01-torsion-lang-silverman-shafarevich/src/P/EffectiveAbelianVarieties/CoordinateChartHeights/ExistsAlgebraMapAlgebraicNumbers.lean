import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.AddSubgroup
import P.EffectiveAbelianVarieties.CoordinateChartHeights.DenseEven
import P.EffectiveAbelianVarieties.RationalPeriodLattices.ExistsLinearMap
import P.EffectiveAbelianVarieties.TraceHeightBounds.NatAbsComputableCondition
import P.EffectiveAbelianVarieties.CoordinateChartHeights.QMemRange
import P.EffectiveAbelianVarieties.RiemannForms.ExistsDim

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory ThetaCharacteristics.K MvPolynomial CategoryTheory AlgebraicGeometry Matrix NumberField

open private BijectiveCondition.existsIsUnitDet from P.EffectiveAbelianVarieties.RiemannForms.ExistsDim in
theorem AlgebraicNumbersChartOpensComplex.dualNumberEqAeval {K : snocLast} [NumberField K] {A : OverSpecGrpGaloisData K} {e g} (F : AlgebraicNumbersChartOpensComplex A e g) {χ}
    (hχ : AlgebraicNumbersCondition_2 χ) : ∃ E k, k ≠ 0 ∧ MatrixAlternatingPosDefComplexData F.complex E k ∧ ∀ s, ComplexCondition (F.law s) (χ s) E E := by
  obtain rfl := F.dim_eq
  have x : AllData.OpensSurjSurjectiveData (X := ThetaConstants.repEqZero.comapIffValuation A) F.parameter F.exp := ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩
  obtain ⟨H, pos, int⟩ := ComplexTori.T.degreeLeGenus x (AllData.allData _ _ _ _ _ _ x)
  have mem (a) : F.exp (F.period.col a) = 0 := (F.kernel _).2 ⟨Pi.single a 1, (mulVec_single_one _ a).symm.trans
    (congrArg _ (funext fun i => by simp [Pi.single_apply]))⟩
  obtain ⟨E, hE⟩ := BijectiveCondition.existsIsUnitDet F.periodComplex pos fun a b => int _ (mem a) _ (mem b)
  exact (mulIdentityPeriodComplex K A e _ F χ hχ E 0 hE).dualNumberEqAeval

theorem factorialDvdMulRight : FactorialConditionNumberField := by
  refine ⟨fun g hg => ⟨16 * factorialInProof g, hg, by omega, dvd_mul_right _ _⟩, fun K _ A e => ?_⟩
  obtain ⟨⟨χ, hχ⟩, h⟩ := algebraMapAlgebraicNumbers K
  obtain ⟨F⟩ := (h A e).1
  obtain ⟨D, k, k₀, hD, inv⟩ := F.dualNumberEqAeval hχ
  exact ⟨k, fun N => rightNeZeroOfMulCastNeZero K A e _ F χ D k N hχ hD k₀ inv⟩

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {σ : K →+* ℂ} {e : AlgebraicNumbers →+* ℂ} {g k N m : ℕ}

private theorem hIdentity {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {i : K →+* R} {i' : K →+* R'}
    {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''} (w : ψ'.comp ψ = χ) (h : ψ.comp i = i')
    (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'') (P : Pt A i) :
    Pt.map A ψ' h' (Pt.map A ψ h P) = Pt.map A χ h'' P := ThetaConstants.subgroupRingAut.hIdentity_2 (A := ThetaConstants.repEqZero.comapIffValuation A) w h h' h'' P

private theorem homogeneousEqP (P : Pt A σ) : Pt.map A (RingHom.id ℂ) σ.id_comp P = P := Pt.ext (by
  change specMapImpl (RingHom.id ℂ) ≫ P.xIdentity_2 = _
  simp [specMapImpl])

private theorem ChartOpensParameterLinearData.evalIff_16 (X : ChartOpensParameterLinearData A σ g k N m) {τ : ℂ →+* ℂ} {h : τ.comp σ = σ} {x x'}
    (move : Pt.map A τ h (X.valuationIdentity_6 x) = X.valuationIdentity_6 x') {Q : MvPolynomial (Fin m) ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    eval (X.form · x') (map τ Q) = 0 ↔ eval (X.form · x) Q = 0 := by
  obtain ⟨κ, infinitePlaceInProof, q⟩ := (X.valuationIdentityIffForm τ h (P := X.valuationIdentity_6 x) (X.valueIdentity x) x').1 move
  rw [q, mvPolynomialIdentity_5 (hQ.map τ), mul_eq_zero_iff_left (pow_ne_zero n infinitePlaceInProof), ← map_eval, map_eq_zero]

open private topBound_10 from P.EffectiveAbelianVarieties.CoordinateChartHeights.Default in
private theorem ChartOpensParameterLinearData.ringHomCompId [NumberField K] (X : ChartOpensParameterLinearData A (e.comp (algebraMap K AlgebraicNumbers)) g k N m)
    (N₀ : N ≠ 0) (hN : Even N) {P : Pt A (RingHom.id K)} (off : InjectiveConditionDimCondition_2 P) : OpensXIdentityCondition P := by
  intro O valuationSubringRatFunc_4
  obtain ⟨a, ha⟩ := X.surjectiveValuationIdentity (Pt.map A _ (RingHom.comp_id _) P)
  let c := X.valuationConditionIff
  refine (topBound_10 ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ (u := fun x => (X.valuationIdentity_6 x).hom)
    X.surjectiveValuationIdentity X.valueIdentity (z := (· • a)) (fun Q n hQ zero w => by_contra fun ne => ?_) valuationSubringRatFunc_4).imp fun j hj => ?_
  swap
  · rw [map_nsmul, ha, ← map_nsmul] at hj
    exact fun x _ => Subsingleton.elim (specMapImpl (e.comp (algebraMap K AlgebraicNumbers)) default) x ▸
      hj (Set.mem_univ (default : Spec (.of ℂ)))
  have n₀ : n ≠ 0 := by
    rintro rfl
    have e (x) : eval x Q = eval 0 Q := by simpa using (mvPolynomialIdentity_5 hQ 0 x).symm
    exact ne ((e _).trans ((e _).symm.trans (zero 0)))
  let S := (fun Q x => eval (X.form · x) Q) '' {Q | Q.IsHomogeneous n ∧ ∀ j : ℕ, eval (X.form · (j • a)) Q = 0}
  have fix (τ : ℂ →+* ℂ) (h) : Pt.map A τ h (X.valuationIdentity_6 a) = X.valuationIdentity_6 a := by
    rw [ha]
    exact hIdentity h _ _ _ P
  have key {τ : ℂ →+* ℂ} {h x x'} (move : Pt.map A τ h (X.valuationIdentity_6 x) = X.valuationIdentity_6 x') (z : ∀ F ∈ S, F x' = 0) :
      ∀ F ∈ S, F x = 0 := by
    rintro _ ⟨G, ⟨hG, G₀⟩, rfl⟩
    exact (X.evalIff_16 move hG).1 (z _ ⟨_, ⟨hG.map τ, fun j => (X.evalIff_16 (h := h)
      (by rw [map_nsmul, map_nsmul, fix]) hG).2 (G₀ j)⟩, rfl⟩)
  have k₀ := X.ne_zero
  have hZImpl (x) : X.valuationIdentity_6 x ∈ X.valuationIdentity_6 '' {x | ∀ F ∈ S, F x = 0} ↔ ∀ F ∈ S, F x = 0 :=
    ⟨fun ⟨_, z, q⟩ => key ((homogeneousEqP _).trans q.symm) z, fun z => ⟨x, z, rfl⟩⟩
  obtain ⟨p, δ, hp, p₁, δ₀, mvPolynomialDistinct, ⟨x, hx⟩, intermediateFieldAlgebraicNumbers⟩ := existsLinearMap_2 X.pNeEval (even_two_mul k)
    (by positivity) (S := S) (q := n * N ^ 2) (by
      rintro _ ⟨G, hG, rfl⟩
      exact WittVectorMvPolynomialCondition.mvPolynomialEqSum_3 X.formInProof hG.1) (by positivity) ⟨_, ⟨Q, ⟨hQ, zero⟩, rfl⟩, Function.ne_iff.2 ⟨w, ne⟩⟩
    (a := a) (by
      rintro _ ⟨G, hG, rfl⟩
      exact hG.2) X.surjectiveValuationIdentity (fun l => by
      rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul, map_nsmul, X.valuationIdentityEqZero_13, smul_zero]) hZImpl
  obtain ⟨B, φ, sub, lt, mem⟩ := X.qMemRange N₀ hN hp p₁ δ₀ mvPolynomialDistinct fun τ h => by
    have h' : (τ.symm : ℂ →+* ℂ).comp _ = _ := RingHom.ext fun z => τ.symm_apply_eq.2 (RingHom.congr_fun h z).symm
    have left (y) := (hIdentity (A := A) τ.symm_comp h h' _ y).trans (homogeneousEqP y)
    refine intermediateFieldAlgebraicNumbers ((Pt.map A _ h).toAddEquiv (Pt.map A _ h') (AddMonoidHom.ext left) (AddMonoidHom.ext fun y =>
      (hIdentity τ.comp_symm h' h _ y).trans (homogeneousEqP y))) (fix _ h) fun y => ?_
    obtain ⟨y, rfl⟩ := X.surjectiveValuationIdentity y
    obtain ⟨y', q⟩ := X.surjectiveValuationIdentity (Pt.map A _ h (X.valuationIdentity_6 y))
    rw [AddMonoidHom.toAddEquiv_apply, ← q, hZImpl, hZImpl]
    exact ⟨key q.symm, key ((congrArg (Pt.map A _ h') q).trans (left _))⟩
  exact off B φ δ sub (lt.trans_eq X.dim_eq.symm) δ₀ (mem _ x (by rw [hIdentity rfl _ _ (RingHom.comp_id _), map_nsmul, ← ha, hx]))

theorem algebraicClosureIsAlgebraic_2 : NumberFieldRingHomCondition_4 := by
  intro K _ A P
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ)
  refine ⟨fun off => ?_, fun simple infinite B φ n sub lt n₀ ⟨Q, hQ⟩ => ?_⟩
  · obtain ⟨k, h⟩ := factorialDvdMulRight.2 K A e
    obtain ⟨m, ⟨X⟩⟩ := h 16 (by decide) dvd_rfl
    exact X.ringHomCompId (by decide) (by decide) off
  obtain ⟨U, t, u, hu⟩ := hasFDerivAtIdentity_2 B (e.comp (algebraMap K AlgebraicNumbers))
  have : IsEmpty (Fin (dim B)) := simple B φ sub lt ▸ inferInstance
  obtain rfl : Q = 0 := AllData.injectiveInProof_3 (ThetaConstants.repEqZero.comapIffValuation B) e rfl (hu.surj.subsingleton.elim _ _)
  exact infinite (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n₀.bot_lt, AllData.injectiveInProof_3 (ThetaConstants.repEqZero.comapIffValuation A)
    (algebraMap K AlgebraicNumbers) rfl (hQ.symm.trans ((map_zero φ).trans (map_zero _).symm))⟩)

open AckCondition in
theorem existsAlgebraMapAlgebraicNumbers_2 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C) {b n : ℕ} [NumberField K]
    (deg : Module.finrank ℚ K ≤ min b n) (metricStrictBound : (discr K).natAbs ≤ n) (good : DimCondition_2 b n A) (i : AlgebraicNumbers →+* ℂ)
    (N₀ : N ≠ 0) (hN : 16 ∣ N) : ∃ m, Nonempty (ChartOpensParameterLinearData A (i.comp (algebraMap K AlgebraicNumbers)) (dim A)
      (factorialInProof_12 b (towerConstFactorial b n (factorialRange e C b))).factorial N m) := by
  obtain ⟨⟨χ, hχ⟩, frames⟩ := algebraMapAlgebraicNumbers K
  obtain ⟨F⟩ := (frames A i).1
  obtain ⟨E, hE, inv⟩ := (addSubgroupInProof_18 e C h b n _ le_rfl).singleEqMul_2 K A i _ F (le_min_iff.1 deg).1 good.1
    ⟨(le_min_iff.1 deg).2, metricStrictBound⟩ good.2 χ hχ
  exact rightNeZeroOfMulCastNeZero K A i _ F χ E _ N hχ hE (Nat.factorial_ne_zero _) inv N₀ hN

end ExplicitAbelianVarieties
