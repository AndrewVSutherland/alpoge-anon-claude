import P.EffectiveAbelianVarieties.ThetaValueIntegrality.ComputableFactorial
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.OriginPoints

namespace ExplicitAbelianVarieties

open BotLtDvdMulTheory AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module ThetaConstants ThetaConstants.repEqZero NumberField Height

variable {g k M : ℕ}

section
variable {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : UniformlyEncardCondition g k C Γ)

theorem UniformlyEncardCondition.algebraMapDistinct_5 {n : ℕ} (n₀ : n ≠ 0) : ∃ Y : UniformlyEncardCondition g (k * n) C Γ, Y.Ω = X.Ω ∧ Y.action = X.action ∧
    ∀ a, Y.map a = X.map ((n : ℝ)⁻¹ • a) := by
  have r₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  have back (a : V (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ r₀]
  have down (a : V (Fin g)) (h : X.map ((n : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
    rw [← back a, map_nsmul, h, smul_zero]
  refine ⟨⟨X.Ω, X.map.comp (LinearMap.lsmul ℝ _ (n : ℝ)⁻¹).toAddMonoidHom, X.action, X.pNeEval,
    mul_ne_zero X.ne_zero n₀, fun y => ?_, fun a h => ?_, fun l => ?_, fun σ => ?_⟩, rfl, rfl, fun _ => rfl⟩
  · obtain ⟨a, rfl⟩ := X.surjective y
    exact ⟨(n : ℝ) • a, congrArg X.map (inv_smul_smul₀ r₀ a)⟩
  · obtain ⟨l, hl⟩ := X.integral _ h
    exact ⟨(n : ℤ) • l, by rw [SpanBoundArithmeticActionCondition.symEq, ← hl, Int.cast_natCast]; exact (smul_inv_smul₀ r₀ a).symm⟩
  · refine (congrArg X.map ?_).trans (X.exponent l)
    change (n : ℝ)⁻¹ • (k * n) • weierstrassPIdentity l = _
    rw [mul_smul, smul_comm, smul_comm _ n, back]
  · obtain ⟨F, differentiableAtGtTop, period, law⟩ := X.conjugate σ
    refine ⟨F, differentiableAtGtTop, fun l h => period l (down l h), fun m m₀ => ?_⟩
    obtain ⟨U, d, h⟩ := law m m₀
    refine ⟨U, d, fun a o => ⟨?_, (h a (down _ o)).2.1, fun b q => (h a (down _ o)).2.2 b (down _ q)⟩⟩
    exact (h ((n : ℝ)⁻¹ • a) ((congrArg X.map (smul_comm _ _ _)).trans o)).1.trans (congrArg X.map (U.map_smul _ _))

theorem UniformlyEncardCondition.addSubgroupEqZero {u : (Fin g → ℂ) → C} (map : ∀ a, X.map a = u (mapsToIdentity X.Ω a)) :
    (∀ z, u z = 0 → z ∈ addSubgroupInProof_3 X.Ω) ∧ ∀ z ∈ addSubgroupInProof_3 X.Ω, k • u z = 0 := by
  have powEqU (m : ComplexCarrier g → ℤ) :
      mapsToIdentity X.Ω (weierstrassPIdentity (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, ThetaCharacteristics.K.mapsToIdentity]
    rfl
  refine ⟨fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.pNeEval.algebraMapEqAeval
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (powEqU (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (congrArg (fun v => k • u v) (powEqU m)).symm.trans ?_
    rw [← map, ← map_nsmul, X.exponent]

private theorem UniformlyEncardCondition.evalIdentityIdentity_34 (M₀ : M ≠ 0) (d : 16 * k ∣ M) (κ : ℂ) :
    {z | ∃ b x, X.map (M • x) = 0 ∧ z = κ * X.evalIdentity_10 b x}.Finite := by
  have pos : 0 < 2 * M ^ 2 := by positivity
  have one : ex (1 / M ^ 2) ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [← zpow_natCast, ← mulEqPow_3, SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (t := 0) 1 (by push_cast; field_simp; ring), SpanBoundArithmeticActionCondition.oneIdentity]
  refine (((Polynomial.nthRoots (2 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.image2
    (fun u r => κ * (u * intermediateFieldInProof_3 M X.Ω r)) Set.finite_univ).insert 0).subset ?_
  rintro _ ⟨b, x, hx, rfl⟩
  rcases X.evalIdentityIdentity_14 M₀ d b hx with v | ⟨n, r, v⟩
  · exact .inl (by rw [v, mul_zero])
  refine .inr ⟨ex (1 / M ^ 2) ^ n, ?_, r, trivial, by rw [v]⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots pos, ← zpow_natCast, ← _root_.zpow_mul,
    mul_comm n, _root_.zpow_mul, zpow_natCast, one, _root_.one_zpow]

end

variable {K : snocLast} [NumberField K] {A : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {F : AlgebraicNumbersChartOpensComplex A e g}
  {X : UniformlyEncardCondition g k (GaloisIsCommMonObjOfIsProperOfTheory.Pt A (e.comp (algebraMap K AlgebraicNumbers))) (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K))}

omit [NumberField K] in
private theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.actionEqY_4 (c : F.ChartMvPolynomialChartAtSourceData X) {N : ℕ} (N₀ : N ≠ 0) : ∃ S : Finset AlgebraicNumbers,
    ∀ σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K), (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, N • y = 0 → X.action σ y = y := by
  obtain ⟨S, hS⟩ := E3.pIdentity_2 (s := {P | N • P = 0}) (E3.nsmulAddMonoidHomInProof ChartsAndUniformization.finInf (comapIffValuation A) N₀)
  refine ⟨S, fun σ h y hy => ?_⟩
  obtain ⟨P, hP, rfl⟩ := F.distBound_37 N₀ hy
  obtain ⟨γ, hγ⟩ := existsRingAutAlgebraicNumbers e σ.1
  let s : GaloisIsCommMonObjOfIsProperOfTheory.DualCondition K := ⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩
  exact (c.actionIdentity_2 (γ := s) (fun z => (hγ z).symm) P).trans
    (congrArg _ (hS s (fun z m => e.injective ((hγ z).trans (h z m))) P hP))

theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.rangeGtIcc (c : F.ChartMvPolynomialChartAtSourceData X) (M₀ : M ≠ 0) (d : 16 * k ∣ M) :
    ∃ (B : ℕ) (κ ω : ℂ), κ ≠ 0 ∧ X.LowOrbitRangeActionData M B ω ∧ ∀ b, X.IsAlgebraicLowActionData M B (κ • X.evalIdentity_10 b) ∧
      ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 → σ (κ * X.evalIdentity_10 b x) = κ * X.evalIdentity_10 b x := by
  obtain ⟨S, hS⟩ := c.actionEqY_4 (N := (16 * M) ^ 2) (by positivity)
  obtain ⟨N, hN, map⟩ := c.1
  obtain ⟨ker, exp⟩ := X.addSubgroupEqZero (u := fun z => F.exp (N *ᵥ z)) map
  obtain ⟨e', ε, _, _, Y, ρ, -, eq, -⟩ := inlInrDet (A := comapIffValuation A) (u := F.exp) F.dim_eq
    ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩ X.pNeEval hN X.ne_zero
    (fun z o => (ker z o).imp fun _ => Eq.symm) fun a => exp _ ⟨a, rfl⟩
  have minpolyIdentity := eq ▸ Y.minpolyIdentity
  have even : Even M := even_iff_two_dvd.2 (.trans (.mul_right (by decide) _) d)
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (intermediateFieldNeZero_4 X.pNeEval even M₀)
  have alg := fun b m x (m₀ : m ≠ 0) => X.isAlgebraicEvalIdentity M₀ d minpolyIdentity n₀ b (x := x) m₀
  have fin := X.evalIdentityIdentity_34 M₀ d (intermediateFieldInProof_3 M X.Ω b₀)⁻¹
  generalize hW : {z | ∃ b x, X.map (M • x) = 0 ∧ z = (intermediateFieldInProof_3 M X.Ω b₀)⁻¹ * X.evalIdentity_10 b x} = W at fin
  have : Finite (W ∪ e '' S : Set ℂ) := fin.union (S.finite_toSet.image e)
  let L := IntermediateField.adjoin ℚ (W ∪ e '' S)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (h | ⟨z, -, rfl⟩)
    · obtain ⟨b, x, hx, rfl⟩ := hW.ge h
      exact (alg b M x M₀ hx).isIntegral
    · exact (((AlgebraicClosure.isAlgebraic ℚ).1 z).algHom e.toRatAlgHom).isIntegral)
  have : NumberField L := {}
  have mem {z} (h : z ∈ W ∪ e '' S) : z ∈ L := IntermediateField.subset_adjoin ℚ _ h
  have val {b x} (hx : X.map (M • x) = 0) : (intermediateFieldInProof_3 M X.Ω b₀)⁻¹ * X.evalIdentity_10 b x ∈ W := hW.le ⟨b, x, hx, rfl⟩
  obtain ⟨ω, low, orbit, fix⟩ := existsRangeRingAut (algebraMap L ℂ) (B := finrank ℚ L + (discr L).natAbs)
    le_self_add le_add_self
  generalize finrank ℚ L + (discr L).natAbs = B at low orbit
  obtain ⟨r, hr⟩ := ((fin.preimage (f := algebraMap L ℂ) (algebraMap L ℂ).injective.injOn).image logHeight₁).bddAbove
  obtain ⟨H, hH⟩ := exists_nat_ge r
  refine ⟨B * 2 ^ B + 2 + B + H, (intermediateFieldInProof_3 M X.Ω b₀)⁻¹, ω, inv_ne_zero n₀, ⟨low.mono (Nat.cast_le.2 (by omega)),
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (orbit.trans (Nat.cast_le.2 (by omega))),
    fun σ u => hS σ fun z m => fix _ u ⟨_, mem (.inr ⟨z, m, rfl⟩)⟩⟩, fun b => ⟨⟨alg b, fun x hx => ?_⟩,
    fun σ u x hx => fix σ u ⟨_, mem (.inl (val hx))⟩⟩⟩
  exact ⟨L, _, _, algebraMap L ℂ, ⟨_, mem (.inl (val hx))⟩, rfl, ((hr ⟨_, val hx, rfl⟩).trans hH).trans
    ((Nat.cast_le.2 le_add_self).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩

end ExplicitAbelianVarieties
