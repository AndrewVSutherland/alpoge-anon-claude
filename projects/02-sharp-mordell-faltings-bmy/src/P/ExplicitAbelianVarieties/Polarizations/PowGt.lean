import P.ExplicitAbelianVarieties.Polarizations.ArithmeticAbelianHeightsCondition
import P.ExplicitAbelianVarieties.Polarizations.NeZeroNeZero
import P.ExplicitAbelianVarieties.Polarizations.AlgebraMapEqAeval
import P.ExplicitAbelianVarieties.Polarizations.CoverDouble

section

open ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {K : intermediateFieldInProof_5} [NumberField K] {A B : OverSpecGrpData K} {e : AlgebraicClosureCarrier →+* ℂ}
    {g q k m m' : ℕ} {F : AlgebraicNumbersChartOpensComplex A e g}
  {F' : AlgebraicNumbersChartOpensComplex B e g} {Y : SubgroupRingAutCoverCoverData g q m (AdditiveOverSpecCarrier A (e.comp (algebraMap K AlgebraicClosureCarrier)))
    (subgroupRingAut_2 (e '' K))}
  {Y' : SubgroupRingAutCoverCoverData g q m' (AdditiveOverSpecCarrier B (e.comp (algebraMap K AlgebraicClosureCarrier))) (subgroupRingAut_2 (e '' K))}

omit [NumberField K] in
private theorem AlgebraicNumbersChartOpensComplex.IsThetaGenEvalIdentityActionData.actionIdentity_2 (h : F.IsThetaGenEvalIdentityActionData Y) {σ : subgroupRingAut_2 (e '' K)}
    {s : explicitBoundsDimCondition K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) (P : AlgebraMapCarrier_2 A) :
      Y.action σ (AdditiveOverSpecCarrier.toFunAdditive A e rfl P) = AdditiveOverSpecCarrier.toFunAdditive A e rfl (s • P) := by
  refine AdditiveOverSpecCarrier.ext ((h.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (specInProof_5 e) P.specInProof_2) =
    CategoryTheory.CategoryStruct.comp (specInProof_5 e) (CategoryTheory.CategoryStruct.comp
      (specInProof_5 (s.1 : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier)) P.specInProof_2)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (s.1 : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext fun z =>
    (hs z).symm]

private theorem matrixEqV {N : Matrix (Fin g) (Fin g) ℂ} (hN : N.det ≠ 0) (z : Fin g → ℂ) :
    N⁻¹ *ᵥ N *ᵥ z = z := by
  rw [mulVec_mulVec, nonsing_inv_mul _ hN.isUnit, one_mulVec]

theorem AlgebraicNumbersChartOpensComplex.IsThetaGenEvalIdentityActionData.isomorphicInProof_2 (h : F.IsThetaGenEvalIdentityActionData Y) (h' : F'.IsThetaGenEvalIdentityActionData Y')
    {U : FinInProof (Fin g) ≃ₗ[ℝ] FinInProof (Fin g)}
    (u : Y.LinearMatrixCoverCoverData Y' U) (u' : Y'.LinearMatrixCoverCoverData Y U.symm) : IsomorphicImpl A B := by
  obtain ⟨N, hN, map⟩ := h.1
  obtain ⟨N', hN', map'⟩ := h'.1
  obtain ⟨P, hP⟩ := Y.cover.pNeEval.existsToFunMapAdd
  obtain ⟨P', hP'⟩ := Y'.cover.pNeEval.existsToFunMapAdd
  obtain ⟨T, hT⟩ := u.linear
  have gEqInl (z) : ∃ a, N *ᵥ explicitBounds_3 Y.cover.Ω a = z := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ z)
    exact ⟨a, by rw [← hP, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]⟩
  have value (a) :
    toLin' (N' * T * N⁻¹) (N *ᵥ explicitBounds_3 Y.cover.Ω a) = N' *ᵥ explicitBounds_3 Y'.cover.Ω (U a) := by
    rw [toLin'_apply, ← mulVec_mulVec, matrixEqV hN, ← mulVec_mulVec, ← hT,
      LinearEquiv.coe_coe]
  have inj : Function.Injective (toLin' (N' * T * N⁻¹)) := fun z w hz => by
    obtain ⟨a, rfl⟩ := gEqInl z
    obtain ⟨b, rfl⟩ := gEqInl w
    have := congrArg (N'⁻¹ *ᵥ ·) hz
    simp only [value, matrixEqV hN', ← hP'] at this
    rw [U.injective (P'.injective this)]
  refine linearUnit.isomorphicInProof_2 F F' (.ofInjectiveEndo _ inj) (fun z =>
    ?_) fun s Q Q' z w fin hQ hQ' hw => ?_
  · obtain ⟨a, rfl⟩ := gEqInl z
    rw [LinearEquiv.coe_ofInjectiveEndo, value, ← map, ← map']
    exact ⟨fun o => by simpa using u'.kernel _ o, u.kernel a⟩
  · obtain ⟨a, rfl⟩ := gEqInl z
    obtain ⟨b, rfl⟩ := gEqInl w
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    obtain ⟨σ, hσ⟩ := existsRingAut e s.1
    let τ : subgroupRingAut_2 (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hσ, s.2 x m]⟩
    rw [LinearEquiv.coe_ofInjectiveEndo, value, ← map'] at hQ' ⊢
    rw [← map] at hQ hw
    rw [← h'.actionIdentity_2 (σ := τ) hσ, hQ']
    exact u.action τ n a b n₀.ne' (by rw [map_nsmul, ← hQ, ← map_nsmul, hn, map_zero])
      (by rw [← hQ, h.actionIdentity_2 (σ := τ) hσ, hw])

variable {N N' : Matrix (Fin g) (Fin g) ℂ} {T T' : (ComplexCarrier g → ℝ) ≃ₗ[ℝ] FinInProof (Fin g)}
    {E E' a : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ}
  {U : FinInProof (Fin g) →ₗ[ℝ] FinInProof (Fin g)}

omit [NumberField K] in
private theorem AlgebraicNumbersChartOpensComplex.IsFormImpl.natAbsIff (form : F.IsFormImpl Y.cover.Ω N T E)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ explicitBounds_3 Y.cover.Ω x)) {x : ComplexCarrier g →
      ℝ} (hx : Y.cover.map (T x) = 0) :
    ∃ c : ComplexCarrier g → ℤ, x = fun i => (c i : ℝ) := by
  rw [map, form.linear, F.kernel] at hx
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, F.periodComplex.2.1 (by simpa using hc)⟩

theorem AlgebraicNumbersChartOpensComplex.IsThetaGenEvalIdentityActionData.kernelCover (h : F.IsThetaGenEvalIdentityActionData Y) (h' : F'.IsThetaGenEvalIdentityActionData Y') (algebraicGeometryIsNoetherian : N.det ≠ 0)
    (hN' : N'.det ≠ 0)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ explicitBounds_3 Y.cover.Ω x))
    (map' : ∀ x, Y'.cover.map x = F'.exp (N' *ᵥ explicitBounds_3 Y'.cover.Ω x))
      (form : F.IsFormImpl Y.cover.Ω N T E)
    (sumIdentity_21 : F'.IsFormImpl Y'.cover.Ω N' T' E') (linear : ComplexCondition_2 F.complex F'.complex a)
    (conjugate : ∀ s, ComplexCondition_3 (F.law s) (F'.law s) a a) (hU : ∀ x,
      U (T x) = T' (a.map (↑) *ᵥ x)) :
    Y.LinearMatrixCoverCoverData Y' U := by
  have kernel (v) (hvImpl : Y.cover.map v = 0) : Y'.cover.map (U v) = 0 := by
    obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨c, rfl⟩ := form.natAbsIff map hvImpl
    rw [hU, map', sumIdentity_21.linear, F'.kernel]
    exact ⟨a *ᵥ c, congrArg _ (funext fun i => by simp [mulVec, dotProduct])⟩
  refine ⟨?_, kernel, fun σ n v v' n₀ hvImpl hv' => ?_⟩
  · obtain ⟨M, hM⟩ := (iffMatrix F.periodComplex F'.periodComplex).1 linear
    refine ⟨N'⁻¹ * M * N, fun v => ?_⟩
    obtain ⟨x, rfl⟩ := T.surjective v
    rw [← mulVec_mulVec, ← mulVec_mulVec, form.linear, mulVec_mulVec _ M, hM,
      ← matrixEqV hN' (explicitBounds_3 _ _), hU,
      sumIdentity_21.linear, ← mulVec_mulVec _ F'.period]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨φ, -, hφ⟩ := F.existsTorsionCondition F' linear
  have point (c : ComplexCarrier g → ℚ) :
    Y.cover.map (T fun i => c i) = AdditiveOverSpecCarrier.toFunAdditive A e rfl (F.torsion c) := by
    rw [map, form.linear, F.map_torsion]
    simp
  have point' (c : ComplexCarrier g → ℚ) :
    Y'.cover.map (U (T fun i => c i)) = AdditiveOverSpecCarrier.toFunAdditive B e rfl (φ (F.torsion c)) := by
    rw [hU, map', sumIdentity_21.linear, hφ, F'.map_torsion]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨γ, hγ⟩ := existsRingAutAlgebraicNumbers e σ.1
  let s : explicitBoundsDimCondition K := ⟨γ, fun z hz => e.injective ((hγ z).trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
  have hs (z) : σ.1 (e z) = e (s.1 z) := (hγ z).symm
  obtain ⟨x, rfl⟩ := T.surjective v
  rw [← map_nsmul] at hvImpl
  obtain ⟨c, hc⟩ := form.natAbsIff map hvImpl
  lift n to ℕ+ using Nat.pos_of_ne_zero n₀
  obtain rfl : x = fun i => ((c i / n : ℚ) : ℝ) := funext fun i => by
    have := congrFun hc i
    rw [Pi.smul_apply, nsmul_eq_mul] at this
    push_cast
    rw [← this, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 n₀)]
  choose c' hc' using fun i => ZMod.intCast_surjective (((F.law s).map (· n) *ᵥ fun i =>
    (c i : ZMod n)) i)
  have law := (F.complexCarrier s n c c').2 (funext hc').symm
  rw [point, h.actionIdentity_2 hs, law, ← point, ← sub_eq_zero, ← map_sub] at hv'
  have := kernel _ hv'
  rw [map_sub, map_sub, sub_eq_zero] at this
  rw [point', h'.actionIdentity_2 hs, (AlgebraicNumbersChartOpensComplex.torsionIdentity hφ hφ s).1 (conjugate s) n c, law,
    ← point', this]

omit [NumberField K] in
theorem SubgroupRingAutCoverCoverData.LinearMatrixCoverCoverData.existsCastSubLtPowSelf (u : Y.LinearMatrixCoverCoverData Y' U) (algebraicGeometryIsNoetherian : N.det ≠ 0)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ explicitBounds_3 Y.cover.Ω x))
      (form : F.IsFormImpl Y.cover.Ω N T E)
    (sumIdentity_21 : F'.IsFormImpl Y'.cover.Ω N' T' E') (hE : MatrixAlternatingPosDefComplexData F.complex E k) (alt : E'ᵀ = -E')
    (hU : ∀ x, U (T x) = T' (a.map (↑) *ᵥ x)) {H : ℕ}
    (small : (F.complexᵀ * (H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef) :
    ∃ G, Y.ArithmeticAbelianHeightsCondition_4 Y' (4 ^ H) (Y.evalDistinctEqComapSubmodule Y' U) G := by
  have split : (4 ^ H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ) =
      ((4 ^ H - H : ℕ) : ℝ) • E.map (↑) + (H • E - aᵀ * E' * a).map (↑) := by
    ext i j
    rw [Nat.cast_sub (Nat.lt_pow_self (by norm_num)).le]
    simp [-nsmul_eq_mul]
    ring
  obtain ⟨Ω, M, S, mvPowerSeriesPderiv, hM, second⟩ := F.detNeIsForm (E := 4 ^ H • E - aᵀ * E' * a)
    (by
      rw [transpose_sub, transpose_smul, transpose_mul, transpose_mul, hE.alternating, alt,
        transpose_transpose]
      simp [Matrix.mul_assoc, sub_eq_add_neg, add_comm])
    (by
      rw [split, Matrix.mul_add, Matrix.mul_smul]
      exact (hE.positive.smul (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Nat.lt_pow_self (by
        norm_num))))).add_posSemidef small)
  refine u.existsNeIffEvenTwo (W := S.toLinearMap ∘ₗ T.symm.toLinearMap) (T := M⁻¹ * N) mvPowerSeriesPderiv (fun v =>
    ?_) (fun v hvImpl => ?_)
    fun v w => ?_
  · obtain ⟨x, rfl⟩ := T.surjective v
    rw [← mulVec_mulVec, form.linear, ← second.linear, matrixEqV hM]
    simp
  · obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨c, rfl⟩ := form.natAbsIff map hvImpl
    simpa using second.integral c
  · obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨y, rfl⟩ := T.surjective w
    have cast : (4 ^ H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ) =
        (4 : ℝ) ^ H • E.map (↑) - (a.map (↑))ᵀ * E'.map (↑) * a.map (↑) := by
      ext i j
      simp [mul_apply, -nsmul_eq_mul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hU, hU, sumIdentity_21.form, second.form, form.form, cast, sub_mulVec, dotProduct_sub, smul_mulVec,
      dotProduct_smul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x (a.map _)ᵀ, vecMul_transpose,
        smul_eq_mul]
    ring

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties

open Matrix

theorem SpacePtsConditionCondition.DenMinpolyCondition.isomorphicInProof_2 {K : intermediateFieldInProof_5} {g k m : ℕ} {c : SpacePtsConditionCondition g k m}
    {A B : OverSpecGrpData K}
    (h : c.DenMinpolyCondition A) (h' : c.DenMinpolyCondition B) : IsomorphicImpl A B :=
  have ⟨a, a₀, ha⟩ := h
  have ⟨b, b₀, hb⟩ := h'
  isomorphicInProof a b (fun y => (ha y).trans (hb y).symm) a₀ b₀

theorem valuationBoundLink : NumberFieldIsAdmissibleCondition := by
  rintro K _ n n' g k m m' q d ζ c c' A B v v' valuationBound_2 hSetoid_3 a b ⟨S, link⟩
  obtain ⟨e, -, -, he, -⟩ := valuationBound_2.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.systemEqDomain valuationBound_2 he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.systemEqDomain hSetoid_3 he
  obtain ⟨U, u, u'⟩ := (link.coverGt v valuationBound_2.dvd t t').algebraMapEqAeval (by
    convert link.symm.coverGt v' valuationBound_2.dvd t' t using 1
    ext ⟨P, Q⟩
    exact ⟨fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩, fun ⟨p, hp, r⟩ =>
      ⟨p.swap, hp, congrArg Prod.swap r⟩⟩)
  exact ((b₀.originPoints (s.isomorphicInProof_2 s' u u')).originPoints (a.isomorphicInProof_2 a₀)).isomorphicInProof_2 b

theorem ComplexFactorialCondition.powGt_9 {β : ℕ → ℕ} {H : ℕ → ℕ → ℕ} (h : ComplexFactorialCondition β H) :
    NumberFieldFinrankCondition_54 β fun n q => 4 ^ H n (q * q) := by
  intro K _ n r r' g k m m' q R ζ c c' A B deg metricStrictBound hg good v v' valuationBound_2 hSetoid_3 a b iso
  obtain ⟨e, -, -, he, -⟩ := valuationBound_2.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.systemEqDomain valuationBound_2 he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.systemEqDomain hSetoid_3 he
  obtain ⟨χ, hχ⟩ := existsZModCarrier K
  obtain ⟨N, hN, map⟩ := s.1
  obtain ⟨N', hN', map'⟩ := s'.1
  obtain ⟨T, E, form, hE⟩ := F.mulIdentity_200 Y.cover hN map
  obtain ⟨T', E', sumIdentity_21, hEImpl⟩ := F'.mulIdentity_200 Y'.cover hN' map'
  obtain ⟨_, ⟨x, rfl⟩, linear, conjugate, small, qNeAeval⟩ :=
    h n (q * q) K A₀ e g F (deg.trans (min_le_left _ _)) hg
    ⟨deg.trans (min_le_right _ _), metricStrictBound⟩ (fun w D lt =>
      (a₀.isomorphicInProof_2 a).mapNsmulMapZero (good.2 w D lt)) B₀ F' χ E E' hχ hE hEImpl
    (s.lawInProof map form hχ) (s'.lawInProof map' sumIdentity_21 hχ)
    (((b.originPoints iso).originPoints (a₀.isomorphicInProof_2 a)).isomorphicInProof_2 b₀)
  have mul (S : Type) [CommRing S] (y z : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) :
      (y * z).map ((↑) : ℤ → S) = y.map (↑) * z.map (↑) := Matrix.map_mul (f := Int.castRingHom S)
  have one (S : Type) [CommRing S] (y : (Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ)ˣ) :
      y.1.map ((↑) : ℤ → S) * y⁻¹.1.map (↑) = 1 := by
    rw [← mul, Units.mul_inv, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have swap {S : Type} [CommRing S] {y z : Matrix (ComplexCarrier g) (ComplexCarrier g) S}
    (p : x.1.map (↑) * y = z * x.1.map (↑)) :
      x⁻¹.1.map (↑) * z = y * x⁻¹.1.map (↑) := by
    rw [← Matrix.mul_one (_ * z), ← one S x, ← Matrix.mul_assoc, Matrix.mul_assoc _ z, ← p,
      ← Matrix.mul_assoc,
      show _ * x.1.map _ = 1 from one S x⁻¹, Matrix.one_mul]
  let U := T.symm ≪≫ₗ toLin'OfInv (one ℝ x⁻¹) (one ℝ x) ≪≫ₗ T'
  have hU (y) : U.toLinearMap (T y) = T' (x.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T' (x.1.map (↑) *ᵥ z)) (T.symm_apply_apply y)
  have hU' (y) : U.symm.toLinearMap (T' y) = T (x⁻¹.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T (x⁻¹.1.map (↑) *ᵥ z)) (T'.symm_apply_apply y)
  have u := s.kernelCover s' hN hN' map map' form sumIdentity_21 linear conjugate hU
  have u' := s'.kernelCover s hN' hN map' map sumIdentity_21 form (swap linear) (fun γ =>
    (swap (conjugate γ).symm).symm) hU'
  refine SpacePtsConditionCondition.neZeroNeZero v v' (((dvd_mul_right q q).mul_right _).trans valuationBound_2.dvd) t t' u
    u'
    (u.existsCastSubLtPowSelf hN map form sumIdentity_21 hE hEImpl.alternating hU small)
    (u'.existsCastSubLtPowSelf hN' map' sumIdentity_21 form hEImpl hE.alternating hU' ?_)
  convert qNeAeval.conjTranspose_mul_mul_same (x⁻¹.1.map (↑)) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← transpose_mul, ← swap linear,
    transpose_mul,
    ← transpose_map, Matrix.mul_assoc F'.complexᵀ, Matrix.mul_assoc F'.complexᵀ, ← mul, ← mul,
      Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← transpose_mul,
    Matrix.mul_assoc _ x.1, Units.mul_inv, transpose_one, Matrix.one_mul, Matrix.mul_one]

end ExplicitAbelianVarieties

end
