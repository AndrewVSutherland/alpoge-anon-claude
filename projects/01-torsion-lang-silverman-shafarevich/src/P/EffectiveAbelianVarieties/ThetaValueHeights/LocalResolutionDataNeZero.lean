import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.Sound
import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.RationalPeriodLattices.FactorialFunProp

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField Height Module CategoryTheory AlgebraicGeometry SubgroupRingAutMatrixActionData Filter MonObj
open AbelianSetting (Ground AbelianVariety GroundNumberFieldCondition_9 GroundNumberFieldCondition_3)

variable {K : Ground} [NumberField K] {A : AbelianVariety K} {m : ℕ}

private def valuationConditionIff (c : A.Charts m) : MatrixLinearIndependentCondition A.abelianVariety_4.grpProper_3.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private def abelianVarietyGrpProper (P : A.AlgOfSizeQuotOfSizeCondition) : Pt A.abelianVariety_4.grpProper_3 (RingHom.id K) := Additive.ofMul P

omit [NumberField K] in
private theorem powIdentity_864 (P : A.AlgOfSizeQuotOfSizeCondition) (j : ℤ) : abelianVarietyGrpProper (P ^ j) = j • abelianVarietyGrpProper P := rfl

private theorem rulesInProof_9 {g D D' : ℕ} {H H' : ℝ} {Ω : AbelianSetting.SiegelImpl g} (h : GroundNumberFieldCondition_3 Ω D H)
    (hD : D ≤ D') (hH : H ≤ H') : GroundNumberFieldCondition_3 Ω D' H' := by
  obtain ⟨L, _, i, y, κ, a, b, c⟩ := h
  exact ⟨L, ‹_›, i, y, κ, a, b.trans hD, c.trans hH⟩

private theorem NumberFieldLogHeightCondition_3.logBound_2 {g k Γ} {X : SubgroupRingAutMatrixActionData g k Γ} {D H} (h : X.NumberFieldLogHeightCondition_3 D H) : 1 ≤ H := by
  obtain ⟨S, -, h⟩ := h.idealNeZero
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)).trans h

private theorem EvenLatticeCondition.mono {g k Γ} {X : SubgroupRingAutMatrixActionData g k Γ} {S T} (h : EvenLatticeCondition X S) (le : S ⊆ T) :
    EvenLatticeCondition X T := fun r r₀ hr F hF z => h r r₀ hr F hF fun x hx => z x (le hx)

private theorem inrIff_2 (uniformMordellCountSharpEqRoot : GroundNumberFieldCondition_9) (free : NumberFieldLogHeightCondition_9) (rules : IndexAddSubgroupCondition) (computableCondition : ComputableCondition_5)
    (principal : RealCondition_5) (algebraicIndependentGtIdeal : IndexHcoeffHnormCondition) (lift : RealCondition) (law : RealCondition_3) (hMap_36 : RealCondition_4)
    (point : IsAlgClosedValuationCondition) {e C} (elimInProof_3 : CosSinDistCondition e C) {c : A.Charts m} {P : A.AlgOfSizeQuotOfSizeCondition} {q : ℝ}
    (hq : c.TendstoHeightCondition P q) {ε : AlgebraicNumbers →+* ℂ} {U} {t : Fin (dim A.abelianVariety_4.grpProper_3) → _}
    {u : _ →+ Pt _ (ε.comp (algebraMap K AlgebraicNumbers))} (hu : OpensSurjSurjectiveData (X := A.abelianVariety_4.grpProper_3) (U := U) t u) :
    ∃ (k : ℕ) (Z : MatrixLinearCoverActionData (valuationConditionIff c) u k) (X : _) (a : _) (W : SubgroupRingAutMatrixActionData (8 * A.dimension) 1 _) (ψ : Hom X W)
      (χ : Hom W X), Z.MeasureMassUnivIntegrableData (e := ε) X ∧ (∀ j : ℤ, Z.CoverXIdentityCondition (j • abelianVarietyGrpProper P) (j • a) ∧
        (j • a ∈ X.addSubgroupInProof_3 ↔ j • abelianVarietyGrpProper P = 0)) ∧ ψ.IsometrySymRealActionData ∧
        (∀ x, χ.real (ψ.real x) = x) ∧ 0 ≤ q ∧ W.AddSubgroupRealCondition (ψ.real a) (hcoeffHnorm e C (8 * A.dimension) (finrank ℚ K)) q := by
  obtain ⟨k, ⟨Z⟩⟩ := lift K _ ε m (valuationConditionIff c) U t u hu
  obtain ⟨X, hX⟩ := law K _ ε m _ U t u hu k Z
  obtain ⟨mvPolynomialDistinct, ne, -⟩ := hMap_36 K _ ε m _ U t u hu k Z X hX
  obtain ⟨a, fixed, ha⟩ := point K _ ε m _ U t u hu k Z X (abelianVarietyGrpProper P) hX
  obtain ⟨W, ψ, χ, hψ, hχ⟩ := principal _ _ _ X
  have index := submoduleMatrixDistinct (K := K) (e := ε)
  have height : X.FilterAtTopCondition a q := by
    refine (rules _ _ _ X a q fixed).1 2 _ Z.infinitePlaceEqZero index.1 mvPolynomialDistinct ne fun δ δ₀ => ?_
    filter_upwards [hq.eventually_lt_const (show q < q + δ / 4 by linarith), eventually_gt_atTop 0] with j hj j₀
    intro L _ _ i y hy
    obtain ⟨⟨x, hx⟩, e₁, -⟩ := ((uniformMordellCountSharpEqRoot.1 K A).2 (P ^ j)).2 m c
    obtain ⟨⟨x', hx'⟩, e₂, -⟩ := ((uniformMordellCountSharpEqRoot.1 K A).2 (P ^ j)⁻¹).2 m c
    obtain ⟨w, hw, e₃⟩ := (ha j).2.2 x x' (by
      rw [natCast_zsmul]
      exact hx.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩) (by
      rw [natCast_zsmul]
      exact hx'.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩)
    rw [natCast_zsmul] at hw
    have e₄ := free _ L K i _ _ y w hy hw
    have L₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
    rw [e₁ x hx, e₂ x' hx', div_lt_iff₀ (by positivity), ← add_div] at hj
    rw [← div_le_iff₀' L₀, e₄, e₃, mul_div_assoc]
    push_cast
    linarith
  have pass := computableCondition _ _ _ W _ _ X ψ a hψ
  exact ⟨k, Z, X, a, W, ψ, χ, hX, fun j => ⟨(ha j).1, (ha j).2.1⟩, hψ, hχ, height.1,
    algebraicIndependentGtIdeal e C elimInProof_3 _ _ W _ _ q index.1 index.2 (pass.1.2 fixed) ((pass.2 index.1 fixed q).2 height)⟩

omit [NumberField K] in
private theorem algebraMapDistinct (σ : K →+* ℂ) : ∃ ε : AlgebraicNumbers →+* ℂ, ε.comp (algebraMap K AlgebraicNumbers) = σ := by
  let _ := σ.toAlgebra
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K AlgebraicNumbers := .tower_top (K := ℚ) K
  exact ⟨_, (IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).comp_algebraMap⟩

private theorem existsAlgebraicNumbersDim (A : AbelianVariety K) : ∃ (ε : AlgebraicNumbers →+* ℂ) (U : _) (t : Fin (dim A.abelianVariety_4.grpProper_3) → _)
    (u : _ →+ Pt _ (ε.comp (algebraMap K AlgebraicNumbers))), OpensSurjSurjectiveData (X := A.abelianVariety_4.grpProper_3) (U := U) t u := by
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (AlgebraicNumbers →+* ℂ) := ⟨(IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨_, u, U, t, -, h₁, h₂, h₃, h₄⟩ := ((AbelianSetting.abelianVarietyFactsAndExamples.1 K).2 A).2.2.2.1 (ε.comp (algebraMap K AlgebraicNumbers))
  exact ⟨ε, U, t, u, h₁, h₂, h₃, h₄⟩

private theorem mulBoundInProof_331 (e C : ℕ → ℕ → ℕ) (g d : ℕ) : 128 * hcoeffHnorm e C (8 * g) d ≤ hcoeffHnorm_3 e C g d ∧
    d * hcoeffHnorm e C (8 * g) d ≤ hcoeffHnorm_3 e C g d := by
  unfold hcoeffHnorm_3
  constructor <;> gcongr <;> omega

private theorem downCastIdentity {g k G Γ} {X : SubgroupRingAutMatrixActionData g k Γ} {W : SubgroupRingAutMatrixActionData G 1 Γ} {ψ : Hom X W} {χ : Hom W X}
    (h : ∀ x, χ.real (ψ.real x) = x) {ν : ℕ} {a} (o : ν • ψ.real a ∈ W.addSubgroupInProof_3) : ν • a ∈ X.addSubgroupInProof_3 := by
  have := χ.realMemAddSubgroup o
  rwa [map_nsmul, h] at this

private theorem abelianVarietyGrpProper_3 (dense : RingHomOpensCondition) (rulesInProof_12 : GrpCoverCondition) {c : A.Charts m}
    {P : A.AlgOfSizeQuotOfSizeCondition} {ε : AlgebraicNumbers →+* ℂ} {U} {t : Fin (dim A.abelianVariety_4.grpProper_3) → _} {u : _ →+ Pt _ (ε.comp (algebraMap K AlgebraicNumbers))}
    (hu : OpensSurjSurjectiveData (X := A.abelianVariety_4.grpProper_3) (U := U) t u) {k} {Z : MatrixLinearCoverActionData (valuationConditionIff c) u k} {X} (hX : Z.MeasureMassUnivIntegrableData (e := ε) X)
    {a} (ha : Z.CoverXIdentityCondition ((1 : ℤ) • abelianVarietyGrpProper P) ((1 : ℤ) • a)) (h : AbelianVariety.IsDense (AbelianVariety.submoduleInProof_155 P)) :
    EvenLatticeCondition X (.range fun ρ : Hom X X => ρ.real a) := by
  rw [one_smul, one_smul] at ha
  choose ρ hρ using fun f => rulesInProof_12 K _ ε m _ U t u hu k Z X f hX
  refine (dense K _ ε m _ U t u hu k Z X _ (fun f : A.toGrp ⟶ A.toGrp => abelianVarietyGrpProper (P ≫ f.hom.hom)) (fun f => (ρ f).real a)
    hX (fun f => ?_) fun O hO => ?_).mono (Set.range_comp_subset_range ρ fun ρ : Hom X X => ρ.real a)
  · refine (congrArg (·.left) (hρ f a)).trans ?_
    exact (congrArg (· ≫ f.hom.hom.left) ha).trans (Category.assoc _ _ _)
  · obtain ⟨_, ⟨f, rfl⟩, hf⟩ := h O hO
    exact ⟨f, hf⟩

private theorem abelianSettingGtAdd {B : ℕ → ℕ → ℕ} (supportLeLog : AbelianSetting.IsDenseSubmoduleCondition B) {c'}
    (linear : AbelianSetting.CharZeroIntermediateFieldCondition_2 c') : AbelianSetting.IsDenseSubmoduleCondition_3 fun g d => B g d * (c' (g, d, 1) + 1) := by
  intro K _ A m c P q hq g₀ h σ Λ hΛ
  obtain ⟨S, hS, sum⟩ := supportLeLog K A m c P q hq g₀ h
  obtain ⟨h₁, h₂⟩ := linear K A S σ Λ 1 hS hΛ one_ne_zero
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  beta_reduce
  generalize B A.dimension (finrank ℚ K) = B at sum ⊢
  generalize c' (A.dimension, finrank ℚ K, 1) = D at h₁ h₂ ⊢
  have B₁ : 1 ≤ B := Nat.one_le_iff_ne_zero.2 (by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul] at sum
    linarith)
  have hD : D ≤ B * (D + 1) := by nlinarith
  have hH : D * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) ≤
      (B * (D + 1) : ℕ) * (q + Real.log |(discr K : ℝ)|) := by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hD) D₀
    have := mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg (α := ℝ) D)
    push_cast at *
    nlinarith
  exact ⟨h₁.imp fun _ o => ⟨o.1, rulesInProof_9 o.2 hD hH⟩, fun Ω o => rulesInProof_9 (h₂ Ω o) hD hH⟩

omit [NumberField K] in
private theorem abelianSettingKer {B : OverSpecGrpGaloisData K} {ε : AlgebraicNumbers →+* ℂ} {g k g' k' : ℕ} {c : MatrixLinearIndependentCondition B.X (Fin m)}
    {u : (Fin g → ℂ) →+ Pt B (ε.comp (algebraMap K AlgebraicNumbers))} {Z : MatrixLinearCoverActionData c u k} {X} (hX : Z.MeasureMassUnivIntegrableData X)
    {Ω : AbelianSetting.SiegelImpl g'} {N : Matrix (Fin g') (Fin g) ℂ} {Q : Matrix (Fin g) (Fin g') ℂ} (hMulIdentity_112 : Q * N = k' • 1)
    (hN : ∀ x ∈ X.addSubgroupInProof_3, ∃ l, N *ᵥ mapsToIdentity X.Ω x = mapsToIdentity Ω.1 (weierstrassPIdentity l))
    (hQ : ∀ l, ∃ x ∈ X.addSubgroupInProof_3, Q *ᵥ mapsToIdentity Ω.1 (weierstrassPIdentity l) = mapsToIdentity X.Ω x) : AbelianSetting.MatrixAddSubgroupCondition_7 u.ker Ω k' := by
  have unit := Z.det_ne_zero.isUnit
  obtain ⟨R, hR⟩ := Z.pNeEval.algebraMapEqAeval
  rw [hX.period] at hN hQ
  refine ⟨N * Z.linear⁻¹, Z.linear * Q, ?_, fun z hz => ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hMulIdentity_112, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      mul_nonsing_inv _ unit]
  · obtain ⟨x, hx⟩ := R.surjective (Z.linear⁻¹ *ᵥ z)
    rw [hR] at hx
    obtain ⟨l, hl⟩ := hN x ((hX.periods x).2 (by
      rw [Z.baseIdentity, hx, mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
      exact hz))
    exact ⟨Sum.elim l.1 l.2, (ThetaConstants.repEqZero.inlEqFromCols Ω.1 _).symm.trans (hl.symm.trans (by rw [hx, mulVec_mulVec]))⟩
  · rintro _ ⟨n, rfl⟩
    obtain ⟨x, hx, e₁⟩ := hQ (n ∘ Sum.inl, n ∘ Sum.inr)
    rw [ThetaConstants.repEqZero.inlEqFromCols] at e₁
    have := (hX.periods x).1 hx
    rw [Z.baseIdentity, ← e₁, mulVec_mulVec] at this
    exact this

section

variable (uniformMordellCountSharpEqRoot : GroundNumberFieldCondition_9) (free : NumberFieldLogHeightCondition_9) (rules : IndexAddSubgroupCondition) (computableCondition : ComputableCondition_5)
  (principal : RealCondition_5) (algebraicIndependentGtIdeal : IndexHcoeffHnormCondition) (lift : RealCondition) (law : RealCondition_3) (hMap_36 : RealCondition_4)
  (point : IsAlgClosedValuationCondition) {e C : ℕ → ℕ → ℕ} (elimInProof_3 : CosSinDistCondition e C)
include uniformMordellCountSharpEqRoot free rules computableCondition principal algebraicIndependentGtIdeal lift law hMap_36 point elimInProof_3

private theorem abelianSetting_7 : AbelianSetting.AbelianVarietyCondition_2 (hcoeffHnorm_3 e C) := fun K _ A m c P q hq => by
  obtain ⟨ε, U, t, u, hu⟩ := existsAlgebraicNumbersDim A
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, -, hχ, q₀, ν, measureInProof_22, hν, h⟩ :=
    inrIff_2 uniformMordellCountSharpEqRoot free rules computableCondition principal algebraicIndependentGtIdeal lift law hMap_36 point elimInProof_3 hq hu
  have B := (mulBoundInProof_331 e C A.dimension (finrank ℚ K)).1
  refine h.imp (fun o => ⟨ν, measureInProof_22, by omega, ?_⟩) fun ⟨_, _, _, _, Y, _, _, _, _, low⟩ => (NumberFieldLogHeightCondition_3.logBound_2 low).trans ?_
  · have := (ha ν).2.1 (natCast_zsmul a ν ▸ downCastIdentity hχ o)
    rwa [natCast_zsmul] at this
  · gcongr
    omega

variable (cardBound : UnivFilterCondition) (dense : RingHomOpensCondition) (rulesInProof_12 : GrpCoverCondition)
include cardBound dense rulesInProof_12

private theorem abelianSetting_5 (mvPolynomialLeFinrank : NumberFieldLogCondition_7) (good : PrimeAsIdealCondition) :
    AbelianSetting.IsDenseSubmoduleCondition (hcoeffHnorm_3 e C) := fun K _ A m c P q hq g₀ h => by
  obtain ⟨ε, U, t, u, hu⟩ := existsAlgebraicNumbersDim A
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, -, hχ, q₀, ν, measureInProof_22, -, hν⟩ :=
    inrIff_2 uniformMordellCountSharpEqRoot free rules computableCondition principal algebraicIndependentGtIdeal lift law hMap_36 point elimInProof_3 hq hu
  obtain ⟨off, on⟩ := cardBound _ _ _ X a ν g₀ measureInProof_22.ne' (abelianVarietyGrpProper_3 dense rulesInProof_12 hu hX (ha 1).1 h)
  obtain ⟨g', -, k', -, Y, φ, b, -, hb, low⟩ := hν.resolve_left fun o => off (downCastIdentity hχ o)
  obtain ⟨S, hS, sum⟩ := low.idealNeZero
  obtain ⟨T, hT, out⟩ := (mvPolynomialLeFinrank K).2.2 S
  replace hb := χ.realMemAddSubgroup hb
  rw [map_sub, map_nsmul, hχ] at hb
  refine ⟨T, fun w hw => AbelianSetting.abelianVarietyIff_2.2 (AbelianVarietyEncoding.abelianVarietyIff_2.2 (good K _ ε m _ U t u hu k Z X S w hX
    (on _ _ Y (χ.comp φ) b hb S hS) (out w hw))), ?_⟩
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (mulBoundInProof_331 e C A.dimension (finrank ℚ K)).2) q₀
  push_cast at this
  nlinarith [mul_le_mul_of_nonneg_left sum (zero_le_one.trans d₁)]

private theorem aevalAevalEqEvalEval (inside : RealRangeCondition) (classical : AbelianSettingSiegelCondition) {c : A.Charts m} {P : A.AlgOfSizeQuotOfSizeCondition} {q : ℝ}
    (hq : c.TendstoHeightCondition P q) (g₀ : dim A.abelianVariety_4.grpProper_3 ≠ 0)
    (h : AbelianVariety.IsDense (AbelianVariety.submoduleInProof_229 P)) {ε : AlgebraicNumbers →+* ℂ} {U} {t : Fin (dim A.abelianVariety_4.grpProper_3) → _}
    {u : _ →+ Pt _ (ε.comp (algebraMap K AlgebraicNumbers))} (hu : OpensSurjSurjectiveData (X := A.abelianVariety_4.grpProper_3) (U := U) t u) :
    ∃ h ≤ 8 * A.dimension, ∃ (Ω : AbelianSetting.SiegelImpl h) (k : ℕ), 0 < k ∧
      k ≤ hcoeffHnorm_3 e C A.dimension (finrank ℚ K) ∧ AbelianSetting.MatrixAddSubgroupCondition_7 u.ker Ω k ∧ GroundNumberFieldCondition_3 Ω
        (hcoeffHnorm_3 e C A.dimension (finrank ℚ K)) (hcoeffHnorm_3 e C A.dimension (finrank ℚ K) * q) := by
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, hψ, hχ, q₀, ν, measureInProof_22, -, hν⟩ :=
    inrIff_2 uniformMordellCountSharpEqRoot free rules computableCondition principal algebraicIndependentGtIdeal lift law hMap_36 point elimInProof_3 hq hu
  have off := (cardBound _ _ _ X a ν g₀ measureInProof_22.ne' (abelianVarietyGrpProper_3 dense rulesInProof_12 hu hX (ha 1).1 fun O hO =>
    (h O hO).imp fun _ o => ⟨((uniformMordellCountSharpEqRoot.1 K A).2 P).1 o.1, o.2⟩)).1
  obtain ⟨g', hg', k', hk', Y, φ, b, hφ, hb, low⟩ := hν.resolve_left fun o => off (downCastIdentity hχ o)
  obtain ⟨N, Q, hMulIdentity_112, hN, hQ⟩ := inside _ _ _ X _ W ψ χ g' k' Y φ a b ν hψ hχ hφ measureInProof_22.ne'
    (dense K _ ε m _ U t u hu k Z X ℤ (fun j => j • abelianVarietyGrpProper P) (fun j => j • a) hX (fun j => (ha j).1) fun O hO => by
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h O hO
      exact ⟨j, by rw [← powIdentity_864]; exact hj⟩) hb
  obtain ⟨L, _, _, i, y, hy, deg, height⟩ := low.intermediateFieldInProof_3
  have B := (mulBoundInProof_331 e C A.dimension (finrank ℚ K)).1
  refine ⟨g', hg', ⟨Y.Ω, Y.pNeEval⟩, k', Y.ne_zero.bot_lt, by omega, abelianSettingKer hX hMulIdentity_112 hN hQ,
    rulesInProof_9 (classical g' ⟨Y.Ω, Y.pNeEval⟩ L i y hy) (by omega) ?_⟩
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 B) q₀
  push_cast at this
  linarith

private theorem abelianSetting_6 (inside : RealRangeCondition) (classical : AbelianSettingSiegelCondition) :
    AbelianSetting.IsDenseSubmoduleCondition_2 (hcoeffHnorm_3 e C) := fun K _ A m c P q hq g₀ h σ Λ hΛ => by
  obtain ⟨ε, rfl⟩ := algebraMapDistinct σ
  obtain ⟨u, U, t, rfl, h₁, h₂, h₃, h₄⟩ := hΛ
  exact aevalAevalEqEvalEval uniformMordellCountSharpEqRoot free rules computableCondition principal algebraicIndependentGtIdeal lift law hMap_36 point elimInProof_3 cardBound dense rulesInProof_12
    inside classical hq g₀ h (t := t) (u := u) ⟨h₁, h₂, h₃, h₄⟩

end

theorem localResolutionDataNeZero : GroundNumberFieldCondition_9 → NumberFieldLogHeightCondition_9 → IndexAddSubgroupCondition → ComputableCondition_5 → RealCondition_5 → NumberFieldLogCondition_7 → IndexHcoeffHnormCondition →
    UnivFilterCondition → RealRangeCondition → RealCondition → RealCondition_3 → RealCondition_4 → IsAlgClosedValuationCondition → RingHomOpensCondition → GrpCoverCondition → PrimeAsIdealCondition →
    AbelianSettingSiegelCondition → ExplicitInequalitiesImpl :=
  fun uniformMordellCountSharpEqRoot free rules computableCondition principal mvPolynomialLeFinrank algebraicIndependentGtIdeal cardBound inside lift law hMap_36 point dense rulesInProof_12 good
    classical _ _ elimInProof_3 =>
  have supportLeLog := abelianSetting_5 uniformMordellCountSharpEqRoot free rules computableCondition principal algebraicIndependentGtIdeal lift law hMap_36 point elimInProof_3 cardBound dense
    rulesInProof_12 mvPolynomialLeFinrank good
  ⟨abelianSetting_7 uniformMordellCountSharpEqRoot free rules computableCondition principal algebraicIndependentGtIdeal lift law hMap_36 point elimInProof_3, supportLeLog,
    abelianSetting_6 uniformMordellCountSharpEqRoot free rules computableCondition principal algebraicIndependentGtIdeal lift law hMap_36 point elimInProof_3 cardBound dense rulesInProof_12
      inside classical, fun _ => abelianSettingGtAdd supportLeLog⟩

end ExplicitAbelianVarieties.ThetaHeights
