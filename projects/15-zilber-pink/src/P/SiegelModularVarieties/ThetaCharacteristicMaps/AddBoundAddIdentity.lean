import P.SiegelThetaBounds.ThetaNullValues.Shift
import P.SiegelModularVarieties.ThetaCharacteristicMaps.SubMembershipMatrixCondition
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.SubringAffineHeightCondition
import P.SiegelModularVarieties.ThetaCharacteristicMaps.TraceJSquared
import P.SiegelModularVarieties.ThetaCharacteristicMaps.LieMulNonsingInv
import P.SiegelModularVarieties.ThetaCharacteristicMaps.RedAddBound
import P.SiegelModularVarieties.ThetaCharacteristicMaps.MkIffMatchScalars
import P.SiegelModularVarieties.ThetaCharacteristicMaps.FormsNcardCondition
set_option autoImplicit false
noncomputable section

section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv FamImpl kroneckerMapCast_2 kroneckerMapCast spanInsert submoduleInProof_67 Dd mulAutConj valuationStrictBound ArithmeticSubmoduleMatrixCondition SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem derivationIdentity_120 (l1 : coefficientNormImpl) (cardFactorial_4 : ContainsSpecialLinearCardCondition_15) (g : ℕ) (R₀ : ℕ) (hB₀ : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hg₀ : g ≤ R₀) : ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 7 R₀ ∧
    ∀ (𝔥 : Lie g) τ (N : ℕ) (ε : matrixSymplecticGroup g ℚ), SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 τ →
    SubmoduleSpanCondition 𝔥.toSubmodule N → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → (∀ A ∈ 𝔥, A * ε = ε * A) →
    (∀ φ : matrixSymplecticGroup g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) → ∃ (q : ℕ) (e : matrixSymplecticGroup g ℤ), 0 < q ∧ q ≤ (N + 2) ^ c ∧
      Bd ((N + 2) ^ c : ℕ) e ∧ derivationInProof e = (q : ℚ) • ε := by
  obtain ⟨c₁, hCardFactorialCardBound, cardFactorial_4⟩ := cardFactorial_4 (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) _ (hB₀.E 1) (MixedSiegelBounds.R.cardBound_105 hB₀ hg₀)
  rw [SiegelOptimalBounds.addIdentity_3] at hCardFactorialCardBound
  have hPolynomialIdentityIdentity_8 := MixedSiegelBounds.R.cardBound_78 hB₀ hg₀
  set n := Fintype.card (idealMvPowerSeries_2 g)
  obtain ⟨c₂, hWithReducible_14, h2⟩ := MixedSiegelBounds.R.cEqPow (n + n * n + 4) (2 * (2 * c₁ + 2))
  refine ⟨c₂ * c₁, (by refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 6) hB₀ ?_) (by norm_num); rw [hWithReducible_14]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)),
    fun 𝔥 τ N ε ad sp e1 e2 e3Impl e4 => ?_⟩
  let ι := {A : matrixSymplecticGroup g ℤ // Bd N A ∧ derivationInProof A ∈ 𝔥} × (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)
  have cm : ∀ X : matrixSymplecticGroup g ℚ, (∀ i : ι, (derivationInProof i.1.1 * X - X * derivationInProof i.1.1) i.2.1 i.2.2 = 0) → ∀ A ∈ 𝔥, A * X = X * A :=
    fun X h A hA => sub_eq_zero.1 ((Submodule.span_le (p := LinearMap.ker (LinearMap.mulRight ℚ X - LinearMap.mulLeft ℚ X))).2
      (by rintro _ ⟨a, B, b, rfl⟩; exact Matrix.ext fun i j => h (⟨B, valuationLePow_6.2 b, a⟩, (i, j))) (sp hA))
  have subringInProof_20 : ∀ X : matrixSymplecticGroup g ℚ, (∀ A ∈ 𝔥, A * X = X * A) → matrixInProof_23 ℝ X * ofRealIdentity τ = ofRealIdentity τ * matrixInProof_23 ℝ X := fun X h =>
    sub_eq_zero.1 (submoduleMembership_17 (U := ⊥) (fun A hA => by
      change matrixInProof_23 ℝ X * matrixInProof_23 ℝ A - matrixInProof_23 ℝ A * matrixInProof_23 ℝ X = 0
      rw [← matrixIdentity_79, ← matrixIdentity_79, h A hA, sub_self]) _ ad.2.2)
  have b1Impl : ∀ (i : ι) k, |kroneckerMapCast i.1.1 i.2 k| ≤ (2 * N : ℕ) := fun i k =>
    valuationLePow_6.1 (by push_cast; exact matrixPowBound i.1.2.1) _ _
  set P := (N + 2) ^ (2 * c₁ + 2) with hP
  have p1 : 2 * N + 2 ≤ (N + 2) ^ 2 := by nlinarith
  have p2 : (2 * N + 2) ^ c₁ ≤ P := by
    rw [hP, pow_add, pow_mul]
    exact (Nat.pow_le_pow_left p1 _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have p3Impl : 2 * N + 2 ≤ P := p1.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have primrecGtPair : n + n * (n * (P * P)) + P + 2 ≤ (N + 2) ^ c₂ := by
    have := h2 N
    rw [mul_comm 2, pow_mul, ← hP] at this
    have primrecGt : P ≤ P * P := Nat.le_mul_self P
    nlinarith [Nat.mul_le_mul_left n (show 1 ≤ P * P by omega)]
  let ι' := {φ : matrixSymplecticGroup g ℤ // Bd P φ ∧ ∀ A ∈ 𝔥, A * derivationInProof φ = derivationInProof φ * A}
  have E1Impl : matrixInProof_23 ℝ ε * matrixInProof_23 ℝ ε = matrixInProof_23 ℝ ε := by rw [← matrixIdentity_79, e1]
  have ex : ∀ φ : ι', ∃ y : ℤ, (y : ℝ) = (φ.1.map (Int.cast : ℤ → ℝ) * matrixInProof_23 ℝ ε).trace := fun φ =>
    MapTraceTraceTheory.isIntegralAlgebraMap φ.1 (matrixInProof_23 ℝ ε) (derivationInProof φ.1 * ε).trace (by
      rw [← toRDerivation]; change _ * (matrixInProof_23 ℝ _ * _) = matrixInProof_23 ℝ _ * _
      rw [← matrixIdentity_79, ← matrixIdentity_79, ← mul_assoc, ← e4 _ φ.2.2, mul_assoc, e1]) (by rw [← matrixEqTrace_5, matrixIdentity_79, ← toRDerivation]; rfl)
  choose y hy using ex
  obtain ⟨q, z, q1Impl, q2Impl, q3Impl, q4Impl⟩ := (cardFactorial_4 (ι ⊕ ι') (n + n * (n * (P * P)) + P)
    (Sum.elim (fun i => kroneckerMapCast i.1.1 i.2) fun φ k => φ.1 k.2 k.1) (Sum.elim 0 y) (by
      rintro (i | φ)
      · exact ⟨by simp; positivity, fun k => (b1Impl i k).trans (by exact_mod_cast (by omega))⟩
      · refine ⟨?_, fun k => (valuationLePow_6.1 φ.2.1 _ _).trans (by exact_mod_cast (by omega))⟩
        have := traceLeCard_5 l1 ad.1 E1Impl (by rw [← matrixIdentity_96, ← matrixIdentity_79, ← e2, matrixIdentity_79]; rfl) (subringInProof_20 ε e3Impl)
          (toRDerivation φ.1 ▸ subringInProof_20 _ φ.2.2) (iffCast.2 φ.2.1)
        rw [← hy] at this
        have k : 2 * |y φ| ≤ n + n * (n * (P * P)) := by exact_mod_cast this
        have := abs_nonneg (y φ)
        change |y φ| ≤ _
        push_cast; linarith [Int.natCast_nonneg P])).2 ⟨comapIffValuation_3 (matrixInProof_23 ℝ ε), by
      rintro (i | φ)
      · refine (row i.1.1 _ i.2).trans ?_
        rw [← toRDerivation]; change (matrixInProof_23 ℝ (derivationInProof i.1.1) * matrixInProof_23 ℝ ε - matrixInProof_23 ℝ ε * matrixInProof_23 ℝ (derivationInProof i.1.1)) _ _ = _
        rw [← matrixIdentity_79, ← matrixIdentity_79, e3Impl _ i.1.2.2]; simp
      · exact (castTrace φ.1 _).trans (hy φ).symm⟩
  have zeroLocusGt : ∀ z : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g → ℤ, (∀ i : ι, ∑ k, kroneckerMapCast i.1.1 i.2 k * z k = 0) →
      ∀ A ∈ 𝔥, A * derivationInProof (GaloisOrbitLemmas.G.detNeAlgebraMap z) = derivationInProof (GaloisOrbitLemmas.G.detNeAlgebraMap z) * A := fun z h => cm _ fun i =>
    (row i.1.1 (fun k => (z k : ℚ)) i.2).symm.trans (by exact_mod_cast h i)
  have le : (n + n * (n * (P * P)) + P + 2) ^ c₁ ≤ (N + 2) ^ (c₂ * c₁) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left primrecGtPair _
  refine ⟨q, GaloisOrbitLemmas.G.detNeAlgebraMap z, q1Impl, q2Impl.trans le, valuationLePow_6.2 fun i j => (q3Impl (i, j)).trans (by exact_mod_cast le), sub_eq_zero.1 ?_⟩
  have d1 : ∀ A ∈ 𝔥, A * (derivationInProof (GaloisOrbitLemmas.G.detNeAlgebraMap z) - (q : ℚ) • ε) = (derivationInProof (GaloisOrbitLemmas.G.detNeAlgebraMap z) - (q : ℚ) • ε) * A := fun A hA => by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, e3Impl A hA, zeroLocusGt z (fun i => by simpa using q4Impl (.inl i)) A hA]
  have d2 : ∀ φ : ι', (derivationInProof φ.1 * (derivationInProof (GaloisOrbitLemmas.G.detNeAlgebraMap z) - (q : ℚ) • ε)).trace = 0 := fun φ => by
    have k1Impl : (derivationInProof φ.1 * derivationInProof (GaloisOrbitLemmas.G.detNeAlgebraMap z)).trace = q * y φ :=
      (castTrace φ.1 fun k => (z k : ℚ)).symm.trans (by exact_mod_cast q4Impl (.inr φ))
    have k2Impl : (derivationInProof φ.1 * ε).trace = y φ := Rat.cast_injective (α := ℝ) (by
      rw [← matrixEqTrace_5, matrixIdentity_79, Rat.cast_intCast, hy, ← toRDerivation]; rfl)
    rw [mul_sub, mul_smul_comm, trace_sub, trace_smul, k1Impl, k2Impl, smul_eq_mul, sub_self]
  generalize derivationInProof (GaloisOrbitLemmas.G.detNeAlgebraMap z) - (q : ℚ) • ε = δ at *
  let f : (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g → ℚ) →ₗ[ℚ] ℚ := traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulRight ℚ δ ∘ₗ
    ⟨⟨GaloisOrbitLemmas.G.detNeAlgebraMap, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have d3 : (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ).trace = 0 := (Submodule.span_le (p := LinearMap.ker f)).2
    (by rintro _ ⟨w, w1Impl, w2Impl, rfl⟩
        exact d2 ⟨GaloisOrbitLemmas.G.detNeAlgebraMap w, valuationLePow_6.2 fun i j => (w1Impl (i, j)).trans (by exact_mod_cast p2), zeroLocusGt w w2Impl⟩)
    ((cardFactorial_4 ι (2 * N) (fun i => kroneckerMapCast i.1.1 i.2) 0 fun i => ⟨by simp, b1Impl i⟩).1 (comapIffValuation_3 (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ)) fun i => by
      refine (row i.1.1 _ i.2).trans ?_
      have s := ad.2.1 _ i.1.2.2
      have k := congrArg transpose (d1 _ i.1.2.2)
      have hJImpl := J_squared (Fin g) ℚ
      rw [transpose_mul, transpose_mul] at k
      unfold SubringIsHomogeneousOneData at s
      change (derivationInProof i.1.1 * (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ) - J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * derivationInProof i.1.1) _ _ = 0
      generalize derivationInProof i.1.1 = A at *
      generalize J (Fin g) ℚ = j at *
      rw [show A * (j * δᵀ * j) - j * δᵀ * j * A = 0 by
        linear_combination (norm := noncomm_ring) j * k * j - j * δᵀ * s - j * s * j * δᵀ * j + hJImpl * A * j * δᵀ * j
          + j * Aᵀ * hJImpl * δᵀ * j]
      rfl)
  refine injectiveMatrix_2 (K := ℝ) (((zIdentity_24 l1 ad.1 (subringInProof_20 δ d1)).2 ?_).trans matrixEqZero_18.symm)
  have := matrixEqTrace_5 (K := ℝ) (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ)
  rw [d3, matrixIdentity_79, matrixIdentity_79, matrixIdentity_79, matrixIdentity_96, Rat.cast_zero] at this
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc]; exact this
end OptimalSubvarieties.ThetaGaloisOrbits.G
end
section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv FamImpl kroneckerMapCast_2 kroneckerMapCast spanInsert submoduleInProof_67 Dd mulAutConj valuationStrictBound ArithmeticSubmoduleMatrixCondition SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem frameInProof.elimGt_9 (F : frameInProof) (evalIdentity_55 : ContainsSpecialLinearLieCondition) (g r : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hB₀ : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀)
    (hc₀ : c⁻¹ ≤ SiegelOptimalBounds.E 1 R₀) : ∃ e : ℕ, e ≤ SiegelOptimalBounds.E 11 R₀ ∧ ∀ (a : Bool → Pt (g + r)) (N : ℕ), (∀ j, MorGtSubmoduleCondition c (a j)) →
    TotalDegreeCondition (closedBallMembership ⊥ (powIdentity_2 a)) N → ∃ 𝔮, TotalDegreeCondition 𝔮 ((N + 2) ^ e) ∧ OptimalSubvarieties.subDep (a true) ≤ 𝔮 ∧ 𝔮 ≤ closedBallMembership ⊥ (a true) ∧
      ∀ T : Bool → Pt (g + r), (∀ j, T j ∈ detEqUniv g r) → OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ (powIdentity_2 a)) (powIdentity_2 T) → grImpl (T true) ∈ OptimalSubvarieties.integralBound (OptimalSubvarieties.subDep (a true)) := by
  obtain ⟨e, hEvalIdentityAddBound, evalIdentity_55⟩ := evalIdentity_55 (g + g) (r + r) c hc _ (hB₀.E 1) (MixedSiegelBounds.R.addBound_37 hB₀ hg₀ hg₀) (MixedSiegelBounds.R.addBound_37 hB₀ hr₀ hr₀) hc₀
  rw [SiegelOptimalBounds.addIdentity_3] at hEvalIdentityAddBound
  refine ⟨e, hEvalIdentityAddBound, fun a N ha sz => ?_⟩
  obtain ⟨m, gb⟩ := F.fromRowsEq fun j => (ha j).1
  have ad := F.lieIffLie m subInProof_68
  obtain ⟨h, _, h1, h2, -⟩ := evalIdentity_55 _ _ N (((F.hCardBound_3 g r g r).1 _ _).2.1 c (ha false) (ha true)) ad sz
  have b1Impl : grImpl (powIdentity_2 a) ∈ OptimalSubvarieties.integralBound (matrixInProof_484 (OptimalSubvarieties.subDep (a true))) := algebraMapIff_5.2 fun l => by
    rw [gb, mulIdentityEq _ (map_zero l)]
    exact ⟨mulIdentitySubmatrixApplyEq _ _ _, mulIdentitySubmatrixApplyEq _ _ _, by rw [mulIdentitySubmatrixApplyEq, if_pos rfl]; exact algebraMapIff_5.1 (F.subDep_2 (ha true).1).2.2 l⟩
  have b2Impl : lieInProof_2 ⊥ (powIdentity_2 a) ≤ matrixInProof_484 (OptimalSubvarieties.subDep (a true)) := sup_le (F.subDepLeU m b1Impl) (botBound _)
  let 𝔮 : Lie (g + r) := lieInProof_8 (fun A => ∃ Y ∈ closedBallMembership ⊥ (powIdentity_2 a) ⊓ matrixInProof_484 ⊤, constantCoeffEqAdd true true Y = A) ⟨0, zero_mem _, rfl⟩
    (by rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩; exact ⟨_, add_mem h k, rfl⟩)
    (by rintro c _ ⟨Y, h, rfl⟩; exact ⟨_, LieSubalgebra.smul_mem _ c h, rfl⟩) (by
      rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩
      exact ⟨_, wMembership h k, by rw [subIdentity_42, mulIdentity_71, mulIdentity_71, h.2.1, k.2.1]; simp⟩)
  have q1Impl : ∀ Y ∈ closedBallMembership ⊥ (powIdentity_2 a), constantCoeffEqAdd true true Y ∈ 𝔮 := fun Y hY => by
    obtain ⟨y1Impl, y2⟩ := lieIff.1 hY
    obtain ⟨d, y2⟩ := aevalIff_7.1 y2
    refine ⟨mvPolynomialIdentity_20 fun j => constantCoeffEqAdd j j Y, ⟨lieIff.2 ⟨fun b hb => ?_, aevalIff_7.2 ⟨d, coneCondition_3 y2.constantCoeffEqAdd⟩⟩, mulIdentitySubmatrixApplyEq _ _ _, mulIdentitySubmatrixApplyEq _ _ _,
      trivial⟩, mulIdentitySubmatrixApplyEq _ _ _⟩
    obtain ⟨k1Impl, k2Impl, -⟩ := b2Impl hb
    obtain ⟨k3, k4, -⟩ := b2Impl (y1Impl b hb)
    refine (congrArg (· ∈ lieInProof_2 ⊥ (powIdentity_2 a)) (yEqZ fun s t => ?_)).mpr (y1Impl b hb)
    rw [subIdentity_42, mulIdentity_202, mulIdentity_330]
    cases s <;> cases t
    · rw [subIdentity_42, mulIdentity_71, mulIdentity_71, k1Impl, k2Impl]; simp
    · rw [k1Impl, k3]; simp
    · rw [k2Impl, k4]; simp
    · rw [subIdentity_42, mulIdentity_71, mulIdentity_71, k1Impl, k2Impl]; simp
  refine ⟨𝔮, ⟨1, baseVarInProof_6, ?_⟩, F.subDepLeU (ha true).1 (algebraMapIff_5.2 fun l => ?_), ?_, fun T hT k => ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    have y1Impl : Y ∈ Submodule.span ℚ (Set.range fun k => derivationInProof (h k)) := aMemU (K := ℂ) (Submodule.span_le.2
      (by rintro _ ⟨k, rfl⟩; exact submoduleMatrixMembership (Submodule.subset_span ⟨k, rfl⟩)) (h2.le (toCMemIntegralBound_2 hY.1)))
    refine (Submodule.mem_comap (f := msInProof_2 true true)).1 (Submodule.span_le.2 ?_ y1Impl)
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨q1Impl _ (aMemU (K := ℂ) (U := (closedBallMembership ⊥ (powIdentity_2 a)).toSubmodule)
      (h2.ge (Submodule.subset_span ⟨k, rfl⟩))), constantCoeffEqAdd true true (h k), fun i j => by exact_mod_cast (h1 k _ _).1,
      (xIdentity_13 _).symm⟩
  · have := q1Impl _ (algebraMapIff_5.1 ad.2.2 l)
    rwa [gb, mulIdentityEq _ (map_zero l), mulIdentitySubmatrixApplyEq, if_pos rfl] at this
  · rintro _ ⟨Y, hY, rfl⟩
    have := integralBoundMembership_11 (integralBoundLeLinearMap b2Impl (F.mulMemIntegralBound m subInProof_68 (toCMemIntegralBound_2 hY.1)))
    rw [gb, subIdentity_42, mulIdentity_202, mulIdentity_330] at this
    exact F.aMembership_24 (ha true).1 subInProof_68 (aevalIff_7.2 ((aevalIff_7.1 (lieIff.1 hY.1).2).imp fun _ h => h.constantCoeffEqAdd true))
      (integralBoundLeLinearMap (le_sup_left.trans (F.lieLeL (ha true).1 subInProof_68)) this)
  · have := integralBoundMembership_11 (F.mvPolynomialEqAdjoin m k b1Impl)
    rwa [(F.fromRowsEq hT).2, mulIdentitySubmatrixApplyEq, if_pos rfl] at this
end OptimalSubvarieties.ThetaGaloisOrbits.G
end
section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv FamImpl kroneckerMapCast_2 kroneckerMapCast spanInsert submoduleInProof_67 Dd mulAutConj valuationStrictBound ArithmeticSubmoduleMatrixCondition SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem frameInProof.morGtMemSubmoduleMatrix (F : frameInProof) (lieInProof_5 : IsSymmSubDepCondition) (ms : ContainsSpecialLinearLieCondition_4) (g r : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hB₀ : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀)
    (hc₀ : c⁻¹ ≤ SiegelOptimalBounds.E 1 R₀) : ∃ e : ℕ, e ≤ SiegelOptimalBounds.E 11 R₀ ∧ ∀ (𝔮 : Lie (g + r)) a N,
    MorGtSubmoduleCondition c a → OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 a → TotalDegreeCondition 𝔮 N → ∃ (q : ℕ) (v₀ : OptimalSubvarieties.subringInProof_9 g r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)), 0 < q ∧
      q ≤ (N + 2) ^ e ∧ Bd ((N + 2) ^ e : ℕ) v₀ ∧ SubmoduleSpanCondition 𝔥.toSubmodule ((N + 2) ^ e) ∧ SubmoduleSpanCondition B ((N + 2) ^ e) ∧
      (∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B) ∧ (∀ A ∈ 𝔥, ∃ A' ∈ 𝔮, coeffMembership A' = A) ∧ (∀ b ∈ B, ∃ S, analyticAtIdentity 0 0 b S ∈ 𝔮) ∧
      ∀ T, OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T → SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 (rankLeMinpoly T) ∧ morGt T - matrixInProof_23 ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ submoduleMatrix_6 ℝ B := by
  obtain ⟨e, hEvalIdentityAddBound, ms⟩ := ms g r c hc _ (hB₀.E 1) (SiegelOptimalBounds.cardLeMinpoly 1 hg₀) (SiegelOptimalBounds.cardLeMinpoly 1 hr₀) hc₀
  rw [SiegelOptimalBounds.addIdentity_3] at hEvalIdentityAddBound
  refine ⟨e, hEvalIdentityAddBound, fun 𝔮 a N red ad sz => ?_⟩
  obtain ⟨q, v₀, s₀, 𝔩, q1Impl, q2Impl, s1, v1, -, cjImpl, w1Impl, w2Impl, hValueNeZero_39, p1', -⟩ := ms 𝔮 a N red (F.inlEqMvPolynomial ad) sz
  obtain ⟨p, d, A0Impl, powerSeries⟩ := F.g0Impl ((q : ℚ)⁻¹ • v₀.map Int.cast) ((s1.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have tr := fun T (h : OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T) => (((F.modelInProof_3 g r _ (F.modelInProof_3 g r _ p).1).2.2.2 _ _ (nonsingInvNonsingInvMulAssoc d cjImpl)).2.2 T h.1).2.1 h
  obtain ⟨triImpl, le, eq, -⟩ := (lieInProof_5 g r a ad.1).2.2.1 𝔩 (tr a ad).2.1 w1Impl
  have mem : ∀ A ∈ valuationBound_7 𝔩, ∀ v ∈ valuationEqOne_3 𝔩, _ ∈ 𝔮 := fun A hA v hvImpl => A0Impl A v 0 (triImpl.1 A hA) ▸
    (cjImpl _).1 (le ((((F.m1 g r).2.2.2 false _ _ _ triImpl).1 _).2 ⟨0, fun _ => rfl, A, hA, v, hvImpl, 0, zero_mem _, rfl⟩))
  refine ⟨q, v₀, _, _, q1Impl, q2Impl, valuationLePow_6.2 (by exact_mod_cast v1), hValueNeZero_39, p1', triImpl.2.2.1,
    fun A hA => ⟨_, mem A hA 0 (zero_mem _), F.coeffMembershipEqB _ _ _ _⟩, fun b hb => ?_, fun T h => ?_⟩
  · have := mem 0 (zero_mem _) b hb
    rw [Matrix.zero_mul, sub_zero] at this
    exact ⟨_, this⟩
  · obtain ⟨t1, -, t3Impl, univPiFinset⟩ := powerSeries T h.1
    have := ((lieInProof_5 g r _ t1).2.1 _ _ _ triImpl).1.1 ((congrArg (OptimalSubvarieties.IntegralIdentityLogCondition · _) (eq (w2Impl ad))).mp (tr T h))
    rw [t3Impl, univPiFinset] at this
    exact ⟨this.1, this.2.1⟩
theorem existsCastMatrixCoeffMembership (F : frameInProof) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (lieInProof_5 : IsSymmSubDepCondition) (ms : ContainsSpecialLinearLieCondition_4) (evalIdentity_55 : ContainsSpecialLinearLieCondition) (cardFactorial_4 : ContainsSpecialLinearCardCondition_15) (g r : ℕ) {c₀ : ℝ}
    (hc : 0 < c₀) (R₀ : ℕ) (hB₀ : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (hc₀ : c₀⁻¹ ≤ SiegelOptimalBounds.E 1 R₀) : ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 20 R₀ ∧
    ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid (g + r)) π 𝒯 (R : G) (N : ℕ), MemBaseVarCoeffMembershipData ρ π 𝒯 →
    (castMatrix ℚ (ρ true R) - 1) * (castMatrix ℚ (ρ true R) - 1) = 0 → SubringIsHomogeneousOneData (castMatrix ℚ (ρ true R) - 1) → coeffMembership (castMatrix ℚ (ρ true R) - 1) ≠ 0 →
    ∀ a ∈ 𝒯, (∀ j, MorGtSubmoduleCondition c₀ (a j)) → TotalDegreeCondition (closedBallMembership ⊥ (powIdentity_2 a)) N → (∀ T ∈ 𝒯, OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ (powIdentity_2 a)) (powIdentity_2 T)) → ∀ s ∈ 𝒯,
    (∀ γ, castMatrix ℚ (ρ true (γ * R * γ⁻¹)) - 1 ∈ closedBallMembership (subInProof_28 r) (s true)) → ∃ N' ≤ (N + 2) ^ c, CutOutInWeightImpl N' (s true) := by
  obtain ⟨c₁, hCardFactorialCardBound, continuousLinearMapProj⟩ := F.elimGt_9 evalIdentity_55 g r hc R₀ hB₀ hg₀ hr₀ hc₀
  obtain ⟨c₂, hMatrixMembershipLie, matrixMembership⟩ := F.morGtMemSubmoduleMatrix lieInProof_5 ms g r hc R₀ hB₀ hg₀ hr₀ hc₀
  obtain ⟨c₃, hDerivationIdentityCardFactorial, hDerivationIdentityCardFactorial_2⟩ := derivationIdentity_120 F.l1 cardFactorial_4 g R₀ hB₀ hg₀
  have hPolynomialIdentityIdentity_8 := MixedSiegelBounds.R.cardBound_78 hB₀ hg₀
  obtain ⟨c₄, hValuationIdentityCard, valuationIdentity_7⟩ := MixedSiegelBounds.R.cEqPow (Fintype.card (idealMvPowerSeries_2 g) + 1) (((c₁ + 2) * c₂ + 2) * (c₃ + 1) * 4)
  refine ⟨c₄, (by refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 11) hB₀ ?_) (by norm_num); rw [hValuationIdentityCard]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)),
    fun G _ ρ π 𝒯 R N D r1 r2 addBound a ha red sz ad s hs nu => ?_⟩
  have m := D.mem
  obtain ⟨𝔮, z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts⟩ := continuousLinearMapProj a N red sz
  have aMembership : ∀ T ∈ 𝒯, OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 (T true) := fun T h =>
    ⟨m T h _, fun A hA => (lieIff.1 (powMemAddSubmonoid hA)).2, integralBoundLeLinearMap z2Impl (finCasesExacts T (m T h) (ad T h))⟩
  obtain ⟨q, v₀, 𝔥, B, q0, q1Impl, bv, s1, s2, hb, h1, h2, h3⟩ := matrixMembership 𝔮 _ _ (red true) (aMembership a ha) z1Impl
  have analyticAtGtPolynomial : ∀ γ δ, castMatrixMatrix ℚ (ρ true γ) (castMatrix ℚ (ρ true δ) - 1) = castMatrix ℚ (ρ true (γ * δ * γ⁻¹)) - 1 := fun γ δ => by
    rw [castMatrixIdentity_5, map_mul, map_mul, map_inv]
  have existsIsUnitFactorial_2 : ∀ δ, coeffMembership (castMatrix ℚ (ρ true δ) - 1) = castMatrix ℚ (π true δ) - 1 := fun δ => by
    rw [coeffMembershipIdentity_3, coeffMembershipEqOne, castMatrix, castMatrix, (D.baseVarInProof_4 true δ).2]; rfl
  have mulIdentity_5 : ∀ γ, ConeCondition 0 (castMatrix ℚ (ρ true (γ * R * γ⁻¹)) - 1) := fun γ => analyticAtGtPolynomial γ R ▸ ConeCondition.AdImpl
    ⟨r2, by rw [sub_mul, castMatrixIdentity_4 (D.baseVarInProof_4 true R).1]; simp⟩ (D.baseVarInProof_4 true γ).1
  have x2Impl : ∀ γ, (castMatrix ℚ (π true (γ * R * γ⁻¹)) - 1) * (castMatrix ℚ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← existsIsUnitFactorial_2, ← coeffMembershipIdentity_4 (mulIdentity_5 γ) (mulIdentity_5 γ), ← analyticAtGtPolynomial, ← mulIdentity_98, r1, valueEqZero_325]; rfl
  have hCastMatrixIdentity_3 : ∀ γ, (castMatrix ℝ (π true (γ * R * γ⁻¹)) - 1) * (castMatrix ℝ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← matrixEqCastMatrix_3, ← matrixIdentity_79, x2Impl, matrixEqZero_18]
  have xs : ∀ γ, SubringIsHomogeneousOneData (castMatrix ℚ (π true (γ * R * γ⁻¹)) - 1) := fun γ => by
    obtain ⟨_, _, h, -⟩ := F.coeffMembershipIdentity_6 (mulIdentity_5 γ)
    rwa [existsIsUnitFactorial_2] at h
  obtain ⟨𝒰, u1, primrecGtUnpair⟩ := toSubmoduleEqSubmodule D.pure R x2Impl xs
  have matrixMvPolynomial : ∀ T ∈ 𝒯, ofRealIdentity (rankLeMinpoly (T true)) ∈ submoduleInProof_2 (SiegelModularVarieties.subDep (rankLeMinpoly (a true))) := fun T h =>
    xMemSubmodule_4 (integralBoundLeLinearMap (le_sup_left.trans (F.lieBound_2 logLeMul (m a ha _) subInProof_68)) (finCasesExacts T (m T h) (ad T h))) (F.coeffMembershipEqMatrix (m T h _))
  have ja : ∀ δ, castMatrixMatrix ℝ (π true δ) (ofRealIdentity (rankLeMinpoly (a true))) ∈ submoduleInProof_2 (SiegelModularVarieties.subDep (rankLeMinpoly (a true))) := fun δ => by
    have := matrixMvPolynomial _ (D.adjoinLeSubmodule δ a ha)
    rwa [F.actIdentity_3 (m a ha _) (D.baseVarInProof_4 true δ).1 (D.baseVarInProof_4 true δ).2, (toRIdentity F.l2Impl _ (τ := rankLeMinpoly _) (m a ha _).2).2] at this
  have sumLeMul : SiegelModularVarieties.SubSubmoduleCondition 𝒰 (rankLeMinpoly (a true)) := primrecGtUnpair _ ⟨a, ha, rfl⟩
  have evalEqOne : SiegelModularVarieties.SubSubmoduleCondition 𝒰 (rankLeMinpoly (s true)) := primrecGtUnpair _ ⟨s, hs, rfl⟩
  obtain ⟨ε, 𝔨, E, k1Impl, k2Impl, e3Impl, e4, hk, sk, matrixIdentityEqToP, w1Impl⟩ := mulEqToSubmodule F.l1 logLeMul addBound_3 dimInProof_3 u1 (by rintro _ ⟨γ, rfl⟩; exact x2Impl γ) sumLeMul evalEqOne
    (by rintro _ ⟨γ, rfl⟩
        refine idealEqLog logLeMul sumLeMul.1 (addSubgroupMembership_6 ?_)
        rw [matrixEqCastMatrix_3, (mulMemOfReal (hCastMatrixIdentity_3 γ) _).1, ← map_inv]; exact sub_mem (ja _) (ja _))
    (by rintro _ ⟨γ, rfl⟩; have := F.coeffMembershipMemSubDep logLeMul (m s hs _) submoduleSpanInduction_2 (nu γ); rwa [existsIsUnitFactorial_2] at this) (matrixMvPolynomial s hs) (h3 _ (aMembership a ha)).1
    fun A hA => by obtain ⟨A', x, rfl⟩ := h1 A hA; exact F.coeffMembershipMemSubDep logLeMul (m a ha _) subInProof_68 (powMemAddSubmonoid x)
  obtain ⟨q₁, e, p0, p1, be, he⟩ := hDerivationIdentityCardFactorial_2 𝔥 _ _ ε (h3 _ (aMembership a ha)).1 (submoduleSpanMono_4 s1 (powBoundInProof_29 N c₁ c₂)) E.idem E.adj e3Impl e4
  have K1 := powBoundInProof_29 N ((c₁ + 2) * c₂) (c₃ + 1)
  have K2 := (Nat.pow_le_pow_right (n := (N + 2) ^ ((c₁ + 2) * c₂) + 2) (by omega) (Nat.le_succ c₃)).trans K1
  have subgroupInProof_7 := (powBoundInProof_29 N c₁ c₂).trans ((Nat.le_add_right _ 2).trans ((Nat.le_self_pow (Nat.succ_ne_zero c₃) _).trans K1))
  have IntermediateFieldSubgroupEquiv := valuationIdentity_7 N
  rw [pow_mul] at IntermediateFieldSubgroupEquiv
  have K0 : 0 < (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) := by positivity
  generalize (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) = K at K1 K2 subgroupInProof_7 IntermediateFieldSubgroupEquiv K0
  refine ⟨_, le_trans ?_ IntermediateFieldSubgroupEquiv, univInProof_3 q0 p0 K0 (xLePow be (Nat.cast_le.2 K2)) (xLePow bv (Nat.cast_le.2 subgroupInProof_7)) he
    (submoduleSpanMono_4 s1 subgroupInProof_7) (submoduleSpanMono_4 s2 subgroupInProof_7) E.idem E.adj e3Impl hb hk sk (fun b h => ?_) matrixIdentityEqToP (h3 _ (aMembership s hs)).2 w1Impl ?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (p1.trans K2) (q1Impl.trans subgroupInProof_7))).trans_eq (by ring)
  · obtain ⟨b₁, y1Impl, y2⟩ := mulEqSubring F.l1 sumLeMul (fun x hx => hb x (k1Impl hx))
      (fun w hw => submoduleMatrixMembership_3 (U := 𝔥.toSubmodule) hb _ (h3 _ (aMembership a ha)).1.2.2 _ (submoduleMatrixMembership hw)) b h
    have hRLeY := E.kill _ (matrixInProof_23 ℝ (b - b₁)) fun x hx => by rw [← matrixIdentity_79, y2 x hx, matrixEqZero_18]
    have maxInProof : matrixInProof_23 ℝ ε * matrixInProof_23 ℝ b₁ - matrixInProof_23 ℝ b₁ = 0 := matrixMemV (matrixInProof_89 (matrixInProof_23 ℝ ε) - LinearMap.id) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change matrixInProof_23 ℝ ε * matrixInProof_23 ℝ (x * w) - matrixInProof_23 ℝ (x * w) = 0
      rw [matrixIdentity_79, ← Matrix.mul_assoc, E.unit (matrixInProof_23 ℝ x) (toRMemSubmodule_2 hx), sub_self]) b₁ y1Impl
    rw [matrixIdentity_100, Matrix.mul_sub, sub_eq_zero.1 maxInProof, ← matrixIdentity_79, sub_eq_zero] at hRLeY
    rw [injectiveMatrix_2 hRLeY]
    have z0 : analyticAtIdentity 0 0 (0 : OptimalSubvarieties.subringInProof_9 g r ℚ) 0 = 0 := by simpa using (F.addIdentity_129 (-1) 0 0 (0 : OptimalSubvarieties.subringInProof_9 g r ℚ) 0 0 0).symm
    let f : OptimalSubvarieties.subringInProof_9 g r ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ := ⟨⟨fun v => analyticAtIdentity 0 0 v 0, fun v v' => by
      simpa using (F.addIdentity_129 1 0 0 v v' 0 0).symm⟩, fun t v => by simpa [z0] using (F.addIdentity_129 t 0 0 0 v 0 0).symm⟩
    refine (Submodule.span_le (p := (lieInProof_2 (subInProof_28 r) (s true)).toSubmodule.comap f)).2 ?_ y1Impl
    rintro _ ⟨x, hx, w, hw, rfl⟩
    refine (Submodule.span_le (p := (lieInProof_2 (subInProof_28 r) (s true)).toSubmodule.comap (f ∘ₗ matrixInProof_60 w))).2 ?_ (u1.le hx)
    rintro _ ⟨γ, rfl⟩
    obtain ⟨S, t1⟩ := h2 w hw
    obtain ⟨S', t2⟩ := F.lieMembership (m a ha _) (powMemAddSubmonoid t1)
    have notBallCountable := existsTop_2 F D submoduleSpanInduction_2 hs a ha
    have t3Impl := neg_mem (normalizerIffMul_2.1 (sup_le ((F.subDepIff notBallCountable.1 notBallCountable.2.1).1 notBallCountable) (botBound _) t2) _ fun δ => by
      rw [analyticAtGtPolynomial δ (γ * R * γ⁻¹), show δ * (γ * R * γ⁻¹) * δ⁻¹ = δ * γ * R * (δ * γ)⁻¹ by group]; exact nu _) 1
    obtain ⟨v, S'', -, -, univPiFinset⟩ := F.coeffMembershipIdentity_6 (mulIdentity_5 γ)
    rw [map_one, xIdentity_13, neg_sub, univPiFinset, existsIsUnitFactorial_2, F.mulEqAdd_4 _ _ _ _ _ _ (xs γ) filterUpwardsEventuallyGeAtTopGt] at t3Impl
    simp only [mul_zero, zero_mul, sub_zero, Matrix.zero_mul, zero_smul, add_zero, neg_zero] at t3Impl
    obtain ⟨_, ltOfLeOfNeSubAddCancel⟩ := F.lieMembership (m s hs _) t3Impl
    exact F.lieMembership_2 (m s hs _) ltOfLeOfNeSubAddCancel
  · obtain ⟨y1Impl, y2⟩ := toRIdentity F.l2Impl (π true (1 * R * 1⁻¹)) evalEqOne.1
    have hRLeY : castMatrix ℝ (π true (1 * R * 1⁻¹)) - 1 ∈ submoduleInProof_2 𝒰 := matrixEqCastMatrix_3 (K := ℝ) _ ▸ toRMemSubmodule_2 (u1.ge (Submodule.subset_span ⟨1, rfl⟩))
    have maxInProof := neg_mem (submoduleMembership_17 evalEqOne.2.2 _ hRLeY)
    rw [neg_sub] at maxInProof
    refine ⟨_, ⟨y1Impl, submoduleBound k2Impl (addSubgroupMembership_6 ?_)⟩, fun h => addBound ?_⟩
    · rw [y2, (mulMemOfReal (hCastMatrixIdentity_3 1) _).2]
      exact add_mem (nsmul_mem maxInProof 2) (submoduleMembership_28 (fun _ a _ b => wMembership a b) _ hRLeY _ maxInProof)
    · rw [h, castMatrixMatrix] at y2
      have ofRealInv := (zIdentity_24 F.l1 evalEqOne.1 (z := castMatrix ℝ (π true (1 * R * 1⁻¹)) - 1) (by
        have i := castMatrixEqOne_2 (R := ℝ) (π true (1 * R * 1⁻¹))
        generalize castMatrix ℝ (π true (1 * R * 1⁻¹))⁻¹ = t' at y2 i
        generalize castMatrix ℝ (π true (1 * R * 1⁻¹)) = t at y2 i
        linear_combination (norm := noncomm_ring) -(y2 * t) - t * ofRealIdentity (rankLeMinpoly (s true)) * i)).2 (by
          rw [eq_neg_of_add_eq_zero_left (submoduleInProof_147 logLeMul evalEqOne.2.1 hRLeY), neg_mul, mul_assoc (J (Fin g) ℝ), hCastMatrixIdentity_3]; simp)
      rw [← matrixEqCastMatrix_3, ← matrixEqZero_18] at ofRealInv
      rw [existsIsUnitFactorial_2]; simpa using injectiveMatrix_2 ofRealInv
theorem redArithmeticAction (F : frameInProof) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (red : N.ArithmeticActionPolynomialIdentity) (lieInProof_5 : IsSymmSubDepCondition) (ms : ContainsSpecialLinearLieCondition_4) (evalIdentity_55 : ContainsSpecialLinearLieCondition) (cardFactorial_4 : ContainsSpecialLinearCardCondition_15) : ContainsSpecialLinearCoeffCondition :=
  fun g r R₀ hB₀ hg₀ hr₀ => by
  obtain ⟨c₀, hc, hc₀, red⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀⁻¹ ≤ SiegelOptimalBounds.E 1 R₀ ∧ ∀ τ ∈ pNeEval g, ∃ γ : submoduleAddSubmonoid g, MatrixIsSymmHermiteHermiteData c₀ (arithmeticActionImpl γ.1 τ) :=
    ⟨1 / N.polynomialIdentity g, by unfold N.polynomialIdentity; positivity, by
      rw [one_div, inv_inv]; exact Nat.cast_le.2 (by refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hB₀ ?_) (by norm_num); unfold N.polynomialIdentity; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)),
      fun τ h => ((red g).1 τ h).imp fun _ => (red g).2 _⟩
  obtain ⟨c, hPolynomialIdentityIdentity_2, e0⟩ := existsCastMatrixCoeffMembership F logLeMul addBound_3 dimInProof_3 lieInProof_5 ms evalIdentity_55 cardFactorial_4 g r hc R₀ hB₀ hg₀ hr₀ hc₀
  refine ⟨c, hPolynomialIdentityIdentity_2, fun G _ ρ π 𝒯 R N D r1 r2 addBound a ha sz ad s hs nu => ?_⟩
  choose α hα hr using fun j => (F.maxLeMaxRightMap g r).2.2.2.2.2.2 c₀ red (a j) (D.mem a ha j)
  obtain ⟨π', D'⟩ := F.idealEqK D hα
  obtain ⟨δ, d1, -, -, mulLePow⟩ := F.symDistinct hα
  have c := F.derivationArithmeticAction (𝔲 := ⊥) (F.fromRowsEq (D.mem a ha)).1 d1
  rw [mulLePow a (D.mem a ha)] at c
  have e : ∀ x : submoduleAddSubmonoid (g + r), derivationInProof (x.1 - 1) = castMatrix ℚ x - 1 := fun x => by
    have := map_sub (Int.castRingHom ℚ).mapMatrix x.1 1
    rw [map_one] at this; exact this
  have mulIdentity_5 : ConeCondition 0 (castMatrix ℚ (ρ true R) - 1) := ⟨by
    have h := congrArg (Int.castRingHom ℚ).mapMatrix r2
    rw [map_add, map_mul, map_mul, map_zero, show (Int.castRingHom ℚ).mapMatrix (J _ ℤ) = J _ ℚ by
      ext (i | i) (j | j) <;> simp [J, one_apply]] at h
    rw [← e]; exact h, by rw [sub_mul, castMatrixIdentity_4 (D.baseVarInProof_4 true R).1]; simp⟩
  obtain ⟨N', n1, n2Impl⟩ := e0 G _ π' _ R N D' (by
      rw [mulIdentity_186, ← castMatrixIdentity_5, ← mulIdentity_98, ← e, ← GaloisOrbitLemmas.G.mulIdentity_12, r1, show derivationInProof 0 = 0 from Matrix.map_zero _ Int.cast_zero,
        valueEqZero_325]) (by rw [mulIdentity_186, ← castMatrixIdentity_5]; exact transposeTransposeMul _ _ mulIdentity_5.1) (fun h => addBound (by
      obtain ⟨α₀, e0⟩ := F.coeffMembershipIdentity_12 (hα true)
      rw [mulIdentity_186, ← castMatrixIdentity_5, coeffMembershipIdentity_8 mulIdentity_5 (hα true) e0] at h
      have := congrArg (castMatrixMatrix ℚ α₀⁻¹) h
      rw [xIdentity_18, valueEqZero_325, ← e] at this
      rw [← sub_eq_zero, ← coeffMembershipEqOne (r := r)]
      ext i j
      exact Int.cast_eq_zero.1 (congrFun (congrFun this i) j))) _ ⟨a, ha, rfl⟩ hr ((F.algebraicIndependentEqZero d1 c).1 _ sz)
    (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (OptimalSubvarieties.IntegralIdentityLogCondition _) (mulLePow P (D.mem P hP))).mp (((F.algebraicIndependentEqZero d1 c).2 _).2 (ad P hP)))
    _ ⟨s, hs, rfl⟩ fun γ => by
      rw [mulIdentity_186, ← castMatrixIdentity_5]
      refine (iffDerivationCastMatrix (F.derivationArithmeticAction (D.mem s hs true) (hα true)) _).1 (F.aMembership_17 (D.mem s hs true) submoduleSpanInduction_2
        (aevalIff_7.2 ⟨0, ?_⟩) (e _ ▸ nu γ))
      rw [map_mul, map_mul, map_inv, ← castMatrixIdentity_5]; exact mulIdentity_5.AdImpl (D.baseVarInProof_4 true γ).1
  exact ⟨α true, N', hα true, by exact_mod_cast n1, n2Impl⟩
end OptimalSubvarieties.ThetaGaloisOrbits.G
end
section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv FamImpl kroneckerMapCast_2 kroneckerMapCast spanInsert submoduleInProof_67 Dd mulAutConj valuationStrictBound ArithmeticSubmoduleMatrixCondition SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem cardBoundCard (F : frameInProof) (logLeMul : ModelSequenceOfBlowupsCondition) (lieInProof_5 : IsSymmSubDepCondition) : ContainsSpecialLinearSubCondition_2 := fun g r R₀ hB₀ hg₀ _ => by
  have hPolynomialIdentityIdentity_8 := MixedSiegelBounds.R.cardBound_78 hB₀ hg₀
  obtain ⟨c, hCard_10, hc⟩ := MixedSiegelBounds.R.cEqPow ((Fintype.card (idealMvPowerSeries_2 g) + 2) ^ 10) (2 * 10)
  refine ⟨c, (by refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hB₀ ?_) (by norm_num); rw [hCard_10]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)),
    fun X 𝔲 u T h ⟨γ, N, hγ, hN, e, 𝔨, B, v₀, inlInr_2, e1, e2, _, bv, sk, s1, s2, k1Impl, k2Impl, matrixIdentityEqToP, hvImpl, w1Impl, w2Impl⟩ => ?_⟩
  have m := (F.arithmeticActionIdentity_24 h hγ).1
  have ii := F.arithmeticActionEqX h hγ
  generalize arithmeticActionImpl γ.1 T = T₁ at k2Impl matrixIdentityEqToP hvImpl w1Impl w2Impl m ii
  have triImpl : ConstVarSaturationData 𝔨 B (subInProof_131 B) := ⟨sk, fun S hS => submoduleSpanInduction_2 S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (k1Impl a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, A0Impl, powerSeries⟩ := F.g0Impl ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := powerSeries T₁ m
  obtain ⟨𝔫, c1⟩ := existsLieMulAdd d (OptimalSubvarieties.mk false 𝔨 B (subInProof_131 B))
  obtain ⟨hAckBound_7, c2⟩ := existsDerivation γ⁻¹ 𝔫
  have submoduleMatrix : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 inlInr_2.ne'
  have un : ∀ {κ : Type} (b : Matrix (idealMvPowerSeries_2 g) κ ℚ), derivationInProof e * b = N • b → ((N : ℝ)⁻¹ • matrixInProof_23 ℝ (derivationInProof e)) * matrixInProof_23 ℝ b - matrixInProof_23 ℝ b = 0 :=
    fun b k => by
      rw [Matrix.smul_mul, ← matrixIdentity_79, k, ← Nat.cast_smul_eq_nsmul ℚ, matrixIdentity_131, Rat.cast_natCast, smul_smul,
        inv_mul_cancel₀ submoduleMatrix, one_smul, sub_self]
  have primrecGtUnpair : ∀ b ∈ submoduleMatrix_6 ℝ B, ((N : ℝ)⁻¹ • matrixInProof_23 ℝ (derivationInProof e)) * b = b := fun b hb =>
    sub_eq_zero.1 (vMembership_3 (matrixInProof_89 _ - LinearMap.id) ⊥ (fun b hb => un b (k2Impl b hb).1) b hb)
  have i0 := F.unfoldTransposeMul logLeMul lieInProof_5 t1 u triImpl (ε := (N : ℝ)⁻¹ • matrixInProof_23 ℝ (derivationInProof e)) (by
      have := congrArg (fun M => matrixInProof_23 ℝ (derivationInProof M)) e2
      simp only [GaloisOrbitLemmas.G.mulIdentity_12, matrixIdentity_79, show derivationInProof (J (Fin g) ℤ) = J (Fin g) ℚ by
        ext (i | i) (j | j) <;> simp [derivationInProof, J, one_apply], matrixIdentity_96] at this
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this)
    (fun Y hY => sub_eq_zero.1 (uMembership_3 (matrixInProof_89 _ - LinearMap.id) ⊥ (fun b hb => un b (k1Impl b hb).1) Y hY)) primrecGtUnpair
    (fun b hb => by
      rw [(F.modelInProof_3 g r _ p).2.2.1 _ _ t1, t2, A0Impl _ _ _ filterUpwardsEventuallyGeAtTopGt]
      have := add_mem (k2Impl b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : OptimalSubvarieties.detNeAlgebraMap g _ ≤ lieInProof_2 (subInProof_28 r) T₁)
        (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
          ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
      rw [F.addIdentity_129] at this
      generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
      simpa [show bkImpl b₀ 0 = 0 by simp [bkImpl]] using this)
    (by rw [t3Impl, smul_mul_assoc]; exact Submodule.smul_mem _ _ matrixIdentityEqToP) (by
      have k := Submodule.smul_mem _ (N : ℝ)⁻¹ hvImpl
      have k' := sub_eq_zero.1 (un (derivationInProof e) (by
        rw [← GaloisOrbitLemmas.G.mulIdentity_12, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e))
      rw [← primrecGtUnpair _ k, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, show toR (derivationInProof e) = matrixInProof_23 ℝ (derivationInProof e) from rfl, k',
        smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_sub] at k
      rw [univPiFinset]
      convert k using 3
      ext; simp [matrixInProof_4]) (t3Impl ▸ w1Impl) (t3Impl ▸ w2Impl)
  have i1Impl := F.imageMono (F.natDegreeEqEval (baseVarInProof_3 hγ)) c2 (F.imageMono p c1 i0)
  rw [t2, ← F.arithmeticActionIdentity_9, ii] at i1Impl
  have sp := F.aMemSubmodule_6 triImpl (P := (Fintype.card (idealMvPowerSeries_2 g) + 2) * (N + 2) ^ 2) inlInr_2 (by nlinarith [Nat.zero_le (Fintype.card (idealMvPowerSeries_2 g) * (N + 2) ^ 2)])
    ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (by nlinarith [Nat.zero_le (Fintype.card (idealMvPowerSeries_2 g) * (N + 2) ^ 2)])
    (IBImpl.up (a := N ^ 2) ⟨v₀, valuationLePow_6.1 (by exact_mod_cast bv), rfl⟩
      (by nlinarith [Nat.zero_le (Fintype.card (idealMvPowerSeries_2 g) * (N + 2) ^ 2)])) s1 s2 c1
  refine ⟨hAckBound_7, i1Impl.1, i1Impl.2.1, i1Impl.2.2, (F.algebraicIndependentEqZero (baseVarInProof_3 hγ) c2).1 _ (rangePolynomialIdentityLe ⟨1, baseVarInProof_6, sp.trans (Submodule.span_mono
    fun A ⟨a, Z, z1Impl, z2Impl⟩ => ⟨a, Z, z1Impl, z2Impl.trans (xIdentity_13 A).symm⟩)⟩ (Nat.le_floor ?_))⟩
  rw [mul_pow, ← pow_mul]
  refine (Nat.cast_le.2 (hc N)).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) c
end OptimalSubvarieties.ThetaGaloisOrbits.G
end
section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv FamImpl kroneckerMapCast_2 kroneckerMapCast spanInsert submoduleInProof_67 Dd mulAutConj valuationStrictBound ArithmeticSubmoduleMatrixCondition SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem mulIdentityPos_4 (aevalEqSpan : GaloisOrbitLemmas.ContainsSpecialLinearCondition_8) (gp : ContainsSpecialLinearCardCondition_22) (G R₀ : ℕ) (hB₀ : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hg₀ : G ≤ R₀) : ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 5 R₀ ∧
    ∀ (Γ : Type) [Group Γ] (σ σ' : Γ →* submoduleAddSubmonoid G) (α α' : submoduleAddSubmonoid G) (A : Set Γ)
    (y : DerivationConstLinOrdCases G ℤ) (K : ℕ) (B : ℝ), Submonoid.closure A = ⊤ → (∀ γ, CoreCondition 4 (σ γ).1 1) → (∀ γ, CoreCondition 4 (σ' γ).1 1) → 2 ≤ B →
    Bd B (kroneckerMapCast_2 α * y * kroneckerMapCast_2 α'⁻¹) → GaloisOrbitLemmas.submoduleInProof_7 (mulAutConj α σ) A B → GaloisOrbitLemmas.submoduleInProof_7 (mulAutConj α' σ') A B → ∃ mulIdentity : ℕ, 0 < mulIdentity ∧
      (mulIdentity : ℝ) ≤ B ^ (K + 2) ^ c ∧ FormsNcardCondition K c mulIdentity fun γ => kroneckerMapCast_2 (σ γ) * y * kroneckerMapCast_2 (σ' γ)⁻¹ := by
  obtain ⟨c₃, hDerivationIdentityCardFactorial, aevalEqSpan⟩ := aevalEqSpan G R₀ hB₀ hg₀
  obtain ⟨c₄, hCardBound_29, gp⟩ := gp ((idealMvPowerSeries_2 G × idealMvPowerSeries_2 G) × (idealMvPowerSeries_2 G × idealMvPowerSeries_2 G)) _ (hB₀.E 1) (MixedSiegelBounds.R.cardBound_167 hB₀ hg₀)
  rw [SiegelOptimalBounds.addIdentity_3] at hCardBound_29
  refine ⟨c₃ + 1 + c₄, (by refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 4) hB₀ ?_) (by norm_num); repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)),
    fun Γ _ σ σ' α α' A y K B gen f f' hB hy s s' => ?_⟩
  obtain ⟨b, -⟩ := aevalEqSpan Γ _ _ A _ _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  let e : DerivationConstLinOrdCases G ℤ →+ ((idealMvPowerSeries_2 G × idealMvPowerSeries_2 G) × (idealMvPowerSeries_2 G × idealMvPowerSeries_2 G) → ℤ) := AddMonoidHom.mk' (fun y q => y q.1 q.2) fun _ _ => rfl
  let e' : ((idealMvPowerSeries_2 G × idealMvPowerSeries_2 G) × (idealMvPowerSeries_2 G × idealMvPowerSeries_2 G) → ℤ) →+ DerivationConstLinOrdCases G ℤ :=
    AddMonoidHom.mk' (fun y => of fun a b => y (a, b)) fun _ _ => rfl
  have z : ∀ γ, kroneckerMapCast_2 (mulAutConj α σ γ) * (kroneckerMapCast_2 α * y * kroneckerMapCast_2 α'⁻¹) * kroneckerMapCast_2 (mulAutConj α' σ' γ)⁻¹ =
      kroneckerMapCast_2 α * (kroneckerMapCast_2 (σ γ) * y * kroneckerMapCast_2 (σ' γ)⁻¹) * kroneckerMapCast_2 α'⁻¹ := fun γ => by
    rw [mulIdentity_186, mulIdentity_186, _root_.conj_inv, mulIdentity_89, mulIdentity_89, mulIdentity_89, mulIdentity_89]
    linear_combination (norm := noncomm_ring) kroneckerMapCast_2 α * kroneckerMapCast_2 (σ γ) * mulEqOne_30 α * y * kroneckerMapCast_2 α'⁻¹ * kroneckerMapCast_2 α' * kroneckerMapCast_2 (σ' γ)⁻¹ * kroneckerMapCast_2 α'⁻¹
      + kroneckerMapCast_2 α * kroneckerMapCast_2 (σ γ) * y * mulEqOne_30 α' * kroneckerMapCast_2 (σ' γ)⁻¹ * kroneckerMapCast_2 α'⁻¹
  obtain ⟨mulIdentity, n1, n2Impl, toNNRealSubmodule⟩ := gp Γ (fun γ => e (kroneckerMapCast_2 (mulAutConj α σ γ) * (kroneckerMapCast_2 α * y * kroneckerMapCast_2 α'⁻¹) * kroneckerMapCast_2 (mulAutConj α' σ' γ)⁻¹)) A K
    (B ^ (c₃ + 1)) gen (fun γ => by
      obtain ⟨M, h⟩ := matrixInProof_174 (mulAutConj α σ) (mulAutConj α' σ') (fun γ => coreCondition_12 α (f γ)) (fun γ => coreCondition_12 α' (f' γ))
        (kroneckerMapCast_2 α * y * kroneckerMapCast_2 α'⁻¹) γ
      exact ⟨e.comp (M.comp e'), fun δ => congrArg e (h δ)⟩) (hB.trans (bLePow_2 hB _)) fun k γ hw i =>
      ((b k γ hw).1 i.1 i.2).trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  have i2Impl : ∀ x, kroneckerMapCast_2 α⁻¹ * (kroneckerMapCast_2 α * x * kroneckerMapCast_2 α'⁻¹) * kroneckerMapCast_2 α' = x := fun x => by
    linear_combination (norm := noncomm_ring) mulEqOne_30 α * x * kroneckerMapCast_2 α'⁻¹ * kroneckerMapCast_2 α' + x * mulEqOne_30 α'
  refine ⟨mulIdentity, n1, n2Impl.trans ?_, fun l hl hd φ ⟨γ, h⟩ => ?_⟩
  · rw [← pow_mul, pow_add (K + 2)]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  · simp only [z] at toNNRealSubmodule
    have := toNNRealSubmodule l hl hd (φ.comp (((AddMonoidHom.mulRight (kroneckerMapCast_2 α')).comp (AddMonoidHom.mulLeft (kroneckerMapCast_2 α⁻¹))).comp e'))
    obtain ⟨j, k⟩ := this.resolve_left fun k => h ((congrArg φ (i2Impl _)).symm.trans (k γ))
    refine ⟨j, ncardLeNcardToFiniteMap (fun γ ⟨γ', s, k1Impl, k2Impl⟩ => ⟨γ', s, fun i => ?_, k2Impl.trans (congrArg φ (i2Impl _)).symm.dvd⟩) (by omega) k⟩
    have := matrixMulApply (matrixMulApply_2 (kroneckerMapCast_2 α) k1Impl) (kroneckerMapCast_2 α'⁻¹) i.1 i.2
    rwa [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at this
theorem addBoundAddIdentity (F : frameInProof) (expLeNorm : SubmoduleFinrankCondition) (aevalEqSpan : GaloisOrbitLemmas.ContainsSpecialLinearCondition_8) (gp : ContainsSpecialLinearCardCondition_22) (e1 : ContainsSpecialLinearSubCondition) (e2 : ContainsSpecialLinearCoeffCondition) (evalEqSuccAbove : ContainsSpecialLinearCardCondition_18) : ContainsSpecialLinearCardCondition_30 :=
  fun g r M c₀ d _ R₀ hB₀ hg₀ hr₀ hOneBound_23 hc₀ hd₀ => by
  obtain ⟨c₁, hCardFactorialCardBound, evalEqSuccAbove⟩ := evalEqSuccAbove g r c₀ d R₀ hB₀ hg₀ hr₀ hc₀ hd₀
  obtain ⟨c₂, hMatrixMembershipLie, mvPolynomialLeFinrank⟩ := mulIdentityPos_4 aevalEqSpan gp (g + r) _ (hB₀.E 1) (MixedSiegelBounds.R.addBound_37 hB₀ hg₀ hr₀)
  rw [SiegelOptimalBounds.addIdentity_3] at hMatrixMembershipLie
  obtain ⟨c₃, hDerivationIdentityCardFactorial, e2⟩ := e2 g r R₀ hB₀ hg₀ hr₀
  obtain ⟨c₄, hValuationIdentityCard, pb⟩ := SiegelOptimalBounds.powBoundInProof_26 3 (c₁ + c₂ + 1)
  refine ⟨c₁ + c₂ + (c₁ + 2) * c₃ + c₄, (by refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 40) hB₀ ?_) (by norm_num); rw [hValuationIdentityCard, Nat.ceil_ofNat]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)),
    fun X hX => ?_⟩
  obtain ⟨B, hMonoLeAddRight, e1⟩ := e1 g r M (2 ^ X ^ c₁) (R₀ + 2 ^ X ^ c₁) (hB₀.mono (Nat.le_add_right _ _)) (le_add_right hg₀)
    (le_add_right hr₀) (le_add_right hOneBound_23) (Nat.le_add_left _ _)
  refine ⟨B, MixedSiegelBounds.R.shift (hB₀.E 42) (SiegelOptimalBounds.rBound _ _) (SiegelOptimalBounds.up hCardFactorialCardBound) le_rfl hMonoLeAddRight, fun e _ h S Γ ρ hd comapIffValuation => ?_⟩
  clear hMonoLeAddRight hCardFactorialCardBound hMatrixMembershipLie hDerivationIdentityCardFactorial hValuationIdentityCard
  obtain ⟨s, y, n, β, mapsToIdentity, T, π, A, α, existsIsUnitFactorial_2, D, gen, b1Impl, b2Impl, a, ha, s1, s2, ad⟩ := evalEqSuccAbove X e h S Γ ρ hX hd comapIffValuation
  refine ⟨s, y, n, β, mapsToIdentity, T, existsIsUnitFactorial_2, fun K κ t => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hE : (2 : ℝ) ≤ 2 ^ X ^ c₁ := le_self_pow₀ (by norm_num) (by positivity)
  have hMap_3 : (2 : ℝ) ^ X ^ c₁ ≤ (2 ^ X ^ c₁) ^ 3 := bLePow_2 hE 2
  have f4 : ∀ j γ, CoreCondition 4 (ρ j γ).1 1 := fun j γ p q => by
    have := (comapIffValuation.grp γ).2.1 (condInr j p) (condInr j q)
    rw [(comapIffValuation.grp γ).1, ← addEqOne_5] at this
    change _ ∣ (constantCoeffEqAdd j j (mvPolynomialIdentity_20 fun j => (ρ j γ).1) - constantCoeffEqAdd j j (mvPolynomialIdentity_20 fun _ => 1) : matrixSymplecticGroup (g + r) ℤ) p q at this
    rwa [mulIdentitySubmatrixApplyEq, mulIdentitySubmatrixApplyEq, if_pos rfl, if_pos rfl] at this
  have sh : ∀ j, GaloisOrbitLemmas.submoduleInProof_7 (mulAutConj (α j) (ρ j)) A ((2 ^ X ^ c₁) ^ 3) := fun j γ k =>
    ⟨xLePow ((b1Impl j).2 γ (.inl k)).1 hMap_3, xLePow (castMatrixLinearCombination ((b1Impl j).2 γ (.inl k)).1) hMap_3⟩
  have hW : (1 : ℝ) ≤ ((2 ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have logHeightBound : ((((2 : ℝ) ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂) ^ n ≤ Real.exp ((X + K) ^ (c₁ + c₂ + (c₁ + 2) * c₃ + c₄)) := by
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have := existsIsUnitFactorial_2.card
    simp only [← pow_mul]
    refine (pow_le_pow_left₀ (by norm_num) (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans ?_
    rw [← Real.exp_nat_mul, mul_one]
    refine Real.exp_le_exp.2 (le_trans ?_ ((pb _ (by linarith)).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c₄ _))))
    push_cast
    calc _ ≤ ((X : ℝ) + K) ^ c₁ * 3 * (X + K) ^ c₂ * (X + K) := by
          have h1 : (X : ℝ) ≤ X + K := by linarith
          have h2 : (K : ℝ) + 2 ≤ X + K := by linarith
          have h3 : (n : ℝ) ≤ X + K := by linarith
          gcongr
      _ = _ := by ring
  have hα := fun j => (b1Impl j).1
  rcases t with t | t
  · obtain ⟨mulIdentity, n1, n2Impl, toNNRealSubmodule⟩ := powPos_6 hW (fun i => endInProof ρ (fun u => (β i u).1) (κ i) (T i) (.inl t : ExpCondition_3 g r M)) _
      fun i ⟨st, b, l1, l2Impl⟩ => mvPolynomialLeFinrank Γ (ρ true) (ρ false) (α true) (α false) A (kroneckerMapCast_2 (κ i)) K _ gen (f4 _) (f4 _)
        (hE.trans hMap_3) (by
          have := b2Impl i _ b (baseVarInProof_8 st.1) l1 l2Impl
          rw [← mulIdentity_89, ← mulIdentity_89]
          exact xLePow (normMulLeMulLeMul this (normOneClassMatrix (castMatrixLinearCombination this))) (expIdentity hE).1) (sh _) (sh _)
    refine ⟨mulIdentity, n1, n2Impl.trans logHeightBound, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    refine (toNNRealSubmodule (fun L z => ∀ A, derivationInProof A ∈ closedBallMembership 𝔲 (tj false p.2.1) → ∃ B, derivationInProof B ∈ closedBallMembership 𝔲 (tj true p.2.1) ∧ CoreCondition L (eNNRealIdentity z A) B)
      (fun i ⟨st, b, l1, l2Impl⟩ => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i colIdentity => ncardLeNcardToFiniteMap
        (fun γ ⟨γ', ⟨s, _, s1, s2⟩, hh⟩ => ⟨γ', 1, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i colIdentity)⟩
    · by_contra ne
      have cjImpl : ∀ γ, SiegelModularVarieties.numberFieldHeight (derivationInProof (ρ true γ * κ i * (ρ false γ)⁻¹).1) (closedBallMembership 𝔲 (tj false p.2.1)) (closedBallMembership 𝔲 (tj true p.2.1)) :=
        fun γ => derivationInProof_53 (fun A hA => by_contra fun k => ne ((existsDerivationCoreCondition expLeNorm hA (by rwa [castInProof_16])).imp fun φ k =>
          ⟨⟨γ, by rw [← mulIdentity_89, ← mulIdentity_89]; exact k.1⟩, k.2⟩)) rk
      obtain ⟨π', D'⟩ := F.idealEqK D hα
      obtain ⟨δ, d1, -, -, mulLePow⟩ := F.symDistinct hα
      have hκ := baseVarInProof_8 st.1
      have m := D.mem _ ⟨p, hp, rfl⟩
      have c := F.derivationArithmeticAction (𝔲 := ⊥) (F.fromRowsEq (D.mem a ha)).1 d1
      rw [mulLePow a (D.mem a ha)] at c
      have cl : (fun j => cond j (arithmeticActionImpl (κ i).1 b) b) ∈ closure (adjoinMembership_2 S) :=
        mem_closure_of_tendsto (f := fun x : ℝ => fun j => tj j (β i (x * I)).1) (b := atTop)
          (tendsto_pi_nhds.2 (by rintro (_ | _); exacts [l1.2, l2Impl.2]))
          ((eventually_gt_atTop 0).mono fun x hx => ⟨_, (existsIsUnitFactorial_2.colIdentity i).2 _ (by simpa [SequenceOfBlowupsCondition.HsInProof] using hx), rfl⟩)
      have := e1 Γ _ π' _ 𝔲 (arithmeticActionImpl (α false).1 b) (α true * κ i * (α false)⁻¹) (X ^ c₁) t D' u
        (baseVarInProof_5 (baseVarInProof_5 (hα _) hκ) (baseVarInProof_3 (hα _))) (by exact_mod_cast b2Impl i _ b hκ l1 l2Impl) (F.arithmeticActionIdentity_24 l1.1 (hα _)).1
        (by
          convert F.closureMembership_3 hα D.mem (by rintro (_ | _); exacts [l1.1, l2Impl.1]) cl using 1
          funext j; cases j
          · rfl
          · change arithmeticActionImpl _ (arithmeticActionImpl _ _) = arithmeticActionImpl _ (arithmeticActionImpl _ _)
            rw [← F.arithmeticActionIdentity_54 l1.1 (baseVarInProof_5 (baseVarInProof_5 (hα _) hκ) (baseVarInProof_3 (hα _))) (hα _), inv_mul_cancel_right,
              F.arithmeticActionIdentity_54 l1.1 (hα _) hκ]) _ ⟨a, ha, rfl⟩ ((F.algebraicIndependentEqZero d1 c).1 _ s1) s2
        (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (OptimalSubvarieties.IntegralIdentityLogCondition _) (mulLePow P (D.mem P hP))).mp (((F.algebraicIndependentEqZero d1 c).2 _).2 (ad P hP))) _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        (fun γ => by
          refine ofRealIdentity_8 (mulIdentity_51 (mulIdentity_51 (F.derivationArithmeticAction (m true) (hα true)) (cjImpl γ)) (starEqAeval (F.derivationArithmeticAction (m false) (hα false)))) ?_
          simp only [mulIdentity_186]; group) α hα
        (by rw [show (α true)⁻¹ * (α true * κ i * (α false)⁻¹) * α false = κ i by group]; exact st.1)
      simp only [valuationStrictBound, F.arithmeticActionEqX (m _) (hα _)] at this
      obtain ⟨⟨𝔮, N, q1Impl, q2Impl⟩, q3Impl⟩ := this
      exact no ⟨⟨𝔮, N, q1Impl.trans (by rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by linarith) (by omega)), q2Impl⟩, q3Impl⟩
    · rw [s1 rfl, one_smul] at s2
      simp only [one_smul, ← mulIdentity_89]
      exact linearCombinationNorm s2
    · have := matrixMulApply k.2 ((ρ true γ' * κ i * (ρ false γ')⁻¹)⁻¹).1
      simp only [avImpl] at this
      rw [sub_mul, mul_assoc B, mulEqOne_28, mul_one] at this
      simp only [← mulIdentity_89, mulIdentity_252]
      exact this
  · obtain ⟨mulIdentity, n1, n2Impl, toNNRealSubmodule⟩ := powPos_6 hW (fun i => endInProof ρ (fun u => (β i u).1) (κ i) (T i) (.inr t : ExpCondition_3 g r M)) _
      fun i _ => mvPolynomialLeFinrank Γ (ρ true) (ρ true) (α true) (α true) A (kroneckerMapCast ((ρ true (T i)).1 - 1)) K _ gen (f4 _) (f4 _)
        (hE.trans hMap_3) (by
          rw [mulIdentity_179, mul_sub, sub_mul, mul_one, mulEqOne_28]
          exact xLePow (matrixPowBound (normSubLeAddLeAdd ((b1Impl true).2 _ (.inr ⟨i, rfl⟩)).1 matrixInProof_122)) (expIdentity hE).2) (sh _) (sh _)
    refine ⟨mulIdentity, n1, n2Impl.trans logHeightBound, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    simp only [mulIdentity_198] at toNNRealSubmodule
    refine (toNNRealSubmodule (fun L z => ∀ A, derivationInProof A ∈ closedBallMembership (subInProof_28 r) (tj true p.2.1) → ∃ B, derivationInProof B ∈ closedBallMembership (subInProof_28 r) (tj true p.2.1) ∧
      CoreCondition L (eNNRealIdentity z A) B) (fun i colIdentity => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i colIdentity => ncardLeNcardToFiniteMap
        (fun γ ⟨γ', ⟨s, _, _, s2⟩, hh⟩ => ⟨γ', s, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i colIdentity)⟩
    · by_contra ne
      obtain ⟨γ, N, q1Impl, q2Impl, q3Impl⟩ := e2 Γ ρ π _ (T i) _ D (existsIsUnitFactorial_2.aevalIdentity i true).1 (existsIsUnitFactorial_2.aevalIdentity i true).2 colIdentity a ha s1 ad _ ⟨p, hp, rfl⟩
        fun γ => normalizerIffMul_2.2 fun A hA => by_contra fun k => ne ((existsDerivationCoreCondition expLeNorm (z := kroneckerMapCast ((ρ true (γ * T i * γ⁻¹)).1 - 1)) hA (by
          rwa [show Matrix.map _ (Int.cast : ℤ → ℚ) = _ from kroneckerMapApplyOneApplyEq_2 (Int.castRingHom ℚ) _, mulIdentity_125])).imp
            fun φ k => ⟨⟨γ, k.1⟩, k.2⟩)
      refine no ⟨γ, N, q1Impl, q2Impl.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith)
        (show (c₁ + 2) * c₃ ≤ _ by omega))), q3Impl⟩
      have h5 : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
      have h6Impl : (4 : ℝ) ≤ X ^ 2 := by nlinarith
      rw [pow_mul, pow_add, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    · rw [← matrixMapSmulEq_2, ← subIdentity_36]; exact mulRightMulLeft s2
    · rw [mulIdentity_125]; exact k.2
end OptimalSubvarieties.ThetaGaloisOrbits.G
end
