import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.PhiPiecewise
import P.EllipticTranscendence.PeriodLattices.ExistsSpanEqMaximalIdealCardEqRingKrullDim
import P.EllipticTranscendence.PeriodLattices.Hcomap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MvPolynomial JInvariantUnlikelyIntersections UnlikelyIntersections ModularRelationBounds UnlikelyIntersections.Z.RpowLtRpowIffAlgebraicIndependentTheory
open UnlikelyIntersections.Z (OfFunCondition_3 DepTauCardDepData mvPolynomialInProof_169)

namespace ModularOptimalSubvarieties.AbcAlgHomExtOfEqAdjoinTheory

noncomputable section

theorem isAlgebraicLeFinrank_2 {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (z : ℂ) (P : Polynomial ℂ) (hP : P ≠ 0) (hc : ∀ j, P.coeff j ∈ K0) (hz : P.eval z = 0) :
    IsAlgebraic E z ∧ (minpoly E z).natDegree ≤ Module.finrank E K0 * P.natDegree := by
  have hl : P ∈ Polynomial.lifts (algebraMap K0 ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨P', rfl⟩ := (Polynomial.mem_lifts _).1 hl
  have hPolynomialDistinct : P' ≠ 0 := fun h => hP (by rw [h, Polynomial.map_zero])
  have hz' : Polynomial.aeval z P' = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz
  have halg : IsAlgebraic K0 z := ⟨P', hPolynomialDistinct, hz'⟩
  have hint : IsIntegral K0 z := halg.isIntegral
  have : FiniteDimensional K0 (IntermediateField.adjoin K0 {z}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have h := JInvariantUnlikelyIntersections.C.MaxSynthPendingDepthAddLeftCancelTheory.finrankPos K0 (IntermediateField.adjoin K0 {z}) z
    (IntermediateField.mem_adjoin_simple_self K0 z)
  refine ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [IntermediateField.adjoin.finrank hint,
    Polynomial.natDegree_map_eq_of_injective (algebraMap K0 ℂ).injective]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K0 z hz') hPolynomialDistinct

theorem mvPolynomialIdentity_527 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (subgroupInProof_8 : Finset (MvPolynomial (Fin n) K0))
    (T subgroupEquiv_3 : Finset (Fin n)) (a : Fin n → Fin n) (ε subgroupEquiv_28 : ℝ)
    (hPW : ∀ T' : ℝ, 1 ≤ T' → ∀ subringMvPolynomial : Finset (Fin n → ℂ),
      (∀ z ∈ subringMvPolynomial, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
          UnlikelyIntersections.SubgroupDetCondition (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 g z) →
      subgroupEquiv_28 * T' ^ ε < (subringMvPolynomial.card : ℝ) → ∃ p ∈ subringMvPolynomial, PolynomialSubgroupCondition (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 p)
    (y0Impl : Fin n → ℂ) (hfd : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range y0Impl)))
    (hsh : DepTauCardDepData T subgroupEquiv_3 a y0Impl) (hMvPolynomialEqZero : ∀ F ∈ subgroupInProof_8, MvPolynomial.aeval y0Impl F = 0)
    (ValuationSubringRelativeInequality : Fin n → ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hrel : ∀ i, JInvariantUnlikelyIntersections.DiscriminantCondition (ValuationSubringRelativeInequality i) (y0Impl (a i)) (y0Impl i)) (subgroupEquiv_25 : ∀ i ∈ subgroupEquiv_3, 2 ≤ ValuationSubringRelativeInequality i)
    (hNX : ∀ i, (ValuationSubringRelativeInequality i : ℝ) ≤ X)
    (hineq : subgroupEquiv_28 * (10 * X ^ 2) ^ ε <
      (Module.finrank K0 (IntermediateField.adjoin K0 (Set.range y0Impl)) : ℝ)) :
    ∃ (σ : ℂ →ₐ[K0] ℂ) (p : Fin n → ℂ), (∀ i, 0 < (p i).im) ∧ PolynomialSubgroupCondition (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 p ∧
      UnlikelyIntersections.ballInProof p = fun i => σ (y0Impl i) := by
  classical
  set L := IntermediateField.adjoin K0 (Set.range y0Impl) with hLdef
  have hmemL : ∀ i, y0Impl i ∈ L := fun i => IntermediateField.subset_adjoin K0 _ ⟨i, rfl⟩
  let finSumFinEquivInProof_3 : (L →ₐ[K0] ℂ) → Fin n → ℂ := fun ι i => ι ⟨y0Impl i, hmemL i⟩
  have fIdentity : ∀ ι : L →ₐ[K0] ℂ, ∃ σ : ℂ →ₐ[K0] ℂ, finSumFinEquivInProof_3 ι = fun i => σ (y0Impl i) := by
    intro ι
    have : Algebra.IsAlgebraic K0 L := Algebra.IsAlgebraic.of_finite K0 L
    obtain ⟨σ, hσ⟩ := JInvariantUnlikelyIntersections.C.arootsInProof.1 K0 L (L.val) ι
    exact ⟨σ, funext fun i => (congrArg (fun f : L →ₐ[K0] ℂ => f ⟨y0Impl i, hmemL i⟩) hσ).symm⟩
  have hlift := fun (w : ℂ) => normEqY w
  choose isHomogeneousDvdCastRingHom hliftInProof_5 hliftInProof_6 hliftInProof_4 hliftInProof_2 using hlift
  let finSumFinEquivInProof : (Fin n → ℂ) → (Fin n → ℂ) := fun y i => isHomogeneousDvdCastRingHom (y i)
  have iooCarrier_5 : ∀ y, UnlikelyIntersections.ballInProof (finSumFinEquivInProof y) = y := fun y => funext fun i => hliftInProof_2 (y i)
  let subringMvPolynomial : Finset (Fin n → ℂ) := Finset.univ.image (fun ι => finSumFinEquivInProof (finSumFinEquivInProof_3 ι))
  have hinj : Function.Injective (fun ι : L →ₐ[K0] ℂ => finSumFinEquivInProof (finSumFinEquivInProof_3 ι)) := by
    intro ι ι' h
    have h1 : finSumFinEquivInProof_3 ι = finSumFinEquivInProof_3 ι' := by
      have h2 := congrArg UnlikelyIntersections.ballInProof h
      simp only [iooCarrier_5] at h2
      exact h2
    refine IntermediateField.algHom_ext_of_eq_adjoin (↥K0) hLdef ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun h1 i
  have hcard : (subringMvPolynomial.card : ℝ) = Module.finrank K0 L := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card]
  have hMatrix_3 : ∀ z ∈ subringMvPolynomial, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ 10 * X ^ 2) ∧
        UnlikelyIntersections.SubgroupDetCondition (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 g z := by
    intro z hz
    obtain ⟨ι, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨σ, hσ⟩ := fIdentity ι
    have hByIdentity_254 : ∀ i, JInvariantUnlikelyIntersections.DiscriminantCondition (ValuationSubringRelativeInequality i) (finSumFinEquivInProof_3 ι (a i)) (finSumFinEquivInProof_3 ι i) := by
      intro i
      rw [hσ]
      exact ((UnlikelyIntersections.Z.InfiniteIffLeERkIffTheory.countableSubfieldAddGt σ.toRingHom).1 _ _ _).2 (hrel i)
    have hg : ∀ i, ∃ g : Matrix (Fin 2) (Fin 2) ℤ, JInvariantUnlikelyIntersections.J.SubgroupCondition g ∧ g.det = (ValuationSubringRelativeInequality i : ℤ) ∧
        JInvariantUnlikelyIntersections.DetCondition g (finSumFinEquivInProof (finSumFinEquivInProof_3 ι) (a i)) (finSumFinEquivInProof (finSumFinEquivInProof_3 ι) i) := by
      intro i
      have h1 : JInvariantUnlikelyIntersections.DiscriminantCondition (ValuationSubringRelativeInequality i) (JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (finSumFinEquivInProof (finSumFinEquivInProof_3 ι) (a i))) (JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (finSumFinEquivInProof (finSumFinEquivInProof_3 ι) i)) := by
        rw [← discriminantIdentity_2 (hliftInProof_5 _), ← discriminantIdentity_2 (hliftInProof_5 _)]
        show JInvariantUnlikelyIntersections.DiscriminantCondition (ValuationSubringRelativeInequality i) (UnlikelyIntersections.upperHalfPlaneOfComplex (isHomogeneousDvdCastRingHom (finSumFinEquivInProof_3 ι (a i)))) (UnlikelyIntersections.upperHalfPlaneOfComplex (isHomogeneousDvdCastRingHom (finSumFinEquivInProof_3 ι i)))
        rw [hliftInProof_2, hliftInProof_2]
        exact hByIdentity_254 i
      exact JInvariantUnlikelyIntersections.J.nPosHyNPos (ValuationSubringRelativeInequality i) _ _ (hliftInProof_5 _) (hliftInProof_5 _) h1
    choose infinitePlaceInProof_43 hgPImpl hDiscrEqOne hGLeM using hg
    have hDetIdentity_5 : ∀ i, ((infinitePlaceInProof_43 i).map (Int.cast : ℤ → ℝ)).det = (ValuationSubringRelativeInequality i : ℝ) := by
      intro i
      have h := hDiscrEqOne i
      rw [Matrix.det_fin_two] at h ⊢
      simp only [Matrix.map_apply]
      have h' : (((infinitePlaceInProof_43 i 0 0 * infinitePlaceInProof_43 i 1 1 - infinitePlaceInProof_43 i 0 1 * infinitePlaceInProof_43 i 1 0 : ℤ)) : ℝ) = ((ValuationSubringRelativeInequality i : ℤ) : ℝ) := by
        rw [h]
      push_cast at h'
      exact h'
    have heqR : ∀ i, ((((infinitePlaceInProof_43 i).map (Int.cast : ℤ → ℝ)) 0 0 : ℝ) : ℂ) * finSumFinEquivInProof (finSumFinEquivInProof_3 ι) (a i) +
        ((((infinitePlaceInProof_43 i).map (Int.cast : ℤ → ℝ)) 0 1 : ℝ) : ℂ) =
        finSumFinEquivInProof (finSumFinEquivInProof_3 ι) i * (((((infinitePlaceInProof_43 i).map (Int.cast : ℤ → ℝ)) 1 0 : ℝ) : ℂ) * finSumFinEquivInProof (finSumFinEquivInProof_3 ι) (a i) +
          ((((infinitePlaceInProof_43 i).map (Int.cast : ℤ → ℝ)) 1 1 : ℝ) : ℂ)) := by
      intro i
      have h := (hGLeM i).2
      simp only [Matrix.map_apply, Complex.ofReal_intCast]
      exact h
    refine ⟨fun i => (infinitePlaceInProof_43 i).map (Int.cast : ℤ → ℝ), fun i r s => ⟨⟨infinitePlaceInProof_43 i r s, rfl⟩, ?_⟩,
      ?_, fun i => ⟨hliftInProof_6 _, hliftInProof_4 _, hliftInProof_5 _, ?_, heqR i, fun hi => ⟨hsh.2.1 i hi, ?_⟩⟩⟩
    · have hb := detBound_9 ((infinitePlaceInProof_43 i).map (Int.cast : ℤ → ℝ)) (finSumFinEquivInProof (finSumFinEquivInProof_3 ι) (a i)) (finSumFinEquivInProof (finSumFinEquivInProof_3 ι) i)
        (fun r s => ⟨infinitePlaceInProof_43 i r s, rfl⟩) (by rw [hDetIdentity_5]; exact_mod_cast (by
          have := (hGLeM i).1; rw [hDiscrEqOne i] at this; exact_mod_cast this))
        (hliftInProof_6 _) (sqrtBound_34 (hliftInProof_5 _) (hliftInProof_6 _) (hliftInProof_4 _)) (hliftInProof_6 _)
        (sqrtBound_34 (hliftInProof_5 _) (hliftInProof_6 _) (hliftInProof_4 _)) (heqR i) r s
      rw [hDetIdentity_5] at hb
      have inlInr : (0 : ℝ) ≤ ValuationSubringRelativeInequality i := Nat.cast_nonneg _
      have hsq : (ValuationSubringRelativeInequality i : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ inlInr (hNX i) 2
      linarith
    · exact yMemSubgroup subgroupInProof_8 _ (by
        rw [iooCarrier_5, hσ]
        intro F hF
        rw [mvPolynomialIdentity_85, hMvPolynomialEqZero F hF, map_zero])
    · rw [hDetIdentity_5]
      have := (hGLeM i).1
      rw [hDiscrEqOne i] at this
      exact_mod_cast this
    · have hai := hsh.2.1 i hi
      have hM := hGLeM i
      rw [hai] at hM
      have h2 : (2 : ℤ) ≤ (infinitePlaceInProof_43 i).det := by rw [hDiscrEqOne i]; exact_mod_cast subgroupEquiv_25 i hi
      have := valueNeZero_311 (infinitePlaceInProof_43 i) (finSumFinEquivInProof (finSumFinEquivInProof_3 ι) i) (hliftInProof_5 _) (hgPImpl i) hM h2
      simp only [Matrix.map_apply]
      exact_mod_cast this
  have coefficientNormInProof : (1 : ℝ) ≤ 10 * X ^ 2 := by nlinarith
  have hlt : subgroupEquiv_28 * (10 * X ^ 2) ^ ε < (subringMvPolynomial.card : ℝ) := by rw [hcard]; exact hineq
  obtain ⟨p, hp, hacc⟩ := hPW _ coefficientNormInProof subringMvPolynomial hMatrix_3 hlt
  obtain ⟨ι, -, hι⟩ := Finset.mem_image.1 hp
  obtain ⟨σ, hσ⟩ := fIdentity ι
  refine ⟨σ, p, fun i => ?_, hacc, ?_⟩
  · rw [← hι]; exact hliftInProof_5 _
  · rw [← hι, iooCarrier_5, hσ]

theorem powLeSqrt_8 (M : ℝ) (κ : ℕ) (hκ : 1 ≤ κ) (hM : 0 ≤ M) :
    (10 * (M ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) ≤ 2 * Real.sqrt M := by
  have hκ' : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hValueNonneg_22 : (κ : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have e1 : (10 * (M ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) =
      (10 : ℝ) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) * Real.sqrt M := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← pow_mul, ← Real.rpow_natCast M (κ * 2),
      ← Real.rpow_mul hM, Real.sqrt_eq_rpow,
      show ((κ * 2 : ℕ) : ℝ) * (1 / ((4 * κ : ℕ) : ℝ)) = 1 / 2 by push_cast; field_simp; ring]
  rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc (10 : ℝ) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) ≤ 10 ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith))
    _ ≤ 16 ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

theorem powLtD (A D c d : ℝ) (κ : ℕ) (hκ : 1 ≤ κ) (hA : 1 ≤ A) (hD : 1 ≤ D) (hc : 0 ≤ c)
    (hd : 8 * A * D * c ^ 2 < d) :
    c * (10 * ((2 * A * (D * d)) ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) < d := by
  have h8Impl : 0 ≤ 8 * A * D * c ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (sq_nonneg c)
  have hd0Impl : 0 < d := lt_of_le_of_lt h8Impl hd
  have hM : 0 ≤ 2 * A * (D * d) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (mul_nonneg (by linarith) hd0Impl.le)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (powLeSqrt_8 _ κ hκ hM) hc) ?_
  have hs := Real.sq_sqrt hM
  have h2 : (c * (2 * Real.sqrt (2 * A * (D * d)))) ^ 2 < d ^ 2 := by
    have e : (c * (2 * Real.sqrt (2 * A * (D * d)))) ^ 2 = 4 * c ^ 2 * (2 * A * (D * d)) := by
      rw [mul_pow, mul_pow, hs]; ring
    rw [e]; nlinarith [mul_lt_mul_of_pos_right hd hd0Impl]
  exact lt_of_pow_lt_pow_left₀ 2 hd0Impl.le h2

theorem subgroupHrank (memRestrictScalars : ModularRelationBounds.AlgebraicIndependentIsAlgebraic_2) : ModelClosedConditionCondition_2 := by
  intro A B ν n δ D r K x subgroupInProof_8 hH hFG hδ halg hspImpl hrn hMvPolynomialEqZero
  classical
  obtain ⟨rtImpl, t, K₀, ht, hfin, hrank, hK⟩ := hFG
  have hIff_2 : ∀ y : ℂ, y ∈ K → y ∈ K₀ := fun y hy => by
    rw [← hK] at hy; exact (IntermediateField.mem_restrictScalars ℚ).1 hy
  obtain ⟨⟨T, subgroupEquiv_3, a⟩, hToNat_2, hsh⟩ := cardBound_181 x r hspImpl
  have hTr : T.card ≤ r := hToNat_2
  have hfd : FiniteDimensional K (IntermediateField.adjoin K (Set.range x)) :=
    IntermediateField.finiteDimensional_adjoin fun y hy => by
      obtain ⟨i, rfl⟩ := hy; exact (halg i).isIntegral
  have hd1Impl : 0 < Module.finrank K (IntermediateField.adjoin K (Set.range x)) := Module.finrank_pos
  have hD1 : 0 < D := lt_of_lt_of_le Module.finrank_pos hrank
  set d := Module.finrank K (IntermediateField.adjoin K (Set.range x)) with hd
  have hdegImpl : ∀ i, IsAlgebraic (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) (x i) ∧ (minpoly (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) (x i)).natDegree ≤ D * d := by
    intro i
    have hxi : x i ∈ IntermediateField.adjoin K (Set.range x) :=
      IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
    have hint : IsIntegral K (x i) := (halg i).isIntegral
    obtain ⟨h1, h2⟩ := isAlgebraicLeFinrank_2 K₀ (x i) ((minpoly K (x i)).map (algebraMap K ℂ))
      (Polynomial.map_ne_zero (minpoly.ne_zero hint))
      (fun j => by rw [Polynomial.coeff_map]; exact hIff_2 _ ((minpoly K (x i)).coeff j).2)
      (by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval K (x i))
    refine ⟨h1, h2.trans (Nat.mul_le_mul hrank ?_)⟩
    have e : minpoly K (x i) =
        minpoly K (⟨x i, hxi⟩ : IntermediateField.adjoin K (Set.range x)) :=
      minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin K (Set.range x)) ℂ).injective ⟨x i, hxi⟩
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K ℂ).injective, e]
    haveI : Module.Free K (IntermediateField.adjoin K (Set.range x)) := Module.Free.of_divisionRing _ _
    exact minpoly.natDegree_le _
  have hL := memRestrictScalars (A : ℝ) B (by exact_mod_cast hH.one) hH.abc rtImpl t ht (D * d)
  have hEDistinct := hsh
  obtain ⟨hOfFun_6, hOfFun_7, -, hoff⟩ := hEDistinct
  have hN : ∀ i, ∃ N : ℕ, JInvariantUnlikelyIntersections.DiscriminantCondition N (x (a i)) (x i) ∧ (i ∈ subgroupEquiv_3 → 2 ≤ N) ∧
      (N : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ zilberPinkHeightsIdentity B := by
    intro i
    by_cases hi : i ∈ subgroupEquiv_3
    · have hai : a i = i := hOfFun_7 i hi
      obtain ⟨N, hN2, hMulIdentityEqSqrt, hMatrixBound_9⟩ := (hL.2 (x i) (hdegImpl i).1 (hdegImpl i).2 ((hOfFun_6 i).1 hi)).2
      exact ⟨N, by rw [hai]; exact hMatrixBound_9, fun _ => hN2, hMulIdentityEqSqrt⟩
    · obtain ⟨-, hac, N, hLogBound⟩ := hoff i hi
      have isCM_5 : ¬ JInvariantUnlikelyIntersections.IsCMImpl (x (a i)) := fun h => hac ((hOfFun_6 (a i)).2 h)
      exact ⟨N, hLogBound, fun h => absurd h hi,
        hL.1 _ _ N (hdegImpl (a i)).1 (hdegImpl i).1 (hdegImpl (a i)).2 (hdegImpl i).2 isCM_5 hLogBound⟩
  choose ValuationSubringRelativeInequality ofFunInProof_16 ofFunInProof_17 ofFunInProof_15 using hN
  obtain ⟨i0, -, hi0Impl⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), i ∉ T :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hH.one
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hk1Impl : 1 ≤ zilberPinkHeightsIdentity B := Nat.one_le_iff_ne_zero.2 (by unfold ModularRelationBounds.zilberPinkHeightsIdentity; positivity)
  have hDd : (1 : ℝ) ≤ ((D * d : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hM1 : (1 : ℝ) ≤ 2 * (A : ℝ) * ((D * d : ℕ) : ℝ) := by nlinarith
  by_cases finsuppSingle_53 : (d : ℝ) ≤ 8 * (A : ℝ) * (D : ℝ) * ((ν δ : ℕ) : ℝ) ^ 2
  · left
    refine ⟨a i0, i0, ValuationSubringRelativeInequality i0, ?_, ofFunInProof_16 i0, fun h => ?_⟩
    · have h1 : 2 * (A : ℝ) * ((D * d : ℕ) : ℝ) ≤ (((4 * A * D * ν δ : ℕ) : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left finsuppSingle_53
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith) : (0 : ℝ) ≤ 2 * A * D)
        push_cast; nlinarith [this]
      have h2 : (ValuationSubringRelativeInequality i0 : ℝ) ≤ (((4 * A * D * ν δ) ^ (2 * zilberPinkHeightsIdentity B) : ℕ) : ℝ) := by
        calc (ValuationSubringRelativeInequality i0 : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ zilberPinkHeightsIdentity B := ofFunInProof_15 i0
          _ ≤ ((((4 * A * D * ν δ : ℕ) : ℝ)) ^ 2) ^ zilberPinkHeightsIdentity B := pow_le_pow_left₀ (by linarith) h1 _
          _ = (((4 * A * D * ν δ) ^ (2 * zilberPinkHeightsIdentity B) : ℕ) : ℝ) := by rw [← pow_mul]; push_cast; ring
      exact_mod_cast h2
    · by_cases hi : i0 ∈ subgroupEquiv_3
      · exact ofFunInProof_17 i0 hi
      · exact absurd (by rw [← h]; exact (hoff i0 hi).1) hi0Impl
  · right
    push_neg at finsuppSingle_53
    have hTotalDegreeEqBy_16 : ∀ G ∈ mvPolynomialInProof_169 subgroupInProof_8, G.totalDegree ≤ δ := by
      intro G hG
      simp only [UnlikelyIntersections.Z.mvPolynomialInProof_169, Finset.mem_image] at hG
      obtain ⟨EvalEvalCondition, hG0Impl, rfl⟩ := hG
      have h1 : (MvPolynomial.map (algebraMap K ℂ) EvalEvalCondition).totalDegree ≤ EvalEvalCondition.totalDegree := by
        simp only [MvPolynomial.totalDegree]
        exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
      exact h1.trans (hMvPolynomialEqZero EvalEvalCondition hG0Impl).1
    have hPW : ∀ T' : ℝ, 1 ≤ T' → ∀ subringMvPolynomial : Finset (Fin n → ℂ),
        (∀ z ∈ subringMvPolynomial, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
          (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
            UnlikelyIntersections.SubgroupDetCondition (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 g z) →
        (ν δ : ℝ) * T' ^ ((1 : ℝ) / ((4 * zilberPinkHeightsIdentity B : ℕ) : ℝ)) < (subringMvPolynomial.card : ℝ) →
          ∃ p ∈ subringMvPolynomial, PolynomialSubgroupCondition (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 p :=
      fun T' hT' subringMvPolynomial hAddIdentity_10 hlt => hH.finrankEqSubmodule n le_rfl δ (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 T' subringMvPolynomial hTotalDegreeEqBy_16 hT' hAddIdentity_10 hlt
    have hX : (1 : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ zilberPinkHeightsIdentity B := one_le_pow₀ hM1
    have hineq : (ν δ : ℝ) * (10 * ((2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ zilberPinkHeightsIdentity B) ^ 2) ^
        ((1 : ℝ) / ((4 * zilberPinkHeightsIdentity B : ℕ) : ℝ)) < (d : ℝ) := by
      have := powLtD (A : ℝ) (D : ℝ) (ν δ : ℝ) (d : ℝ) (zilberPinkHeightsIdentity B) hk1Impl hA1 hD1' (Nat.cast_nonneg _) finsuppSingle_53
      rw [Nat.cast_mul]; exact this
    obtain ⟨σ, p, hpim, hacc, hjpImpl⟩ := mvPolynomialIdentity_527 K subgroupInProof_8 T subgroupEquiv_3 a _ _ hPW x hfd hsh
      (fun F hF => (hMvPolynomialEqZero F hF).2) ValuationSubringRelativeInequality _ hX ofFunInProof_16 ofFunInProof_17 ofFunInProof_15 hineq
    exact ⟨σ, T, subgroupEquiv_3, a, p, hTr, hsh, hpim, hacc, hjpImpl⟩

end

end ModularOptimalSubvarieties.AbcAlgHomExtOfEqAdjoinTheory

namespace ModularOptimalSubvarieties

theorem subgroupHrankMap : ModularRelationBounds.MatrixDetCondition_15 → ModularRelationBounds.AlgebraicIndependentIsAlgebraic_2 → ModelClosedConditionCondition_2 := fun _ h => ModularOptimalSubvarieties.AbcAlgHomExtOfEqAdjoinTheory.subgroupHrank h

end ModularOptimalSubvarieties
