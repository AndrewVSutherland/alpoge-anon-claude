module
public import P.BoxTileEstimates.TiledBoxFamilies.Split
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
public import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MeanFixTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxDepthTheory

section Laws

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem distBound_28 {κ : Type} [Fintype κ] {Γ : κ → Type} {submoduleExpIdentity_31 : ∀ k, MixedSampleSpace → Γ k} (hX : MutuallyIndependent submoduleExpIdentity_31)
    {x x' : κ → w.A.M.F} (hx : ∀ k, IsFixedByStabilizer (submoduleExpIdentity_31 k) (x k) ∧ (x k).firstMoment = 0)
    (hx' : ∀ k, IsFixedByStabilizer (submoduleExpIdentity_31 k) (x' k) ∧ (x' k).firstMoment = 0) :
    dist (boxSum Finset.univ x) (boxSum Finset.univ x') ≤ ∑ k, dist (x k) (x' k) := by
  obtain ⟨-, hd, -, -⟩ := matrixConditionEqDist (W := w.A.toGaussianGeometry) (Z' := fun _ : MixedSampleSpace => ()) hX
    (AbsSubLeExpectEqSumDivCardTheory.indepGt (Loc.productSubmodules hX.1)) (fun k => submoduleMatrix_19 w.A (submoduleExpIdentity_31 k))
    (fun k y hy => ⟨matrixCondition_2 hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 (X := w.A.M.F) _)
    (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 (X := w.A.M.F) _)
  have h2 : dist (boxSum Finset.univ x) (boxSum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
    simpa using hd
  have hS : 0 ≤ ∑ k, dist (x k) (x' k) := Finset.sum_nonneg fun k _ => dist_nonneg
  have hsq : ∑ k, dist (x k) (x' k) ^ 2 ≤ (∑ k, dist (x k) (x' k)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => dist (x j) (x' j)) (fun j _ => dist_nonneg) (Finset.mem_univ k))
      dist_nonneg
  have h0 := dist_nonneg (x := boxSum Finset.univ x) (y := boxSum Finset.univ x')
  nlinarith [sq_nonneg (dist (boxSum Finset.univ x) (boxSum Finset.univ x') - ∑ k, dist (x k) (x' k))]

variable {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ]
  [DecidableEq (Pl ⊕ rInProof_4)] (e : InjectiveElimCondition Pl rInProof_4 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)]

theorem matrixIdentity_521 (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N) (hBZ : IsUniformLocal (pairVariables B' Z)) (d : Pl ⊕ rInProof_4 → w.A.M.F)
    (hd : ∀ x, IsFixedByStabilizer (fun o => split e Q (zMod_2 (B' o) (Z o)) x) (d x) ∧ (d x).firstMoment = 0) :
    conePairing (boxSum Finset.univ d) (entropyFiltration w.A.toGaussianGeometry B') =
      ∑ x, conePairing (d x) (entropyFiltration w.A.toGaussianGeometry fun o => split e Q (B' o) x) := by
  set arithmeticRoth : ∀ x : Pl ⊕ rInProof_4, MixedSampleSpace → CardSubmoduleCondition_3 e Q x × CardSubmoduleCondition_3 e N x :=
    fun x o => (split e Q (B' o) x, split e N (Z o) x) with hAlgebraMapCoeff
  have hΦ : Function.Bijective fun V : Box Q × Box N =>
      (Equiv.arrowProdEquivProdArrow _ _ _).symm (Prod.map (split e Q) (split e N) V) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.bijective.comp ((bijectiveInProof_7 e Q).prodMap (bijectiveInProof_7 e N))
  have hIsUnitEqBy : IsUniformLocal fun o x => arithmeticRoth x o :=
    FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply (Equiv.ofBijective _ hΦ)) _ hBZ
  obtain ⟨-, dependsOnInProof_14⟩ := iffCardSubmoduleIndep.mp hIsUnitEqBy
  obtain ⟨hZModEqBy_2, -, -⟩ := indepIff.mp hBZ
  have hsB : IsUniformLocal fun o => split e Q (B' o) := zModGt_3 e Q hZModEqBy_2
  obtain ⟨hBox_37, hBox_36⟩ := iffCardSubmoduleIndep (E := fun x o => split e Q (B' o) x) |>.mp hsB
  have hBox_14 : entropyFiltration w.A.toGaussianGeometry B' = entropyFiltration w.A.toGaussianGeometry (fun o => split e Q (B' o)) := by
    have hfunImpl : IsDeterminedBy (fun o => split e Q (B' o)) B' := fun ω ω' h => by simp only [h]
    have h := distEqSub_2 (W := w.A.toGaussianGeometry) hZModEqBy_2.1 hfunImpl
    rw [IsUniformLocal.H hZModEqBy_2, IsUniformLocal.H hsB, Fintype.card_of_bijective (bijectiveInProof_7 e Q), sub_self] at h
    exact dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
  have hBox_17 : entropyFiltration w.A.toGaussianGeometry (fun o => split e Q (B' o)) =
      boxSum Finset.univ fun x => entropyFiltration w.A.toGaussianGeometry fun o => split e Q (B' o) x :=
    (ZeroFreeHalfPlane.spanIdentity_11 w.A hBox_36 (fun x => (hBox_37 x).1)).symm
  rw [hBox_14, hBox_17]
  apply ArtinLSeries.ResidueFamilyEstimates.InvLeInvMulLtMulTheory.matrixIdentity_82 dependsOnInProof_14
  · intro x
    refine ⟨ArtinLSeries.ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_45 ?_ (hd x).1, (hd x).2⟩
    intro ω ω' h
    simp only [hAlgebraMapCoeff, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    cases x with
    | inl π =>
      simp only [split] at h1 h2 ⊢
      funext i
      have a := congrFun h1 i
      have b := congrFun h2 i
      simp only [zMod_2]
      rw [a, b]
    | inr i =>
      simp only [split] at h1 h2 ⊢
      simp only [zMod_2]
      rw [h1, h2]
  · intro x
    refine ⟨ArtinLSeries.ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_45 ?_ (submoduleMatrix_3 (hBox_37 x).1), FamilyOperations.valueEqZero_63 _ (hBox_37 x).1⟩
    intro ω ω' h
    exact congrArg Prod.fst h

theorem logIdentity_105 (B : MixedSampleSpace → Box Q) (hB : IsUniformLocal B) :
    radius (entropyFiltration w.A.toGaussianGeometry B) = √(∑ α, Real.log (Q α)) := by
  have h1 := radius_sq_entropyFiltration_eq_entropy (W := w.A.toGaussianGeometry) hB.1
  rw [IsUniformLocal.H hB, Fintype.card_pi] at h1
  simp only [ZMod.card] at h1
  rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α))] at h1
  rw [← h1, Real.sqrt_sq (valueNonneg _)]

end Laws

section NumberFieldLogHeightCondition

theorem addBound_282 {T G t : ℝ} {R n : ℕ} (hT : 100 ≤ T) (hIndepGt : T ≤ G) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (hLogBound_39 : (n : ℝ) ≤ T) (hR : t * G ^ 5 + 2 ≤ R) : 2 * (t * G + 2) ≤ ((R / n : ℕ) : ℝ) := by
  have hn0Impl : 0 < n := hn
  have hlt : R < R / n * n + n := Nat.lt_div_mul_add hn0Impl
  have hAddIdentity_122 : (R : ℝ) < ((R / n : ℕ) : ℝ) * n + n := by exact_mod_cast hlt
  have hG : 100 ≤ G := le_trans hT hIndepGt
  have hAddSubgroupDistinct : (n : ℝ) ≤ G := le_trans hLogBound_39 hIndepGt
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hG0Impl : 0 ≤ G := by linarith
  have ht0Impl : 0 ≤ t := by linarith
  have hG2Impl : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hFinrankEqBy_3 : 100 * G ≤ G ^ 2 := by nlinarith
  have key : (n : ℝ) * (2 * (t * G + 2) + 1) ≤ R := by
    have h1 : (n : ℝ) * (2 * (t * G + 2) + 1) ≤ G * (2 * (t * G + 2) + 1) :=
      mul_le_mul_of_nonneg_right hAddSubgroupDistinct (by positivity)
    have h2 : G * (2 * (t * G + 2) + 1) ≤ t * G ^ 5 := by
      have h3 : G * (2 * (t * G + 2) + 1) = 2 * t * G ^ 2 + 5 * G := by ring
      rw [h3]
      have h4 : 5 * G ≤ 5 * t * G := by nlinarith
      have h5 : t * G ^ 2 * 7 ≤ t * G ^ 5 := by
        have : 7 * G ^ 2 ≤ G ^ 5 := by
          have h6Impl : G ^ 5 = G ^ 2 * G ^ 3 := by ring
          have h7 : 7 ≤ G ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hG 3]
          rw [h6Impl]; nlinarith [sq_nonneg G]
        nlinarith
      have h8Impl : 5 * t * G ≤ 5 * t * G ^ 2 := by
        have : G ≤ G ^ 2 := by nlinarith
        nlinarith
      nlinarith
    linarith
  by_contra hContradiction_2
  have hcon := not_le.mp hContradiction_2
  have : (R : ℝ) < (2 * (t * G + 2) + 1) * n := by nlinarith
  nlinarith

theorem logLeMax {T t o hLamEqLamSubmodule : ℝ} {p i M c c₁ : ℕ} (hT : 100 ≤ T) (ht : 1 ≤ t) (ho : 0 ≤ o)
    (hOLePow : o ≤ 2 * (T ^ c)⁻¹) (hc : c₁ + 10 ≤ c) (hM : M = 2 * p + i) (hLogLePow_14 : (M : ℝ) ≤ T ^ ((1 : ℝ) / 100))
    (hAddBound_16 : 0 ≤ hLamEqLamSubmodule) (hPowLeMul_4 : hLamEqLamSubmodule ^ 2 ≤ M * T) :
    i * (T ^ (c₁ + 2))⁻¹ + hLamEqLamSubmodule * ((2 * o + 22 / t) * (p + i) + (p * (4 * o + 4 / t) + i * (2 * o + 22 / t))) ≤
      (T ^ c₁)⁻¹ + 60 * M * hLamEqLamSubmodule / t := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : 0 < T := by linarith
  have ht0Impl : 0 < t := by linarith
  have hByIdentity_837 : (M : ℝ) ≤ T := by
    have h := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have hPDvdM : (p : ℝ) ≤ M := by rw [hM]; push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i), (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have hCastNonnegIdentity_49 : (i : ℝ) ≤ M := by rw [hM]; push_cast; linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have hENNRealIdentity : (M : ℝ) = 2 * p + i := by rw [hM]; push_cast; ring
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hi0Impl : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hM0Impl : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hByIdentity_557 : hLamEqLamSubmodule ≤ T := by
    have h1 : hLamEqLamSubmodule ^ 2 ≤ T ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ hAddBound_16 hT0Impl.le (by norm_num)).mp h1
  have hsplit : hLamEqLamSubmodule * ((2 * o + 22 / t) * (p + i) + (p * (4 * o + 4 / t) + i * (2 * o + 22 / t))) =
      hLamEqLamSubmodule * o * (6 * p + 4 * i) + hLamEqLamSubmodule / t * (26 * p + 44 * i) := by
    field_simp
    ring
  rw [hsplit]
  have hA : hLamEqLamSubmodule / t * (26 * p + 44 * i) ≤ 60 * M * hLamEqLamSubmodule / t := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right ht0Impl, hENNRealIdentity]
    nlinarith
  set u : ℝ := (T ^ c₁)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hpow2 : (T ^ (c₁ + 2))⁻¹ = u / T ^ 2 := by
    rw [hu, pow_add, mul_inv, div_eq_mul_inv]
  have isPreconnectedInProof_12 : (T ^ c)⁻¹ ≤ u / T ^ 10 := by
    have h1 : T ^ (c₁ + 10) ≤ T ^ c := pow_le_pow_right₀ coefficientNormInProof hc
    have h2 : (T ^ c)⁻¹ ≤ (T ^ (c₁ + 10))⁻¹ := inv_anti₀ (by positivity) h1
    rw [pow_add, mul_inv] at h2
    rw [hu, div_eq_mul_inv]
    exact h2
  have hB : (i : ℝ) * (T ^ (c₁ + 2))⁻¹ ≤ u / 100 := by
    rw [hpow2]
    have h1 : (i : ℝ) * (u / T ^ 2) ≤ T * (u / T ^ 2) := mul_le_mul_of_nonneg_right (le_trans hCastNonnegIdentity_49 hByIdentity_837) (by positivity)
    have h2 : T * (u / T ^ 2) = u / T := by field_simp
    have h3 : u / T ≤ u / 100 := div_le_div_of_nonneg_left hu0.le (by norm_num) hT
    linarith
  have hC : hLamEqLamSubmodule * o * (6 * p + 4 * i) ≤ u / 100 := by
    have h6Impl : 6 * (p : ℝ) + 4 * i ≤ 4 * M := by rw [hENNRealIdentity]; linarith
    have h1 : hLamEqLamSubmodule * o * (6 * p + 4 * i) ≤ T * (2 * (u / T ^ 10)) * (4 * T) := by
      have hPrimrecSuccIdentity_2 : o ≤ 2 * (u / T ^ 10) := le_trans hOLePow (by linarith)
      have hpos : 0 ≤ 6 * (p : ℝ) + 4 * i := by positivity
      calc hLamEqLamSubmodule * o * (6 * p + 4 * i) ≤ T * (2 * (u / T ^ 10)) * (6 * p + 4 * i) := by
            apply mul_le_mul_of_nonneg_right _ hpos
            exact mul_le_mul hByIdentity_557 hPrimrecSuccIdentity_2 ho hT0Impl.le
        _ ≤ T * (2 * (u / T ^ 10)) * (4 * T) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    have h2 : T * (2 * (u / T ^ 10)) * (4 * T) = 8 * u / T ^ 8 := by field_simp; ring
    have h3 : 8 * u / T ^ 8 ≤ u / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h4 : (100 : ℝ) ^ 8 ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
      nlinarith
    linarith
  linarith

end NumberFieldLogHeightCondition

end ArtinLSeries.MeanFixTheory
