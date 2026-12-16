module
public import P.BoxTileEstimates.TiledBoxFamilies.TilesLeOne
public import P.BoxTileEstimates.TiledBoxFamilies.Split
public import P.BoxTileEstimates.TiledBoxFamilies.LogLeMax
public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.ResidueBoxProfiles.RationalPointProperty.CoeffConditionGtCard
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsPrimeExp
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxDepthTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.MeanFixTheory

theorem injectiveBound_3 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, FamilyOperations.GcdCondition ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) →
      conePairing ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y
               (fun o => zMod_2 (B' o) (Z o))) (entropyFiltration w.A.toGaussianGeometry B') ≤
        ∑ π, conePairing ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v =>
              famBox emptyInProof (fun i => (J (inlInProof_15 e π i)).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y
              (fun o => zMod_2 (fun i => B' o (inlInProof_15 e π i)) (fun i => Z o (inlInProof_15 e π i))))
            (entropyFiltration w.A.toGaussianGeometry fun o i => B' o (inlInProof_15 e π i)) +
          (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ * √(∑ α, Real.log (Q α)) / σ' := by
  classical
  obtain ⟨cf, hcf⟩ := ArtinLSeries.MatrixDimDimData.existsPrimeExp hS (c₁ + 2)
  refine ⟨max cf (c₁ + 10), ?_⟩
  intro c hc w sc g invLeInv hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hLoLeHi_2 J k ν hν hk3 hkT
    realInProof_57 σ' hσ' boxInProof_34 hMulLeCard hΛ R hR1 hR2Impl s hptImpl hs B' Z hBZ
  have hLeTransIdentity_138 : cf ≤ c := le_trans (le_max_left _ _) hc
  have hAddEqLeTrans_7 : c₁ + 10 ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  set J' : ∀ α, FamImpl w (ZMod (Q α)) := fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl with hJ'
  set X : MixedSampleSpace → Box Q := fun o => zMod_2 (B' o) (Z o) with hAlgebraMapEqEval
  have hX : IsUniformLocal X := FamilyOperations.comapGt boxGtZMod (pairVariables B' Z) hBZ
  set elimInProof_4 := fun o => split e Q (X o) with elimInProof_186
  have hXs : IsUniformLocal elimInProof_4 := zModGt_3 e Q hX
  obtain ⟨hElimIdentity_21, hElim_12⟩ := (iffCardSubmoduleIndep (E := fun x o => elimInProof_4 o x)).mp hXs

  set t : ℝ≥0 := σ' with htdef
  have ht : 0 < t := lt_of_lt_of_le one_pos hσ'
  have ht1Impl : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hσ'
  have hCardEqCardLeOfInjective : Fintype.card σ = 2 * Fintype.card Pl + Fintype.card rInProof_4 := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hn : Fintype.card (Pl ⊕ rInProof_4) = Fintype.card Pl + Fintype.card rInProof_4 := Fintype.card_sum
  have hLogLePow_14 : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := hC.card_le
  have hTBound_2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hCardIdentity_20 : (Fintype.card (Pl ⊕ rInProof_4) : ℝ) ≤ Fintype.card σ := by
    rw [hn, hCardEqCardLeOfInjective]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)]
  have hLogBound_39 : (Fintype.card (Pl ⊕ rInProof_4) : ℝ) ≤ sc.T := le_trans hCardIdentity_20 (le_trans hLogLePow_14 hTBound_2)
  set R' := R / Fintype.card (Pl ⊕ rInProof_4) with resCoeff
  have hCardLeR : Fintype.card (Pl ⊕ rInProof_4) * R' ≤ R := Nat.mul_div_le R _
  have hDivLeSelfIdentity : R' ≤ R := Nat.div_le_self R _
  have hinImpl : ∀ v x, FamilyOperations.CoeffCondition_3 (evalEqUniv_2 e J' (ν v) x) (R' / t) (2 * sc.e) := by
    intro v x
    have hn1 : 1 ≤ Fintype.card (Pl ⊕ rInProof_4) := Fintype.card_pos_iff.mpr ⟨x⟩
    exact coeffConditionGtMul e J (ν v) x ht (addBound_282 hT sc.maxBound ht1Impl hn1 hLogBound_39 hR1)
  have hk0Impl : 0 < k := by omega
  have hpi := FamilyOperations.famGt hν hptImpl hk0Impl ht hCardLeR (fun v => evalEqUniv_2 e J' (ν v)) hinImpl elimInProof_4 hXs
  set cc : Pl ⊕ rInProof_4 → w.A.M.F := fun x =>
    (FamilyOperations.aevalEqAlgebraMap hν (s, 1) t R' fun v => evalEqUniv_2 e J' (ν v) x).Y fun o => elimInProof_4 o x with hcc
  set ddImpl : Pl ⊕ rInProof_4 → w.A.M.F := Sum.elim
      (fun π => (FamilyOperations.aevalEqAlgebraMap hν (s, 1) t R fun v => evalEqUniv_2 e J' (ν v) (Sum.inl π)).Y fun o => elimInProof_4 o (Sum.inl π))
      (fun i => (J' (e (Sum.inr i))).Y fun o => elimInProof_4 o (Sum.inr i)) with hdd
  have hcd : ∀ x, dist (cc x) (ddImpl x) ≤
      Sum.elim (fun _ => 4 * (2 * sc.e) + 4 / (t : ℝ)) (fun _ => 2 * (2 * sc.e) + 22 / (t : ℝ)) x := by
    rintro (π | i)
    · exact FamilyOperations.pointsInProof_2 hν hptImpl hk0Impl ht hDivLeSelfIdentity (fun v => evalEqUniv_2 e J' (ν v) (Sum.inl π))
        (fun v => hinImpl v _) _ (hElimIdentity_21 (Sum.inl π))
    · exact FamilyOperations.addGt_10 hν hptImpl hk0Impl ht (J' (e (Sum.inr i))) (hinImpl ⟨0, hk0Impl⟩ (Sum.inr i)) _
        (hElimIdentity_21 (Sum.inr i))
  have hZMod_5 : ∀ x, IsFixedByStabilizer (fun o => elimInProof_4 o x) (cc x) ∧ (cc x).firstMoment = 0 := fun x =>
    ⟨(FamilyOperations.aevalEqAlgebraMap hν (s, 1) t R' fun v => evalEqUniv_2 e J' (ν v) x).fix _ (hElimIdentity_21 x),
      (FamilyOperations.aevalEqAlgebraMap hν (s, 1) t R' fun v => evalEqUniv_2 e J' (ν v) x).mean _ (hElimIdentity_21 x)⟩
  have hSubmoduleMatrixIdentity_73 : ∀ x, IsFixedByStabilizer (fun o => elimInProof_4 o x) (ddImpl x) ∧ (ddImpl x).firstMoment = 0 := by
    rintro (π | i)
    · exact ⟨(FamilyOperations.aevalEqAlgebraMap hν (s, 1) t R fun v => evalEqUniv_2 e J' (ν v) (Sum.inl π)).fix _ (hElimIdentity_21 _),
        (FamilyOperations.aevalEqAlgebraMap hν (s, 1) t R fun v => evalEqUniv_2 e J' (ν v) (Sum.inl π)).mean _ (hElimIdentity_21 _)⟩
    · exact ⟨(J' (e (Sum.inr i))).fix _ (hElimIdentity_21 (Sum.inr i)), (J' (e (Sum.inr i))).mean _ (hElimIdentity_21 (Sum.inr i))⟩
  have prodMulDistribHprod := distBound_28 hElim_12 hZMod_5 hSubmoduleMatrixIdentity_73
  have hPowEqMatrix := matrixIdentity_521 e B' Z hBZ ddImpl hSubmoduleMatrixIdentity_73
  have hβ : (1 : ℝ) ≤ g.β * sc.T := by
    have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ coefficientNormInProof
    have h2 : sc.T ^ c ≤ g.β := invLeInv.2.2.2.1
    nlinarith
  have hPowEqLeTrans_93 : (g.β * sc.T) ^ cf ≤ sc.G := le_trans (pow_le_pow_right₀ hβ hLeTransIdentity_138) hG
  have hInrIdentity_5 : ∀ i : rInProof_4, conePairing (ddImpl (Sum.inr i)) (entropyFiltration w.A.toGaussianGeometry fun o => split e Q (B' o) (Sum.inr i)) ≤
      (sc.T ^ (c₁ + 2))⁻¹ := by
    intro i
    have pairInProof_27 : IsUniformLocal (pairVariables (fun o => B' o (e (Sum.inr i))) (fun o => Z o (e (Sum.inr i)))) := by
      let f : Box Q × Box N →+ ZMod (Q (e (Sum.inr i))) × ZMod (N (e (Sum.inr i))) :=
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e (Sum.inr i))).prodMap
          (Pi.evalAddMonoidHom (fun β => ZMod (N β)) (e (Sum.inr i)))
      have hf : SubmoduleCondition_3 f := cardEqFintypeCardCardSubtype f (by
        rintro ⟨y₁, y₂⟩
        exact ⟨(Function.update 0 (e (Sum.inr i)) y₁, Function.update 0 (e (Sum.inr i)) y₂), by simp [f]⟩)
      exact FamilyOperations.comapGt hf _ hBZ
    have hN' : (q₀ : ℝ) ^ m * sc.T ^ cf ≤ N (e (Sum.inr i)) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof hLeTransIdentity_138) (by positivity)) (hC.posCardLe _)
    have hQ' : (N (e (Sum.inr i)) : ℝ) * sc.T ^ 10 ≤ Q (e (Sum.inr i)) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by omega)) (by positivity)) (hC.hLe_4 _)
    have differentiableOnEqExp : Real.log (Q (e (Sum.inr i))) ≤ sc.T / 2 := by linarith [hC.hLogBound_3 (e (Sum.inr i))]
    have key := hcf w sc g (ZeroFreeHalfPlane.ParWidthFactorialBoundTestData.mono hLeTransIdentity_138 invLeInv) hPowEqLeTrans_93 q₀ hC.prime hC.oneLtHaveIMem l L hC.logPos hC.expLeMul
      (st (e (Sum.inr i))) m hC.depth (hC.of_applyInProof _) (hC.le_one _) (hC.tiles _) (hC.supp _) (N (e (Sum.inr i))) hN'
      (Q (e (Sum.inr i))) hQ' differentiableOnEqExp (J (e (Sum.inr i))) _ _ pairInProof_27
    have hsh : mvPolynomialPolynomial_2 (fun o => B' o (e (Sum.inr i))) (lieLeNorm fun o => Z o (e (Sum.inr i))) = fun o => elimInProof_4 o (Sum.inr i) := by
      funext o
      simp [mvPolynomialPolynomial_2, lieLeNorm, elimInProof_4, X, split, zMod_2]
    rw [hsh] at key
    exact key

  have hB' : IsUniformLocal B' := (indepIff.mp hBZ).1
  have hAddBound_16 := logIdentity_105 (w := w) B' hB'
  have hLHS := famBoxEqFam_2 e hν (s, 1) t R J' X hX
  have hdist : dist ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) t R fun v => FamImpl.productSubmodules (evalEqUniv_2 e J' (ν v))).Y elimInProof_4) (boxSum Finset.univ ddImpl) ≤
      (2 * (2 * sc.e) + 22 / (t : ℝ)) * Fintype.card (Pl ⊕ rInProof_4) + ∑ x, dist (cc x) (ddImpl x) :=
    le_trans (dist_triangle _ (boxSum Finset.univ cc) _) (add_le_add hpi prodMulDistribHprod)
  have hsum : ∑ x, dist (cc x) (ddImpl x) ≤ Fintype.card Pl * (4 * (2 * sc.e) + 4 / (t : ℝ)) +
      Fintype.card rInProof_4 * (2 * (2 * sc.e) + 22 / (t : ℝ)) := by
    calc ∑ x, dist (cc x) (ddImpl x) ≤ ∑ x, Sum.elim (fun _ : Pl => 4 * (2 * sc.e) + 4 / (t : ℝ))
          (fun _ : rInProof_4 => 2 * (2 * sc.e) + 22 / (t : ℝ)) x := Finset.sum_le_sum fun x _ => hcd x
      _ = _ := by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hMatrixBound_26 : ∑ i : rInProof_4, conePairing (ddImpl (Sum.inr i)) (entropyFiltration w.A.toGaussianGeometry fun o => split e Q (B' o) (Sum.inr i)) ≤
      Fintype.card rInProof_4 * (sc.T ^ (c₁ + 2))⁻¹ := by
    calc _ ≤ ∑ _i : rInProof_4, (sc.T ^ (c₁ + 2))⁻¹ := Finset.sum_le_sum fun i _ => hInrIdentity_5 i
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hip := matrixLeDist_2 (entropyFiltration w.A.toGaussianGeometry B')
    ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) t R fun v => FamImpl.productSubmodules (evalEqUniv_2 e J' (ν v))).Y elimInProof_4) (boxSum Finset.univ ddImpl)
  rw [hAddBound_16] at hip
  have hS0 : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q α)))
  have hPowLeMul_4 : √(∑ α, Real.log (Q α)) ^ 2 ≤ (Fintype.card σ : ℕ) * sc.T := by
    rw [Real.sq_sqrt hS0]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.hLogBound_3 α
      _ = Fintype.card σ * (sc.T / 100) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by nlinarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have hOLePow : 2 * sc.e ≤ 2 * (sc.T ^ c)⁻¹ := by linarith [invLeInv.1.1]
  have he0 : 0 ≤ 2 * sc.e := by linarith [sc.valuePos]
  have hErrBound := logLeMax (p := Fintype.card Pl) (i := Fintype.card rInProof_4) hT ht1Impl he0 hOLePow hAddEqLeTrans_7 hCardEqCardLeOfInjective hLogLePow_14
    (Real.sqrt_nonneg _) hPowLeMul_4
  have hSqrtNonnegIdentity_5 := Real.sqrt_nonneg (∑ α, Real.log (Q α))
  have hCardIdentity_165 : (Fintype.card (Pl ⊕ rInProof_4) : ℝ) = Fintype.card Pl + Fintype.card rInProof_4 := by
    rw [hn]; push_cast; ring
  rw [hCardIdentity_165] at hdist
  have hMatrixIdentity_95 : conePairing (boxSum Finset.univ ddImpl) (entropyFiltration w.A.toGaussianGeometry B') =
      ∑ π, conePairing ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) t R fun v =>
                   famBox emptyInProof (fun i => (J (inlInProof_15 e π i)).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y
                   (fun o => zMod_2 (fun i => B' o (inlInProof_15 e π i)) (fun i => Z o (inlInProof_15 e π i))))
            (entropyFiltration w.A.toGaussianGeometry fun o i => B' o (inlInProof_15 e π i)) +
        ∑ i : rInProof_4, conePairing (ddImpl (Sum.inr i)) (entropyFiltration w.A.toGaussianGeometry fun o => split e Q (B' o) (Sum.inr i)) := by
    rw [hPowEqMatrix, Fintype.sum_sum_type]
    rfl
  rw [hLHS, matrixIdentity]
  rw [matrixIdentity] at hMatrixIdentity_95
  have hPowerSeriesIdentity_4 : 0 ≤ dist ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) t R fun v => FamImpl.productSubmodules (evalEqUniv_2 e J' (ν v))).Y elimInProof_4) (boxSum Finset.univ ddImpl) :=
    dist_nonneg
  have hmul : √(∑ α, Real.log (Q α)) * dist ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) t R fun v => FamImpl.productSubmodules (evalEqUniv_2 e J' (ν v))).Y elimInProof_4)
      (boxSum Finset.univ ddImpl) ≤ √(∑ α, Real.log (Q α)) * ((2 * (2 * sc.e) + 22 / (t : ℝ)) *
        (Fintype.card Pl + Fintype.card rInProof_4) + (Fintype.card Pl * (4 * (2 * sc.e) + 4 / (t : ℝ)) +
          Fintype.card rInProof_4 * (2 * (2 * sc.e) + 22 / (t : ℝ)))) :=
    mul_le_mul_of_nonneg_left (by linarith) hSqrtNonnegIdentity_5
  have hab := le_abs_self (conePairing (entropyFiltration w.A.toGaussianGeometry B')
    ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) t R fun v => FamImpl.productSubmodules (evalEqUniv_2 e J' (ν v))).Y elimInProof_4) -
      conePairing (entropyFiltration w.A.toGaussianGeometry B') (boxSum Finset.univ ddImpl))
  linarith

end ArtinLSeries.BoxTileEstimates.BoxDepthTheory
