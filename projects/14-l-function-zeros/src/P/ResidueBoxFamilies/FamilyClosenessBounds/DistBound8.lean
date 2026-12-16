module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyClosenessBounds.XIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisPrimeEstimates.TruncatedTowers.MulBound2
public import P.ResidueGeometry.ResidueApproximation.ZModInr
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
public import P.ResidueBoxFamilies.FamilyClosenessBounds.SMemEval

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations LeSqrtPowLePowIffLeftTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem distBound_83 {q' : ℕ} [NeZero q'] (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : TendstoNhdsCondition sc) (_J : w.AtTopMeasureCondition sc Q a) {ζ : NeZeroFamZModCellData w sc q a} {ζ' : NeZeroFamZModCellData w sc q' a}
    (hζ : NeZeroSubmoduleZModData ζ) (hζ' : NeZeroSubmoduleZModData ζ') {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'}
    (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    dist (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ entropyFiltration w.A.toGaussianGeometry Z)
      (ζ'.Y X' ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) ≤ oneInProof sc 2 := by
  classical
  obtain ⟨hTBound_2, he, hLogBound_77⟩ := logBound_205 hT hLogLePow_11
  set W := w.A.toGaussianGeometry with hW
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hcoordEach_2 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ coefficientNormInProof
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hCastPosIdentity_2 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have realInProof_54 : (q' : ℝ) ≤ q := by nlinarith
  have hHfbij_2 : q' ≤ q := by exact_mod_cast realInProof_54
  have hqQ : (q : ℝ) ≤ Q := by nlinarith
  have hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q := le_trans (by nlinarith) hQ
  have logInProof_150 : Real.log q ≤ Real.log Q := Real.log_le_log hq0Impl hqQ
  have hLogEqBy_290 : Real.log (Fintype.card (ZMod Q × ZMod q)) ≤ sc.T := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast NeZero.ne Q) (by exact_mod_cast NeZero.ne q)]
    linarith
  set c : MixedSampleSpace → ZMod q × ZMod q' := pairVariables Z X' with submoduleInProof_696
  have hcU : IsUniformLocal c := setoidInProof_19
  have hZImpl : IsUniformLocal Z := ExportDependsOnTheory.submoduleSubmoduleHA hcU
  have hIndepEqIndepIff_5 : Indep Z X' := ((indepIff).1 hcU).2.2
  obtain ⟨B, hB, hBc⟩ := isRatLeSqrt (ZMod Q) hcU.1
  set X : MixedSampleSpace → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with logInProof_180
  have hXc : IsDeterminedBy X c := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [c] at h1 h2
    simp only [X, h1, h2]
  have evalInProof_31 : IsUniformLocal X :=
    (Indep.mvPolynomialDvdAeval hZImpl hIndepEqIndepIff_5 fun x : ZMod q' => Equiv.addRight ((x.val : ℕ) : ZMod q)).1
  have hIndepIdentity_67 := Indep.mvPolynomialDvdAeval hB hBc fun y : ZMod q × ZMod q' => Equiv.addRight ((y.1.val : ℕ) : ZMod Q)
  set B' : MixedSampleSpace → ZMod Q := fun o => B o + ((Z o).val : ZMod Q) with clsInProof_20
  have iBInProof_3 : IsUniformLocal B' := hIndepIdentity_67.1
  have indepInProof_48 : Indep B' c := hIndepIdentity_67.2
  have hIndepIdentity_148 := Indep.mvPolynomialDvdAeval hB hBc fun y : ZMod q × ZMod q' =>
    Equiv.addRight (((y.1.val : ℕ) : ZMod Q) + ((y.2.val : ℕ) : ZMod Q) -
      (((y.1 + ((y.2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q))
  set B₁ : MixedSampleSpace → ZMod Q := fun o => B o + (((Z o).val : ZMod Q) + ((X' o).val : ZMod Q) - ((X o).val : ZMod Q))
    with hfbijInProof
  have iBInProof : IsUniformLocal B₁ := hIndepIdentity_148.1
  have indepInProof_57 : Indep B₁ c := hIndepIdentity_148.2
  have hU : mvPolynomialPolynomial_2 B₁ (lieLeNorm X) = mvPolynomialPolynomial_2 B' (lieLeNorm X') := by
    funext o
    simp only [mvPolynomialPolynomial_2, lieLeNorm, B₁, B', Int.cast_natCast]
    ring
  have hIndepIdentity_51 : Indep B₁ Z := Indep.mono indepInProof_57 (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective Z X')
  have hIndepIdentity_4 : Indep B' Z := Indep.mono indepInProof_48 (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective Z X')
  have hMatrixIdentityIdentity_4 := (entropyFiltration_pair_and_orthogonal_of_indep (W := W) hIndepIdentity_51).1
  have hMatrixIdentityIdentity_5 := (entropyFiltration_pair_and_orthogonal_of_indep (W := W) hIndepIdentity_4).1
  have sY := Indep.mvPolynomialDvdAeval iBInProof hIndepIdentity_51 fun z : ZMod q => Equiv.addRight ((z.val : ℕ) : ZMod Q)
  set Y₁ : MixedSampleSpace → ZMod Q × ZMod q := pairVariables (fun o => B₁ o + ((Z o).val : ZMod Q)) Z with hCoeffMemExpBound_2
  have hIndepIffIdentity_46 : IsUniformLocal Y₁ := (indepIff).2 ⟨sY.1, hZImpl, sY.2⟩
  have hIndepIffIdentity_18 : IsUniformLocal (pairVariables B' Z) := (indepIff).2 ⟨iBInProof_3, hZImpl, hIndepIdentity_4⟩
  have hHfbij : entropyFiltration W (pairVariables B₁ Z) = entropyFiltration W Y₁ := by
    apply leAntisymmSetoidBoundEq
    · intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Y₁] at h1 h2
      rw [h2] at h1
      show (B₁ ω, Z ω) = (B₁ ω', Z ω')
      rw [add_right_cancel h1, h2]
    · intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      show (B₁ ω + ((Z ω).val : ZMod Q), Z ω) = (B₁ ω' + ((Z ω').val : ZMod Q), Z ω')
      rw [h1, h2]
  set A : Finset (ZMod q) := Finset.univ.filter (fun z : ZMod q => q - q' ≤ z.val) with hA
  have hCardIdentity_31 : A.card ≤ q' := by
    have := Finset.card_le_card_of_injOn (s := A) (t := Finset.range q') (fun z : ZMod q => z.val - (q - q'))
      (by
        intro z hz
        simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp only [Finset.mem_coe, Finset.mem_range]
        have := ZMod.val_lt z
        omega)
      (by
        intro z hz z' hz' h
        simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
        apply ZMod.val_injective
        simp only at h
        omega)
    simpa using this
  have logHeightLeFinrank : ∀ ω, Y₁ ω ≠ pairVariables B' Z ω → Z ω ∈ A := by
    intro ω hNeInProof
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hlt
    rw [not_le] at hlt
    apply hNeInProof
    have hZModIdentity_76 : (X' ω).val < q' := ZMod.val_lt _
    have hsum : (Z ω).val + (X' ω).val < q := by omega
    have hXval : (X ω).val = (Z ω).val + (X' ω).val := by
      simp only [X]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hZModIdentity_76 hHfbij_2),
        Nat.mod_eq_of_lt hsum]
    show (B₁ ω + ((Z ω).val : ZMod Q), Z ω) = (B' ω, Z ω)
    refine Prod.ext ?_ rfl
    show B₁ ω + ((Z ω).val : ZMod Q) = B' ω
    simp only [B₁, B', hXval, Nat.cast_add]
    ring
  have hpr : eventProbability (fun ω => Y₁ ω ≠ pairVariables B' Z ω) ≤ (sc.T ^ 4)⁻¹ := by
    have h4 : (q' : ℝ) ≤ (sc.T ^ 4)⁻¹ * q := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hq
    have hasCompactSupportInProof_5 : (A.card : ℝ) ≤ q' := by exact_mod_cast hCardIdentity_31
    calc eventProbability (fun ω => Y₁ ω ≠ pairVariables B' Z ω) ≤ eventProbability (fun ω => Z ω ∈ A) := ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory.measureRealMonoSubmoduleLe logHeightLeFinrank
      _ ≤ A.card / Fintype.card (ZMod q) := ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory.cardBound_28 hZImpl A
      _ ≤ (sc.T ^ 4)⁻¹ := by
        rw [ZMod.card, div_le_iff₀ hq0Impl]
        linarith
  have hPowEqLeSelfPow_67 : sc.T ≤ sc.T ^ 4 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hτ2 : (sc.T ^ 4)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hCardEqBy := distLeMul_3 W hIndepIffIdentity_46.1 hIndepIffIdentity_18.1 hpr hτ2 hLogEqBy_290
  have hPowEqBy_656 : binEntropyBound (sc.T ^ 4)⁻¹ sc.T ≤ 3 * sc.T⁻¹ := by
    apply mulBoundInProof_9 (by positivity) (by positivity) hτ2
    · rw [inv_pow]
      have := inv_pos.2 (pow_pos hT0Impl 4)
      linarith
    · apply mulBoundInProof_44 (by positivity) hT0Impl.le
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      exact pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hDistEqBy_3 : dist (entropyFiltration W B₁ ⊞₂ entropyFiltration W Z) (entropyFiltration W B' ⊞₂ entropyFiltration W Z) ≤ 6 / sc.T := by
    rw [← hMatrixIdentityIdentity_4, ← hMatrixIdentityIdentity_5, hHfbij]
    calc _ ≤ 2 * binEntropyBound (sc.T ^ 4)⁻¹ sc.T := hCardEqBy
      _ ≤ 2 * (3 * sc.T⁻¹) := by linarith
      _ = 6 / sc.T := by ring
  exact (sMemEval hTBound_2 he hLogBound_77 hQ hQ' hLogEqBy_290 _J hζ hζ' hcU evalInProof_31 hXc iBInProof indepInProof_57 iBInProof_3 indepInProof_48 hU hDistEqBy_3).trans
    (addBound_243 sc.T hT.1 le_rfl)

theorem distBound_281 {q' r : ℕ} [NeZero q'] [NeZero r] [NeZero (q' * r)]
    (hq : (q' : ℝ) * sc.T ^ 4 ≤ q' * r) (hQ : ((q' * r : ℕ) : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : TendstoNhdsCondition sc) (_J : w.AtTopMeasureCondition sc Q a) {ζ : NeZeroFamZModCellData w sc (q' * r) a}
    {ζ' : NeZeroFamZModCellData w sc q' a} (hζ : NeZeroSubmoduleZModData ζ) (hζ' : NeZeroSubmoduleZModData ζ') {V : MixedSampleSpace → ZMod r} {D : MixedSampleSpace → ZMod q'}
    (hVD : IsUniformLocal fun o => (V o, D o)) :
    dist (ζ.Y (fun o => ((q' * (V o).val + (D o).val : ℕ) : ZMod (q' * r))) ⊞₂ entropyFiltration w.A.toGaussianGeometry V)
      (ζ'.Y D ⊞₂ entropyFiltration w.A.toGaussianGeometry V) ≤ oneInProof sc 2 := by
  classical
  obtain ⟨hTBound_2, he, hLogBound_77⟩ := logBound_205 hT hLogLePow_11
  set W := w.A.toGaussianGeometry with hW
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne r)
  have hOneLeIffNeZeroIdentity_2 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q')
  have hNBound_5 : ((q' * r : ℕ) : ℝ) = (q' : ℝ) * r := by push_cast; ring
  rw [hNBound_5] at hQ
  have hMulEqLeMulOfOneLeRight_15 : (q' : ℝ) ≤ q' * r := le_mul_of_one_le_right (by linarith) hr1
  have hMulEqLeMulOfOneLeLeft_14 : (r : ℝ) ≤ q' * r := le_mul_of_one_le_left (by linarith) hOneLeIffNeZeroIdentity_2
  have hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right hMulEqLeMulOfOneLeRight_15 (by positivity)) hQ
  have hLeTransIdentity_23 : (r : ℝ) ≤ Q := le_trans (hMulEqLeMulOfOneLeLeft_14.trans (le_mul_of_one_le_right (by positivity) hExpBound_10)) hQ
  have differentiableOnEqExp : Real.log (Fintype.card (ZMod Q × ZMod r)) ≤ sc.T := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast NeZero.ne Q) (by exact_mod_cast NeZero.ne r)]
    have := Real.log_le_log (by linarith) hLeTransIdentity_23
    linarith
  rw [← hNBound_5] at hQ
  set c : MixedSampleSpace → ZMod r × ZMod q' := pairVariables V D with submoduleInProof_696
  have hcU : IsUniformLocal c := hVD
  have hV : IsUniformLocal V := ExportDependsOnTheory.submoduleSubmoduleHA hcU
  obtain ⟨B, hB, hBc⟩ := isRatLeSqrt (ZMod Q) hcU.1
  have hlt : ∀ (v : ZMod r) (d : ZMod q'), q' * v.val + d.val < q' * r := by
    intro v d
    have h1 := ZMod.val_lt d
    have h2 : v.val + 1 ≤ r := ZMod.val_lt v
    calc q' * v.val + d.val < q' * v.val + q' := by omega
      _ = q' * (v.val + 1) := by ring
      _ ≤ q' * r := Nat.mul_le_mul_left _ h2
  set f : ZMod r × ZMod q' → ZMod (q' * r) := fun y => ((q' * y.1.val + y.2.val : ℕ) : ZMod (q' * r))
    with hf
  have hAevalIdentity_36 : ∀ y, (f y).val = q' * y.1.val + y.2.val := fun y => by
    simp only [f]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt y.1 y.2)]
  have hfinj : Function.Injective f := by
    intro y y' h
    have hPosOfNeZeroIdentity_2 : 0 < q' := Nat.pos_of_ne_zero (NeZero.ne q')
    have e : q' * y.1.val + y.2.val = q' * y'.1.val + y'.2.val := (hAevalIdentity_36 y).symm.trans (h ▸ hAevalIdentity_36 y')
    have evalIdentity : y.2.val = y'.2.val := by
      have e' : y.1.val * q' + y.2.val = y'.1.val * q' + y'.2.val := by rw [mul_comm _ q', mul_comm _ q']; exact e
      have := congrArg (· % q') e'
      rwa [Nat.mul_add_mod_of_lt (ZMod.val_lt _), Nat.mul_add_mod_of_lt (ZMod.val_lt _)] at this
    have singleIdentity : y.1.val = y'.1.val := by
      have := congrArg (· / q') e
      rwa [Nat.mul_add_div hPosOfNeZeroIdentity_2, Nat.mul_add_div hPosOfNeZeroIdentity_2, Nat.div_eq_of_lt (ZMod.val_lt _),
        Nat.div_eq_of_lt (ZMod.val_lt _), add_zero, add_zero] at this
    exact Prod.ext (ZMod.val_injective _ singleIdentity) (ZMod.val_injective _ evalIdentity)
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, by simp [ZMod.card, mul_comm]⟩
  set X : MixedSampleSpace → ZMod (q' * r) := fun o => ((q' * (V o).val + (D o).val : ℕ) : ZMod (q' * r)) with logInProof_180
  have evalInProof_31 : IsUniformLocal X := ExportDependsOnTheory.submoduleIndep hcU (Equiv.ofBijective f hfbij)
  have hXval : ∀ o, (X o).val = q' * (V o).val + (D o).val := fun o => hAevalIdentity_36 (V o, D o)
  have hXc : IsDeterminedBy X c := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [c] at h1 h2
    simp only [X, h1, h2]
  have hIndepIdentity_67 := Indep.mvPolynomialDvdAeval hB hBc fun y : ZMod r × ZMod q' => Equiv.addRight ((q' * y.1.val : ℕ) : ZMod Q)
  set B' : MixedSampleSpace → ZMod Q := fun o => B o + ((q' * (V o).val : ℕ) : ZMod Q) with clsInProof_20
  have iBInProof_3 : IsUniformLocal B' := hIndepIdentity_67.1
  have indepInProof_48 : Indep B' c := hIndepIdentity_67.2
  have hU : mvPolynomialPolynomial_2 B (lieLeNorm X) = mvPolynomialPolynomial_2 B' (lieLeNorm D) := by
    funext o
    show B o + (((X o).val : ℤ) : ZMod Q) = (B o + ((q' * (V o).val : ℕ) : ZMod Q)) + (((D o).val : ℤ) : ZMod Q)
    rw [hXval o]
    push_cast
    ring
  have hbasisInProof : Indep B V := Indep.mono hBc (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective V D)
  have hIndepIdentity_155 : Indep B' V := Indep.mono indepInProof_48 (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective V D)
  have hδ : dist (entropyFiltration W B ⊞₂ entropyFiltration W V) (entropyFiltration W B' ⊞₂ entropyFiltration W V) ≤ 0 := by
    rw [← (entropyFiltration_pair_and_orthogonal_of_indep (W := W) hbasisInProof).1, ← (entropyFiltration_pair_and_orthogonal_of_indep (W := W) hIndepIdentity_155).1]
    have hcg : entropyFiltration W (pairVariables B V) = entropyFiltration W (pairVariables B' V) := by
      apply leAntisymmSetoidBoundEq
      · intro ω ω' h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only [B'] at h1 h2
        rw [h2] at h1
        show (B ω, V ω) = (B ω', V ω')
        rw [add_right_cancel h1, h2]
      · intro ω ω' h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only at h1 h2
        show (B ω + ((q' * (V ω).val : ℕ) : ZMod Q), V ω) = (B ω' + ((q' * (V ω').val : ℕ) : ZMod Q), V ω')
        rw [h1, h2]
    rw [hcg, dist_self]
  exact (sMemEval hTBound_2 he hLogBound_77 hQ hQ' differentiableOnEqExp _J hζ hζ' hcU evalInProof_31 hXc hB hBc iBInProof_3 indepInProof_48 hU hδ).trans
    (addBound_243 sc.T hT.1 (by positivity))

end ArtinLSeries.ResidueFamilyEstimates
