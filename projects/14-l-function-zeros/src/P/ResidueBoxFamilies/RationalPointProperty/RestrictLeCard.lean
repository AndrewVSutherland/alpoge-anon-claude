module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.BoxPlaceSplittings.RestrictLeM

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.NeZeroMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem zModIdentity_245 {q TrdegOverCondition q' : ℕ} [NeZero q] [NeZero TrdegOverCondition] [NeZero q'] (realInProof_157 : q' ≤ TrdegOverCondition) (a : ZMod q)
    (x : ZMod q') (d : ZMod TrdegOverCondition) (hxd : x.val ≤ d.val) :
    a - (((d - ((x.val : ℕ) : ZMod TrdegOverCondition)).val : ℕ) : ZMod q) = a + ((x.val : ℕ) : ZMod q) - ((d.val : ℕ) : ZMod q) := by
  have hValuationEqLtOfLeOfNe : x.val < TrdegOverCondition := lt_of_lt_of_le (ZMod.val_lt x) realInProof_157
  have hvImpl : (((x.val : ℕ) : ZMod TrdegOverCondition)).val = x.val := ZMod.val_natCast_of_lt hValuationEqLtOfLeOfNe
  have hle : (((x.val : ℕ) : ZMod TrdegOverCondition)).val ≤ d.val := by rw [hvImpl]; exact hxd
  rw [ZMod.val_sub hle, hvImpl, Nat.cast_sub hxd]
  ring

private theorem zModCardLe {TrdegOverCondition : ℕ} [NeZero TrdegOverCondition] (b : ℕ) {E : MixedSampleSpace → ZMod TrdegOverCondition} (hE : IsUniformLocal E) :
    eventProbability (fun o => (E o).val < b) ≤ (b : ℝ) / TrdegOverCondition := by
  rw [filterIdentityUnivGt hE (fun d : ZMod TrdegOverCondition => d.val < b)]
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hinj : Set.InjOn (fun d : ZMod TrdegOverCondition => d.val) (Finset.univ.filter fun d : ZMod TrdegOverCondition => d.val < b) :=
    fun x _ y _ h => ZMod.val_injective TrdegOverCondition h
  have h := Finset.card_le_card_of_injOn (fun d : ZMod TrdegOverCondition => d.val) (t := Finset.range b)
    (fun d hd => by simpa using (Finset.mem_filter.1 hd).2) hinj
  have h' : (Finset.univ.filter fun d : ZMod TrdegOverCondition => d.val < b).card ≤ b := by simpa using h
  have h'' := (Nat.cast_le (α := ℝ)).2 h'
  convert h'' using 3
  ext d
  simp

private theorem xLeAdd_8 {sc : UltrafilterTendstoAtTopRepData} (hT : TendstoNhdsCondition sc) {G n x : ℝ} (hn : 0 ≤ n)
    (hx : x ^ 2 ≤ G + n * (1 / sc.T)) : x ≤ √G + artinLSeries_4 sc / 2 * √n := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hc0 : 0 ≤ artinLSeries_4 sc := by
    unfold artinLSeries_4 oneInProof
    exact Real.rpow_nonneg hT0Impl.le _
  have c3Impl : artinLSeries_4 sc ^ 2 = sc.T ^ (-(2 / 27 : ℝ)) := by
    unfold artinLSeries_4 oneInProof
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hPrimrecSuccEqTotalDegree : (84 : ℝ) ≤ sc.T ^ (1 / 5 : ℝ) := by
    have h5 : (84 : ℝ) ^ (5 : ℕ) ≤ sc.T :=
      le_trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
        (by norm_num : (10 : ℕ) ≤ 5000))) hT.1
    have h := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((5 : ℕ) : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one] at h
  have hb : sc.T ^ (1 / 5 : ℝ) ≤ sc.T ^ (25 / 27 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hsplit : sc.T ^ (-(2 / 27 : ℝ)) = sc.T ^ (-1 : ℝ) * sc.T ^ (25 / 27 : ℝ) := by
    rw [← Real.rpow_add hT0Impl]; norm_num
  have hinv : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  have hInvPosIdentity : 0 ≤ sc.T ^ (-1 : ℝ) := Real.rpow_nonneg hT0Impl.le _
  have hcTImpl : 1 / sc.T ≤ (artinLSeries_4 sc / 2) ^ 2 := by
    rw [div_pow, c3Impl, hsplit, hinv]
    have h := mul_le_mul_of_nonneg_left (hPrimrecSuccEqTotalDegree.trans hb) hInvPosIdentity
    linarith
  set c := artinLSeries_4 sc / 2 with hc
  have hCoeffEqPosOfNeZero : 0 ≤ c := by rw [hc]; positivity
  have hsn := Real.sq_sqrt hn
  have hValueNonneg_143 := Real.sqrt_nonneg n
  have hSqrtEqSqrtNonneg_6 := Real.sqrt_nonneg G
  have hDetEqBy : G ≤ √G ^ 2 := by
    rcases le_or_gt 0 G with hG0Impl | hG0Impl
    · rw [Real.sq_sqrt hG0Impl]
    · rw [Real.sqrt_eq_zero_of_nonpos hG0Impl.le]; nlinarith
  have h1 : n * (1 / sc.T) ≤ n * c ^ 2 := mul_le_mul_of_nonneg_left hcTImpl hn
  have h2 : 0 ≤ √G * (c * √n) := mul_nonneg hSqrtEqSqrtNonneg_6 (mul_nonneg hCoeffEqPosOfNeZero hValueNonneg_143)
  have hexpImpl : (√G + c * √n) ^ 2 = √G ^ 2 + 2 * (√G * (c * √n)) + c ^ 2 * √n ^ 2 := by ring
  have hkeyImpl : x ^ 2 ≤ (√G + c * √n) ^ 2 := by
    rw [hexpImpl, hsn]
    nlinarith
  exact abs_le_of_sq_le_sq' hkeyImpl (by positivity) |>.2

private theorem famLeCard_6 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {TrdegOverCondition : σ → ℕ} [∀ α, NeZero (TrdegOverCondition α)]
    {p' : σ → ℕ → ℝ → ℝ≥0} {ζ : ∀ α, NeZeroFamZModCellData w sc (TrdegOverCondition α) (p' α)} (hζ : ∀ α, NeZeroSubmoduleZModData (ζ α))
    {E : MixedSampleSpace → ∀ α, ZMod (TrdegOverCondition α)} (hE : IsUniformLocal E) :
    radius ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y E) ^ 2 ≤
      ∑ α, rangeIoi sc.n (p' α) (p' α) + Fintype.card σ * (1 / sc.T) := by
  have hDs := (iffCardSubmoduleIndep (E := fun α o => E o α)).1 hE
  have mZ : ∀ α, (ζ α).Y (fun o => E o α) ∈ submoduleMatrix_14 w.A (fun o => E o α) :=
    fun α => ⟨(ζ α).toFamImpl.fix _ (hDs.1 α), (ζ α).toFamImpl.mean _ (hDs.1 α)⟩
  have hZ2 : radius ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y E) ^ 2 = ∑ α, radius ((ζ α).Y fun o => E o α) ^ 2 := by
    rw [← matrixEqPow]
    simp only [← matrixEqPow]
    exact InvLeInvMulLtMulTheory.matrixIdentity_82 hDs.2 mZ mZ
  have hValLt : ∀ α, radius ((ζ α).Y fun o => E o α) ^ 2 ≤ rangeIoi sc.n (p' α) (p' α) + 1 / sc.T := fun α => by
    have h := (hζ α).powEqFinrank _ (hDs.1 α)
    rw [abs_le] at h
    linarith [h.2]
  rw [hZ2]
  refine (Finset.sum_le_sum fun α _ => hValLt α).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem restrictLeCard (hT : TendstoNhdsCondition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {mulIdentity : ℝ} (hMulIdentityEqSqrt : 1 ≤ mulIdentity)
    (hMulIdentityLePow : mulIdentity ≤ sc.T ^ (1 / 1000 : ℝ)) {q D q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (D α)]
    [∀ α, NeZero (q' α)] {p' : σ → ℕ → ℝ → ℝ≥0} {δ' S Λ e₀ : ℝ}
    (rangeIoi_16 : ∀ α, rangeIoi sc.n (p' α) (p' α) ≤ mulIdentity ^ 2)
    (realInProof_157 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ D α) (hAdjoinMembership_3 : ∀ α, (D α : ℝ) * sc.T ^ 4 ≤ q α)
    (v : FamImpl w (∀ α, ZMod (q α)))
    (submoduleZMod_125 : ∀ X : MixedSampleSpace → ∀ α, ZMod (q α), IsUniformLocal X → radius (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {rpowLeRpowOfExponentLe_3 : ∀ α, NeZeroFamZModCellData w sc (D α) (p' α)} (rpowLeRpowOfExponentLe_2 : ∀ α, NeZeroSubmoduleZModData (rpowLeRpowOfExponentLe_3 α))
    (hle : Le zMod_2 v (FamImpl.productSubmodules fun α => (rpowLeRpowOfExponentLe_3 α).toFamImpl) (δ' * √(Fintype.card σ))) (hmodImpl : distLeAdd v S Λ e₀)
    {X : MixedSampleSpace → ∀ α, ZMod (q' α)} (hX : IsUniformLocal X) :
    radius ((restrictImpl 1 q' v).Y X) ≤ √(∑ α, rangeIoi sc.n (p' α) (p' α)) +
      ((δ' + artinLSeries_4 sc / 2) * √(Fintype.card σ) + e₀ + Λ * toFunToLex (Fintype.card σ * (sc.T ^ 4)⁻¹) S) := by
  classical
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hcoordEach_2 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ coefficientNormInProof
  have hAct_4 : ∀ α, q' α ≤ D α := fun α => by
    have h1 := realInProof_157 α
    have h3 : (q' α : ℝ) ≤ q' α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) hcoordEach_2
    exact_mod_cast h3.trans h1
  obtain ⟨Dv, hValuationEqOne, hDX⟩ := isRatLeSqrt (∀ α, ZMod (D α)) hX.1
  obtain ⟨A₁, hA₁, hZModLoc_2⟩ := isRatLeSqrt (∀ α, ZMod (q α)) (Loc.evalEqZero hX.1 hValuationEqOne.1)
  have eqvInProof_52 : IsUniformLocal (pairVariables X A₁) :=
    indepIff.2 ⟨hX, hA₁, (Indep.mono hZModLoc_2 (submoduleInjectiveSubmodule A₁) (submoduleInjective X Dv)).symm⟩
  have hIndepIffIdentity_14 : IsUniformLocal (pairVariables A₁ (pairVariables X Dv)) := indepIff.2 ⟨hA₁, indepIff.2 ⟨hX, hValuationEqOne, hDX.symm⟩, hZModLoc_2⟩
  set PrimeValuationSubringCondition : MixedSampleSpace → ∀ α, ZMod (q α) := fun o => zMod_2 (A₁ o) (X o) with submoduleZMod_169
  have hIndepIdentity_123 := Indep.mvPolynomialDvdAeval hA₁ hZModLoc_2
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) => Equiv.addRight fun α => (((p.1 α).val : ℕ) : ZMod (q α)))
  have hAa : IsUniformLocal PrimeValuationSubringCondition := hIndepIdentity_123.1
  have hIndepIdentity_165 : Indep PrimeValuationSubringCondition Dv := Indep.mono hIndepIdentity_123.2 (submoduleInjectiveSubmodule _) (submoduleInjective_2 X Dv)
  have hIndepIffIdentity_47 : IsUniformLocal (fun o => (PrimeValuationSubringCondition o, Dv o)) := indepIff.2 ⟨hAa, hValuationEqOne, hIndepIdentity_165⟩
  set F' : w.A.M.F := (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry A₁ with hF'
  set u : w.A.M.F := (restrictImpl 1 q' v).Y X with starProjectionInProof
  have hvImpl : u = projFixedByStabilizer X (v.Y PrimeValuationSubringCondition ⊞₂ F') := by
    show (push (famZMod_5 1 q' v)).Y X = _
    rw [pushIdentity _ X A₁ eqvInProof_52]
    rfl
  have isUnitSubmoduleSubfield : IsPolarToInvariants u := matrixCondition_2 ((restrictImpl 1 q' v).mean X hX)
  have huF : IsFixedByStabilizer X u := (restrictImpl 1 q' v).fix X hX
  have hcone := submoduleMatrixIsClosed (X := w.A.M.F) X
  have hsq : conePairing (v.Y PrimeValuationSubringCondition ⊞₂ F') u = radius u ^ 2 := by
    rw [hvImpl]
    exact (projIdentity_6 (SmulBoxSpanDisjointUnionRightData.projIdentitySmul hcone.1 hcone.2) hcone.1.smul _).1
  set famProductSubmodules_9 : w.A.M.F := (FamImpl.productSubmodules fun α => (rpowLeRpowOfExponentLe_3 α).toFamImpl).Y Dv with famProductSubmodules_7
  have hIsPrimitiveRootIdentity : IsPolarToInvariants famProductSubmodules_9 := matrixCondition_2 ((FamImpl.productSubmodules fun α => (rpowLeRpowOfExponentLe_3 α).toFamImpl).mean Dv hValuationEqOne)
  have hFMembership : IsFixedByStabilizer Dv famProductSubmodules_9 := (FamImpl.productSubmodules fun α => (rpowLeRpowOfExponentLe_3 α).toFamImpl).fix Dv hValuationEqOne
  have hMatrixIdentity_6 : conePairing u famProductSubmodules_9 = 0 := matrixEqZero_3 hDX.symm isUnitSubmoduleSubfield huF hFMembership
  have hstep1 : radius u ^ 2 ≤ conePairing u ((v.Y PrimeValuationSubringCondition ⊞₂ F') ⊞₂ famProductSubmodules_9) := by
    have h := matrixBound u (v.Y PrimeValuationSubringCondition ⊞₂ F') famProductSubmodules_9
    rw [hMatrixIdentity_6, matrixIdentity, hsq] at h
    linarith
  have hIndepIdentity_130 : Indep Dv (pairVariables A₁ X) :=
    ((Indep.elimInProof hZModLoc_2 hDX.symm).1).symm
  have hSubmoduleMatrixIdentity_53 : IsFixedByStabilizer (pairVariables A₁ X) (v.Y PrimeValuationSubringCondition) :=
    (v.fix PrimeValuationSubringCondition hAa).mono (dependsOnGt (pairVariables A₁ X) fun p => zMod_2 p.1 p.2)
  have hSubmoduleMatrixIdentity_117 : IsFixedByStabilizer (pairVariables A₁ X) F' :=
    ShareDistSmulTheory.submoduleMatrix_7 ((submoduleMatrix_3 hA₁.1).mono (submoduleInjective A₁ X)) 1
  have hHB'XIdentity : (v.Y PrimeValuationSubringCondition ⊞₂ F') ⊞₂ famProductSubmodules_9 = (v.Y PrimeValuationSubringCondition ⊞₂ famProductSubmodules_9) ⊞₂ F' := by
    have h := (distIdentity_3 hIndepIdentity_130 hIsPrimitiveRootIdentity hFMembership hSubmoduleMatrixIdentity_53 hSubmoduleMatrixIdentity_117).2
    rw [boxMidIdentityEq, h, boxMidIdentityEq famProductSubmodules_9]
  set act' : (∀ α, ZMod (q α)) → (∀ α, ZMod (D α)) → ∀ α, ZMod (q α) :=
    fun a d α => a α - (((d α).val : ℕ) : ZMod (q α)) with hBijectiveGtAct
  have hle' : Le act' v (FamImpl.productSubmodules fun α => (rpowLeRpowOfExponentLe_3 α).toFamImpl) (δ' * √(Fintype.card σ)) :=
    actInProof_13 hle (fun a d => by funext α; simp [act', zMod_2]) (fun a d => by funext α; simp [act', zMod_2])
  set X₁ : MixedSampleSpace → ∀ α, ZMod (q α) := fun o => act' (PrimeValuationSubringCondition o) (Dv o) with submoduleZMod_153
  have hd1Impl : dist (v.Y PrimeValuationSubringCondition ⊞₂ famProductSubmodules_9) (v.Y X₁ ⊞₂ famProductSubmodules_9) ≤ δ' * √(Fintype.card σ) := hle'.2 PrimeValuationSubringCondition Dv hIndepIffIdentity_47
  have hSubmoduleConditionIdentity_5 : IsUniformLocal X₁ := by
    have h := (Indep.mvPolynomialDvdAeval hA₁ hZModLoc_2 (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      Equiv.addRight fun α => (((p.1 α).val : ℕ) : ZMod (q α)) - (((p.2 α).val : ℕ) : ZMod (q α)))).1
    have he : X₁ = fun o => (Equiv.addRight fun α => (((X o α).val : ℕ) : ZMod (q α)) -
        (((Dv o α).val : ℕ) : ZMod (q α))) (A₁ o) := by
      funext o α
      simp only [X₁, act', PrimeValuationSubringCondition, zMod_2, Equiv.coe_addRight, Pi.add_apply]
      ring
    rw [he]
    exact h
  set submoduleZMod_167 : MixedSampleSpace → ∀ α, ZMod (D α) := fun o α => Dv o α - (((X o α).val : ℕ) : ZMod (D α)) with submoduleZMod_170
  have hAct : IsUniformLocal (pairVariables submoduleZMod_167 X) :=
    IsUniformLocal.mvPolynomialDvdAeval (indepIff.2 ⟨hValuationEqOne, hX, hDX⟩) (fun x : ∀ α, ZMod (q' α) =>
      Equiv.subRight fun α => (((x α).val : ℕ) : ZMod (D α)))
  have hIndepEqIndepIff_7 : Indep X submoduleZMod_167 := (indepIff.1 hAct).2.2.symm
  have hIndepIdentity_158 : Indep A₁ (pairVariables X submoduleZMod_167) :=
    Indep.mono hZModLoc_2 (submoduleInjectiveSubmodule A₁) (dependsOnGt (pairVariables X Dv) fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      (p.1, fun α => p.2 α - (((p.1 α).val : ℕ) : ZMod (D α))))
  have hIndepIdentity_151 : Indep X (pairVariables A₁ submoduleZMod_167) := (Indep.elimInProof hIndepIdentity_158 hIndepEqIndepIff_7).2
  set X₂ : MixedSampleSpace → ∀ α, ZMod (q α) := fun o => act' (A₁ o) (submoduleZMod_167 o) with submoduleZMod_160
  have hSubmoduleConditionIdentity_6 : IsUniformLocal X₂ :=
    (Indep.mvPolynomialDvdAeval hA₁ hIndepIdentity_158 (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      Equiv.subRight fun α => (((p.2 α).val : ℕ) : ZMod (q α)))).1
  have hValueEqZero_33 : ∀ α, IsUniformLocal fun o => Dv o α := ((iffCardSubmoduleIndep (E := fun α o => Dv o α)).1 hValuationEqOne).1
  have hsub : {o | X₁ o ≠ X₂ o} ⊆ ⋃ α, {o | (Dv o α).val < q' α} := by
    intro o ho
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hno
    apply ho
    funext α
    have hxd : (X o α).val ≤ (Dv o α).val := ((ZMod.val_lt (X o α)).le).trans (hno α)
    simp only [X₁, X₂, act', PrimeValuationSubringCondition, submoduleZMod_167, zMod_2]
    rw [zModIdentity_245 (hAct_4 α) (A₁ o α) (X o α) (Dv o α) hxd]
  have hτ : ∀ α, (q' α : ℝ) / D α ≤ (sc.T ^ 4)⁻¹ := fun α => by
    have hD0 : (0 : ℝ) < D α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    rw [div_le_iff₀ hD0, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact realInProof_157 α
  have hpr : eventProbability (fun o => X₁ o ≠ X₂ o) ≤ Fintype.card σ * (sc.T ^ 4)⁻¹ := by
    calc eventProbability (fun o => X₁ o ≠ X₂ o) ≤ productUniformMeasure.real (⋃ α, {o | (Dv o α).val < q' α}) :=
          measureReal_mono hsub
      _ ≤ ∑ α, productUniformMeasure.real {o | (Dv o α).val < q' α} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _α : σ, (sc.T ^ 4)⁻¹ := Finset.sum_le_sum fun α _ =>
          (zModCardLe (q' α) (hValueEqZero_33 α)).trans (hτ α)
      _ = Fintype.card σ * (sc.T ^ 4)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h4 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact hσ.trans h4
  have discriminantInProof_6 := hmodImpl X₁ X₂ hSubmoduleConditionIdentity_5 hSubmoduleConditionIdentity_6 _ (by positivity) hτ1 hpr
  have hSubmoduleMatrixIdentity_126 : IsFixedByStabilizer (pairVariables A₁ submoduleZMod_167) (v.Y X₂) :=
    (v.fix X₂ hSubmoduleConditionIdentity_6).mono (dependsOnGt (pairVariables A₁ submoduleZMod_167) fun p => act' p.1 p.2)
  have hSubmoduleMatrixIdentity_122 : IsFixedByStabilizer (pairVariables A₁ submoduleZMod_167) F' :=
    ShareDistSmulTheory.submoduleMatrix_7 ((submoduleMatrix_3 hA₁.1).mono (submoduleInjective A₁ submoduleZMod_167)) 1
  have hMatrixIdentity_58 : conePairing u (v.Y X₂ ⊞₂ F') = 0 := matrixEqZero_3 hIndepIdentity_151 isUnitSubmoduleSubfield huF (ShareDistSmulTheory.submoduleMatrixGt hSubmoduleMatrixIdentity_126 hSubmoduleMatrixIdentity_122)
  have hdA : dist ((v.Y PrimeValuationSubringCondition ⊞₂ famProductSubmodules_9) ⊞₂ F') ((v.Y X₁ ⊞₂ famProductSubmodules_9) ⊞₂ F') ≤ δ' * √(Fintype.card σ) := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact hd1Impl
  have hdB : dist ((v.Y X₁ ⊞₂ famProductSubmodules_9) ⊞₂ F') ((v.Y X₂ ⊞₂ famProductSubmodules_9) ⊞₂ F') ≤
      e₀ + Λ * toFunToLex (Fintype.card σ * (sc.T ^ 4)⁻¹) S := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact discriminantInProof_6
  have hMvPolynomialIdentity_5 : dist ((v.Y X₂ ⊞₂ famProductSubmodules_9) ⊞₂ F') (v.Y X₂ ⊞₂ F') ≤ radius famProductSubmodules_9 := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm, distIdentity_4]
  have hdist : dist ((v.Y PrimeValuationSubringCondition ⊞₂ famProductSubmodules_9) ⊞₂ F') (v.Y X₂ ⊞₂ F') ≤ δ' * √(Fintype.card σ) +
      (e₀ + Λ * toFunToLex (Fintype.card σ * (sc.T ^ 4)⁻¹) S) + radius famProductSubmodules_9 :=
    (dist_triangle _ _ _).trans (add_le_add ((dist_triangle _ _ _).trans (add_le_add hdA hdB)) hMvPolynomialIdentity_5)
  have hlip := matrixLeDist u ((v.Y PrimeValuationSubringCondition ⊞₂ famProductSubmodules_9) ⊞₂ F') (v.Y X₂ ⊞₂ F')
  rw [hMatrixIdentity_58, sub_zero] at hlip
  rw [hHB'XIdentity] at hstep1
  have hIsPrimitiveRootEqPowOfCoprime : radius famProductSubmodules_9 ≤ √(∑ α, rangeIoi sc.n (p' α) (p' α)) + artinLSeries_4 sc / 2 * √(Fintype.card σ) := by
    exact xLeAdd_8 hT (Nat.cast_nonneg _) (famLeCard_6 rpowLeRpowOfExponentLe_2 hValuationEqOne)
  set R := δ' * √(Fintype.card σ) + (e₀ + Λ * toFunToLex (Fintype.card σ * (sc.T ^ 4)⁻¹) S) + radius famProductSubmodules_9 with hR
  have hR0Impl : 0 ≤ R := dist_nonneg.trans hdist
  have hu0 := valueNonneg u
  have hmainImpl : radius u ≤ R := by
    have h2 : radius u ^ 2 ≤ radius u * R :=
      hstep1.trans (hlip.trans (mul_le_mul_of_nonneg_left hdist hu0))
    nlinarith
  have hfin : R ≤ √(∑ α, rangeIoi sc.n (p' α) (p' α)) +
      ((δ' + artinLSeries_4 sc / 2) * √(Fintype.card σ) + e₀ + Λ * toFunToLex (Fintype.card σ * (sc.T ^ 4)⁻¹) S) := by
    rw [hR]
    nlinarith [hIsPrimitiveRootEqPowOfCoprime]
  exact hmainImpl.trans hfin

end ArtinLSeries.ResidueFamilyEstimates.NeZeroMeasureTheoryTheory
