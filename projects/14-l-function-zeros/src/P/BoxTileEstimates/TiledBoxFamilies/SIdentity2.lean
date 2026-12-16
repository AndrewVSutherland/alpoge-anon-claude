module
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData
public import P.ResidueBoxFamilies.UniformVariables.DistLeAdd
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2
public import P.ResidueConePoints.CoordinateUpdates.UpdateHconv
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
public import P.BoxTileEstimates.TiledBoxFamilies.PowBound3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxOneLeSqrtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

private theorem toFunInvFunGt {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : MixedSampleSpace → ∀ α, Γ α} {X : MixedSampleSpace → ∀ α, Δ α} (h : IsUniformLocal (pairVariables A X)) :
    (∀ α, IsUniformLocal fun o => (A o α, X o α)) ∧ MutuallyIndependent fun α o => (A o α, X o α) := by
  have hu : IsUniformLocal (fun o (α : σ) => (A o α, X o α)) :=
    IsUniformLocal.comp h (f := fun p α => (p.1 α, p.2 α))
      (uniqueApplySymmApply
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  exact iffCardSubmoduleIndep.1 hu

theorem sIdentity_40 (hS : NeZeroMeasurableConditionCondition) (c₂ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (sc₂ : UltrafilterTendstoAtTopRepData) (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)] (J₂ : ∀ α, w.AtTopMeasureCondition sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω → sc₂.n = sc.n → sc₂.lo = sc.lo → sc₂.Y = sc.Y → sc.T ≤ sc₂.T → sc.e ≤ sc₂.e →
      sc₂.G = sc.G → sc₂.τ = sc.τ → ∀ c' : ℕ, c₀ ≤ c' → ParWidthFactorialBoundTestData c' sc₂ g →
      (∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α) → (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) →
      ArtinLSeriesCondition_2 e Q₂ (H * (g.β * sc.T) ^ c) 1 →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N) (D : MixedSampleSpace → Box Q₂), IsUniformLocal (fun o => (B' o, Z o, D o)) →
      dist ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o)) ⊞₂
          entropyFiltration w.A.toGaussianGeometry D)
        ((famBox e (fun α => (J₂ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y
            (fun o => zMod_2 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) ⊞₂
          entropyFiltration w.A.toGaussianGeometry D) ≤ (sc.T ^ c₂)⁻¹ := by
  classical
  refine ⟨8 * c₂ + 40, ?_⟩
  intro c hc w sc g hR hAevalEqBy_2 Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hsetImpl J u hu sc₂ Q₂ _ J₂ hω hn hlo hY hT he
    hG₂ hτ c' hc' hR₂ hQ₂ hLogIdentity_22 hMatrixBound B' Z D hU
  have hTBound_2 : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  set t : ℝ := (sc.T ^ c)⁻¹ with ht
  have ht0Impl : 0 ≤ t := by positivity
  have hScEqHT_2 : 1 ≤ sc.T ^ c := one_le_pow₀ coefficientNormInProof
  have ht1Impl : t ≤ 1 := inv_le_one_of_one_le₀ hScEqHT_2
  obtain ⟨hB', hmaxIdx, hHBHmaxIdx⟩ := (indepIff (E := B') (E' := fun o => (Z o, D o))).1 hU
  obtain ⟨hZImpl, hD, hIndepIffHmaxIdx⟩ := (indepIff (E := Z) (E' := D)).1 hmaxIdx
  have hind : Indep (pairVariables B' Z) D := (Indep.elimInProof hHBHmaxIdx hIndepIffHmaxIdx).1
  have hBZ : IsUniformLocal (pairVariables B' Z) := indepIff.2 ⟨hB', hZImpl,
    hHBHmaxIdx.mono (fun _ _ h => h) (fun o o' h => congrArg Prod.fst h)⟩
  set X₁ : MixedSampleSpace → Box Q := fun o => e.mvPolynomialDvdAeval u (zMod_2 (B' o) (Z o)) with hX₁
  set D' : MixedSampleSpace → Box Q₂ := fun o => e.mvPolynomialDvdAeval u (D o) with hD'
  set X₂ : MixedSampleSpace → Box Q₂ := fun o => e.mvPolynomialDvdAeval u (zMod_2 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o))
    with hX₂
  have hSubmoduleConditionIdentity_5 : IsUniformLocal X₁ := IsUniformLocal.comp (IsUniformLocal.comp hBZ boxGtZMod) (e.submoduleCondition_3 u)
  have hPowIdentity_202 : IsUniformLocal D' := IsUniformLocal.comp hD (e.submoduleCondition_3 u)
  have hBox_20 : IsDeterminedBy X₁ (pairVariables B' Z) := fun o o' h => by
    have h1 : B' o = B' o' := congrArg Prod.fst h
    have h2 : Z o = Z o' := congrArg Prod.snd h
    show e.mvPolynomialDvdAeval u (zMod_2 (B' o) (Z o)) = e.mvPolynomialDvdAeval u (zMod_2 (B' o') (Z o'))
    rw [h1, h2]
  have hFiniteDimensionalEqHcomapEq : IsDeterminedBy D' D := fun o o' h => by
    show e.mvPolynomialDvdAeval u (D o) = e.mvPolynomialDvdAeval u (D o')
    rw [h]
  have hcomapEq : IsDeterminedBy D D' := fun o o' h => (e.mvPolynomialDvdAeval u).injective h
  have hIndepEqMono_27 : Indep X₁ D' := hind.mono hBox_20 hFiniteDimensionalEqHcomapEq
  have hDX : IsUniformLocal (pairVariables D' X₁) := indepIff.2 ⟨hPowIdentity_202, hSubmoduleConditionIdentity_5, hIndepEqMono_27.symm⟩
  obtain ⟨hcu, hci⟩ := toFunInvFunGt hDX
  have hBox_23 := (iffCardSubmoduleIndep (E := fun α o => D' o α)).1 hPowIdentity_202
  have hBox_3 := (iffCardSubmoduleIndep (E := fun α o => X₁ o α)).1 hSubmoduleConditionIdentity_5
  have hIndepIffIdentity_13 : IsUniformLocal (pairVariables D (pairVariables B' Z)) := indepIff.2 ⟨hD, hBZ, hind.symm⟩
  have hZModEqBy_10 : IsUniformLocal (pairVariables (fun o => D o + fun β => ((B' o β).val : ZMod (Q₂ β))) Z) := by
    obtain ⟨locB, -, hi⟩ := indepIff.1
      (IsUniformLocal.addGt hIndepIffIdentity_13 (fun p : Box Q × Box N => fun β => ((p.1 β).val : ZMod (Q₂ β))))
    exact indepIff.2 ⟨locB, hZImpl, hi.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)⟩
  have hSubmoduleConditionIdentity_6 : IsUniformLocal X₂ := IsUniformLocal.comp (IsUniformLocal.comp hZModEqBy_10 boxGtZMod) (e.submoduleCondition_3 u)
  have hBox_18 := (iffCardSubmoduleIndep (E := fun α o => X₂ o α)).1 hSubmoduleConditionIdentity_6
  have hT₂ : sc.T ≤ sc₂.T := hT
  have hMinpolyDistinct : 100 ≤ min (2 * sc.T) sc₂.T := le_min (by linarith) (by linarith)
  have hMinEqMinLeRight_2 : min (2 * sc.T) sc₂.T ≤ sc₂.T := min_le_right _ _
  let sc₃ : UltrafilterTendstoAtTopRepData :=
    { ω := sc₂.ω, n := sc₂.n, T := min (2 * sc.T) sc₂.T, e := sc₂.e, τ := sc₂.τ, G := sc₂.G, lo := sc₂.lo,
      Y := sc₂.Y, existsComputableEffectiveCase := sc₂.existsComputableEffectiveCase, nBound := sc₂.nBound,
      hLogLeT := le_min (by rw [hn, hY]; linarith [sc.hLogLeT]) sc₂.hLogLeT,
      tEqLeSelfPowLe := hMinpolyDistinct, maxBound := hMinEqMinLeRight_2.trans sc₂.maxBound, valuePos := sc₂.valuePos,
      addLeLog := sc₂.addLeLog.trans (one_div_le_one_div_of_le (by linarith) hMinEqMinLeRight_2),
      valuePos_2 := sc₂.valuePos_2,
      hPowBound_2 := sc₂.hPowBound_2.trans (pow_le_pow_left₀ (div_nonneg sc₂.valuePos.le (by linarith))
        (div_le_div_of_nonneg_left sc₂.valuePos.le (by linarith) hMinEqMinLeRight_2) 4),
      hPowBound := sc₂.hPowBound }
  let hGt_58 : ∀ α, w.AtTopMeasureCondition sc₃ (Q₂ α) (st α) := fun α =>
    { toNeZeroSubmoduleZModDigitsData := (J₂ α).toNeZeroSubmoduleZModDigitsData, of_applyInProof := (J₂ α).of_applyInProof, le_one := (J₂ α).le_one, supp := (J₂ α).supp,
      hat := (J₂ α).hat, hCardBound := le_min (hLogIdentity_22 α) (J₂ α).hCardBound }
  have hInrEqLog_2 : sc₃.τ = sc.τ := hτ
  have hAddEqLeTrans : sc.τ ≤ t := by
    have h1 : sc.e ≤ t := hR.1.1
    have he1 : sc.e ≤ 1 := sc.addLeLog.trans (by rw [div_le_one hT0Impl]; linarith)
    have h2 : sc.e / sc.T ≤ sc.e := div_le_self sc.valuePos.le coefficientNormInProof
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.valuePos.le hT0Impl.le) (h2.trans he1) (by norm_num)
    linarith [sc.hPowBound_2]
  have hres : ∀ α, ∃ J' : w.AtTopMeasureCondition sc₃ (Q α) (st α), J'.Y = (J α).Y := fun α =>
    ZeroFreeHalfPlane.PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w (J α) hω hn hlo hY (le_min (by linarith) hT₂) he (le_of_eq hG₂.symm) (le_of_eq hτ)
      (by show 10 * sc₂.Y ^ sc₂.n ≤ sc₂.τ * Q α; rw [hY, hn, hτ]; exact (J α).hat)
  choose submoduleMvPolynomial hPowEqHalfLeSelf using hres
  set W : ∀ α, MixedSampleSpace → ZMod (Q₂ α) := fun α => mvPolynomialPolynomial_2 (fun o => D' o α) (lieLeNorm fun o => X₁ o α) with hW
  have hIsUnitEqBy : ∀ α, IsUniformLocal (W α) := fun α => by
    have hi : Indep (fun o => D' o α) (lieLeNorm fun o => X₁ o α) :=
      ((indepIff (E := fun o => D' o α) (E' := fun o => X₁ o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [lieLeNorm, h])
    exact ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.indepEquiv (hBox_23.1 α) hi
  have hA : ∀ α, dist ((hGt_58 α).Y (W α) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => D' o α))
      ((submoduleMvPolynomial α).Y (fun o => X₁ o α) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => D' o α)) ≤
      50 * sc₃.e + 4 * binEntropyBound (t + sc₃.τ) sc₃.T := fun α => by
    have hXD : Indep (fun o => X₁ o α) (fun o => D' o α) :=
      ((indepIff (E := fun o => D' o α) (E' := fun o => X₁ o α)).1 (hcu α)).2.2.symm
    have hDiv : Indep (fun o => D' o α) (lieLeNorm fun o => X₁ o α) :=
      hXD.symm.mono (fun o o' h => h) (fun o o' h => by simp only [lieLeNorm, h])
    have hAevalGtElim : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have hCastPosIdentity_3 : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    have hcard : (Fintype.card (ZMod (Q₂ α)) : ℝ) ≤ Real.exp sc₃.T := by
      rw [ZMod.card]
      calc (Q₂ α : ℝ) = Real.exp (Real.log (Q₂ α)) := (Real.exp_log hCastPosIdentity_3).symm
        _ ≤ Real.exp sc₃.T := Real.exp_le_exp.2 ((hGt_58 α).hCardBound)
    have isSymmInProof_32 : t + sc₃.τ ≤ 1 / 2 := by
      have : t ≤ 1 / 100 := by
        rw [ht]; exact (inv_anti₀ (by norm_num) (le_trans hTBound_2 (le_self_pow₀ coefficientNormInProof (by omega)))).trans
          (by norm_num)
      rw [hInrEqLog_2]; linarith
    refine ArtinLSeries.ResidueFamilyEstimates.HconeLeOneTheory.distLeAdd_26 w (hGt_58 α) (submoduleMvPolynomial α) (c := fun o => D' o α)
      (hBox_23.1 α).1 hcard (hBox_3.1 α) hXD (fun d => ((d.val : ℕ) : ℤ)) (hIsUnitEqBy α) isSymmInProof_32 ?_
    have hInrGt_2 := submoduleZModLePow (X := fun o => D' o α) (V := lieLeNorm fun o => X₁ o α) (hBox_23.1 α) hDiv (m := Q α)
      (fun o => by
        have h1 : ((X₁ o α).val : ℝ) < Q α := by exact_mod_cast ZMod.val_lt (X₁ o α)
        simp only [lieLeNorm]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
    have hle : (Q α : ℝ) / Q₂ α ≤ t := by
      rw [div_le_iff₀ hCastPosIdentity_3, ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hQ₂ α
    exact hInrGt_2.trans hle
  have hAddBound_15 : 1 ≤ g.β := hScEqHT_2.trans hR.2.2.2.1
  have hN' : ∀ α, (N α : ℝ) ≤ t * Q α := fun α => by
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hsetImpl.hLe_4 α
  have hQ' : ∀ α, (Q α : ℝ) ≤ t * Q₂ α := fun α => by
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hQ₂ α
  have hMatrixBound_10 : ∀ π, |(u : ℝ)| * Q (e.lo π) ≤ t * Q (e.up π) := fun π => by
    have h1 := hsetImpl.tilesInProof π
    have logInProof_149 : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
      pow_le_pow_left₀ hT0Impl.le (le_mul_of_one_le_left hT0Impl.le hAddBound_15) c
    have hQl : (0 : ℝ) ≤ Q (e.lo π) := Nat.cast_nonneg _
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have hH0 : 0 ≤ H := by linarith [hsetImpl.oneBound_4]
    calc |(u : ℝ)| * Q (e.lo π) * sc.T ^ c ≤ H * Q (e.lo π) * (g.β * sc.T) ^ c :=
          mul_le_mul (mul_le_mul_of_nonneg_right hu hQl) logInProof_149 (by positivity) (mul_nonneg hH0 hQl)
      _ = H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) := by ring
      _ ≤ Q (e.up π) := h1
  have hMulEqDivLeDivIff : 4 * t ≤ 1 / 4 := by
    have : t ≤ 1 / 100 := by
      rw [ht]; exact (inv_anti₀ (by norm_num) (le_trans hTBound_2 (le_self_pow₀ coefficientNormInProof (by omega)))).trans
        (by norm_num)
    linarith
  have hB : ∀ α, dist ((hGt_58 α).Y (W α)) ((hGt_58 α).Y (fun o => X₂ o α)) ≤
      20 * sc₃.e + 20 * binEntropyBound (2 * (4 * t) + 2 * sc₃.τ) sc₃.T := fun α =>
    ZeroFreeHalfPlane.PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_3 w (hGt_58 α) (hGt_58 α) (hIsUnitEqBy α) (hBox_18.1 α) hMulEqDivLeDivIff
      (ArtinLSeries.ValLtCardEquivTheory.zModLeMul e u ht0Impl hN' hQ' hMatrixBound_10 hU α)
  have hF : entropyFiltration w.A.toGaussianGeometry D = boxSum Finset.univ fun α => entropyFiltration w.A.toGaussianGeometry fun o => D' o α := by
    rw [ZeroFreeHalfPlane.MeasurableIndicatorConstIffMemMapTheory.updateEq hcomapEq hFiniteDimensionalEqHcomapEq]
    exact (spanIdentity_11 w.A hBox_23.2 fun α => (hBox_23.1 α).1).symm
  set x : σ → w.A.M.F := fun α => (J α).Y fun o => X₁ o α with hx
  set y : σ → w.A.M.F := fun α => (J₂ α).Y (W α) with hy
  set z : σ → w.A.M.F := fun α => (J₂ α).Y fun o => X₂ o α with hz
  set f : σ → w.A.M.F := fun α => entropyFiltration w.A.toGaussianGeometry fun o => D' o α with hf
  have hgoal : dist ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o)) ⊞₂
        entropyFiltration w.A.toGaussianGeometry D)
      ((famBox e (fun α => (J₂ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y
          (fun o => zMod_2 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) ⊞₂
        entropyFiltration w.A.toGaussianGeometry D) =
      dist (boxSum Finset.univ x ⊞₂ boxSum Finset.univ f) (boxSum Finset.univ z ⊞₂ boxSum Finset.univ f) := by
    rw [hF]; rfl
  rw [hgoal]
  set submoduleExpIdentity_31 : ∀ α, MixedSampleSpace → ZMod (Q₂ α) × ZMod (Q α) := fun α o => (D' o α, X₁ o α) with hBoundedDegreeIdentity
  have hmem : ∀ α, x α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) ∧ y α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) ∧
      f α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) := by
    intro α
    refine ⟨⟨((J α).fix _ (hBox_3.1 α)).mono fun o o' h => congrArg Prod.snd h, (J α).mean _ (hBox_3.1 α)⟩,
      ⟨((J₂ α).fix _ (hIsUnitEqBy α)).mono fun o o' h => ?_, (J₂ α).mean _ (hIsUnitEqBy α)⟩,
      ⟨(submoduleMatrix_3 (hBox_23.1 α).1).mono fun o o' h => congrArg Prod.fst h, ?_⟩⟩
    · have h1 : D' o α = D' o' α := congrArg Prod.fst h
      have h2 : X₁ o α = X₁ o' α := congrArg Prod.snd h
      simp only [hW, mvPolynomialPolynomial_2, lieLeNorm, h1, h2]
    · simpa using FamImpl.valueEqZero_61 (w := w) (1 : ℝ≥0) _ (hBox_23.1 α)
  have hxf : ∀ α, x α ⊞₂ f α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) := fun α =>
    ⟨ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory.submoduleMatrixGt (hmem α).1.1 (hmem α).2.2.1, by
      rw [L2Filtration.addIdentity, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have hyf : ∀ α, y α ⊞₂ f α ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 α) := fun α =>
    ⟨ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory.submoduleMatrixGt (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [L2Filtration.addIdentity, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  have hxy := (distIdentity_18 w.A hci hxf hyf).1
  rw [← (distIdentity_18 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    ← (distIdentity_18 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2] at hxy
  set M : ℝ := (Fintype.card σ : ℝ) with hM
  set b₁ : ℝ := 50 * sc₃.e + 4 * binEntropyBound (t + sc₃.τ) sc₃.T with hb₁
  set b₂ : ℝ := 20 * sc₃.e + 20 * binEntropyBound (2 * (4 * t) + 2 * sc₃.τ) sc₃.T with hb₂
  have hRightNeZeroOfMulDistinct_3 : 0 ≤ b₁ := by
    have := sc₂.valuePos
    have : 0 ≤ binEntropyBound (t + sc₃.τ) sc₃.T := Real.sqrt_nonneg _
    show 0 ≤ 50 * sc₂.e + 4 * binEntropyBound (t + sc₃.τ) sc₃.T
    positivity
  have hd1Impl : dist (boxSum Finset.univ x ⊞₂ boxSum Finset.univ f) (boxSum Finset.univ y ⊞₂ boxSum Finset.univ f) ≤
      √M * b₁ := by
    have hsq : dist (boxSum Finset.univ x ⊞₂ boxSum Finset.univ f) (boxSum Finset.univ y ⊞₂ boxSum Finset.univ f) ^ 2 ≤
        (√M * b₁) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hxy]
      calc ∑ α, dist (x α ⊞₂ f α) (y α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, b₁ ^ 2 :=
            Finset.sum_le_sum fun α _ => by
              refine pow_le_pow_left₀ dist_nonneg ?_ 2
              have h := hA α
              rw [hPowEqHalfLeSelf α] at h
              rw [dist_comm]
              exact h
        _ = M * b₁ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have hd2Impl : dist (boxSum Finset.univ y ⊞₂ boxSum Finset.univ f) (boxSum Finset.univ z ⊞₂ boxSum Finset.univ f) ≤
      M * b₂ := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (distBound_7 _ _ _).trans ?_
    calc ∑ α, dist (y α) (z α) ≤ ∑ _α : σ, b₂ := Finset.sum_le_sum fun α _ => hB α
      _ = M * b₂ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hLogLePow_14 : M ≤ sc.T := by
    have h1 := hsetImpl.card_le
    have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    rw [Real.rpow_one] at h2
    exact h1.trans h2
  have he₂ : sc₂.e ≤ (sc.T ^ c')⁻¹ :=
    hR₂.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ hT0Impl.le hT₂ c'))
  have hnum := ArtinLSeries.ValLtCardEquivTheory.powBoundInProof_692 (T := sc.T) (T₃ := sc₃.T) (M := M) (e₂ := sc₂.e) (τ := sc.τ) c c₂ c' hc hc' hTBound_2
    (by show (0 : ℝ) ≤ min (2 * sc.T) sc₂.T; linarith) (min_le_left _ _) hLogLePow_14
    sc₂.valuePos.le he₂ sc.valuePos_2.le hAddEqLeTrans
  have hb : √M * b₁ + M * b₂ = √M * (50 * sc₂.e + 4 * binEntropyBound ((sc.T ^ c)⁻¹ + sc.τ) sc₃.T) +
      M * (20 * sc₂.e + 20 * binEntropyBound (2 * (4 * (sc.T ^ c)⁻¹) + 2 * sc.τ) sc₃.T) := by
    rw [hb₁, hb₂, hInrEqLog_2]
  calc dist (boxSum Finset.univ x ⊞₂ boxSum Finset.univ f) (boxSum Finset.univ z ⊞₂ boxSum Finset.univ f)
      ≤ dist (boxSum Finset.univ x ⊞₂ boxSum Finset.univ f) (boxSum Finset.univ y ⊞₂ boxSum Finset.univ f) +
        dist (boxSum Finset.univ y ⊞₂ boxSum Finset.univ f) (boxSum Finset.univ z ⊞₂ boxSum Finset.univ f) :=
        dist_triangle _ _ _
    _ ≤ √M * b₁ + M * b₂ := add_le_add hd1Impl hd2Impl
    _ ≤ (sc.T ^ c₂)⁻¹ := by rw [hb]; exact hnum

end ArtinLSeries.BoxTileEstimates.BoxOneLeSqrtTheory
