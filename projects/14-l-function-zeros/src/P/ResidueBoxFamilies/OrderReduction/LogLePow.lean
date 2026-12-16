module

public import P.ResidueBoxFamilies.OrderReduction.BoxEvalAddMonoidHom
public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.BoxPlaceSplittings.ComapSubmoduleGt

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.HRRTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory
open ArtinLSeries.BlocksBoxTheory

private theorem unfoldEqInProof_34 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) {z : Fin k → FamImpl w Γ} {z' : Fin k → FamImpl w Γ'}
    {X : MixedSampleSpace → Γ} {X' : MixedSampleSpace → Γ'} (h : ∀ v, (z v).Y X = (z' v).Y X') :
    (aevalEqAlgebraMap hν pt t R z).Y X = (aevalEqAlgebraMap hν pt t R z').Y X' := by
  show relationsInProof hν pt t R z X = relationsInProof hν pt t R z' X'
  unfold relationsInProof supportMonomialData_2
  simp only [h]

private def zMod_193 (q : ℕ) : ZMod q ≃ (Unit → ZMod q) where
  toFun x _ := x
  invFun f := f ()
  left_inv _ := rfl
  right_inv f := funext fun u => by cases u; rfl

private theorem coeffCondition_20 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {s : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q s)
    {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hR : (t : ℝ) * sc.G + 2 ≤ R) : CoeffCondition_3 J.toNeZeroSubmoduleZModDigitsData.toFamImpl (R / t) sc.e := by
  have h := ArtinLSeries.BoxShearEstimates.ApproxBoxTheory.coeffConditionGtCard (σ := Unit) (Q := fun _ => q) (fun _ => J)
    (zMod_193 q) (ResidueGeometry.uniqueApplySymmApply (zMod_193 q)) ht (R := R) (by simpa using hR)
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  refine ⟨u, hu, ?_⟩
  have hY : (comapSubmodule (zMod_193 q) (ResidueGeometry.uniqueApplySymmApply (zMod_193 q)) (FamImpl.productSubmodules fun _ : Unit => J.toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X =
      J.toNeZeroSubmoduleZModDigitsData.toFamImpl.Y X := by
    show boxSum Finset.univ _ = _
    simp [boxSum, Finset.univ_unique, boxEqTop]
    rfl
  simpa [hY] using hd

private theorem artinLSeries_78 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q')
    {s : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q s) : Nonempty (w.AtTopMeasureCondition sc q' s) := by
  subst h
  exact ⟨J⟩

private theorem matrixEqInr_2 {σ Pl rInProof_4 : Type} (e : InjectiveElimCondition Pl rInProof_4 σ) (Q : σ → ℕ) (a : ℕ) (i : rInProof_4) :
    e.matrixInProof_10 a Q (e (Sum.inr i)) = Q (e (Sum.inr i)) := by
  simp [InjectiveElimCondition.matrixInProof_10]


private theorem distBound_17 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (x x' y : w.A.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using distBound x y x' y

private def onePointSubfield_6 {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4]
    (e : InjectiveElimCondition Pl rInProof_4 σ) {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} (Q : σ → ℕ) [∀ α, NeZero (Q α)]
    {st : σ → ℕ → ℝ → ℝ≥0} (hMatrixIdentity_15 : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (v : ℤ) : ∀ β, FamImpl w (FamElimInrDepNilData e Q β)
  | .inl π => comapSubmodule (e₂.mvPolynomialDvdAeval v) (e₂.submoduleCondition_3 v) (FamImpl.productSubmodules fun α => (hMatrixIdentity_15 (inj e π α)).toNeZeroSubmoduleZModDigitsData.toFamImpl)
  | .inr i => (hMatrixIdentity_15 (e (Sum.inr i))).toNeZeroSubmoduleZModDigitsData.toFamImpl

private theorem comapSubmoduleEqFam_2 {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype rInProof_4] [DecidableEq rInProof_4] (e : InjectiveElimCondition Pl rInProof_4 σ) {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} (Q : σ → ℕ)
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (hMatrixIdentity_15 : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (v : ℤ) (X : MixedSampleSpace → Box Q)
    (hX : IsUniformLocal X) :
    (comapSubmodule (e.mvPolynomialDvdAeval v) (e.submoduleCondition_3 v) (FamImpl.productSubmodules fun α => (hMatrixIdentity_15 α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X =
      (FamImpl.productSubmodules (onePointSubfield_6 e Q hMatrixIdentity_15 v)).Y fun o => mulMembership e Q (X o) := by
  show (FamImpl.productSubmodules fun α => (hMatrixIdentity_15 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => e.mvPolynomialDvdAeval v (X o)) = _
  rw [famIdentity_6 e _ _ (comapGt (e.submoduleCondition_3 v) X hX)]
  show boxSum Finset.univ _ = boxSum Finset.univ _
  congr 1
  funext β
  cases β with
  | inl π =>
    show (FamImpl.productSubmodules fun α => (hMatrixIdentity_15 (inj e π α)).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y _ =
      (FamImpl.productSubmodules fun α => (hMatrixIdentity_15 (inj e π α)).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y _
    congr 1
    funext o
    exact mulMembershipIdentity_6 e Q v (X o) π
  | inr i =>
    show (hMatrixIdentity_15 (e (Sum.inr i))).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y _ = (hMatrixIdentity_15 (e (Sum.inr i))).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y _
    congr 1
    funext o
    exact mulMembershipIdentity_3 e Q v (X o) i

theorem logLePow_34 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4] (e : InjectiveElimCondition Pl rInProof_4 σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a Q α)] (ha : e.SignIdentityWittVectorCondition a Q), a ≤ 2 →
    ResidueFamilyEstimates.TendstoNhdsCondition sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → ∀ {Hn : ℝ},
    (∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) → ∀ wi : ℤ, 0 ≤ wi → (wi : ℝ) ≤ Hn →
    (∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) → Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ) →
    (∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) → ∀ t : ℝ≥0, 1 ≤ t →
    ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → ∀ R : ℕ, (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R →
    ∀ {st st' : σ → ℕ → ℝ → ℝ≥0}, (∀ i, st' (e (Sum.inr i)) = st (e (Sum.inr i))) →
    ∀ (hMatrixIdentity_15 : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (J' : ∀ α, w.AtTopMeasureCondition sc (e.matrixInProof_10 a Q α) (st' α))
      (famZMod_32 : ∀ π, w.AtTopMeasureCondition sc (Q (e.lo π)) (st' (e.lo π))) (δ₀ : ℝ),
    (∀ π, SubmoduleZModCondition_29 w sc ν a wi t (st (e.up π)) (st (e.lo π)) (st' (e.up π)) (st' (e.lo π)) δ₀) →
    sc.e ≤ (sc.T ^ c)⁻¹ →
      CondSuccCondition (comapSubmodule (e.ex a wi) (e.bijectiveBijectiveIffInjectiveAnd ha wi)
          (aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
            comapSubmodule (e.mvPolynomialDvdAeval (ν v)) (e.submoduleCondition_3 (ν v)) (FamImpl.productSubmodules fun α => (hMatrixIdentity_15 α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
        (famBox_6 e ha (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) + Fintype.card σ * (ResidueFamilyEstimates.oneInProof sc 1 + 30 / t)) := by
  obtain ⟨ch, hch⟩ := ArtinLSeries.BoxShearEstimates.InjectiveElimCondition.addBound_415 (σ := EmptyCarrier)
  refine ⟨max ch 1, ?_⟩
  intro w sc σ Pl rInProof_4 _ _ _ _ _ e Q _ a _ ha ha2Impl hT hσ k ν hν hk hkT Hn realInProof_57 wi hw0 hwH hptImpl hHn hQ t ht hΛ R hR
    st st' hst hMatrixIdentity_15 J' famZMod_32 δ₀ primeInProof_32 he
  classical
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hEBound : sc.e ≤ (sc.T ^ 1)⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (le_max_right _ _)))
  have hMulBoundIdentity_24 := mulBoundInProof_158 hT hEBound
  rcases isEmpty_or_nonempty Pl with hPl | hPl
  · exact comapSubmoduleGt_4 e ha hT hν hk wi hptImpl t ht R hR hst hMatrixIdentity_15 J' famZMod_32 δ₀ hMulBoundIdentity_24
  have heImpl : sc.e ≤ (sc.T ^ ch)⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (le_max_left _ _)))
  have ht1Impl : (1 : ℝ) ≤ t := ht
  have ht0Impl : (0 : ℝ) < t := by linarith
  have htp : 0 < t := by exact_mod_cast ht0Impl
  have hGT : sc.T ≤ sc.G := sc.maxBound
  have hValueNonneg_27 : ((t : ℝ) * sc.G * sc.T) ^ ch ≤ sc.ω.Λ := by
    refine le_trans (pow_le_pow_right₀ ?_ (le_max_left ch 1)) hΛ
    have h1 : (1 : ℝ) ≤ (t : ℝ) * sc.G := by nlinarith
    nlinarith
  have hEPos : 0 ≤ sc.e := sc.valuePos.le
  have hCardEqCardLeOfInjective : Fintype.card σ = 2 * Fintype.card Pl + Fintype.card rInProof_4 := by
    rw [← Fintype.card_congr e]
    simp [Fintype.card_sum, Fintype.card_prod]
    ring
  have hCardIdentity_24 : Fintype.card (Pl ⊕ rInProof_4) = Fintype.card Pl + Fintype.card rInProof_4 := Fintype.card_sum
  have hP1 : 1 ≤ Fintype.card Pl := Fintype.card_pos
  set P := Fintype.card Pl with hPdef
  set I := Fintype.card rInProof_4 with hIdef
  set n := P + I with natDegreeInProof_33
  have hn : 0 < n := by omega
  set R' := R / n with resCoeff
  have hnR : n * R' ≤ R := Nat.mul_div_le R n
  have hxpos : (0 : ℝ) ≤ (t : ℝ) * (2 * sc.G + 1) + 4 := by nlinarith
  have hAddEqBy_211 : (t : ℝ) * (2 * sc.G + 1) + 3 < R' := by
    have h1 : R < R / n * n + n := Nat.lt_div_mul_add hn
    have h1Impl : (R : ℝ) < ((R' : ℝ) + 1) * n := by
      have : (R : ℝ) < ((R / n * n + n : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [resCoeff, add_mul] using this
    have h2 : (n : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R := by
      have hOrderOfIdentity : (n : ℝ) ≤ Fintype.card σ := by
        rw [hCardEqCardLeOfInjective]; push_cast; simp only [natDegreeInProof_33]; push_cast; linarith [(Nat.cast_nonneg P : (0:ℝ) ≤ P)]
      exact le_trans (mul_le_mul_of_nonneg_right hOrderOfIdentity hxpos) hR
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith
  intro X' hX'
  set hInterOfIsOpenLeft : MixedSampleSpace → Box Q := fun o => e.ex a wi (X' o) with submoduleBox
  have hXe : IsUniformLocal hInterOfIsOpenLeft := comapGt (e.bijectiveBijectiveIffInjectiveAnd ha wi) X' hX'
  set Z : MixedSampleSpace → ∀ β, FamElimInrDepNilData e Q β := fun o => mulMembership e Q (hInterOfIsOpenLeft o) with spaceInProof_38
  have hZImpl : IsUniformLocal Z := comapGt (ResidueGeometry.uniqueApplySymmApply (boxInProof_13 e Q)) hInterOfIsOpenLeft hXe
  set W : MixedSampleSpace → ∀ β, elimBox_2 e a Q β := fun o => elimBox e a Q (X' o) with hWdef
  have hW : IsUniformLocal W := comapGt (ResidueGeometry.uniqueApplySymmApply (boxMatrix e a Q)) X' hX'
  have hIsUnitEqBy := iffCardSubmoduleIndep.mp (show IsUniformLocal fun ω β => (fun β ω => W ω β) β ω from hW)
  have hZu := iffCardSubmoduleIndep.mp (show IsUniformLocal fun ω β => (fun β ω => Z ω β) β ω from hZImpl)
  have hpt' : GcdCondition ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨?_, fun v => ?_⟩
    · exact Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩
    · intro h
      apply hptImpl v
      simp only at h
      linarith
  have hk0Impl : 0 < k := by omega
  have hc2Impl : (Fintype.card EmptyCarrier : ℝ) = 2 := by simp [EmptyCarrier]
  have hCoeffConditionFam : ∀ v β, CoeffCondition_3 (onePointSubfield_6 e Q hMatrixIdentity_15 (ν v) β) (R' / t) (2 * sc.e) := by
    intro v β
    cases β with
    | inl π =>
      have h := ArtinLSeries.BoxShearEstimates.ApproxBoxTheory.coeffConditionGtCard (σ := EmptyCarrier) (Q := AlgebraicNumbersImpl e Q π) (fun α => hMatrixIdentity_15 (inj e π α))
        (e₂.mvPolynomialDvdAeval (ν v)) (e₂.submoduleCondition_3 (ν v)) htp (R := R') (by rw [hc2Impl]; nlinarith)
      rw [hc2Impl] at h
      exact h
    | inr i =>
      intro X hX
      obtain ⟨u, hu, hd⟩ := coeffCondition_20 (hMatrixIdentity_15 (e (Sum.inr i))) htp (R := R') (by nlinarith) X hX
      exact ⟨u, hu, hd.trans (by linarith)⟩
  have hpi := famGt hν hpt' hk0Impl htp (R := R) (R' := R') (by rw [hCardIdentity_24]; exact hnR)
    (fun v => onePointSubfield_6 e Q hMatrixIdentity_15 (ν v)) hCoeffConditionFam Z hZImpl
  set x : ∀ β, w.A.M.F := fun β =>
    (aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => onePointSubfield_6 e Q hMatrixIdentity_15 (ν v) β).Y fun o => Z o β with hxdef
  set famZMod_40 : ∀ α, FamImpl w (ZMod (e.matrixInProof_10 a Q α)) := fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl with famZMod_37
  set famZMod_38 : ∀ π, FamImpl w (ZMod (Q (e.lo π))) := fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl with famZMod_36
  set x' : ∀ β, w.A.M.F := fun β => (famInProof_25 e ha famZMod_40 famZMod_38 β).Y fun o => W o β with truncateInProof_7
  have hZW : ∀ β, ∀ o o', W o β = W o' β → Z o β = Z o' β := by
    intro β o o' h
    cases β with
    | inl π =>
      show mulMembership e Q (e.ex a wi (X' o)) (.inl π) = mulMembership e Q (e.ex a wi (X' o')) (.inl π)
      rw [mulMembershipEqElimBox_2, mulMembershipEqElimBox_2]
      exact congrArg _ h
    | inr i =>
      show mulMembership e Q (e.ex a wi (X' o)) (.inr i) = mulMembership e Q (e.ex a wi (X' o')) (.inr i)
      rw [mulMembershipEqElimBox, mulMembershipEqElimBox]
      exact congrArg _ (congrArg ZMod.val h)
  have hx : ∀ β, IsFixedByStabilizer (fun o => W o β) (x β) ∧ (x β).firstMoment = 0 := fun β =>
    ⟨((aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => onePointSubfield_6 e Q hMatrixIdentity_15 (ν v) β).fix _ (hZu.1 β)).mono
      (hZW β), (aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => onePointSubfield_6 e Q hMatrixIdentity_15 (ν v) β).mean _ (hZu.1 β)⟩
  have hx' : ∀ β, IsFixedByStabilizer (fun o => W o β) (x' β) ∧ (x' β).firstMoment = 0 := fun β =>
    ⟨(famInProof_25 e ha famZMod_40 famZMod_38 β).fix _ (hIsUnitEqBy.1 β), (famInProof_25 e ha famZMod_40 famZMod_38 β).mean _ (hIsUnitEqBy.1 β)⟩
  have hbrImpl := distIdentity_26 w.A hIsUnitEqBy.2 hx hx'
  set stInProof_2 : ℝ := δ₀ + o₁ sc + 30 / t + (28 * sc.e + 4 / t) with hAEqAdd
  set C : ℝ := 22 * sc.e + 22 / t with hCdef
  set R'' : ℕ := max R' ⌈(t : ℝ) * (2 * sc.G + 1) + 4⌉₊ with rMax
  have hR'' : (t : ℝ) * (2 * sc.G + 1) + 4 ≤ R'' :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have onePoint_33 : ∀ π, dist (x (.inl π)) (x' (.inl π)) ≤ stInProof_2 := by
    intro π
    have hq : e.matrixInProof_10 a Q (e.up π) = e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π) (e₂.up ()) := matrixIdentity_52 e Q a π (.inl ((), 0))
    obtain ⟨idealMvPowerSeries_5⟩ := artinLSeries_78 hq (J' (e.up π))
    have hH := hch e₂ (Q := AlgebraicNumbersImpl e Q π) (algebraicNumbers_8 e ha π) ha2Impl hν hk hkT realInProof_57 wi hw0 hwH hptImpl hHn (hQ π) t ht hValueNonneg_27
      R'' hR'' (fun α => hMatrixIdentity_15 (inj e π α)) idealMvPowerSeries_5 (famZMod_32 π) δ₀ (primeInProof_32 π) heImpl
    have hInlIdentity_30 : IsUniformLocal fun o => W o (.inl π) := hIsUnitEqBy.1 (.inl π)
    have hInlIdentity_65 : IsUniformLocal fun o => Z o (.inl π) := hZu.1 (.inl π)
    have d1 := pointsInProof_2 hν hpt' hk0Impl htp (le_max_left R' ⌈(t : ℝ) * (2 * sc.G + 1) + 4⌉₊)
      (fun v => onePointSubfield_6 e Q hMatrixIdentity_15 (ν v) (.inl π)) (fun v => hCoeffConditionFam v (.inl π)) _ hInlIdentity_65
    have d2 := hH _ hInlIdentity_30
    have hex : (fun o => e₂.ex a wi (W o (.inl π) : Box (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π)))) = fun o => Z o (.inl π) := by
      funext o
      exact (mulMembershipEqElimBox_2 e Q a wi (X' o) π).symm
    have hInlIdentity_70 : IsUniformLocal fun o => (W o (.inl π) : Box (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π))) (.inl ((), 0)) :=
      (iffCardSubmoduleIndep.mp (show IsUniformLocal fun ω α => (fun α ω => (W ω (.inl π) : Box (e₂.matrixInProof_10 a (AlgebraicNumbersImpl e Q π))) α) α ω
        from hInlIdentity_30)).1 _
    have d3 := distLeMul_79 hq rfl (J' (e.up π)) idealMvPowerSeries_5 hInlIdentity_70
    have hDistEqBy_13 : dist ((add (comapSubmodule (e₂.zModMatrix_4 a) (e₂.projMatrix_2 (algebraicNumbers_8 e ha π)) idealMvPowerSeries_5.toNeZeroSubmoduleZModDigitsData.toFamImpl)
        (comapSubmodule (e₂.zMod_139 a) (e₂.zMod_142 (algebraicNumbers_8 e ha π)) (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y
          fun o => W o (.inl π)) (x' (.inl π)) ≤ 20 * sc.e := by
      refine (distBound_17 _ _ _).trans ?_
      rw [dist_comm]
      exact d3
    have hDistGtInl : dist ((aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R'' fun v => onePointSubfield_6 e Q hMatrixIdentity_15 (ν v) (.inl π)).Y
        fun o => Z o (.inl π)) ((add (comapSubmodule (e₂.zModMatrix_4 a) (e₂.projMatrix_2 (algebraicNumbers_8 e ha π)) idealMvPowerSeries_5.toNeZeroSubmoduleZModDigitsData.toFamImpl)
        (comapSubmodule (e₂.zMod_139 a) (e₂.zMod_142 (algebraicNumbers_8 e ha π)) (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y
          fun o => W o (.inl π)) ≤ δ₀ + o₁ sc + 30 / t := by
      rw [← hex]
      exact d2
    calc dist (x (.inl π)) (x' (.inl π)) ≤ _ := dist_triangle4 _ _ _ _
      _ ≤ (4 * (2 * sc.e) + 4 / t) + (δ₀ + o₁ sc + 30 / t) + 20 * sc.e := add_le_add (add_le_add d1 hDistGtInl) hDistEqBy_13
      _ = stInProof_2 := by rw [hAEqAdd]; ring
  have hInrIdentity_5 : ∀ i, dist (x (.inr i)) (x' (.inr i)) ≤ C := by
    intro i
    have hAlgebraicIndependentGt : IsUniformLocal fun o => Z o (.inr i) := hZu.1 (.inr i)
    have coeffReverse : IsUniformLocal fun o => W o (.inr i) := hIsUnitEqBy.1 (.inr i)
    have d1 := addGt_10 hν hpt' hk0Impl htp ((hMatrixIdentity_15 (e (Sum.inr i))).toNeZeroSubmoduleZModDigitsData.toFamImpl)
      (coeffCondition_20 (hMatrixIdentity_15 (e (Sum.inr i))) htp (R := R') (by nlinarith)) _ hAlgebraicIndependentGt
    have hIndepIdentity_98 : (fun o => Z o (.inr i)) = fun o =>
        (((W o (.inr i) : ZMod (e.matrixInProof_10 a Q (e (Sum.inr i))))).val : ZMod (Q (e (Sum.inr i)))) := by
      funext o
      exact mulMembershipEqElimBox e Q a wi (X' o) i
    have d2 := distLeMul_79 (matrixEqInr_2 e Q a i).symm (hst i) (hMatrixIdentity_15 (e (Sum.inr i))) (J' (e (Sum.inr i))) coeffReverse
    rw [← hIndepIdentity_98] at d2
    calc dist (x (.inr i)) (x' (.inr i)) ≤ _ := dist_triangle _ _ _
      _ ≤ (2 * sc.e + 22 / t) + 20 * sc.e := add_le_add d1 d2
      _ = C := by rw [hCdef]; ring
  have hsum : ∑ β, dist (x β) (x' β) ^ 2 ≤ P * stInProof_2 ^ 2 + I * C ^ 2 := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ π, dist (x (.inl π)) (x' (.inl π)) ^ 2 ≤ ∑ hMap_292 : Pl, stInProof_2 ^ 2 :=
      Finset.sum_le_sum fun π _ => pow_le_pow_left₀ dist_nonneg (onePoint_33 π) 2
    have h2 : ∑ i, dist (x (.inr i)) (x' (.inr i)) ^ 2 ≤ ∑ _i : rInProof_4, C ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hInrIdentity_5 i) 2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1 h2
    linarith
  obtain ⟨hAlgebraMapNeZero_2⟩ := hPl
  have hA0Impl : 0 ≤ stInProof_2 := dist_nonneg.trans (onePoint_33 hAlgebraMapNeZero_2)
  have hC0Impl : 0 ≤ C := by rw [hCdef]; positivity
  have hMatrixGtElim : dist (boxSum Finset.univ x) (boxSum Finset.univ x') ≤ Real.sqrt P * stInProof_2 + Real.sqrt I * C := by
    rw [← Real.sqrt_sq dist_nonneg, hbrImpl.1]
    exact (Real.sqrt_le_sqrt hsum).trans (sqrtBound_32 (by positivity) (by positivity) hA0Impl hC0Impl)
  have hnum := sqrtLeAdd_4 P I hP1 hEPos ht0Impl hMulBoundIdentity_24
  have hL : (aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
        comapSubmodule (e.mvPolynomialDvdAeval (ν v)) (e.submoduleCondition_3 (ν v)) (FamImpl.productSubmodules fun α => (hMatrixIdentity_15 α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y hInterOfIsOpenLeft =
      (aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => FamImpl.productSubmodules (onePointSubfield_6 e Q hMatrixIdentity_15 (ν v))).Y Z :=
    unfoldEqInProof_34 hν _ t R fun v => comapSubmoduleEqFam_2 e Q hMatrixIdentity_15 (ν v) hInterOfIsOpenLeft hXe
  have hSubalgebraEndMembership := famBoxEqFam e ha famZMod_40 famZMod_38 X' hX'
  have hmid : dist ((FamImpl.productSubmodules fun β => aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => onePointSubfield_6 e Q hMatrixIdentity_15 (ν v) β).Y Z)
      ((FamImpl.productSubmodules (famInProof_25 e ha famZMod_40 famZMod_38)).Y W) ≤ Real.sqrt P * stInProof_2 + Real.sqrt I * C := hMatrixGtElim
  have hcast : (Fintype.card σ : ℝ) = 2 * P + I := by rw [hCardEqCardLeOfInjective]; push_cast; ring
  have hSumIdentity_3 : (Fintype.card (Pl ⊕ rInProof_4) : ℝ) = P + I := by rw [hCardIdentity_24, natDegreeInProof_33]; push_cast; ring
  have hDistGtFam : dist ((aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => FamImpl.productSubmodules (onePointSubfield_6 e Q hMatrixIdentity_15 (ν v))).Y Z)
      ((FamImpl.productSubmodules fun β => aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => onePointSubfield_6 e Q hMatrixIdentity_15 (ν v) β).Y Z) ≤
      (4 * sc.e + 22 / t) * (P + I) := by
    have h := hpi
    rw [hSumIdentity_3] at h
    have : (2 * (2 * sc.e) + 22 / (t : ℝ)) * (P + I) = (4 * sc.e + 22 / t) * (P + I) := by ring
    rw [← this]
    exact h
  show dist ((aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
        comapSubmodule (e.mvPolynomialDvdAeval (ν v)) (e.submoduleCondition_3 (ν v)) (FamImpl.productSubmodules fun α => (hMatrixIdentity_15 α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y hInterOfIsOpenLeft)
      ((famBox_6 e ha famZMod_40 famZMod_38).Y X') ≤ _
  rw [hL, hSubalgebraEndMembership, hcast]
  have hsplit : Real.sqrt P * stInProof_2 = Real.sqrt P * (δ₀ + o₁ sc + 30 / t) + Real.sqrt P * (28 * sc.e + 4 / t) := by
    rw [hAEqAdd]; ring
  have htriImpl := dist_triangle ((aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => FamImpl.productSubmodules (onePointSubfield_6 e Q hMatrixIdentity_15 (ν v))).Y Z)
    ((FamImpl.productSubmodules fun β => aevalEqAlgebraMap hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => onePointSubfield_6 e Q hMatrixIdentity_15 (ν v) β).Y Z)
    ((FamImpl.productSubmodules (famInProof_25 e ha famZMod_40 famZMod_38)).Y W)
  rw [hCdef] at hmid
  linarith

end ArtinLSeries.BoxShearEstimates.HRRTheory
