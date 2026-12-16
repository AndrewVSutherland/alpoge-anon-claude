module

public import P.ResidueGeometry.ScaleRegimes.DataExtIff
public import P.ResidueGeometry.ScaleRegimes.SubIffFamCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}

theorem powBoundInProof_35 {l : ℝ} (hl : 2 ≤ l) (a b : ℕ) : l ^ a + l ^ b ≤ l ^ (a + b + 1) := by
  have ha : l ^ a ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have hb : l ^ b ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h0 : 0 ≤ l ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem sumLeMul_5 {k : ℕ} {f : Fin k → ℝ} {c : ℝ} (h : ∀ v, f v ≤ c) : ∑ v, f v ≤ k * c :=
  calc ∑ v, f v ≤ ∑ _v : Fin k, c := Finset.sum_le_sum fun v _ => h v
    _ = k * c := by simp

theorem distBound_79 (P : Nat.Primes) (y : A.M.F) (a : (A.res P).M.F) :
    dist (A.reduceFiltration P y.shiftByNegFirstMoment) a ≤ |y.firstMoment| + dist (A.reduceFiltration P y) a := by
  have hc : dist (A.reduceFiltration P y.shiftByNegFirstMoment) (A.reduceFiltration P y) ≤ |y.firstMoment| := by
    calc _ ≤ dist y.shiftByNegFirstMoment y := distBound_3 P _ _
      _ = |y.firstMoment| := distIdentity_7 (subEqOne A) y
  linarith [dist_triangle (A.reduceFiltration P y.shiftByNegFirstMoment) (A.reduceFiltration P y) a]

theorem resLam_2 {P : Nat.Primes} {lam η : ℝ} (S : LamDenseIsDenseLamData (p := P) (A.res P) n lam η)
    (y : A.M.F) (x : S.W.M.F) : |radius y - radius x| ≤ dist (A.reduceFiltration P y) (S.evalEqZero_2 x) := by
  rw [← (resIdentity_2 P y).2, ← (S.coneIdentityMatrixIdentityEq x).2]
  exact subLeDist_9 _ _

theorem isRatOff (hA : NumberFieldAlgebraMapCondition d C) {k R Q : ℕ} {z : Fin k → A.M.F} (hf hz) (hQ : 1 ≤ Q)
    (hm : ∀ v, |(z v).firstMoment| ≤ 2) :
    let h := (dataExtIff z R hf hz).ringHomBound (atTopElim (Q, 1))
    |h.firstMoment| ≤ 2 * k ∧ IsRat d h.shiftByNegFirstMoment (k * R + 2 * k) (d.D h) := by
  intro h
  have off := dataCast (dataExtIff z R hf hz) (fun _ => rfl) hQ
  have hh : h = (dataExtIff z R hf hz).saturatedFiltration.fiber (atTopElim (Q, 1)) := (BinaryForms.Data.stepIdentityUnusedVariablesEq _ off).symm
  have spanUniv_33 : |h.firstMoment| ≤ 2 * k := by
    rw [hh, BinaryForms.Data.sumIdentity_3 _ off.1]
    calc |∑ v, (z v).firstMoment| ≤ ∑ v, |(z v).firstMoment| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ k * 2 := sumLeMul_5 hm
      _ = 2 * k := mul_comm _ _
  have hR : StepCondition h (k * R) := by
    have := (supportMonomialIff.2 (BinaryForms.Data.onePointInfty (dataExtIff z R hf hz).toData off.1)).2
    rw [← hh] at this
    have e : (((dataExtIff z R hf hz).toData.sumR : ℕ) : ℝ) = k * R := by
      simp [BinaryForms.Data.sumR, dataExtIff, dataInProof]
    rwa [e] at this
  refine ⟨spanUniv_33, IsRat.mono (IsRat.isMaximalIffAlgebraMap hA (ArithmeticGaussianGeometry.imageSubset _ hf _) hR) ?_ le_rfl⟩
  linarith

theorem mulLeLam_3 (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in subIff_2, √(windowMass s.subringMembership) / (16 * √n * √s.t) ≤ 1 / 16 ∧
    12 * s.t ^ κ ≤ lo s.subringMembership s.lam * (√(windowMass s.subringMembership) / (16 * √n * √s.t)) ∧ s.subringMembership ≤ 1 / √s.t := by
  filter_upwards [arithmeticSubIff_5, lamBound_2, arithmeticSubIff_2, aevalIdentity_9 (768 * (n : ℝ)) (κ + 2)] with s hw hp hW hl
  have ht0Impl : 0 < s.t := by linarith [hp.1]
  have hsn : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hsn' : √(n : ℝ) ≤ n := by nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have hst : 1 ≤ √s.t := Real.one_le_sqrt.mpr (by linarith [hp.1])
  have hst' : √s.t ≤ s.t := by nlinarith [Real.mul_self_sqrt ht0Impl.le]
  have hti : s.t⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp.1
  refine ⟨by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hw.2], ?_, ?_⟩
  · have hD : 16 * √(n : ℝ) * √s.t ≤ 16 * n * s.t := by gcongr
    calc 12 * s.t ^ κ ≤ s.lam / 2 * (s.t⁻¹ / 2 / (16 * n * s.t)) := by
          rw [show s.lam / 2 * (s.t⁻¹ / 2 / (16 * n * s.t)) = s.lam / (64 * n * s.t ^ 2) by
            field_simp; ring, le_div_iff₀ (by positivity)]
          linarith [show 12 * s.t ^ κ * (64 * n * s.t ^ 2) = 768 * n * s.t ^ (κ + 2) by ring]
      _ ≤ lo s.subringMembership s.lam * (√(windowMass s.subringMembership) / (16 * √(n : ℝ) * √s.t)) := by
          gcongr
          all_goals first | exact hW.mulBoundInProof_2 | exact hw.1 | linarith [hW.mulBoundInProof_2]
  · calc s.subringMembership = s.t⁻¹ ^ 2 := rfl
      _ ≤ s.t⁻¹ := by nlinarith [inv_nonneg.2 ht0Impl.le]
      _ ≤ 1 / √s.t := by rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) hst'

structure IndepCondition (d : ArakelovDegree A) {s : Sc} (𝒮 : FamImpl A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : MixedSampleSpace → ℤ
  Y : MixedSampleSpace → ℤ
  locInProof_12 : Loc X
  locInProof_4 : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  isRatInProof_4 : IsRat d y₁ (s.t + 1) D₁
  isRatInProof_5 : IsRat d y₂ (s.t + 1) D₂
  leRfl_3 : RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j α) X
  lift₂ : RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → mixedRenamingGroup
  E₁ : ∀ p : submoduleInProof_12 C₀ s.J, MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : submoduleInProof_12 C₀ s.J, MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)
  valuationIdentity_2 : ∀ p, IsUniformLocal (pairVariables (E₁ p) (E₂ p))
  hat : ∀ p v, FilterPrimesPrimesCondition s (isHomogeneousMemAlgebraMap (E₁ p) (E₂ p) (existsIdealMvPolynomial k v)) (moveVar (g v) X) ∧ FilterPrimesPrimesCondition s (E₂ p) (moveVar (g v) Y)

abbrev IndepCondition.x {s : Sc} {𝒮 : FamImpl A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : IndepCondition d 𝒮 j k α ε₁ ε₂ D₁ D₂)
    (p : submoduleInProof_12 C₀ s.J) (v : Fin k) : (𝒮 p).W.M.F :=
  lab (𝒮 p).T j α (isHomogeneousMemAlgebraMap (U.E₁ p) (U.E₂ p) (existsIdealMvPolynomial k v)) (U.E₂ p)

private theorem supportMonomial_39 (g : mixedRenamingGroup) {z : A.M.F} {R : ℕ} (h : BinaryForms.IsIntegerStepWithin z R) :
    BinaryForms.IsIntegerStepWithin (g • z) R := by
  refine ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), ?_, ?_⟩
  · change (A.act.hom g).app Unit (z.step _) = ⊤
    rw [h.2.1]
    exact map_top _
  · change (A.act.hom g).app Unit (z.step _) = ⊥
    rw [h.2.2]
    exact map_bot _

private theorem oneLeSubringMembership : ∀ᶠ s : Sc in subIff_2, 1 ≤ lo s.subringMembership s.lam ∧ lo s.subringMembership s.lam ≤ s.lam := by
  filter_upwards [arithmeticSubIff_2, lamBound_2] with s hw hp
  exact ⟨by linarith [hw.mulBoundInProof_2, hp.1, hp.2.1], hw.lo_le⟩

variable (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem logPos_3 : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j k : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : IndepCondition d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 →
    D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.IsFiniteStepGenerated (z v)) ∧
      (∀ v, BinaryForms.IsIntegerStepWithin (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).firstMoment| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.subringMembership s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      EvalGtNcardCondition (ε₁ + ε₂ + s.tiImpl 1) fun p => ∀ v,
        dist (A.reduceFiltration p.1 (z v)) ((𝒮 p).evalEqZero_2 (U.x p v)) ≤ lo s.subringMembership s.lam * (ε₁ + ε₂) + 3 := by
  obtain ⟨C', hC'⟩ := dLeLam hA h₀
  refine ⟨C', ?_⟩
  filter_upwards [hC', oneLeSubringMembership] with s hs hScIdentity_5
  have hlo : 0 ≤ lo s.subringMembership s.lam := by linarith [hScIdentity_5.1]
  intro 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα hPowBound_73 hPowBound_75
  obtain ⟨z, R, hf, hz, hR, hm, hD, good⟩ := hs U.y₁ U.y₂ D₁ D₂ U.isRatInProof_4 U.isRatInProof_5 hPowBound_73 hPowBound_75
  refine ⟨fun v => U.g v • z, R, fun v => hf.valuationStrictBound _, fun v => supportMonomial_39 _ hz, hR,
    fun v => by rw [(actIndEq _ _).2]; exact hm, sumLeMul_5 fun v => (d.actNatAbsEq _ hf).trans_le hD, ?_⟩
  refine ((U.leRfl_3.depGt U.lift₂).depGt good).mono le_rfl ?_
  rintro p ⟨⟨h₁, h₂⟩, h₃⟩ v
  beta_reduce
  rw [resIdentity_7]
  refine distBound_48 (𝒮 p) hj hα U.locInProof_12 U.locInProof_4 (fun E E' hE hEImpl => ?_) (U.g v) (U.hat p v).1
    (U.hat p v).2
  rw [lab, LamDenseIsDenseLamData.isometryDistEqEq, LamDenseIsDenseLamData.coneIdentityMatrixEq]
  refine (h₃ _ _).trans ?_
  gcongr
  exacts [h₁ E hE, h₂ E' hEImpl]

theorem isAdmissibleEqRange (C₁ : ℝ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : IndepCondition d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo s.subringMembership s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (radius h * (∑ v, a v - radius h))) ∧
      EvalGtNcardCondition (ε₁ + ε₂ + 3 * s.tiImpl 1) fun p =>
        (∀ v, k * |a v - radius (U.x p v)| ≤ k * (lo s.subringMembership s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.reduceFiltration p.1 h) ((𝒮 p).evalEqZero_2 (hZImpl p.1 (existsIdealMvPolynomial k) (U.x p) Q)) ≤
          k * (lo s.subringMembership s.lam * (ε₁ + ε₂) + 6) := by
  obtain ⟨C₂, hC₂⟩ := logPos_3 hA h₀
  obtain ⟨C₃, hValuePos_31⟩ := logBound_40 hA 2
  refine ⟨C₂ + C₃ + 1, ?_⟩
  filter_upwards [hC₂, hValuePos_31, sumLeDist hA h₀ C₁, oneLeSubringMembership, lamBound_2, lamBound 1 2, lamBound 1 (C₂ + 2)]
    with s hL hH hF hlo hp hJ2 hJC
  intro 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk existsDenCast hQ hLogLePow_12 hα hPowBound_73 hPowBound_75
  obtain ⟨ht2Impl, htlImpl, hLamEqDivEqMulInv⟩ := hp
  have hl2Impl : 2 ≤ s.lam := by linarith
  have hJImpl : 2 ≤ s.J := by linarith
  have idealCondition : s.J ^ 2 / 2 ≤ s.J ^ 3 := by
    nlinarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ s.J by linarith) (show 2 ≤ 3 by norm_num)]
  obtain ⟨z, R, hf, hz, hR, hm, hD, good⟩ :=
    hL 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (hPowBound_73.trans idealCondition) (hPowBound_75.trans idealCondition)
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hLogEqCeilLtAddOne_3 : (k : ℝ) ≤ s.lam ^ 2 := existsDenCast.trans (by nlinarith)
  obtain ⟨spanUniv_33, logHeightLeNum⟩ := isRatOff hA hf hz hQ hm
  have hHImpl : d.D ((dataExtIff z R hf hz).ringHomBound (atTopElim (Q, 1))) ≤ ∑ v, d.D (z v) + Real.log Q *
      (radius ((dataExtIff z R hf hz).ringHomBound (atTopElim (Q, 1))).shiftByNegFirstMoment * (∑ v, radius (z v).shiftByNegFirstMoment -
        radius ((dataExtIff z R hf hz).ringHomBound (atTopElim (Q, 1))).shiftByNegFirstMoment)) + s.lam ^ C₃ :=
    hH _ R Q hQ (fun _ => rfl) (fun _ => rfl) rfl hLogEqCeilLtAddOne_3 hR
  have hSLeMul_2 : ∑ v, d.D (z v) ≤ s.J ^ 4 := by
    have hY : 0 ≤ s.J ^ 2 + s.lam ^ C₂ := by positivity
    have hX : lo s.subringMembership s.lam * (D₁ + D₂ + s.lam ^ C₂) ≤ s.lam * (s.J ^ 2 + s.lam ^ C₂) := by
      calc _ ≤ lo s.subringMembership s.lam * (s.J ^ 2 + s.lam ^ C₂) := by gcongr; linarith [hlo.1]; linarith
        _ ≤ _ := by gcongr; exact hlo.2
    have b1Impl : s.J ≤ s.J ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have b2Impl : 2 * s.J ^ 3 ≤ s.J ^ 4 := by
      rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ s.J by linarith) 3]
    have b3Impl : s.lam ^ 2 * s.J ^ 2 ≤ s.J * s.J ^ 2 := by gcongr; linarith
    calc ∑ v, d.D (z v) ≤ k * (lo s.subringMembership s.lam * (D₁ + D₂ + s.lam ^ C₂)) := hD
      _ ≤ k * (s.lam * (s.J ^ 2 + s.lam ^ C₂)) := by gcongr
      _ ≤ s.lam * (s.lam * (s.J ^ 2 + s.lam ^ C₂)) := by gcongr
      _ = s.lam ^ 2 * s.J ^ 2 + s.lam ^ (C₂ + 2) := by ring
      _ ≤ s.J ^ 4 := by nlinarith
  refine ⟨((dataExtIff z R hf hz).ringHomBound (atTopElim (Q, 1))).shiftByNegFirstMoment, fun v => radius (z v).shiftByNegFirstMoment, logHeightLeNum.mono ?_ ?_, ?_⟩
  · have q1Impl : (k : ℝ) * R ≤ s.lam * s.lam ^ 2 := by gcongr
    have q2Impl : 2 * s.lam ≤ s.lam ^ 3 := by rw [pow_succ]; nlinarith
    have q3Impl : 2 * s.lam ^ 3 ≤ s.lam ^ 4 := by
      rw [pow_succ]; nlinarith [pow_nonneg (show (0 :     ℝ) ≤ s.lam by linarith) 3]
    have q4Impl : s.lam * s.lam ^ 2 = s.lam ^ 3 := by ring
    linarith
  · have key : k * lo s.subringMembership s.lam * s.lam ^ C₂ + s.lam ^ C₃ ≤
        k * lo s.subringMembership s.lam * s.lam ^ (C₂ + C₃ + 1) := by
      have h1 := powBoundInProof_35 hl2Impl C₂ C₃
      have h2 : 1 ≤ k * lo s.subringMembership s.lam := by nlinarith [hlo.1]
      have h3 : 0 ≤ s.lam ^ C₃ := by positivity
      nlinarith
    nlinarith [hHImpl, hD, key]
  · refine (good.depGt (hF 𝒮 z R Q hf hz hQ existsDenCast hR hLogLePow_12 hSLeMul_2)).mono (by linarith) ?_
    rintro p ⟨hg, hr⟩
    have hk0Impl : (0 : ℝ) ≤ k := by linarith
    refine ⟨fun v => ?_, ?_⟩
    · have e1 := (resLam_2 (𝒮 p) (z v).shiftByNegFirstMoment (U.x p v)).trans (distBound_79 p.1 _ _)
      exact mul_le_mul_of_nonneg_left (by linarith [hg v, hm v]) hk0Impl
    · have e1 := distBound_79 p.1 ((dataExtIff z R hf hz).ringHomBound (atTopElim (Q, 1)))
        ((𝒮 p).evalEqZero_2 (hZImpl p.1 (existsIdealMvPolynomial k) (U.x p) Q))
      have e2 := hr (U.x p)
      have e3Impl := sumLeMul_5 hg
      have e4 : (k : ℝ) * (lo s.subringMembership s.lam * (ε₁ + ε₂) + 6) =
        k * (lo s.subringMembership s.lam * (ε₁ + ε₂) + 3) + 3 * k := by ring
      linarith

theorem polynomialEqIdeal (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : IndepCondition d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(windowMass s.subringMembership) / (16 * √n * √s.t) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + s.valuationIdentity_5 * Real.log Q + s.lam ^ C') ∧
      EvalGtNcardCondition (ε₁ + ε₂ + 3 * s.tiImpl 1) fun p => dist (A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2
        ((𝒮 p).T.ValuationMvPolynomialCondition j (α - 1 / k) (isHomogeneousMemAlgebraMap (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.ValuationMvPolynomialCondition j (1 / k) (U.E₂ p))) ≤
        ε₁ + ε₂ + 12 * s.tiImpl 1 + 2 * s.subringMembership * √(windowMass s.subringMembership) / k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C₂, hC₂⟩ := isAdmissibleEqRange hA h₀ C₁
  refine ⟨C₂, ?_⟩
  filter_upwards [hC₂, arithmeticSubIff_2, lamBound_2, aevalIdentity_9 2 κ, cLeLam 8, mulLeLam_3 hn κ, valuePos_13 h₀]
    with s hC hw hp hκ hLogEqLogNonneg_13 hb hnPImpl
  intro 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk hk2Impl hQ hLogLePow_12 hα hα' hε hPowBound_73 hPowBound_75
  obtain ⟨ht2Impl, htlImpl, hLamEqDivEqMulInv⟩ := hp
  obtain ⟨hb1, hb2, coeffInProof_53⟩ := hb
  have hMulEqMulLeMul : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have existsDenCast : (k : ℝ) ≤ s.lam := by linarith
  have hlo := hw.mulBoundInProof_2
  have hLoNonneg_2 : 0 < lo s.subringMembership s.lam := by linarith
  obtain ⟨h, a, logHeightLeNum, hDepGtIdentity⟩ :=
    hC 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) existsDenCast hQ hLogLePow_12 ⟨by linarith, hα'⟩ hPowBound_73 hPowBound_75
  set u := √(windowMass s.subringMembership) / (16 * √(n : ℝ) * √s.t) with hu
  have hSubMemPow : ε₁ + ε₂ ≤ 1 / 16 := by rcases le_or_gt (ε₁ + ε₂) 0 with h0 | h0 <;> nlinarith
  have hβ : (k : ℝ) * (lo s.subringMembership s.lam * (ε₁ + ε₂) + 6) ≤
      lo s.subringMembership s.lam * √(windowMass s.subringMembership) / (8 * √(n : ℝ) * √s.t) := by
    have e1 : (k : ℝ) * (lo s.subringMembership s.lam * (ε₁ + ε₂)) ≤ lo s.subringMembership s.lam * u := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hε hLoNonneg_2.le
    have e2 : lo s.subringMembership s.lam * √(windowMass s.subringMembership) / (8 * √(n : ℝ) * √s.t) = 2 * (lo s.subringMembership s.lam * u) := by
      rw [hu]; field_simp; ring
    rw [e2]; nlinarith
  have hkp : ∀ p : submoduleInProof_12 C₀ s.J, k ≤ ((p.1 : ℕ)) := fun p => by
    exact_mod_cast (show (k : ℝ) ≤ ((p.1 : ℕ) : ℝ) by
      linarith [le_self_pow₀ (show 1 ≤ s.J by linarith) (show C₀ ≠ 0 by omega), p.2.1])
  have hti : s.tiImpl 1 = s.lam⁻¹ := by simp [Sc.tiImpl]
  have hSmoothHypersurfacesEqIdx : ε₁ + ε₂ + 3 * s.tiImpl 1 < 1 := by
    rw [hti]
    have : s.lam⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) hLogEqLogNonneg_13
    linarith
  obtain ⟨p₀, ha₀, hd₀⟩ := hDepGtIdentity.jLeFinrank hSmoothHypersurfacesEqIdx hnPImpl
  have hH : radius h * (∑ v, a v - radius h) ≤ (1 + 3 / √s.t) * (k * lo s.subringMembership s.lam ^ 2 * windowMass s.subringMembership) :=
    sumLeLam (hw := hw) (hl := by linarith) (hj := hj) (hk := hk) (hkp := hkp p₀) (hα := hα)
      (hα' := hα') (hE := U.valuationIdentity_2 p₀) (Q := (Q : ℤ)) (𝒮 p₀).T (by linarith) coeffInProof_53 hβ ha₀
      ((resLam_2 (𝒮 p₀) h _).trans hd₀)
  set c : ℝ≥0 := ((k : ℝ≥0) * toNNRealSubmodule_2 s.subringMembership s.lam)⁻¹ with hc
  have hcrImpl : (c : ℝ) = ((k : ℝ) * lo s.subringMembership s.lam)⁻¹ := by
    simp [hc, toNNRealSubmodule_2, Real.coe_toNNReal _ hLoNonneg_2.le]
  have hLogEqMulNonneg_11 : 0 < (k : ℝ) * lo s.subringMembership s.lam := by positivity
  refine ⟨c • h, (logHeightLeNum.smul hA c).mono ?_ ?_, hDepGtIdentity.mono le_rfl fun p hp => ?_⟩
  · rw [hcrImpl]
    have : ((k : ℝ) * lo s.subringMembership s.lam)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have : 0 ≤ s.lam ^ 4 := by positivity
    nlinarith
  · rw [hcrImpl, mul_add, ← mul_assoc, inv_mul_cancel₀ hLogEqMulNonneg_11.ne', one_mul]
    have differentiableOnEqExp : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
    have : ((k : ℝ) * lo s.subringMembership s.lam)⁻¹ * (Real.log Q * (radius h * (∑ v, a v - radius h))) ≤
        s.valuationIdentity_5 * Real.log Q := by
      rw [mul_left_comm, mul_comm s.valuationIdentity_5]
      refine mul_le_mul_of_nonneg_left ?_ differentiableOnEqExp
      rw [inv_mul_le_iff₀ hLogEqMulNonneg_11, Sc.valuationIdentity_5]
      calc _ ≤ (1 + 3 / √s.t) * (k * lo s.subringMembership s.lam ^ 2 * windowMass s.subringMembership) := hH
        _ = _ := by ring
    linarith
  · rw [ArithmeticGaussianGeometry.resIdentity]
    have hd : dist (A.reduceFiltration p.1 h) ((𝒮 p).evalEqZero_2 (hZImpl p.1 (existsIdealMvPolynomial k) (U.x p) Q)) ≤
        k * lo s.subringMembership s.lam * (ε₁ + ε₂ + 6 / lo s.subringMembership s.lam) := by
      refine hp.2.trans (le_of_eq ?_)
      field_simp
    have := distLeAdd_9 (𝒮 p) (hw := hw) (hl := by linarith) (hj := hj) (hk := hk) (hkp := hkp p)
      (hα := hα) (hα' := hα') (hE := U.valuationIdentity_2 p) (Q := (Q : ℤ)) hd
    refine this.trans ?_
    have : 6 / lo s.subringMembership s.lam ≤ 12 * s.tiImpl 1 := by
      rw [hti, div_le_iff₀ hLoNonneg_2]
      have : 0 < s.lam := by linarith
      field_simp
      linarith
    linarith

end ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
