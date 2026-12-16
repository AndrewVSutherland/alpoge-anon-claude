module

public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.UniformVariables.FoundationsLemmas
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.UniformVariables.ActMemRange
public import P.ResidueBoxFamilies.UniformVariables.ActAct
public import P.ResidueBoxFamilies.UniformVariables.FamGtCard2
public import P.ResidueBoxFamilies.UniformVariables.ProdEqMulProdSdiffSingletonOfMemRpowNonneg
public import P.GaloisPrimeEstimates.ScaleParameters.CardLeMatrix
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.ResidueGeometry.ResidueApproximation.ZModInr
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd2
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisPrimeEstimates.ScaleParameters.NegLeNegTransLt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ValAddOfLtValCastOfLtTheory.FoldrConsFoldrTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable (w : ZeroFreeHalfPlane.PairMemDomUpperData)

private theorem distLeAdd_32 {sc : UltrafilterTendstoAtTopRepData} {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc q a) (J' : w.AtTopMeasureCondition sc q' a) {Δ : Type} [Fintype Δ] {c : MixedSampleSpace → Δ} (hc : Loc c)
    (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T) {X' : MixedSampleSpace → ZMod q'} (hX' : IsUniformLocal X')
    (indepInProof_47 : Indep X' c) (κ : Δ → ℤ) {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) {τ₀ : ℝ} (isSymmInProof_32 : τ₀ + sc.τ ≤ 1 / 2)
    (hpr : eventProbability (fun o => lieLeNorm X o ≠ κ (c o) + lieLeNorm X' o) ≤ τ₀) :
    dist (J.Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry c) (J'.Y X' ⊞₂ entropyFiltration w.A.toGaussianGeometry c) ≤
      50 * sc.e + 4 * binEntropyBound (τ₀ + sc.τ) sc.T := by
  have hτ : 0 < sc.τ := sc.valuePos_2
  have hConstantCoeffEqZero_2 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hDepGtIdentity : sc.ω.EvalGtNcardCondition (1 / 2) fun P =>
      dist (w.A.reduceFiltration P (J.Y X) ⊞₂ w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry c))
        (w.A.reduceFiltration P (J'.Y X') ⊞₂ w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry c)) ≤ 2 * sc.e + 4 * binEntropyBound (τ₀ + sc.τ) sc.T := by
    have n₁ : sc.ω.EvalGtNcardCondition sc.e _ := J.names X hX
    have n₂ : sc.ω.EvalGtNcardCondition sc.e _ := J'.names X' hX'
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω n₁ n₂)
      (by linarith [le_trans sc.addLeLog (one_div_le_one_div_of_le (by norm_num) sc.tEqLeSelfPowLe)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hnPImpl : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 hPY) (Nat.cast_nonneg _)).trans sc.hLogLeT
    obtain ⟨E', hInfinitePlaceIdentity, hAlgebraMapToAlgebra, hEImpl, -⟩ := zModLeDist hX' indepInProof_47 (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    have hPowEqBy_2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hConstantCoeffEqZero_2]
      push_cast
      have hSumMemRange : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPY _
      linarith only [hSumMemRange, J'.hat]
    obtain ⟨E, hBallIdentity_2⟩ : ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have hsh := Indep.mvPolynomialDvdAeval hInfinitePlaceIdentity hAlgebraMapToAlgebra (fun d => Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n)))
    have squarefreeInProof_10 : IsUniformLocal E := by rw [hBallIdentity_2]; exact hsh.1
    have idealSpan_49 : ZModCondition_2 (sc.τ / 10) E (fun o => κ (c o) + lieLeNorm X' o) := by
      refine ⟨squarefreeInProof_10, ?_⟩
      refine le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe (A := fun ω => E ω ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (fun o => κ (c o) + lieLeNorm X' o) ω)
        (B := fun ω => E' ω ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (lieLeNorm X') ω) fun ω hA hB => hA ?_) (by linarith)
      simp only [submoduleInProof_2] at hB ⊢
      rw [hBallIdentity_2]
      beta_reduce
      rw [hB]
      push_cast
      ring
    obtain ⟨E₀, distInProof_12⟩ := J.existsSubmoduleZMod_2 w hX P hP
    have markedIdealWithBoundarySame_5 : ZModCondition_2 (sc.τ / 10 + τ₀) E₀ (fun o => κ (c o) + lieLeNorm X' o) := ZModCondition_2.zModCondition distInProof_12 hpr
    have hNeInProof : eventProbability (fun ω => E₀ ω ≠ E ω) ≤ τ₀ + sc.τ := (ZModCondition_2.integralBoundEqZero markedIdealWithBoundarySame_5 idealSpan_49).trans (by linarith)
    have hcf := w.distLeMul_7 P J.of_applyInProof J.le_one (ZModCondition_2.valuationIdentity_2 distInProof_12) squarefreeInProof_10 hNeInProof isSymmInProof_32 hnPImpl
    have hZModConditionEqBy : ZModCondition_2 sc.τ E' (lieLeNorm X') := ⟨hInfinitePlaceIdentity, by linarith⟩
    have d₁ := h₁ E₀ (ZModCondition_2.mono distInProof_12 (by linarith))
    have d₂ := h₂ E' hZModConditionEqBy
    have hcone : w.coneImpl P sc.n a E ⊞₂ entropyFiltration (w.A.res P) c = w.coneImpl P sc.n a E' ⊞₂ entropyFiltration (w.A.res P) c := by
      simp only [PairMemDomUpperData.coneImpl, h7, ↓reduceDIte]
      rw [← (w.core P).rangeStepEq hc, ← (w.core P).coneIdentityMatrixEq, ← (w.core P).coneIdentityMatrixEq]
      congr 1
      have hs := ZeroFreeHalfPlane.Cone.spanRangeIdentity_3 (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.of_applyInProof
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) hInfinitePlaceIdentity hAlgebraMapToAlgebra
      simp only [one_smul] at hs
      rw [hBallIdentity_2]
      exact hs
    rw [resIdentity_4 P hc]
    calc dist (w.A.reduceFiltration P (J.Y X) ⊞₂ entropyFiltration (w.A.res P) c) (w.A.reduceFiltration P (J'.Y X') ⊞₂ entropyFiltration (w.A.res P) c)
        ≤ dist (w.A.reduceFiltration P (J.Y X) ⊞₂ entropyFiltration (w.A.res P) c) (w.coneImpl P sc.n a E₀ ⊞₂ entropyFiltration (w.A.res P) c) +
          dist (w.coneImpl P sc.n a E₀ ⊞₂ entropyFiltration (w.A.res P) c) (w.coneImpl P sc.n a E ⊞₂ entropyFiltration (w.A.res P) c) +
          dist (w.coneImpl P sc.n a E ⊞₂ entropyFiltration (w.A.res P) c) (w.A.reduceFiltration P (J'.Y X') ⊞₂ entropyFiltration (w.A.res P) c) :=
          dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * binEntropyBound (τ₀ + sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · refine le_trans (distBound _ _ _ _) ?_
            rw [dist_self]; exact add_le_add d₁ le_rfl
          · refine le_trans (distBound _ _ _ _) ?_
            rw [dist_self]; exact add_le_add hcf le_rfl
          · rw [hcone]
            refine le_trans (distBound _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * binEntropyBound (τ₀ + sc.τ) sc.T := by ring
  have hH : H c ≤ sc.G := by
    have h1 := logBound_3 hc
    have h2 : Real.log (Fintype.card Δ) ≤ sc.T := by
      rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith [sc.tEqLeSelfPowLe]
      · calc Real.log (Fintype.card Δ) ≤ Real.log (Real.exp sc.T) :=
              Real.log_le_log (by exact_mod_cast h0) hcard
          _ = sc.T := Real.log_exp _
    linarith [sc.maxBound]
  have hG : 100 ≤ sc.G := le_trans sc.tEqLeSelfPowLe sc.maxBound
  have he : 0 < sc.e := sc.valuePos
  have he1 : sc.e ≤ 1 := le_trans sc.addLeLog (by rw [div_le_one (by linarith [sc.tEqLeSelfPowLe])]; linarith [sc.tEqLeSelfPowLe])
  have hF0 : (entropyFiltration w.A.toGaussianGeometry c).firstMoment = 0 := (w.A.toGaussianGeometry.normIdentity (setoidKer hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSquarefreeIdentity : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := algebraMapInProof_9 w hc hsq he he1 (by rw [hSquarefreeIdentity]; exact hH)
  rw [hSquarefreeIdentity] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.distLeAdd_2 sc (J.approx X hX) (J'.approx X' hX') hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) hDepGtIdentity
  linarith


end ArtinLSeries.ValAddOfLtValCastOfLtTheory.FoldrConsFoldrTheory

namespace ArtinLSeries.ValAddOfLtValCastOfLtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem distBound_174 {A : ArithmeticGaussianGeometry} {ι : Type} (l : List ι) (u v : ι → A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

private theorem distBound_159 {A : ArithmeticGaussianGeometry} {ι : Type} (s : Finset ι) (u v : ι → A.M.F) :
    dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  exact distBound_174 _ _ _

theorem zModGt_10 {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] :
    SubmoduleCondition_3 (fun z : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) => zMod_2 z.1 z.2) := by
  intro c
  have e : {z : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) // zMod_2 z.1 z.2 = c} ≃ (∀ α, ZMod (Q α)) :=
    { toFun := fun z => z.1.2
      invFun := fun b => ⟨(fun α => c α - ((b α).val : ZMod (Q₀ α)), b), by
        funext α; simp [zMod_2]⟩
      left_inv := by
        rintro ⟨⟨W, b⟩, h⟩
        subst h
        ext α <;> simp [zMod_2]
      right_inv := fun b => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

private theorem zModGt_33 (M m : ℕ) [NeZero M] [NeZero m] :
    SubmoduleCondition_3 (fun z : ZMod M × ZMod m => z.1 + ((z.2.val : ℕ) : ZMod M)) := by
  intro c
  have e : {z : ZMod M × ZMod m // z.1 + ((z.2.val : ℕ) : ZMod M) = c} ≃ ZMod m :=
    { toFun := fun z => z.1.2
      invFun := fun d => ⟨(c - ((d.val : ℕ) : ZMod M), d), by simp⟩
      left_inv := by
        rintro ⟨⟨x, d⟩, h⟩
        subst h
        simp
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

private def zMod_143 (Q₀ Q : σ → ℕ) : (∀ α, ZMod (Q₀ α) × ZMod (Q α)) ≃ (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) where
  toFun f := (fun α => (f α).1, fun α => (f α).2)
  invFun p := fun α => (p.1 α, p.2 α)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem subBound_8 {M m : ℕ} [NeZero M] (hmM : m ≤ M) {W : MixedSampleSpace → ZMod M} (hW : IsUniformLocal W) :
    eventProbability (fun o => M - m ≤ (W o).val) ≤ (m : ℝ) / M := by
  classical
  have h := ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory.cardBound_28 hW (Finset.univ.filter fun c : ZMod M => M - m ≤ c.val)
  have hc : (Finset.univ.filter fun c : ZMod M => M - m ≤ c.val).card ≤ m := by
    have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun c : ZMod M => M - m ≤ c.val)
      (t := Finset.Ico (M - m) M) ZMod.val (fun c hc => by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
        simp only [Finset.coe_Ico, Set.mem_Ico]
        exact ⟨hc, ZMod.val_lt c⟩) (ZMod.val_injective M).injOn
    simpa [Nat.card_Ico, Nat.sub_sub_self hmM] using this
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.card] at h
  refine h.trans ?_
  gcongr

theorem comapSubmodule_6 (_hT : TendstoNhdsCondition sc) (cardInProof_142 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q₀ Q : σ → ℕ}
    [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α)
    (logInProof_167 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J₀ : ∀ α, w.AtTopMeasureCondition sc (Q₀ α) (a α))
    (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (a α)) :
    CondSuccCondition (distDistBound 1 Prod.fst (comapSubmodule _ (zModGt_10 (Q₀ := Q₀) (Q := Q)) (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
      (distDistBound 1 Prod.fst (comapSubmodule Prod.snd toFunInvFunMap (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
      (Fintype.card σ * (50 * sc.e + 4 * binEntropyBound (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T)) := by
  intro Z hZImpl
  have one : ∀ x : w.A.M.F, (1 : ℝ≥0) • x = x := fun x => by simp
  have hTT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hcoordEach_2 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hU : IsUniformLocal fun ω α => ((Z ω).1 α, (Z ω).2 α) :=
    IsUniformLocal.comp hZImpl (ResidueGeometry.uniqueApplySymmApply (zMod_143 Q₀ Q).symm)
  obtain ⟨hV1, ratFunc_84⟩ := iffCardSubmoduleIndep.1 hU
  have hIsUnitEqBy : ∀ α, IsUniformLocal fun ω => (Z ω).1 α := fun α => (indepIff.1 (hV1 α)).1
  have hbu : ∀ α, IsUniformLocal fun ω => (Z ω).2 α := fun α => (indepIff.1 (hV1 α)).2.1
  have hsizeInProof_2 : ∀ α, Indep (fun ω => (Z ω).1 α) (fun ω => (Z ω).2 α) := fun α => (indepIff.1 (hV1 α)).2.2
  have hXLeExp : ∀ α, IsUniformLocal fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)) := fun α =>
    IsUniformLocal.comp (hV1 α) (zModGt_33 (Q₀ α) (Q α))
  have hAddBound_19 : ∀ α, Q α ≤ Q₀ α := fun α => by
    have h1 : (Q α : ℝ) ≤ Q α * sc.T ^ 4 := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by linarith))
    exact_mod_cast h1.trans (hQ α)
  have submoduleZMod_127 : ∀ α, dist ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) ⊞₂
        entropyFiltration w.A.toGaussianGeometry (fun ω => (Z ω).1 α))
      ((J α).Y (fun ω => (Z ω).2 α) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun ω => (Z ω).1 α)) ≤
      50 * sc.e + 4 * binEntropyBound (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T := fun α => by
    have hcard : (Fintype.card (ZMod (Q₀ α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]
      have hAevalGtElim : (0 : ℝ) < Q₀ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      rw [← Real.exp_log hAevalGtElim]
      refine Real.exp_le_exp.2 ((logInProof_167 α).trans ?_)
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _
    have isSymmInProof_32 : 2 * (sc.T ^ 4)⁻¹ + sc.τ ≤ 1 / 2 := by
      have he := sc.valuePos
      have he1 := sc.oneDivLeOneDivOfLeLe
      have hτ := sc.hPowBound_2
      have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have h2 : (sc.e / sc.T) ^ 4 ≤ 1 / 100 := by
        have h3 : sc.e / sc.T ≤ 1 / 100 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        calc (sc.e / sc.T) ^ 4 ≤ (sc.e / sc.T) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) h1 (by norm_num)
          _ ≤ 1 / 100 := by rw [pow_one]; exact h3
      have h4 : (sc.T ^ 4)⁻¹ ≤ 1 / 100 := by
        rw [inv_le_comm₀ hcoordEach_2 (by norm_num)]
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hTT 4]
      linarith
    have hpr : eventProbability (fun o => lieLeNorm (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) o ≠
        (fun c : ZMod (Q₀ α) => (c.val : ℤ)) ((Z o).1 α) + lieLeNorm (fun ω => (Z ω).2 α) o) ≤ 2 * (sc.T ^ 4)⁻¹ := by
      refine (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe (B := fun o => Q₀ α - Q α ≤ ((Z o).1 α).val) fun o h => ?_).trans
        ((subBound_8 (hAddBound_19 α) (hIsUnitEqBy α)).trans ?_)
      · by_contra hlt
        push Not at hlt
        apply h
        have hb : (((Z o).2 α).val : ℕ) < Q α := ZMod.val_lt _
        have hb' : ((((((Z o).2 α).val : ℕ) : ZMod (Q₀ α))).val) = ((Z o).2 α).val :=
          ZMod.val_cast_of_lt (lt_of_lt_of_le hb (hAddBound_19 α))
        simp only [lieLeNorm]
        rw [ZMod.val_add_of_lt (by rw [hb']; omega), hb']
        push_cast
        ring
      · have hAevalGtElim : (0 : ℝ) < Q₀ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        rw [div_le_iff₀ hAevalGtElim]
        have h5 : (Q α : ℝ) ≤ (sc.T ^ 4)⁻¹   * Q₀ α := by
          rw [inv_mul_eq_div, le_div_iff₀    hcoordEach_2]; exact hQ α
        nlinarith [inv_nonneg.2 hcoordEach_2.le]
    exact FoldrConsFoldrTheory.distLeAdd_32 w (J₀ α) (J α) (hIsUnitEqBy α).1 hcard (hbu α) (hsizeInProof_2 α).symm
      (fun c : ZMod (Q₀ α) => (c.val : ℤ)) (hXLeExp α) isSymmInProof_32 hpr
  have dependsOnInProof_14 : MutuallyIndependent fun α ω => (Z ω).1 α := locLocGt ratFunc_84 fun α => Prod.fst
  have hFW : entropyFiltration w.A.toGaussianGeometry (fun ω => (Z ω).1) =
      boxSum Finset.univ fun α => entropyFiltration w.A.toGaussianGeometry (fun ω => (Z ω).1 α) := by
    have h := singleIdentity_15 w.A.toGaussianGeometry ⟨(2 : ℚ), by norm_num, by norm_num⟩ dependsOnInProof_14 (fun α => (hIsUnitEqBy α).1)
      (e := id) Function.injective_id
    refine h.trans ?_
    unfold ZeroFreeHalfPlane.normLeBoundedContinuousFunction
    refine spanIdentity fun α _ => ?_
    simp [Finset.sum_apply, Pi.single_apply]
  have hF : ∀ α, (entropyFiltration w.A.toGaussianGeometry (fun ω => (Z ω).1 α)).firstMoment = 0 ∧
      IsFixedByStabilizer (fun ω => ((Z ω).1 α, (Z ω).2 α)) (entropyFiltration w.A.toGaussianGeometry (fun ω => (Z ω).1 α)) := fun α =>
    ⟨valueEqZero_44 _ (hIsUnitEqBy α).1, (submoduleMatrix_3 (hIsUnitEqBy α).1).mono fun ω ω' h => congrArg Prod.fst h⟩
  have hJ₀ : ∀ α, ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))).firstMoment = 0 ∧
      IsFixedByStabilizer (fun ω => ((Z ω).1 α, (Z ω).2 α))
        ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))) := fun α =>
    ⟨(J₀ α).toNeZeroSubmoduleZModDigitsData.mean _ (hXLeExp α), ((J₀ α).toNeZeroSubmoduleZModDigitsData.fix _ (hXLeExp α)).mono fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]⟩
  have hJImpl : ∀ α, ((J α).Y (fun ω => (Z ω).2 α)).firstMoment = 0 ∧
      IsFixedByStabilizer (fun ω => ((Z ω).1 α, (Z ω).2 α)) ((J α).Y (fun ω => (Z ω).2 α)) := fun α =>
    ⟨(J α).toNeZeroSubmoduleZModDigitsData.mean _ (hbu α), ((J α).toNeZeroSubmoduleZModDigitsData.fix _ (hbu α)).mono fun ω ω' h => congrArg Prod.snd h⟩
  have tendstoGtAtTop := zMod_8 ratFunc_84 hJ₀ hF
  have r1 := zMod_8 ratFunc_84 hJImpl hF
  change dist (boxSum Finset.univ (fun α => (J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))) ⊞₂
      (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun ω => (Z ω).1))
    (boxSum Finset.univ (fun α => (J α).Y (fun ω => (Z ω).2 α)) ⊞₂
      (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun ω => (Z ω).1)) ≤ _
  rw [one, hFW, tendstoGtAtTop.1, r1.1]
  refine (distBound_159 _ _ _).trans ?_
  calc ∑ α ∈ Finset.univ, dist ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) ⊞₂
          entropyFiltration w.A.toGaussianGeometry (fun ω => (Z ω).1 α))
        ((J α).Y (fun ω => (Z ω).2 α) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun ω => (Z ω).1 α))
      ≤ ∑ _α : σ, (50 * sc.e + 4 * binEntropyBound (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) :=
        Finset.sum_le_sum fun α _ => submoduleZMod_127 α
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ArtinLSeries.ValAddOfLtValCastOfLtTheory
