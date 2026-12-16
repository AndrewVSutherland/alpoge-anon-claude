module
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.ProfileLinks.InsertUnionFoldr
public import P.PrimeDigitModels.DigitModelConstruction.SpanUnivGtAdd
public import P.PrimeDigitModels.DigitModelConstruction.MassSucc

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 FoldrConsFoldrTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : MixedSampleSpace → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : MixedSampleSpace → σ → ZMod (p ^ n)}

theorem matrixGt_8 (ha : MeasurableCondition n a) (hE : IsUniformLocal E) :
    ResidueGeometry.IsAsymptotic (truncEntropySum W n E) (spanRange S n a E) (digitFiltration D n (fun i => ZeroFreeHalfPlane.aevalEqRange p (a i)) E) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hzeroImpl⟩ := ha
  have hp : 3 ≤ p := by have := S.seven_le; omega
  have hγ : ∀ m, IsWindowRangeWeight p (coneInProof_22 p a m) := fun m =>
    FoldrConsFoldrTheory.filterInProof_7 ((hm m).sub (hm (m + 1))) fun μ => tsub_le_self.trans (hB m μ)
  have hlowImpl : ∀ m i, IsBoundedWeight p (low p a m i) := fun m i => by
    unfold low
    split_ifs
    · exact (hγ m).1
    · exact IsBoundedWeight.const (p := p) 0
  obtain ⟨evalFinrankIdentity, topInProof_63, -⟩ := IsUniformLocal.rangeIdentity hE (AbsSubLeExpectEqSumDivCardTheory.indepGt hE.1)
  obtain ⟨ihInProof_2, -, -, edgeInProof_6, -⟩ := matrixSpanRange (D := D) hE topInProof_63
  have hGenusEqG := (S.coneMatrixCondition hE).1
  have hIntermediateFieldNonneg := IsDenseHjTheory.spanRange_9 (D := D) hE
  have hConeIdentity_11 : ∀ m, m < n → S.G (coneInProof_22 p a m) n (m + 1) E ∈ {x | Cone (S.rangeEqTop n E) x} := fun m hmn =>
    Cone.gen (Or.inl ⟨_, _, hγ m, hmn, rfl⟩)
  have detMembership : ∀ m, digitFiltration D n (low p a m) E ∈ IsDenseHjTheory.spanRange_7 D E := fun m => ⟨_, hlowImpl m, rfl⟩
  have hMatrixIdentity_87 : ∀ k m, m < k → k < n → conePairing (S.G (coneInProof_22 p a k) n (k + 1) E) (S.G (coneInProof_22 p a m) n (m + 1) E) =
      ((m + 1 : ℕ) : ℝ) * weightInner p (coneInProof_22 p a k) (coneInProof_22 p a m) := by
    intro k m hmkImpl hknImpl
    rw [S.gram _ _ n (k + 1) (m + 1) E (hγ k) (hγ m) (by omega) (by omega) hE, Nat.min_eq_right (by omega)]
  have hMatrixIdentity_100 : ∀ k m, m < k → k < n → conePairing (digitFiltration D n (low p a k) E) (digitFiltration D n (low p a m) E) =
      ((m + 1 : ℕ) : ℝ) * weightInner p (coneInProof_22 p a k) (coneInProof_22 p a m) := by
    intro k m hmkImpl hknImpl
    rw [(spanRangeIdentity (D := D) (hlowImpl k) (hlowImpl m) 1 hE).2.2]
    have htermImpl : ∀ i ∈ Finset.range n, (∫ μ, ((low p a k i μ : ℝ) * low p a m i μ) ∂D.m) =
        if i < m + 1 then weightInner p (coneInProof_22 p a k) (coneInProof_22 p a m) else 0 := by
      intro i _
      unfold low
      split_ifs <;> first | omega | simp [weightInner, PrimeDigitModel.measureIdentity_2 D hp]
    rw [Finset.sum_congr rfl htermImpl, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    rw [show (Finset.range n).filter (· < m + 1) = Finset.range (m + 1) from by ext i; simp; omega,
      Finset.card_range]
  have key : ∀ k, k ≤ n → ResidueGeometry.IsAsymptotic (truncEntropySum W n E)
      (boxSum (Finset.range k) fun m => S.G (coneInProof_22 p a m) n (m + 1) E)
      (boxSum (Finset.range k) fun m => digitFiltration D n (low p a m) E) := by
    intro k
    induction k with
    | zero => intro _; simp only [Finset.range_zero, IndepIsDenseTheory.spanEqZero]; exact IsAsymptotic.reflImpl _ _
    | succ k ih =>
      intro hk
      have hY : ∀ j, L2Filtration.PairingsCancelOnSteps (truncEntropySum W n E) (spanRange_15 W n evalFinrankIdentity E)
          (boxSum (Finset.range j) fun m => digitFiltration D n (low p a m) E) := fun j => by
        rw [IsDenseHjTheory.spanEqSpanRange (D := D) hE _ fun q i => hlowImpl q i]
        exact edgeInProof_6 _ fun i => by rw [Finset.sum_apply]; exact sumMembership_2 _ fun q => hlowImpl q i
      have hMatrixBound_14 : conePairing (boxSum (Finset.range k) fun m => digitFiltration D n (low p a m) E) (digitFiltration D n (low p a k) E) ≤
          conePairing (boxSum (Finset.range k) fun m => S.G (coneInProof_22 p a m) n (m + 1) E) (S.G (coneInProof_22 p a k) n (k + 1) E) := by
        rw [matrixIdentity, matrixIdentity (boxSum _ _), (spanEqRange hIntermediateFieldNonneg (detMembership k) k fun i _ => detMembership i).2,
          (spanEqRange hGenusEqG (hConeIdentity_11 k (by omega)) k fun i hi => hConeIdentity_11 i (by omega)).2]
        exact le_of_eq (Finset.sum_congr rfl fun m hm => by
          rw [Finset.mem_range] at hm
          rw [hMatrixIdentity_100 k m hm (by omega), hMatrixIdentity_87 k m hm (by omega)])
      rw [IndepIsDenseTheory.spanIdentity_22 hGenusEqG fun i hi => hConeIdentity_11 i (by omega),
        IndepIsDenseTheory.spanIdentity_22 hIntermediateFieldNonneg fun i _ => detMembership i]
      have hk' : ResidueGeometry.IsAsymptotic (truncEntropySum W n E) (S.G (coneInProof_22 p a k) n (k + 1) E) (digitFiltration D n (low p a k) E) :=
        S.matrixGt_6 (hγ k) (by omega) hE
      exact (matrixInProof_107 ihInProof_2 (hY k) (edgeInProof_6 _ (hlowImpl k)) (ih (by omega)) hk').2 hMatrixBound_14
  have hsum : (boxSum (Finset.range n) fun m => digitFiltration D n (low p a m) E) =
      digitFiltration D n (fun i => ZeroFreeHalfPlane.aevalEqRange p (a i)) E := by
    rw [IsDenseHjTheory.spanEqSpanRange (D := D) hE _ fun q i => hlowImpl q i]
    refine IsDenseHjTheory.spanIdentityMemRangeEq (fun i hi => ?_) E
    funext μ
    rw [Finset.sum_apply, Finset.sum_apply]
    exact iccIdentity_2 hanti hzeroImpl hi μ
  rw [← hsum]
  exact key n le_rfl

theorem integrableLeDoubleFactorial (hA : ∀ α, MeasurableCondition n (A α)) (hF : IsUniformLocal F) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ (2 * k)) (lNeCard S n A F).rankMeasure ∧
      ∫ t, t ^ (2 * k) ∂(lNeCard S n A F).rankMeasure ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * radius (lNeCard S n A F) ^ (2 * k) := by
  have hp : 3 ≤ p := by have := S.seven_le; omega
  let E : σ → MixedSampleSpace → ZMod (p ^ n) := fun α ω => F ω α
  have hE : IsUniformLocal fun ω α => E α ω := hF
  obtain ⟨hHyx, hind⟩ := iffCardSubmoduleIndep.1 hE
  have hCutEqMin : ∀ α i, IsBoundedWeight p (ZeroFreeHalfPlane.aevalEqRange p (A α i)) := fun α i =>
    (FoldrConsFoldrTheory.filterInProof_7 ((hA α).1 i) ((hA α).2.1.choose_spec i)).1
  have valuationAlgebraMap_5 : ∀ α, ResidueGeometry.IsAsymptotic (truncEntropySum W n (E α)) (spanRange S n (A α) (E α))
      (digitFiltration D n (fun i => ZeroFreeHalfPlane.aevalEqRange p (A α i)) (E α)) := fun α => matrixGt_8 S (hA α) (hHyx α)
  have hdx := fun α => IsAsymptotic.zMod_3 (D := D) (hHyx α) hp (hCutEqMin α) (valuationAlgebraMap_5 α)
  have hdy := fun α => IsAsymptotic.zMod_3 (D := D) (hHyx α) hp (hCutEqMin α)
    (IsAsymptotic.reflImpl (truncEntropySum W n (E α)) (digitFiltration D n (fun i => ZeroFreeHalfPlane.aevalEqRange p (A α i)) (E α)))
  have hN := spanUniv_16 (x := fun α => spanRange S n (A α) (E α))
    (y := fun α => digitFiltration D n (fun i => ZeroFreeHalfPlane.aevalEqRange p (A α i)) (E α)) (V := fun α => truncEntropySum W n (E α)) hind
    (fun α => ⟨by simpa using (hdx α).1 0, (spanRange_4 S (hA α)).eqv.aevalEqU (hHyx α)⟩)
    (fun α => ⟨(spanRange_5 (D := D) (j := n) (hCutEqMin α)).isCentered _ (hHyx α),
      (spanRange_5 (D := D) (j := n) (hCutEqMin α)).eqv.aevalEqU (hHyx α)⟩)
    (fun α => matrixConditionMatrix_2 (W := W) (hHyx α))
    (fun α => by simpa using (hdx α).1 1) (fun α => by simpa using (hdy α).1 1) valuationAlgebraMap_5
  obtain ⟨𝒦, spanInProof_19⟩ := existsFlatIndicatorIdentity D hE
  have hb : ∀ α, ∀ i < n, D.weightedFiltration (ZeroFreeHalfPlane.aevalEqRange p (A α i)) (digitAt p i ∘ E α) ∈ 𝒦 := fun α i hi =>
    spanInProof_19.indicatorIdentity (hCutEqMin α i) α i hi
  have hY : (boxSum Finset.univ fun α => digitFiltration D n (fun i => ZeroFreeHalfPlane.aevalEqRange p (A α i)) (E α)) =
      D.boundedDegreeMembership (fun q : σ × Fin n => ZeroFreeHalfPlane.aevalEqRange p (A q.1 q.2)) (fun q : σ × Fin n => digitAt p q.2 ∘ E q.1) := by
    have hprodImpl := spanIdentity_37 spanInProof_19.flat (Finset.univ : Finset σ) (Finset.univ : Finset (Fin n))
      (u := fun q : σ × Fin n => D.weightedFiltration (ZeroFreeHalfPlane.aevalEqRange p (A q.1 q.2)) (digitAt p q.2 ∘ E q.1))
      (fun q : σ × Fin n => hb q.1 q.2 q.2.isLt)
    rw [Finset.univ_product_univ] at hprodImpl
    unfold PrimeDigitModel.boundedDegreeMembership
    rw [hprodImpl]
    refine IndepIsDenseTheory.spanIdentity fun α _ => ?_
    exact IndepIsDenseTheory.spanIdentity_31 spanInProof_19.flat (hb α)
  have hU : IsUniformLocal fun ω (q : σ × Fin n) => (digitAt p q.2 ∘ E q.1) ω := IsDenseHjTheory.zModGt hE
  have hsub : IntegrableDoubleFactorialCondition (boxSum Finset.univ fun α => digitFiltration D n (fun i => ZeroFreeHalfPlane.aevalEqRange p (A α i)) (E α)) := by
    rw [hY]
    exact PrimeDigitModel.massSucc D (γ := fun q : σ × Fin n => ZeroFreeHalfPlane.aevalEqRange p (A q.1 q.2)) (fun q => hCutEqMin q.1 q.2)
      (E := fun q : σ × Fin n => digitAt p q.2 ∘ E q.1) hU hp
  obtain ⟨hPowEqMatrix, sqrtLog_7, -⟩ := hN.castGtNeSec
  have hk := hsub k
  rw [← hPowEqMatrix, ← sqrtLog_7] at hk
  exact hk

end ZeroFreeHalfPlane.Cone
