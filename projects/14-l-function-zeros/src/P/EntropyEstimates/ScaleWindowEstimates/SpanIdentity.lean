module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.IdealInclusion
public import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
public import P.GaloisPrimeEstimates.ScaleParameters.NegLeNegTransLt2
public import P.ResidueConePoints.ProjectiveLinePoints.HPHcomm
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.GaloisPrimeEstimates.ScaleParameters.ResDistSmul
public import P.EntropyEstimates.ScaleWindowEstimates.AddLePow2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RevInjImageUnivOfSurjectiveTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem isUnitIdentity_3 {sc : UltrafilterTendstoAtTopRepData} {κ m : ℕ} (hm1 : 1 ≤ m) {q : matrixInProof_2 κ m → ℕ} [∀ α, NeZero (q α)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) a) (X : ∀ α, MixedSampleSpace → ZMod (q α)) (hX : ∀ α, IsUniformLocal (X α))
    (wt : matrixInProof_2 κ m → ℝ≥0) (hwt : ∀ α, (wt α : ℝ) ≤ m) {τ' : ℝ} (hτ : sc.τ ≤ τ') (hτ1 : 2 * τ' ≤ 1)
    (hN : (Fintype.card (matrixInProof_2 κ m) : ℝ) + 1 ≤ 3 * sc.G ^ 2) (realInProof_59 : (m : ℝ) ≤ sc.G)
    (hme : (m : ℝ) * sc.e ≤ 1) :
    sc.ω.EvalGtNcardCondition ((Fintype.card (matrixInProof_2 κ m) + 1) * sc.e) fun P =>
      ∀ E' : matrixInProof_2 κ m → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), (∀ α, ZModCondition_2 τ' (E' α) (lieLeNorm (X α))) →
        dist (w.A.reduceFiltration P (boxSum Finset.univ fun α => wt α • (J α).Y (X α)))
          (boxSum Finset.univ fun α => wt α • w.coneImpl P sc.n a (E' α)) ≤
        20 * (Fintype.card (matrixInProof_2 κ m) + 1) * (m * sc.e) + sc.e +
          Fintype.card (matrixInProof_2 κ m) * (m * (sc.e + 4 * toFunToLex (2 * τ') sc.T)) := by
  classical
  set N := Fintype.card (matrixInProof_2 κ m) with hXIdentity_2
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.expLeAdd]; norm_num)
  have hY : 1 ≤ sc.Y := by
    have h1 := (sc.existsComputableEffectiveCase P₀ hP₀).2
    have h2 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.naturalInProof P₀ hP₀
    linarith
  have hq : ∀ α, ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q α ≤ sc.τ := by
    intro α P hP
    have hCastPosIdentity : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have naturalInProof_35 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.naturalInProof P hP
    have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by linarith) (sc.existsComputableEffectiveCase P hP).2 _
    have h2 := (J α).hat
    rw [div_le_iff₀ hCastPosIdentity]
    have : 0 ≤ sc.Y ^ sc.n := by positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have naturalInProof_35 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.naturalInProof P hP
    have h1 := Real.log_le_log (by linarith) (sc.existsComputableEffectiveCase P hP).2
    have h2 := sc.hLogLeT
    have h3 : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have hLe_96 : ∀ α, ∃ J' : w.NeZeroSubmoduleZModDigitsData sc.ω (q α) sc.n a sc.G sc.G (sc.e + 4 * toFunToLex (2 * τ') sc.T) τ' sc.e,
      J'.Y = (J α).Y := fun α =>
    (J α).toNeZeroSubmoduleZModDigitsData.negLeNegTransLt w (J α).of_applyInProof (J α).le_one hτ hτ1 (hq α) hh
  choose J' hJ' using hLe_96
  have hCardEqStep := sc.ω.inductionOnEmptyMem Finset.univ (fun _ => sc.e)
    (fun α P => ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), ZModCondition_2 τ' E (lieLeNorm (X α)) →
      dist (w.A.reduceFiltration P ((J α).Y (X α))) (w.coneImpl P sc.n a E) ≤ sc.e + 4 * toFunToLex (2 * τ') sc.T)
    (fun α _ => by
      have h := (J' α).names (X α) (hX α)
      rw [hJ' α] at h
      exact h)
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have he0 := sc.valuePos
  have he1 : sc.e ≤ 1 / 100 := by
    refine sc.addLeLog.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hAStrictBound : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have happ : ∀ α ∈ (Finset.univ : Finset (matrixInProof_2 κ m)),
      w.IsHomogeneousSubalgebraCondition (wt α • (J α).Y (X α)) (m * sc.G) (m * sc.G) (m * sc.e) := by
    intro α _
    have h := PairMemDomUpperData.IsHomogeneousSubalgebraCondition.smul (w := w) ((J α).approx (X α) (hX α)) (wt α)
    exact PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w h (mul_le_mul_of_nonneg_right (hwt α) (by linarith))
      (mul_le_mul_of_nonneg_right (hwt α) (by linarith)) (mul_le_mul_of_nonneg_right (hwt α) he0.le)
  have hN' : ((N + 1 : ℕ) : ℝ) ≤ 3 * sc.G ^ 2 := by push_cast; exact hN
  have hsum := w.spanGtDist Finset.univ (N := N + 1) (by rw [Finset.card_univ]; omega) (by omega)
    (fun α => wt α • (J α).Y (X α)) (fun _ => 1) sc.ω (R₀ := m * sc.G) (B₀ := m * sc.G) (e₀ := m * sc.e)
    (e₁ := sc.e) (S := ((N + 1 : ℕ) : ℝ) * (m * sc.G + 2))
    (fun α _ => FamImpl.valueEqZero_694 (wt α) (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl (X α) (hX α)) happ (fun _ _ => le_rfl)
    (by nlinarith) (by nlinarith) (mul_pos (by linarith) he0) hme he0 rfl
    (logBound_400 (by push_cast; linarith) hN' hAStrictBound realInProof_59 hme (by linarith) he0 he1 sc.hPowBound)
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hCardEqStep hsum.2) ?_ ?_
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hXIdentity_2]
    linarith
  · rintro P _ ⟨hn, hs⟩ E' hEImpl
    simp only [one_smul] at hs
    calc dist (w.A.reduceFiltration P (boxSum Finset.univ fun α => wt α • (J α).Y (X α)))
          (boxSum Finset.univ fun α => wt α • w.coneImpl P sc.n a (E' α))
        ≤ dist (w.A.reduceFiltration P (boxSum Finset.univ fun α => wt α • (J α).Y (X α)))
            (boxSum Finset.univ fun α => w.A.reduceFiltration P (wt α • (J α).Y (X α))) +
          dist (boxSum Finset.univ fun α => w.A.reduceFiltration P (wt α • (J α).Y (X α)))
            (boxSum Finset.univ fun α => wt α • w.coneImpl P sc.n a (E' α)) := dist_triangle _ _ _
      _ ≤ (20 * ((N + 1 : ℕ) : ℝ) * (m * sc.e) + sc.e) +
          ∑ α, dist (w.A.reduceFiltration P (wt α • (J α).Y (X α))) (wt α • w.coneImpl P sc.n a (E' α)) :=
          add_le_add hs (distBound_7 _ _ _)
      _ ≤ (20 * ((N + 1 : ℕ) : ℝ) * (m * sc.e) + sc.e) +
          ∑ _α : matrixInProof_2 κ m, (m : ℝ) * (sc.e + 4 * toFunToLex (2 * τ') sc.T) := by
          gcongr with α
          rw [resIdentity_42, RadialMetricAction.distIdentity]
          exact mul_le_mul (hwt α) (hn α (Finset.mem_univ _) (E' α) (hEImpl α)) dist_nonneg (by linarith)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hXIdentity_2]
          push_cast
          ring

theorem aevalIdentityIdentity_105 {κ m M : ℕ} [NeZero M] (b : ℤ) (Z : matrixInProof_2 κ m → ZMod M) (k : Fin κ) (i : Fin (m + 1)) :
    aevalIdentity_6 (b : ZMod M) (fun l => Z (k, l)) i = existsEquivPerm (κ := κ) (Q := fun _ : Fin (m + 1) => M) b Z (k, i) := by
  classical
  simp only [aevalIdentity_6, matrixInProof_53, Matrix.mulVec, dotProduct, existsEquivPerm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin (m + 1) => i < l)]
  have h2 : ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => ¬ i < l),
      ((l : ℕ).choose i : ZMod M) * (b : ZMod M) ^ ((l : ℕ) - i) * Z (k, l) = Z (k, i) := by
    rw [Finset.sum_eq_single_of_mem i (by simp)]
    · simp
    · intro l hl hNeInProof
      have hli : (l : ℕ) < i := by
        have := (Finset.mem_filter.mp hl).2
        have : l < i := lt_of_le_of_ne (not_lt.mp this) hNeInProof
        exact this
      simp [Nat.choose_eq_zero_of_lt hli]
  rw [h2, add_comm]
  congr 1
  push_cast
  simp

theorem subIdentity_247 {m : ℕ} (i : Fin (m + 1)) (a : ℕ → ℝ → ℝ≥0) :
    ((m : ℕ) - (i : ℕ)) • a = ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • a := by
  funext j μ
  simp [nsmul_eq_mul]

variable {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))

theorem sysMemMatrixCondition {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a)
    {E' : matrixInProof_2 κ m → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hEImpl : IsUniformLocal fun o α => E' α o) :
    ∃ 𝒦 : Set (w.core P).W'.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ α, spanRange (w.sys P h7) n a (E' α) ∈ 𝒦) ∧
      ∀ y ∈ 𝒦, IsPolarToInvariants y :=
  matrixConditionMembership (cardZModGt hEImpl) fun α =>
    ⟨(Cone.spanRange_4 (w.sys P h7) ha).isCentered _ (evalAddMonoidHomZMod hEImpl α),
      (Cone.spanRange_4 (w.sys P h7) ha).eqv.aevalEqU (evalAddMonoidHomZMod hEImpl α)⟩

theorem coreSys {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (b : ℤ)
    (E : matrixInProof_2 κ m → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
    (hEImpl : IsUniformLocal fun o α => existsEquivPerm (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α)
    {𝒦 : Set (w.core P).W'.M.F} (hK : SmulBoxMatrixInfixlData 𝒦)
    (hmem : ∀ α, spanRange (w.sys P h7) n a
      (fun o => existsEquivPerm (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α) ∈ 𝒦) :
    (boxSum Finset.univ fun k : Fin κ =>
      coneRev (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) (some b)) =
    boxSum Finset.univ fun α : matrixInProof_2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • spanRange (w.sys P h7) n a
      (fun o => existsEquivPerm (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α) := by
  have htermImpl : ∀ (k : Fin κ) (i : Fin (m + 1)),
      spanRange (w.sys P h7) n (((m : ℕ) - (i : ℕ)) • a) (fun o => aevalIdentity_6 (b : ZMod ((P : ℕ) ^ n))
        (fun l => E (k, l) o) i) =
      ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • spanRange (w.sys P h7) n a
        (fun o => existsEquivPerm (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i)) := by
    intro k i
    have hvImpl : (fun o => aevalIdentity_6 (b : ZMod ((P : ℕ) ^ n)) (fun l => E (k, l) o) i) =
        fun o => existsEquivPerm (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i) := by
      funext o; exact aevalIdentityIdentity_105 b (fun β => E β o) k i
    rw [hvImpl, subIdentity_247 i a]
    exact Cone.matrixMatrixMembershipMem (w.sys P h7) ha _ ((iffCardSubmoduleIndep.1 hEImpl).1 (k, i))
  calc (boxSum Finset.univ fun k : Fin κ =>
      coneRev (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) (some b))
      = boxSum Finset.univ fun k : Fin κ => boxSum Finset.univ fun i : Fin (m + 1) =>
          ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • spanRange (w.sys P h7) n a
            (fun o => existsEquivPerm (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i)) := by
        refine spanIdentity fun k _ => ?_
        simp only [coneRev, coneAevalIdentity, Cone.lNeCard]
        exact spanIdentity fun i _ => htermImpl k i
    _ = _ := by
        have hprodImpl := hK.spanIdentity_15 (σ := Fin κ) (τ := Fin (m + 1))
          (w := fun q : Fin κ × Fin (m + 1) => ((m : ℝ≥0) - ((q.2 : ℕ) : ℝ≥0)) • spanRange (w.sys P h7) n a
            (fun o => existsEquivPerm (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) q))
          (fun q => hK.smul _ _ (hmem q))
        exact hprodImpl.symm

theorem spanIdentity_134 {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (E : matrixInProof_2 κ m → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
    (squarefreeInProof_10 : ∀ α, IsUniformLocal (E α)) {𝒦 : Set (w.core P).W'.M.F} (hK : SmulBoxMatrixInfixlData 𝒦)
    (hmem : ∀ α : matrixInProof_2 κ m, spanRange (w.sys P h7) n a (E (α.1, Fin.rev α.2)) ∈ 𝒦) :
    (boxSum Finset.univ fun k : Fin κ =>
      coneRev (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) none) =
    boxSum Finset.univ fun α : matrixInProof_2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
      spanRange (w.sys P h7) n a (E (α.1, Fin.rev α.2)) := by
  classical
  set u : matrixInProof_2 κ m → (w.core P).W'.M.F := fun α => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
    spanRange (w.sys P h7) n a (E (α.1, Fin.rev α.2)) with starProjectionInProof
  have hu : ∀ α, u α ∈ 𝒦 := fun α => hK.smul _ _ (hmem α)
  have htermImpl : ∀ (k : Fin κ) (i : Fin (m + 1)),
      spanRange (w.sys P h7) n (((m : ℕ) - ((Fin.rev i : Fin (m + 1)) : ℕ)) • a) (fun o => E (k, i) o) =
        u (k, Fin.rev i) := by
    intro k i
    simp only [starProjectionInProof, Fin.rev_rev]
    rw [subIdentity_247 (Fin.rev i) a]
    exact Cone.matrixMatrixMembershipMem (w.sys P h7) ha _ (squarefreeInProof_10 (k, i))
  set e : Fin κ × Fin (m + 1) → matrixInProof_2 κ m := fun q => (q.1, Fin.rev q.2) with measurableEquivPiFinSuccAbove
  have he : ∀ x ∈ (Finset.univ : Finset (Fin κ × Fin (m + 1))), ∀ y ∈ (Finset.univ : Finset (Fin κ × Fin (m + 1))),
      e x = e y → x = y := by
    intro x _ y _ h
    simp only [measurableEquivPiFinSuccAbove, Prod.mk.injEq, Fin.rev_inj] at h
    exact Prod.ext h.1 h.2
  have himgImpl : (Finset.univ : Finset (Fin κ × Fin (m + 1))).image e = Finset.univ :=
    Finset.image_univ_of_surjective fun q => ⟨(q.1, Fin.rev q.2), by simp [measurableEquivPiFinSuccAbove]⟩
  calc (boxSum Finset.univ fun k : Fin κ =>
      coneRev (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) none)
      = boxSum Finset.univ fun k : Fin κ => boxSum Finset.univ fun i : Fin (m + 1) => u (k, Fin.rev i) := by
        refine spanIdentity fun k _ => ?_
        simp only [coneRev, coneRev_2, Cone.lNeCard, Function.comp]
        exact spanIdentity fun i _ => htermImpl k i
    _ = boxSum Finset.univ fun q : Fin κ × Fin (m + 1) => u (e q) :=
        (hK.spanIdentity_15 (σ := Fin κ) (τ := Fin (m + 1)) (w := fun q => u (e q)) fun q => hu _).symm
    _ = boxSum ((Finset.univ : Finset (Fin κ × Fin (m + 1))).image e) u :=
        spanIdentity_42 hK u hu e Finset.univ he
    _ = boxSum Finset.univ u := by rw [himgImpl]

end ArtinLSeries.RevInjImageUnivOfSurjectiveTheory
