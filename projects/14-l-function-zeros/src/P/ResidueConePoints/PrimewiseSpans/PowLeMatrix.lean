module

public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueConePoints.ProfileSpans.OfBlowupDataOfSeq
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.ResidueConePoints.PrimewiseSpans.InlIdentity
public import P.ResidueConePoints.ProfileLinks.InsertUnionFoldr
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.ResidueConePoints.PrimewiseSpans.ConeRevEqZero
public import P.ResidueConePoints.PrimewiseSpans.ConeIdentity
public import P.ResidueConePoints.PrimewiseSpans.SubmoduleZMod2
public import P.ResidueConePoints.PrimewiseSpans.EvalAddMonoidHomZMod
public import P.ResidueConePoints.PrimewiseSpans.AevalIdentityEqCore

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.NodupConsNodupToListTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

open Classical in
theorem powLeMatrix_29 (S : PrimePowerFiltrationSystem D) (hW : ZeroFreeHalfPlane.IooCondition) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : MixedSampleSpace → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, ZeroFreeHalfPlane.MeasurableCondition n (b β)) (hc : ∀ β, ZeroFreeHalfPlane.MeasurableCondition n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ windowRange p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K onePoint_31 : 𝔅 → FinSignTypeAttributeData r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (depInProof_136 : ∀ β i j μ, onePoint_31 β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * matrixZMod r i).toNNReal * b β j μ)
    (ν : OnePoint (ZMod p) → ℤ) (onePoint_30 : ν (OnePoint.some 1) = 1) (onePoint_34 : ν (OnePoint.some 2) = 2)
    (onePoint_35 : ν (OnePoint.some 3) = 3) (s : ℤ) (β : 𝔅) :
    radius (coneAevalIdentity S n ((3 * a) • onePoint_31 β) (fun ω => Z ω β) s) ^ 2 ≤ conePairing (fibZMod p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
            (fun v => boxSum Finset.univ fun β => coneAevalIdentity S n (a • K β) (fun ω => Z ω β) (ν v)) (OnePoint.some (s : ZMod p))) (coneAevalIdentity S n ((3 * a) • onePoint_31 β) (fun ω => Z ω β) s) := by
  classical
  have hzeroZMOD : K = fun β => artinLSeries_2 r (b β) (c β) :=
    funext fun β => funext fun i => funext fun j => funext fun μ => hK β i j μ
  have hOnePoint_9 : onePoint_31 = fun β => matrixZModToNNReal r a (b β) (c β) :=
    funext fun β => funext fun i => funext fun j => funext fun μ => depInProof_136 β i j μ
  subst hzeroZMOD hOnePoint_9
  obtain ⟨N, hN⟩ : ∃ N : Finset (OnePoint (ZMod p)), N = {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} :=
    ⟨_, rfl⟩
  rw [← hN]
  have hOneLeMul_2 : ∀ β', MeasurableConditionCondition n (a • artinLSeries_2 r (b β') (c β')) := fun β' =>
    ArtinLSeries.GaloisConjugateShifts.UnivProductUnivToNNRealLeToNNRealTheory.measurableInProof_8 a (hb β') (hc β')
  have hσ : MeasurableConditionCondition n ((3 * a) • matrixZModToNNReal r a (b β) (c β)) :=
    ArtinLSeries.GaloisConjugateShifts.UnivProductUnivToNNRealLeToNNRealTheory.matrixZModToNNReal_2 ha (hb β) (hc β) (hb01 β) fun j μ h => (hbs β j μ h).2
  have hyyInProof : CastSuccSuccCondition p ((3 * a) • matrixZModToNNReal r a (b β) (c β)) :=
    ToNNRealLeToNNRealConeTheory.haSubNonneg r ha (hb β) (hb01 β) (fun j μ h => (hbs β j μ h).2) (hcb β)
  have hIhn : IsUniformLocal fun ω => Z ω β := ToNNRealLeToNNRealConeTheory.evalAddMonoidHomZMod hZImpl β
  have hlift : ∀ v : OnePoint (ZMod p), ∃ w : SpecAlgebraicClosureCarrier, w.idealInclusion p = v := by
    intro v
    induction v using OnePoint.rec with
    | infty => exact ⟨none, rfl⟩
    | coe k => exact ⟨some ((k.val : ℕ) : ℤ), by simp only [SpecAlgebraicClosureCarrier.idealInclusion, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  choose lift hlift using hlift
  obtain ⟨ℓ, contDiffAtInProof_19⟩ : ∃ ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier, ℓ = fun v => if v ∈ N then some (ν v) else lift v :=
    ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y : OnePoint (ZMod p) → FinSignTypeAttributeData r,
      y = fun v => if v ∈ N then a • artinLSeries_2 r (b β) (c β) else 0 := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : OnePoint (ZMod p) → W.M.F, u = fun v => if v ∈ N then
      boxSum (Finset.univ.erase β) (fun β' => coneAevalIdentity S n (a • artinLSeries_2 r (b β') (c β')) (fun ω => Z ω β') (ν v))
      else boxSum Finset.univ (fun β' => coneAevalIdentity S n (a • artinLSeries_2 r (b β') (c β')) (fun ω => Z ω β') (ν v)) :=
    ⟨_, rfl⟩
  have hℓ : ∀ v, (ℓ v).idealInclusion p = v := by
    intro v
    rw [contDiffAtInProof_19]
    dsimp only
    split_ifs with hvImpl
    · rw [hN] at hvImpl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvImpl
      rcases hvImpl with rfl | rfl | rfl
      · rw [onePoint_30]; simp [SpecAlgebraicClosureCarrier.idealInclusion]
      · rw [onePoint_34]; simp [SpecAlgebraicClosureCarrier.idealInclusion]
      · rw [onePoint_35]; simp [SpecAlgebraicClosureCarrier.idealInclusion]
    · exact hlift v
  have hy : ∀ v, MeasurableConditionCondition n (y v) := by
    intro v
    rw [hydef]
    dsimp only
    split_ifs
    · exact hOneLeMul_2 β
    · exact ToNNRealLeToNNRealConeTheory.measurableConstLeRfl n r
  have nonnegativeGt : ∀ v, UnivFilterCondition_2 p (y v) := by
    intro v
    rw [hydef]
    dsimp only
    split_ifs
    · exact ToNNRealLeToNNRealConeTheory.smulApplySmulEqMul_6 r a (b β) (c β)
    · exact ToNNRealLeToNNRealConeTheory.leRfl_24 r
  have hMatrixBound : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ windowRange p, (∃ i' l', ((3 * a) • matrixZModToNNReal r a (b β) (c β)) i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal := by
    intro v i l μ _ _
    rw [hydef]
    dsimp only
    split_ifs
    · exact ToNNRealLeToNNRealConeTheory.castSuccLeSucc r a (hb01 β) (fun j μ h => (hbs β j μ h).2.1) i l μ
    · simp
  have hu : ∀ v, SubmoduleMatrixSubmoduleSize (u v) := by
    intro v
    rw [hudef]
    dsimp only
    split_ifs
    · exact ToNNRealLeToNNRealConeTheory.spanGt_8 S hZImpl _ hOneLeMul_2 _ _
    · exact ToNNRealLeToNNRealConeTheory.spanGt_8 S hZImpl _ hOneLeMul_2 _ _
  have key := ArtinLSeries.ProjectiveLineCones.coneLeMatrix_2 S hW hn hIhn hσ hyyInProof N y (fun _ => (0 : FinSignTypeAttributeData r)) hy
    (fun _ => ToNNRealLeToNNRealConeTheory.measurableConstLeRfl n r) (fun _ => ToNNRealLeToNNRealConeTheory.leRfl_24 r) hMatrixBound ℓ lift hℓ hlift
    (fun v _ => nonnegativeGt v) u hu (some s)
  have hfunImpl : (fun v => coneRev S n (y v) (fun ω => Z ω β) (ℓ v) ⊞₂
      coneRev S n ((fun _ => (0 : FinSignTypeAttributeData r)) v) (fun ω => Z ω β) (lift v) ⊞₂ u v) =
      fun v => boxSum Finset.univ fun β' => coneAevalIdentity S n (a • artinLSeries_2 r (b β') (c β')) (fun ω => Z ω β') (ν v) := by
    funext v
    rw [hydef, contDiffAtInProof_19, hudef]
    dsimp only
    rw [ToNNRealLeToNNRealConeTheory.coneRevEqZero_2 S _ hIhn, boxEqTop]
    split_ifs with hvImpl
    · exact (ToNNRealLeToNNRealConeTheory.spanIdentity_132 S hZImpl _ hOneLeMul_2 β (ν v)).symm
    · rw [ToNNRealLeToNNRealConeTheory.coneRevEqZero_2 S _ hIhn, xIdentity]
  have hNeInProof : ∀ x z : ℕ, x < p → z < p → x ≠ z → ((x : ℕ) : ZMod p) ≠ (z : ZMod p) := by
    intro x z hx hz hxz h
    rw [ZMod.natCast_eq_natCast_iff'] at h
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hz] at h
    exact hxz h
  have h3 : N.card = 3 := by
    rw [hN]
    refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · intro h
      have := hNeInProof 1 2 (by omega) (by omega) (by omega)
      simp only [Nat.cast_one, Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
    · intro h
      have := hNeInProof 1 3 (by omega) (by omega) (by omega)
      simp only [Nat.cast_one, Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
    · intro h
      have := hNeInProof 2 3 (by omega) (by omega) (by omega)
      simp only [Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
  have hsum : ∑ v ∈ N, (coneInProof_3 p n (y v) ((3 * a) • matrixZModToNNReal r a (b β) (c β)) +
      coneRev_3 p n (0 : FinSignTypeAttributeData r) ((3 * a) • matrixZModToNNReal r a (b β) (c β))) =
      3 * coneInProof_3 p n (a • artinLSeries_2 r (b β) (c β)) ((3 * a) • matrixZModToNNReal r a (b β) (c β)) := by
    have hcg : ∀ v ∈ N, coneInProof_3 p n (y v) ((3 * a) • matrixZModToNNReal r a (b β) (c β)) +
        coneRev_3 p n (0 : FinSignTypeAttributeData r) ((3 * a) • matrixZModToNNReal r a (b β) (c β)) =
        coneInProof_3 p n (a • artinLSeries_2 r (b β) (c β)) ((3 * a) • matrixZModToNNReal r a (b β) (c β)) := by
      intro v hvImpl
      rw [hydef]
      dsimp only
      rw [if_pos hvImpl, ToNNRealLeToNNRealConeTheory.coneRevEqZero, add_zero]
    rw [Finset.sum_congr rfl hcg, Finset.sum_const, h3, nsmul_eq_mul]
    norm_num
  have hL : radius (coneAevalIdentity S n ((3 * a) • matrixZModToNNReal r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 =
      ∑ v ∈ N, (coneInProof_3 p n (y v) ((3 * a) • matrixZModToNNReal r a (b β) (c β)) +
        coneRev_3 p n (0 : FinSignTypeAttributeData r) ((3 * a) • matrixZModToNNReal r a (b β) (c β))) -
        matrixZModRange p n ((3 * a) • matrixZModToNNReal r a (b β) (c β)) := by
    rw [hsum, ToNNRealLeToNNRealConeTheory.coneIdentity_60 ha (hb β) (hc β) (hb01 β) (hbs β)]
    rw [← ArtinLSeries.ProjectiveLineCones.matrixIdentity_32 S hσ hσ hIhn (some s)]
    show _ = conePairing (coneAevalIdentity S n _ (fun ω => Z ω β) s) (coneAevalIdentity S n _ (fun ω => Z ω β) s)
    unfold conePairing
    rw [dist_self]
    ring
  calc _ = _ := hL
    _ ≤ _ := key
    _ = _ := by rw [hfunImpl]; rfl

end ArtinLSeries.GaloisConjugateShifts.NodupConsNodupToListTheory

