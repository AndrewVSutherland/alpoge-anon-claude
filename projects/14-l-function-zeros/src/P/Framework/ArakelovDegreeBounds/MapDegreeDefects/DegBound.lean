module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.FromColsHS
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RelIdentity

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsCardSumTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀ : A.M.Sub ι} {S' : A.M.Sub ι'} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}

theorem comapSubmodule_10 (h₀ : A.IsStepGenerated S₀) (hU : A.IsStepGenerated U) : A.IsStepGenerated (S₀ ⊓ U.comap t) :=
  submoduleSystemInf h₀ (comapSubmoduleSub t hU)
theorem comapSubmoduleEqU (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    (S₀ ⊓ U.comap t).map t = U := by
  rw [comapSubmoduleIdentity_2, ht, top_inf_eq]
theorem matrixLeCard_2 (h₀ : A.IsStepGenerated S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.IsStepGenerated U)
    {q : ℚ} (hq : 0 < q)
    (hn : StepLogCondition_2 t q) : |d.supportGtLog S₀ t U - (d.rationalMapDegreeDefect S₀ t - d.rationalMapDegreeDefect (directSumSubspace S₀ U) (fromCols t (q • 1)) +
      FiniteMassSubmoduleSystem.rank U * Real.log q)| ≤ 3 * lamBinEntropy (2 * Fintype.card ι + 1) := by
  classical
  unfold ArakelovDegree.supportGtLog
  have hq₀ := hq.ne'
  have hq' : (0 : ℝ) < q := Rat.cast_pos.2 hq
  have hc : (-q⁻¹ : ℚ) ≠ 0 := by simp [hq₀]
  set K := directSumSubspace S₀ U ⊓ SubmoduleSystem.Sub.comap (fromCols t (q • (1 : Matrix Unit Unit ℚ))) ⊥
  have hComapSubmoduleIdentity := comapSubmodule_10 (t := t) h₀ hU
  have hV₁ : ((S₀ ⊓ U.comap t).map ((-q⁻¹) • t) : A.M.Sub Unit) = U := by
    rw [smulMemMapSmulEq hc.isUnit, comapSubmoduleEqU ht]
  have ker : ∀ x ∈ K.1, arithmeticAction A.M.W t (fun i => x (.inl i)) = -(q • fun k => x (.inr k)) :=
    fun x hx => eq_neg_of_add_eq_zero_left (by simpa [arithmeticActionIdentity_6, actIdentity] using hx.2)
  have hK₁ : (K.map (fromCols (0 : Matrix Unit ι ℚ) 1) : A.M.Sub Unit) = U := by
    refine le_antisymm ?_ fun u hu => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [arithmeticActionIdentity_6, arithmeticActionEqZero, arithmeticActionEqEval, zero_add]; exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -(q • u) ∈ (S₀.map t).1 := ht ▸ xMemSub _
      exact ⟨Sum.elim x u, ⟨⟨hx, hu⟩, subIff_3.2 (by simp [arithmeticActionIdentity_6, actIdentity, e])⟩,
        by simp [arithmeticActionIdentity_6]⟩
  have m₁ := cardBound_68 d hComapSubmoduleIdentity (submoduleSystemSub_6 (submoduleSystemDirectSumSubmodules h₀ hU) _) (t := (-q⁻¹) • t)
    (t' := fromCols (0 : Matrix Unit ι ℚ) 1) (g := fromCols 1 0)
    (fun k j => by rcases j with i | _; exacts [by simpa using matrixInProof_246 k i, by simp])
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [arithmeticActionIdentity_6, arithmeticActionEqEval, arithmeticActionEqZero, add_zero]
      exact ⟨hx.1.1, submoduleSystemIffArithmeticAction.2 (by rw [ker x hx]; exact U.1.neg_mem (U.1.smul_mem q hx.1.2))⟩)
    (fun x hx => subIff_3.2 (by
      simp only [arithmeticActionIdentity_8, arithmeticActionIdentity, arithmeticActionIdentity_6, arithmeticActionEqEval, arithmeticActionEqZero, add_zero, zero_add, actIdentity]
      rw [ker x hx]; simp [smul_smul, hq₀]))
    (hK₁.trans hV₁.symm)
  have m₂ := cardBound_68 d (submoduleSystemSub_6 (submoduleSystemDirectSumSubmodules h₀ hU) _) hComapSubmoduleIdentity (t := fromCols (0 : Matrix Unit ι ℚ) 1)
    (t' := (-q⁻¹) • t) (g := fromRows 1 ((-q⁻¹) • t))
    (fun j i => by
      rcases j with k | u
      · simpa using matrixInProof_246 k i
      · simpa [abs_mul, abs_of_pos hq', inv_mul_le_iff₀ hq'] using hn u i)
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [arithmeticActionEqElim, arithmeticActionEqEval, actIdentity]
      refine ⟨⟨hx.1, U.1.smul_mem _ hx.2⟩, submoduleSystemIffArithmeticAction.2 (subIff_3.2 ?_)⟩
      rw [arithmeticActionIdentity_6, actIdentity, arithmeticActionEqEval]
      change arithmeticAction A.M.W t x + q • ((-q⁻¹) • arithmeticAction A.M.W t x) = 0
      rw [smul_smul, mul_neg, mul_inv_cancel₀ hq₀, neg_one_smul, add_neg_cancel])
    (fun x _ => subIff_3.2 (by simp [Matrix.fromCols_mul_fromRows]))
    (hV₁.trans hK₁.symm)
  have smImpl := d.addIdentity_31 hComapSubmoduleIdentity t hc
  rw [comapSubmoduleEqU ht, Rat.cast_neg, Rat.cast_inv, abs_neg, abs_inv, abs_of_pos hq', Real.log_inv] at smImpl
  have := d.matrixEqSubmoduleSystem h₀ hU t (q • (1 : Matrix Unit Unit ℚ)) (ht ▸ le_top)
  have := valueNonneg_22 (2 * Fintype.card ι + 1)
  rw [Fintype.card_sum, Fintype.card_unit] at m₁ m₂
  ring_nf at m₁ m₂ ⊢
  rw [abs_le]
  constructor <;> linarith
theorem addBound_92 (h₀ : A.IsStepGenerated S₀) (hS' : A.IsStepGenerated S') {t' : Matrix Unit ι' ℚ}
    {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : StepLogCondition_2 g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀)
    (h₂ : S' ≤ SubmoduleSystem.Sub.comap (t' - q • (t * g)) ⊥) :
    d.rationalMapDegreeDefect S' t' ≤ d.supportGtLog S₀ t (S'.map t') + FiniteMassSubmoduleSystem.rank (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * lamBinEntropy (Fintype.card ι + Fintype.card ι') := by
  unfold ArakelovDegree.supportGtLog
  set V : A.M.Sub Unit := S'.map t'
  have hComapSubmoduleIdentity : A.IsStepGenerated (S₀ ⊓ V.comap t) := comapSubmodule_10 h₀ (subInProof_16 t' hS')
  have e : ∀ b ∈ S'.1, arithmeticAction A.M.W t' b = q • arithmeticAction A.M.W t (arithmeticAction A.M.W g b) := fun b hb => by
    have := subIff_3.1 (submoduleSystemIffArithmeticAction.1 (h₂ hb))
    rwa [arithmeticActionIdentity_8, actIdentity, arithmeticActionIdentity, sub_eq_zero] at this
  have h₁' : (S'.map g : A.M.Sub ι) ≤ S₀ ⊓ V.comap t := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨h₁ ⟨b, hb, rfl⟩, submoduleSystemIffArithmeticAction.2 (by
      simpa [e b hb, smul_smul, hq] using V.1.smul_mem q⁻¹ ⟨b, hb, rfl⟩)⟩
  have h₂' : S' ≤ SubmoduleSystem.Sub.comap (t' - (q • t) * g) ⊥ := by rwa [Matrix.smul_mul]
  have h₃ : V = (S₀ ⊓ V.comap t).map (q • t) := by
    rw [smulMemMapSmulEq hq.isUnit, comapSubmoduleIdentity_2]
    refine (inf_eq_right.2 ?_).symm
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨q • arithmeticAction A.M.W g b, S₀.1.smul_mem q (h₁ ⟨b, hb, rfl⟩), by rw [map_smul, e b hb]⟩
  have m := cardBound_68 d hComapSubmoduleIdentity hS' hg h₁' h₂' h₃
  rw [d.addIdentity_31 hComapSubmoduleIdentity t hq, ← smulMemMapSmulEq hq.isUnit, ← h₃] at m
  linarith [valueNonneg_22 (Fintype.card ι + Fintype.card ι')]

theorem matrixEqRel [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (directSumSubspace X X') =
      (A.pl ℓ).T.rel (A.realize ℓ (X ⊔ X')) (A.realize ℓ X ⊔ A.realize ℓ X') := by
  have hc : intMatrixCast ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) =
      fromCols (1 : Matrix ι ι ℚ) (1 : Matrix ι ι ℚ) := by
    ext i (j | j) <;> simp [intMatrixCast, Matrix.one_apply]
  unfold localImageDefectENNReal
  rw [hc, directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.matrixEqS, A.realize_directSum, directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS,
    SubmoduleSystem.Sub.matrixEqS]
private theorem addBound_470 {x₁ x₂ u w v X₁ X₂ Y₂ Y₃ : ℝ≥0∞} (h₁ : x₁ + x₂ = u + w)
    (h₂ : v + u = X₁ + X₂) (h₃ : X₂ ≤ Y₃) (h₄ : w ≤ Y₂) : x₁ + x₂ + v ≤ X₁ + Y₂ + Y₃ := by
  rw [h₁, add_right_comm, add_comm u, h₂, add_right_comm]
  exact add_le_add (add_le_add le_rfl h₄) h₃
theorem fromColsBound_3 [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ)
    {X X' : A.M.Sub ι}
    (h : rationalImage s (X ⊓ X') = rationalImage s X ⊓ rationalImage s X') :
    A.localImageDefectENNReal ℓ s X + A.localImageDefectENNReal ℓ s X' +
        A.localImageDefectENNReal ℓ (fromCols (1 : Matrix κ κ ℤ) 1) (directSumSubspace (rationalImage s X) (rationalImage s X')) ≤
      A.localImageDefectENNReal ℓ s (X ⊔ X') + A.localImageDefectENNReal ℓ s (X ⊓ X') +
        A.localImageDefectENNReal ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (directSumSubspace X X') := by
  rw [matrixEqRel, matrixEqRel]
  unfold localImageDefectENNReal
  have hA := A.map_realize_le ℓ s X
  have hB := A.map_realize_le ℓ s X'
  have htop : SubmoduleSystem.Sub.map (intMatrixCast ℚ s) (X ⊔ X') = rationalImage s X ⊔ rationalImage s X' := SubmoduleSystem.Sub.subDirectSumSubmodules _ _ _
  have e₂ := (A.pl ℓ).T.rel_add (monoIdentity s ((A.realize ℓ).monotone.le_map_sup X X'))
    (A.map_realize_le ℓ s (X ⊔ X'))
  have e₃ := (A.pl ℓ).T.relBound_5 s (A.realize ℓ (X ⊔ X')) (A.realize ℓ X ⊔ A.realize ℓ X')
  rw [htop] at e₂
  rw [SubmoduleSystem.Sub.subDirectSumSubmodules s (A.realize ℓ X)] at e₂ e₃
  rw [htop]
  refine addBound_470 ((A.pl ℓ).T.relIdentity_5 hA hB)
    (((A.pl ℓ).T.rel_add (sup_le_sup hA hB) ((A.realize ℓ).monotone.le_map_sup _ _)).symm.trans e₂)
    e₃ ?_
  rw [show SubmoduleSystem.Sub.map (intMatrixCast ℚ s) (X ⊓ X') = _ from h, comapMatrixEq]
  exact (A.pl ℓ).T.relBound _ (le_inf (monoIdentity s ((A.realize ℓ).monotone inf_le_left))
    (monoIdentity s ((A.realize ℓ).monotone inf_le_right)))
include d in
theorem primesBound_2 [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (hX : A.IsStepGenerated X)
    (hX' : A.IsStepGenerated X') (h : rationalImage s (X ⊓ X') = rationalImage s X ⊓ rationalImage s X') :
    A.globalImageDefect s X + A.globalImageDefect s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ (rationalImage s X) (rationalImage s X') ≤
      A.globalImageDefect s (X ⊔ X') + A.globalImageDefect s (X ⊓ X') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ X X' := by
  have n₁ := d.summable s X hX
  have n₂ := d.summable s X' hX'
  have n₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ)) _
    (submoduleSystemDirectSumSubmodules (subInProof_16 (intMatrixCast ℚ s) hX) (subInProof_16 (intMatrixCast ℚ s) hX'))
  have n₄ := d.summable s _ (submoduleSystemSup hX hX')
  have hSummableIdentity := d.summable s _ (submoduleSystemInf hX hX')
  have hValueNeZero_33 := d.summable (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) _ (submoduleSystemDirectSumSubmodules hX hX')
  simp only [matrixIdentity_86]
  unfold ArithmeticGaussianGeometry.globalImageDefect
  refine hasSum_le (fun ℓ => ?_)
    (((summableGtLog n₁).hasSum.add (summableGtLog n₂).hasSum).add (summableGtLog n₃).hasSum)
    (((summableGtLog n₄).hasSum.add (summableGtLog hSummableIdentity).hasSum).add (summableGtLog hValueNeZero_33).hasSum)
  have r := ENNReal.toReal_mono (by simp [matrixDistinct, n₄, hSummableIdentity, hValueNeZero_33]) (fromColsBound_3 ℓ s h)
  simp [ENNReal.toReal_add, matrixDistinct, n₁, n₂, n₃, n₄, hSummableIdentity, hValueNeZero_33] at r
  simp only [toRealIdentity]
  nlinarith [mul_le_mul_of_nonneg_left r (Real.log_natCast_nonneg ℓ)]
theorem isUnitNeEq (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : rationalImage (matrixInProof_195 t) X = X.map t := by
  have h : (denMatrix t : ℚ) ≠ 0 := by exact_mod_cast (valuePos_34 t).ne'
  rw [rationalImage, matrixEqDenMatrix, smulMemMapSmulEq h.isUnit]
theorem degIdentity_11 (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.supportGtLog S₀ t U + d.deg U = d.deg (S₀ ⊓ U.comap t) - d.deg (S₀ ⊓ SubmoduleSystem.Sub.comap t ⊥) +
      A.globalImageDefect (matrixInProof_195 t) (S₀ ⊓ U.comap t) - FiniteMassSubmoduleSystem.rank U * Real.log (denMatrix t) := by
  have h : (denMatrix t : ℚ) ≠ 0 := by exact_mod_cast (valuePos_34 t).ne'
  have hkerImpl : restrictedKernel (matrixInProof_195 t) (S₀ ⊓ U.comap t) = S₀ ⊓ SubmoduleSystem.Sub.comap t ⊥ := by
    rw [restrictedKernel, matrixEqDenMatrix, comapSubmoduleIdentity_6 h.isUnit, inf_assoc, ← comapSubmoduleIdentity_3,
      inf_eq_right.2 bot_le]
  unfold ArakelovDegree.supportGtLog ArakelovDegree.rationalMapDegreeDefect ArakelovDegree.integralMapDegreeDefect
  rw [hkerImpl, isUnitNeEq, comapSubmoduleEqU ht]
  ring
theorem degBoundInProof_3 (h₀ : A.IsStepGenerated S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤)
    (hU : A.IsStepGenerated U) (hU' : A.IsStepGenerated U') :
    (d.supportGtLog S₀ t U + d.deg U) + (d.supportGtLog S₀ t U' + d.deg U') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ U U' - 4 * Fintype.card ι ≤
      (d.supportGtLog S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.supportGtLog S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have hFibIdentity := comapSubmodule_10 (t := t) h₀ hU
  have hHmonoIdentity_3 := comapSubmodule_10 (t := t) h₀ hU'
  have hsup : S₀ ⊓ (U ⊔ U').comap t = (S₀ ⊓ U.comap t) ⊔ (S₀ ⊓ U'.comap t) := by
    refine le_antisymm (fun x hx => ?_)
      (_root_.sup_le (inf_le_inf_left _ (monotoneSetoid _ le_sup_left))
        (inf_le_inf_left _ (monotoneSetoid _ le_sup_right)))
    obtain ⟨u, hu, u', hu', e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨y, hy, eyImpl⟩ : u ∈ (S₀.map t).1 := ht ▸ xMemSub u
    refine Submodule.mem_sup.2 ⟨y, ⟨hy, ?_⟩, x - y, ⟨S₀.1.sub_mem hx.1 hy, ?_⟩, add_sub_cancel y x⟩
    · refine submoduleSystemIffArithmeticAction.2 ?_
      rw [eyImpl]; exact hu
    · refine submoduleSystemIffArithmeticAction.2 ?_
      rw [map_sub, eyImpl, ← e, add_sub_cancel_left]; exact hu'
  have hinf : S₀ ⊓ (U ⊓ U').comap t = (S₀ ⊓ U.comap t) ⊓ (S₀ ⊓ U'.comap t) := by
    rw [comapSubmoduleIdentity_3, inf_inf_distrib_left]
  have iX : ∀ V, rationalImage (matrixInProof_195 t) (S₀ ⊓ V.comap t) = V := fun V => by rw [isUnitNeEq, comapSubmoduleEqU ht]
  have tm := primesBound_2 d (matrixInProof_195 t) hFibIdentity hHmonoIdentity_3 (by rw [← hinf, iX, iX, iX])
  rw [iX, iX] at tm
  have sl := d.degBoundInProof hFibIdentity hHmonoIdentity_3
  have logLeNatAbs := congrArg (· * Real.log (denMatrix t)) (FiniteMassSubmoduleSystem.rank_sup_add_rank_inf U U')
  simp only [degIdentity_11 d ht, hsup, hinf]
  nlinarith
end FromColsCardSumTheory
end ArithmeticProofFramework
