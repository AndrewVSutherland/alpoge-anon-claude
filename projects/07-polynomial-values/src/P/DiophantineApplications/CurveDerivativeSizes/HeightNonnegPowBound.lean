module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition5
public import P.DiophantineApplications.CurveDerivativeSizes.ArithmeticVariants
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurves2

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

section Bounds

private lemma monotoneInProof_55 : Monotone corollariesCurves_2 := fun a b h => by
  unfold corollariesCurves_2
  exact Nat.pow_le_pow_left (by omega) 4

private lemma addBound_703 (x : ℕ) : x + 1 ≤ corollariesCurves_2 x := by
  unfold corollariesCurves_2
  calc x + 1 ≤ 4 * (x + 1) := by omega
    _ = (4 * (x + 1)) ^ 1 := (pow_one _).symm
    _ ≤ (4 * (x + 1)) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

private lemma powBoundInProof_761 (g : ℕ) :
    corollariesCurves_10 g (arithmeticVariants_2 g) ≤ corollariesCurves_2^[4] (g + 1) := by
  have h4 : corollariesCurves_2^[4] (g + 1) =
      corollariesCurves_2 (corollariesCurves_2 (corollariesCurves_2 (corollariesCurves_2 (g + 1)))) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  obtain ⟨R, hR⟩ : ∃ R, R = corollariesCurves_2 (corollariesCurves_2 (g + 1)) := ⟨_, rfl⟩
  rw [h4, ← hR]
  have hs1 : corollariesCurves_2 g ≤ corollariesCurves_2 (g + 1) := monotoneInProof_55 (by omega)
  have hSMemR : corollariesCurves_2 g ≤ R := by
    rw [hR]
    exact hs1.trans ((Nat.le_succ _).trans (addBound_703 _))
  have hrR : corollariesCurves_2 (corollariesCurves_2 g) ≤ R := by
    rw [hR]
    exact monotoneInProof_55 hs1
  have hMulBound_24 : g + 2 ≤ R := by
    rw [hR]
    exact (addBound_703 (g + 1)).trans ((Nat.le_succ _).trans (addBound_703 _))
  have hR1 : 1 ≤ R := by omega
  have hR3 : R ≤ R ^ 3 := by
    calc R = R ^ 1 := (pow_one R).symm
      _ ≤ R ^ 3 := Nat.pow_le_pow_right hR1 (by norm_num)
  have hc : arithmeticVariants_2 g ≤ R ^ 3 := by
    unfold arithmeticVariants_2
    calc corollariesCurves_2 (corollariesCurves_2 g) * corollariesCurves_2 g * (g + 2) ≤ R * R * R :=
          Nat.mul_le_mul (Nat.mul_le_mul hrR hSMemR) hMulBound_24
      _ = R ^ 3 := by ring
  unfold corollariesCurves_10
  have hx : g + arithmeticVariants_2 g + 1 ≤ 3 * R ^ 3 := by omega
  have hpowImpl : (R : ℕ) ^ 15 ≤ (R + 1) ^ 16 :=
    (Nat.pow_le_pow_left (Nat.le_succ R) 15).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  calc 100 * (g + arithmeticVariants_2 g + 1) ^ 5 ≤ 100 * (3 * R ^ 3) ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hx 5)
    _ = 24300 * R ^ 15 := by ring
    _ ≤ 4 ^ 20 * (R + 1) ^ 16 := Nat.mul_le_mul (by norm_num) hpowImpl
    _ = (4 * (4 * (R + 1)) ^ 4) ^ 4 := by ring
    _ ≤ (4 * ((4 * (R + 1)) ^ 4 + 1)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = corollariesCurves_2 (corollariesCurves_2 R) := by unfold corollariesCurves_2; ring

end Bounds

section PairFilterLogUpdateCommData
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma inlCondition {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : InlCondition F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : InlCondition F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBd, coeffInProof_56, coeffInProof_57, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBd.trans hg,
    fun i j => (coeffInProof_56 i j).trans hH, fun j => (coeffInProof_57 j).trans hH, he⟩

private lemma heightNonneg_4 (P : F[X][X]) : 0 ≤ height P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)

end PairFilterLogUpdateCommData

theorem heightNonnegPowBound : CorollariesCurvesCondition_11 := by
  intro hinv F K _ _ _ _ P t y f D g H hP hD hdegImpl hH hf m
  have hH0 : 0 ≤ H := (heightNonneg_4 P).trans hH
  have hitImpl := inlConditionLog hD hH0 hf (inlCondition_18 hinv hP hD hdegImpl hH) m
  have hle := powBoundInProof_761 g
  refine inlCondition hitImpl (Nat.mul_le_mul_right _ hle) ?_
  have differentiableOnEqExp : 0 ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
  have hle' : (corollariesCurves_10 g (arithmeticVariants_2 g) : ℝ) ≤ (corollariesCurves_2^[4] (g + 1) : ℕ) := by
    exact_mod_cast hle
  gcongr

end Corollaries.Curves
