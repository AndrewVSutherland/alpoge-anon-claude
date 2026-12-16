module
public import P.GaloisPrimeEstimates.ParameterInequalities.LogBound
public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

theorem valueEqZero_162 {L : Type} [CompleteRankLattice L] : (0 : L2Filtration L).firstMoment = 0 := by
  have h := L2Filtration.addIdentity (0 : L2Filtration L) 0
  rw [ArithmeticProofFramework.RadialMetricAction.boxEqTop] at h
  linarith

variable (w : PairMemDomUpperData)

theorem PairMemDomUpperData.resEqZero (P : Nat.Primes) : w.A.reduceFiltration P 0 = 0 := by
  have h := ArithmeticGaussianGeometry.resIdentity P (0 : ℝ≥0) (0 : w.A.M.F)
  rw [ArithmeticProofFramework.RadialMetricAction.valueEqZero_3, ArithmeticProofFramework.RadialMetricAction.valueEqZero_3] at h
  exact h

theorem PairMemDomUpperData.valueNonnegFin {x : w.A.M.F} {R B e : ℝ} (h : w.IsHomogeneousSubalgebraCondition x R B e) {c : ℝ≥0} (hc : c ≤ 1)
    (hR : 0 ≤ R) : w.IsHomogeneousSubalgebraCondition (c • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  have hB : 0 ≤ B := (ArakelovDegree.valueNonneg_4 w.d hy.fin).trans hy.ht
  have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine ⟨c • y, (hy.smul w.bGt c).mono (mul_le_of_le_one_left hR hc') (mul_le_of_le_one_left hB hc'), ?_⟩
  rw [ArithmeticProofFramework.RadialMetricAction.distIdentity]
  exact (mul_le_of_le_one_left dist_nonneg hc').trans hd

theorem PairMemDomUpperData.foldrLeAdd {ι : Type} (ω : TotalDegreeRegularCondition) (z u : ι → w.A.M.F) {N : ℕ} {δ R₁ S B₀ e₀ H K m : ℝ}
    (hδ : 0 < δ) (hSBound_5 : δ ≤ S) (hR₁ : 0 ≤ R₁) (hS : N * R₁ ≤ S) (hK : 0 < K)
    (hm : m = 2000 * S * Real.log (2 * S / δ)) (hH : N * (B₀ + m) ≤ H) (l : List ι) (hl : l.length ≤ N)
    (hz : ∀ i ∈ l, w.A.IsFiniteStepGenerated (z i) ∧ StepLogCondition (z i) δ R₁ ∧ w.d.D (z i) ≤ B₀ ∧ |(z i).firstMoment| ≤ 2 * δ ∧
      dist (z i) (u i) ≤ e₀ + 2 * δ) :
    w.A.IsFiniteStepGenerated ((l.map z).foldr (· ⊞₂ ·) 0) ∧ StepLogCondition ((l.map z).foldr (· ⊞₂ ·) 0) δ (l.length * R₁) ∧
      w.d.D ((l.map z).foldr (· ⊞₂ ·) 0) ≤ l.length * (B₀ + m) ∧
      |((l.map z).foldr (· ⊞₂ ·) 0).firstMoment| ≤ l.length * (2 * δ) ∧
      dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * (e₀ + 2 * δ) ∧
      ω.EvalGtNcardCondition (l.length * (H / (K * ω.Λ))) fun P =>
        dist (w.A.reduceFiltration P ((l.map z).foldr (· ⊞₂ ·) 0)) ((l.map fun i => w.A.reduceFiltration P (z i)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul]
    refine ⟨ArithmeticGaussianGeometry.IsFiniteStepGenerated.aevalIff, unfoldKey hδ, le_of_eq (ArakelovDegree.depEqOne w.d), by simp [valueEqZero_162],
      (dist_self _).le, ω.arithmeticInProof_4 fun P _ => by simp [w.resEqZero]⟩
  | cons i l ih =>
    have hl' : l.length ≤ N := by simp only [List.length_cons] at hl; omega
    obtain ⟨subringInProof_8, idealMvPolynomial, SizedSubringUnivDescPochhammerClass, hSubringMemConsSelf, totalDegreeEqElim⟩ := hz i List.mem_cons_self
    obtain ⟨submoduleZMod_11, divisorsImageInr, IdealBindTheory, hSubmoduleZModDetLaw_2, detLaw, hSubmoduleZModDetLaw⟩ := ih hl' fun j hj => hz j (List.mem_cons_of_mem _ hj)
    have hk : (l.length : ℝ) + 1 ≤ N := by
      have : l.length + 1 ≤ N := by simpa only [List.length_cons] using hl
      exact_mod_cast this
    have hlen : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have hFoldr : R₁ ≤ S := by nlinarith
    have hkS : (l.length : ℝ) * R₁ ≤ S := by nlinarith
    have hS0 : 0 ≤ S := hδ.le.trans hSBound_5
    have hB₀ : 0 ≤ B₀ := (ArakelovDegree.valueNonneg_4 w.d subringInProof_8).trans SizedSubringUnivDescPochhammerClass
    have hm0 : 0 ≤ m := by
      rw [hm]
      refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
      rw [le_div_iff₀ hδ]
      linarith
    obtain ⟨hD, hcol, hred⟩ :=
      w.logBound_41 hδ hSBound_5 subringInProof_8 submoduleZMod_11 (unfoldTopUnique idealMvPolynomial hFoldr) (unfoldTopUnique divisorsImageInr hkS)
    simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
    refine ⟨subringInProof_8.box submoduleZMod_11, ?_, ?_, ?_, ?_, ?_⟩
    · have e1 : ((l.length : ℝ) + 1) * R₁ = R₁ + l.length * R₁ := by ring
      rw [e1]
      exact StepLogCondition.box hδ idealMvPolynomial divisorsImageInr
    · have e1 : ((l.length : ℝ) + 1) * (B₀ + m) = l.length * (B₀ + m) + (B₀ + m) := by ring
      rw [e1]
      linarith
    · rw [L2Filtration.addIdentity]
      have e1 : ((l.length : ℝ) + 1) * (2 * δ) = 2 * δ + l.length * (2 * δ) := by ring
      rw [e1]
      exact (abs_add_le _ _).trans (add_le_add hSubringMemConsSelf hSubmoduleZModDetLaw_2)
    · have e1 : ((l.length : ℝ) + 1) * (e₀ + 2 * δ) = (e₀ + 2 * δ) + l.length * (e₀ + 2 * δ) := by ring
      rw [e1]
      exact (ArithmeticProofFramework.RadialMetricAction.distBound _ _ _ _).trans (add_le_add totalDegreeEqElim detLaw)
    · have hB : ∑ P ∈ ω.S, w.A.scalarColumnImage P (z i) ((l.map z).foldr (· ⊞₂ ·) 0) * Real.log P ≤ H := by
        refine (hcol ω.S).trans ?_
        have h1 : ((l.length : ℝ) + 1) * (B₀ + m) ≤ N * (B₀ + m) :=
          mul_le_mul_of_nonneg_right hk (add_nonneg hB₀ hm0)
        have e1 : ((l.length : ℝ) + 1) * (B₀ + m) = l.length * (B₀ + m) + (B₀ + m) := by ring
        rw [← hm]
        linarith
      have hM := ω.mulGt (fun P => w.A.scalarColumnImage P (z i) ((l.map z).foldr (· ⊞₂ ·) 0))
        (fun P => ArithmeticGaussianGeometry.scalarColumnImageNonneg P _ _) hK hB
      refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω hSubmoduleZModDetLaw hM) (le_of_eq (by ring)) fun P _ hP => ?_
      obtain ⟨h1, h2⟩ := hP
      have hsq : dist (w.A.reduceFiltration P (z i ⊞₂ (l.map z).foldr (· ⊞₂ ·) 0))
          (w.A.reduceFiltration P (z i) ⊞₂ w.A.reduceFiltration P ((l.map z).foldr (· ⊞₂ ·) 0)) ≤ √(8 * S * K) := by
        rw [← abs_of_nonneg dist_nonneg]
        refine Real.abs_le_sqrt ((hred P).trans ?_)
        have : 0 ≤ 8 * S := by linarith
        exact mul_le_mul_of_nonneg_left h2.le this
      have hsh : dist (w.A.reduceFiltration P (z i) ⊞₂ w.A.reduceFiltration P ((l.map z).foldr (· ⊞₂ ·) 0))
          (w.A.reduceFiltration P (z i) ⊞₂ (l.map fun j => w.A.reduceFiltration P (z j)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
        refine (ArithmeticProofFramework.RadialMetricAction.distBound _ _ _ _).trans ?_
        rw [dist_self, zero_add]
        exact h1
      calc _ ≤ _ := dist_triangle _ (w.A.reduceFiltration P (z i) ⊞₂ w.A.reduceFiltration P ((l.map z).foldr (· ⊞₂ ·) 0)) _
        _ ≤ √(8 * S * K) + l.length * √(8 * S * K) := add_le_add hsq hsh
        _ = ((l.length : ℝ) + 1) * √(8 * S * K) := by ring

end ZeroFreeHalfPlane
