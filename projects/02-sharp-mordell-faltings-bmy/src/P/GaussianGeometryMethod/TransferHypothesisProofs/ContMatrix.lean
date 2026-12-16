import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticAllDegreesFormCondition
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.DoubleFactorialLePow
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.TypCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.E.RuleSystemTransfer (SubmoduleLiftCondition)

theorem valueEqZero_158 {L : Type} [CompleteRankLattice L] {y : L2Filtration L} (h : PrimePowerModules.SubMatrixLowRelEqCases y) : y.firstMoment = 0 := by
  rw [L2Filtration.firstMoment, h]
  exact integral_id_gaussianReal

theorem maxLePow_4 {A : ℝ} (hA : 0 < A) (t : ℝ) : max (|t| - A) 0 ^ 2 ≤ t ^ 4 / A ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have e : t ^ 4 = |t| ^ 2 * |t| ^ 2 := by rw [sq_abs]; ring
  rcases le_total (|t| - A) 0 with h | h
  · rw [max_eq_right h]
    have : (0 : ℝ) ≤ t ^ 4 := by positivity
    nlinarith
  · rw [max_eq_left h, e]
    have h₁ : (|t| - A) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ h (by linarith) 2
    have h₂ : A ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hA.le (by linarith) 2
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

theorem distBound_41 {L : Type} [CompleteRankLattice L] {y : L2Filtration L} (h : PrimePowerModules.SubMatrixLowRelEqCases y) {A : ℝ≥0} (hA : 0 < A) :
    dist (y.truncate A) y ≤ 2 * radius y ^ 2 / A := by
  have hA' : (0 : ℝ) < A := hA
  have sq := L2Filtration.distEqMax A y
  rw [show y.rankMeasure = _ from h, PrimePowerModules.valuationInProof.gaussianRealIdentity_2 (radius y),
    integral_map (by fun_prop) (by fun_prop)] at sq
  have bound : ∫ z, max (|radius y * z| - A) 0 ^ 2 ∂gaussianReal 0 1 ≤ ∫ z, radius y ^ 4 / A ^ 2 * z ^ 4 ∂gaussianReal 0 1 :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => by positivity)
      ((integrableGtGaussianReal_2 4).const_mul _) (Filter.Eventually.of_forall fun z => by
        have := maxLePow_4 hA' (radius y * z)
        calc _ ≤ _ := this
          _ = _ := by ring)
  have four : ∫ z, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    have := gaussianRealEqDoubleFactorial 2
    norm_num [Nat.doubleFactorial] at this
    exact this
  rw [integral_const_mul, four] at bound
  rw [dist_comm]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [sq]
  calc _ ≤ radius y ^ 4 / A ^ 2 * 3 := bound
    _ ≤ 4 * radius y ^ 4 / A ^ 2 := by
      have : 0 ≤ radius y ^ 4 := by positivity
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (2 * radius y ^ 2 / A) ^ 2 := by ring


theorem linearIndependentUpdate {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] {v : ι → V} (hvImpl : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at hvImpl ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k, u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k = i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := hvImpl _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := hvImpl _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk

theorem updateRowInProof {p : ℕ} [Fact p.Prime] {𝒜 σ : Type} [Fintype σ] [DecidableEq σ]
    {M : Matrix σ 𝒜 (WittVectorSubfieldCarrier p)} (h : OrthonormalCondition M) {α γ : σ} (hNeInProof : α ≠ γ) (χ : WittVectorSubfieldCarrier p) :
    OrthonormalCondition (M.updateRow α (M α + χ • M γ)) := by
  unfold OrthonormalCondition at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact linearIndependentUpdate h hNeInProof _

theorem topEqBot {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ} (hs : SubmoduleLiftCondition top bot)
    (c : B → R) (w : σ → 𝒜 → R) (b : B) : matrixInProof_31 top bot c w (bot b) = w (bot b) := by
  funext l
  simp [matrixInProof_31, hs.2]

theorem topEqUpdate {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] [DecidableEq B]
    {top bot : B → σ} (hs : SubmoduleLiftCondition top bot) (c : B → R) (w : σ → 𝒜 → R) {b : B} {s : Finset B} (hb : b ∉ s) :
    matrixInProof_31 top bot (fun β => if β ∈ insert b s then c β else 0) w =
      Function.update (matrixInProof_31 top bot (fun β => if β ∈ s then c β else 0) w) (top b)
        (matrixInProof_31 top bot (fun β => if β ∈ s then c β else 0) w (top b) + c b • w (bot b)) := by
  funext α l
  by_cases hα : α = top b
  · subst hα
    simp [matrixInProof_31, hs.1.eq_iff, hb]
  · rw [Function.update_of_ne hα]
    simp only [matrixInProof_31]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have : β ≠ b := fun e => hα (e ▸ hβ.symm)
      simp [hβ, this]
    · simp [hβ]

section EqSelfIffTrueSqrtEqZeroTheory
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem unfoldSumCommEq (S : SubReadSurjReadData A n) (a b : σ × Fin n → ℝ) : singleIdentityLeD S a b = singleIdentityLeD S b a := by
  unfold singleIdentityLeD
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have : cardEqT σ n S.κ y x = cardEqT σ n S.κ x y := by
    unfold cardEqT
    by_cases h : y.1 = x.1
    · simp [h, min_comm]
    · simp [h, Ne.symm h]
  rw [this]
  ring

theorem subEqAdd (S : SubReadSurjReadData A n) (a b : σ × Fin n → ℝ) :
    singleIdentityLeD S (fun x => a x - b x) (fun x => a x - b x) = singleIdentityLeD S a a + singleIdentityLeD S b b - 2 * singleIdentityLeD S a b := by
  have h : singleIdentityLeD S (fun x => a x - b x) (fun x => a x - b x) = singleIdentityLeD S a a - singleIdentityLeD S a b - singleIdentityLeD S b a + singleIdentityLeD S b b := by
    simp only [singleIdentityLeD, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, unfoldSumCommEq S b a]
  ring

end EqSelfIffTrueSqrtEqZeroTheory

theorem _root_.Arithmetic.AllDegreesForm.GaussianGeometryMethod.contMatrix : HeightTransferCondition_8 := by
  intro A n S P 𝒜 σ _ _ _ _ w E hP hw hU
  have C := (S.cont P hP).matrixNeZero
  have hip : ∀ a b, conePairing (S.mvPolynomialEqAeval w a P E) (S.mvPolynomialEqAeval w b P E) = singleIdentityLeD S (fun x => (a x : ℝ)) fun x => (b x : ℝ) :=
    fun a b => C.gram E _ a b hU hw
  have hn : ∀ a, radius (S.mvPolynomialEqAeval w a P E) = valuationLtOne S a 0 := by
    intro a
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x
      simp
    rw [valuationLtOne, h0, ← hip, matrixEqPow, Real.sqrt_sq (valueNonneg _)]
  have hnormal : ∀ a, PrimePowerModules.SubMatrixLowRelEqCases (S.mvPolynomialEqAeval w a P E) := fun a => C.normal E _ a hU hw
  refine ⟨fun a b => ⟨?_, hn a, valueEqZero_158 (hnormal a), hip a b⟩, ?_, ?_, ?_, ?_⟩
  · rw [valuationLtOne, subEqAdd, ← hip, ← hip, ← hip, matrixEqPow, matrixEqPow, ← integrableOnEqIoi, Real.sqrt_sq dist_nonneg]
  · intro a h hh
    rw [SubReadSurjReadData.mvPolynomialEqAeval, C.zMod_5 E _ a h hU hw]
    congr 1
    funext α
    exact hh α
  · intro τ _ f a b hf hab hzeroImpl
    refine ⟨hw.comp f hf, ?_⟩
    have e := C.sub E _ ⟨f, hf⟩ a hU hw hzeroImpl
    rw [SubReadSurjReadData.mvPolynomialEqAeval, SubReadSurjReadData.mvPolynomialEqAeval, e]
    congr 1
    funext q
    exact hab q.1 q.2
  · intro B _ top bot c hs
    classical
    have key : ∀ s : Finset B, MatrixCondition_2 P (matrixInProof_31 top bot (fun β => if β ∈ s then c β else 0) w) ∧
        ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, subMembership (fun j => a (top β, j)) l ≤ subMembership (fun j => a (bot β, j)) l) →
          S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun β => if β ∈ s then c β else 0) w) a P E = S.mvPolynomialEqAeval w a P E := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have e : matrixInProof_31 top bot (fun β => if β ∈ (∅ : Finset B) then c β else 0) w = w := by
          funext α l
          simp [matrixInProof_31]
        rw [e]
        exact ⟨hw, fun _ _ => rfl⟩
      | insert b s hb ih =>
        obtain ⟨frame, pts⟩ := ih
        set w₀ := matrixInProof_31 top bot (fun β => if β ∈ s then c β else 0) w with hw₀
        have hNeInProof : top b ≠ bot b := hs.2 b b
        have mat : (Matrix.of fun α l => P.2 (matrixInProof_31 top bot (fun β => if β ∈ insert b s then c β else 0) w α l)) =
            (Matrix.of fun α l => P.2 (w₀ α l)).updateRow (top b)
              ((Matrix.of fun α l => P.2 (w₀ α l)) (top b) +
                (((P.1 : ℕ) : WittVectorSubfieldCarrier P.1) ^ 0 * P.2 (c b)) • (Matrix.of fun α l => P.2 (w₀ α l)) (bot b)) := by
          rw [topEqUpdate hs c w hb]
          ext α l
          by_cases hα : α = top b
          · subst hα
            simp [Matrix.updateRow_apply, hw₀, topEqBot hs]
          · simp [Matrix.updateRow_apply, hα, hw₀]
        refine ⟨?_, fun a cond => ?_⟩
        · unfold MatrixCondition_2
          rw [mat]
          exact updateRowInProof frame hNeInProof _
        · rw [← pts a cond, SubReadSurjReadData.mvPolynomialEqAeval, SubReadSurjReadData.mvPolynomialEqAeval, mat]
          rcases cond b with h0 | hl
          · simp [h0]
          · exact C.mvPolynomialDvdAeval E _ a (top b) (bot b) 0 _ hNeInProof hU frame fun m => by simpa using hl m
    have e : matrixInProof_31 top bot (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) w = matrixInProof_31 top bot c w := by
      simp
    rw [← e]
    exact key Finset.univ
  · intro a x hx
    rw [← hn a]
    exact distBound_41 (hnormal a) hx

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.TypCondition_2
