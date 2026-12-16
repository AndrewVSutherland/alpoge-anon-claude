module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.MaximalIdealMembership
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.PowIdentity

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace submoduleInProof_28
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

theorem hasseDerivIdentity_2 (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) (X * f) = X * hasseDeriv (j + 1) f + hasseDeriv j f := by
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_succ, Finset.sum_eq_single (0, j)]
  · simp
  · rintro ⟨a, b⟩ h hNeInProof
    have ha : a ≠ 0 := by rintro rfl; simp_all [Finset.HasAntidiagonal.mem_antidiagonal]
    rw [hasseDeriv_X (k := a + 1) (by omega), zero_mul]
  · simp

theorem hasseDerivIdentity (α β : K) (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) ((C α * X + C β) * f) =
    (C α * X + C β) * hasseDeriv (j + 1) f + C α * hasseDeriv j f := by
  rw [add_mul, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_add, map_smul, map_smul,
      hasseDerivIdentity_2]
  simp only [smul_eq_C_mul]; ring

theorem powDvdHasseDeriv (α β : K) (i j : ℕ) (f : K[X]) :
    (C α * X + C β) ^ i ∣ (C α * X + C β) ^ j * hasseDeriv j ((C α * X + C β) ^ i * f) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rcases j with _ | j
    · simp
    obtain ⟨a, ha⟩ := ih (j + 1)
    obtain ⟨b, hb⟩ := ih j
    rw [show (C α * X + C β) ^ (i + 1) * f = (C α * X + C β) * ((C α * X + C β) ^ i * f) by ring,
      hasseDerivIdentity]
    generalize C α * X + C β = l at *
    exact ⟨a + C α * b, by linear_combination l * ha + l * C α * hb⟩

def linearMapMulLeft (D : Data M k) (v₀ : Fin k) (j : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K ((∏ v ∈ Finset.univ.erase v₀, rowPolynomial (D.g v) 0) ^ j) ∘ₗ hasseDeriv j

theorem univIdentity_51 (D : Data M k) (v₀ : Fin k) (j : ℕ) (f : K[X]) :
    linearMapMulLeft D v₀ j f = (∏ v ∈ Finset.univ.erase v₀, rowPolynomial (D.g v) 0) ^ j * hasseDeriv j f := rfl

theorem degreeLtAdd_2 (D : Data M k) (hk : 2 ≤ k) (v₀ : Fin k) (j : ℕ) {f : K[X]} {e : ℕ}
    (hf : f.degree < e) :
    (linearMapMulLeft D v₀ j f).degree < (e + j * (k - 2) : ℕ) := by
  rw [univIdentity_51]
  set P := ∏ v ∈ Finset.univ.erase v₀, rowPolynomial (D.g v) 0
  refine degreeLtE_5 fun hNeInProof => ?_
  have h1 : hasseDeriv j f ≠ 0 := right_ne_zero_of_mul hNeInProof
  have h2 : j ≤ f.natDegree := not_lt.1 fun h => h1 (hasseDeriv_eq_zero_of_lt_natDegree f j h)
  have h3 := (natDegree_lt_iff_degree_lt fun h => h1 (by simp [h])).2 hf
  have h5 : P.natDegree ≤ k - 1 := (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ 1 fun v _ => natDegreeLeOne_2 _ _).trans
        (by simp [Finset.card_erase_of_mem])
  have := (natDegree_mul_le (p := P ^ j)).trans
    (add_le_add (natDegree_pow_le_of_le j h5) (natDegree_hasseDeriv_le f j))
  have h9Impl : j * (k - 1) = j * (k - 2) + j := by rw [← Nat.mul_succ]; congr; omega
  omega

section Normal
variable (D : Data M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
include hk h₀

theorem matrixLeAdd_3 (j e : ℕ) :
    (D.sections e).map (matrixInProof_279 (linearMapMulLeft D v₀ j) e (e + j * (k - 2))) ≤ D.sections (e + j * (k - 2)) := by
  rw [stepIdentity_42, stepIdentity_42]
  refine le_iInf fun v => (SubmoduleSystem.Sub.monoIdentity _ (iInf_le _ v)).trans ?_
  refine matrixBound_27 _ (D.det v) _ id
    (fun i r h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)) fun i hi => ?_
  have hT := degreeLtAdd_2 D hk v₀ j (degreeLtE_4 (D.g v) hi)
  by_cases hvImpl : v = v₀
  · subst hvImpl
    have hc : D.g v 0 1 ≠ 0 := fun h => D.det v (by simp [Matrix.det_fin_two, h₀, h])
    have hl : rowPolynomial (D.g v) 0 = C (D.g v 0 1) := by simp [rowPolynomial, h₀]
    refine ⟨C ((D.g v 0 1)⁻¹ ^ i) * linearMapMulLeft D v j (linearIndependentMemSubmodule (D.g v) e i), ?_, ?_⟩
    · rw [degree_C_mul (pow_ne_zero _ (inv_ne_zero hc))]
      have hb : (linearIndependentMemSubmodule (D.g v) e i).degree < (e - i : ℕ) :=
        degreeStrictBound (by rw [hl, ← C_pow, natDegree_C]) (degreeLtSub (D.g v) hi) le_rfl
      simpa [show e - i + j * (k - 2) = e + j * (k - 2) - i by omega] using degreeLtAdd_2 D hk v j hb
    · show _ = rowPolynomial (D.g v) 0 ^ i * _
      rw [hl, ← mul_assoc, ← C_pow, ← C_mul, ← mul_pow, mul_inv_cancel₀ hc]
      simp
  · have hα : D.g v 0 0 ≠ 0 := fun h => D.pairwise_point_ne hvImpl (by rw [h, h₀]; ring)
    obtain ⟨w, hw⟩ : rowPolynomial (D.g v) 0 ^ i ∣ rowPolynomial (D.g v) 0 ^ j * hasseDeriv j (linearIndependentMemSubmodule (D.g v) e i) :=
      powDvdHasseDeriv _ _ i j _
    set Q := ∏ u ∈ (Finset.univ.erase v₀).erase v, rowPolynomial (D.g u) 0
    have hP : linearMapMulLeft D v₀ j (linearIndependentMemSubmodule (D.g v) e i) = rowPolynomial (D.g v) 0 ^ i * (Q ^ j * w) := by
      rw [univIdentity_51, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hvImpl, Finset.mem_univ v⟩)]
      linear_combination Q ^ j * hw
    refine ⟨Q ^ j * w, degreeLtE_5 fun hNeInProof => ?_, hP⟩
    rw [hP] at hT
    have hl : rowPolynomial (D.g v) 0 ^ i ≠ 0 :=
        pow_ne_zero _ fun h => hα (by simpa [rowPolynomial] using congrArg (coeff · 1) h)
    have := (natDegree_lt_iff_degree_lt (mul_ne_zero hl hNeInProof)).2 hT
    rw [natDegree_mul hl hNeInProof, natDegree_pow, rowPolynomial, natDegree_linear hα] at this
    simp only [id]; omega

theorem stepBoundInProof_13 (hoff : D.subalgebraMvPolynomial (0, 1)) (e : ℕ) :
    D.sections e ≤ piSubspace fun j : Fin e => (D.sections (e + j * (k - 2))).map (monomialRow (0, 1) _) := by
  intro x hx
  refine (iffEquivIdentity _ _).2 fun j => ?_
  set c := eval 0 (∏ v ∈ Finset.univ.erase v₀, rowPolynomial (D.g v) 0)
  have hc : c ≠ 0 := by
    simp only [c, eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by simpa [rowPolynomial, Data.natDegreeNeEval] using hoff.2 v
  have hpos : 0 < e + j * (k - 2) := by have := j.2; omega
  set y := arithmeticAction M.W (matrixInProof_279 (linearMapMulLeft D v₀ j) e (e + j * (k - 2))) x
  have h0 : y ⟨0, hpos⟩ = c ^ (j : ℕ) • x j := by
    simp only [y, arithmeticActionEqSum, matrixInProof_279, univIdentity_51, mul_coeff_zero, hasseDeriv_coeff, coeff_X_pow]
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, coeff_zero_eq_eval_zero, eval_pow]
    rw [Finset.sum_eq_single j (fun i _ hij => by
      rw [ite_eq_right_iff.2 fun h => (hij (Fin.ext h.symm)).elim, mul_zero, zero_smul])
      (by simp)]
    simp [c]
  refine ⟨(c ^ (j : ℕ))⁻¹ • y, Submodule.smul_mem _ _ (matrixLeAdd_3 D hk h₀ j e ⟨x, hx, rfl⟩),
      ?_⟩
  funext u
  rw [arithmeticActionEqSum, Finset.sum_eq_single ⟨0, hpos⟩ (fun i _ hi => by
    simp [monomialRow, zero_pow fun h : (i : ℕ) = 0 => hi (Fin.ext h)]) (by simp)]
  simp [monomialRow, h0, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hc)]
end Normal

private theorem truncLe {A : ℕ → M.Sub Unit} {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ r j, T r j ≠ 0 → A j ≤ A r) : (piSubspace fun j : Fin e => A j).map T ≤ piSubspace fun r :
        Fin e' => A r := by
  rintro _ ⟨x, hx, rfl⟩
  refine (iffEquivIdentity _ _).2 fun r => ?_
  have : (fun _ : Unit => arithmeticAction M.W T x r) = ∑ j, T r j • fun _ : Unit => x j := by
    funext u; simp [arithmeticActionEqSum, Finset.sum_apply]
  rw [this]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases eq_or_ne (T r j) 0 with h | h
  · simp [h]
  · exact Submodule.smul_mem _ _ (hT r j h ((iffEquivIdentity _ _).1 hx j))

theorem matrixDetFinTwoLe (D : Data M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) {e e' : ℕ} (he : e ≤ e')
        (h : D.sections e ≤ piSubspace fun j : Fin e => A j) :
    D.generatedSections e e' ≤ maximalIdealMembership g A e' := by
  have hc : g 0 0 ≠ 0 := fun h => hg (by simp [Matrix.det_fin_two, h, h₁])
  have hX (r : ℕ) : rowPolynomial g 0 ^ r * C ((g 0 0)⁻¹ ^ r) = X ^ r := by
    rw [rowPolynomial, h₁, C_0, add_zero, mul_pow, mul_right_comm, ← C_pow, ← C_mul, ← mul_pow,
      mul_inv_cancel₀ hc]
    simp
  have hfl : (piSubspace fun r : Fin e' => A r) ≤ maximalIdealMembership g A e' := by
    intro x hx
    have hx' : x = ∑ r : Fin e', inlIdentity e' (rowPolynomial g 0 ^ (r : ℕ) * C ((g 0 0)⁻¹ ^ (r : ℕ))) (x r) := by
      funext s
      simp only [hX, inlIdentity, Finset.sum_apply, coeff_X_pow]
      simp [Fin.val_inj]
    rw [hx']
    exact Submodule.sum_mem _ fun r _ => inlIdentityMembership hg A
        (fun s hs => hA hs ((iffEquivIdentity _ _).1 hx r))
      (degree_C_le.trans_lt (by norm_cast; omega))
  rw [Data.generatedSections]
  refine iSup_le fun i => ((SubmoduleSystem.Sub.monoIdentity _ h).trans (truncLe fun r j hrj => hA ?_)).trans hfl
  by_contra
  refine hrj ?_
  simp only [polyMulMatrix, ← pow_add, coeff_X_pow]
  exact if_neg (by omega)

theorem matrixBound_201 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit)
    {q e : ℕ} (h : q ≤ e) :
    (maximalIdealMembership g A e).map (matrixInProof_66 g q e) ≤ piSubspace fun j : Fin q => A j := by
  rw [maximalIdealMembership, SubmoduleSystem.Sub.hIdentity, matrixInProof_66, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      (matrixNeZero_2 hg e).isUnit,
    Matrix.mul_one]
  exact truncLe fun r j hrj => (congrArg A (not_not.1 fun h => hrj (if_neg h))).ge

theorem comapDistinctEqAdd (D : Data M k) {β : ℝ} (h : D.sectionCoeffCountAt β ≠ 0) (n : ℕ) : D.sectionCoeffCountAt (β - n) = D.sectionCoeffCountAt β + n := by
  simp only [Data.sectionCoeffCountAt, Int.ceil_sub_natCast] at *
  omega

variable [Infinite K]
theorem stepBoundInProof_48 (D : Data M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
    (hoff : D.subalgebraMvPolynomial (0, 1))
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0) (β : ℝ) (q : ℕ) :
        (D.saturatedFiltration.step β).supportMemIdeal g q ≤
      piSubspace fun j : Fin q => (D.saturatedFiltration.fiber (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  have hc : g 0 0 ≠ 0 := fun h => hg (by simp [Matrix.det_fin_two, h, h₁])
  have hz : D.subalgebraMvPolynomial (onePointMatrix g) :=
    ⟨by simp [onePointMatrix, h₁, hc], fun v => by simpa [Data.natDegreeNeEval, onePointMatrix, h₁, hc] using hoff.2 v⟩
  have hk2Impl : (0 : ℝ) ≤ k - 2 := by rw [sub_nonneg]; exact_mod_cast hk
  have hA : Monotone fun j : ℕ => (D.saturatedFiltration.fiber (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) :=
      fun i j hij =>
    (D.saturatedFiltration.fiber (0, 1)).anti (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) hk2Impl) β)
  have hE : D.sections (D.sectionCoeffCountAt β) ≤
      piSubspace fun j : Fin (D.sectionCoeffCountAt β) => (D.saturatedFiltration.fiber (0, 1)).step (β - ((j : ℕ) : ℝ) * (k - 2 : ℝ)) := by
    refine (stepBoundInProof_13 D hk h₀ hoff _).trans (subTopUniqueLe fun j => le_of_eq ?_)
    have e1 : β - ((j : ℕ) : ℝ) * (k - 2 : ℝ) = β - ((j * (k - 2) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hk]; ring
    rw [e1, SaturatedFiltration.fiber, IsL2Filtration.stepEqApp]
    change _ = (D.saturatedHull (D.sectionCoeffCountAt _)).fiber (0, 1)
    rw [D.isSaturatedIdentity_2 _ hoff, comapDistinctEqAdd D (by have := j.2; omega)]
  rw [show D.saturatedFiltration.step β = D.saturatedHull (D.sectionCoeffCountAt β) from rfl, ← D.addEqIsSaturated hg hz _ q q le_rfl]
  exact (SubmoduleSystem.Sub.monoIdentity _
      (matrixDetFinTwoLe D hg h₁ hA (by omega) hE)).trans (matrixBound_201 hg _ (by omega))

theorem stepBoundInProof_8 (D : Data M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.subalgebraMvPolynomial (onePointMatrix g)) (β : ℝ) (q : ℕ) : (D.saturatedFiltration.step β).supportMemIdeal g q ≤
      piSubspace fun j : Fin q => (D.saturatedFiltration.fiber (onePointMatrix g)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  obtain ⟨v₀⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨γ, mulIdentity_22, hPermIdentity, subNeZero, e11⟩ : ∃ γ : Matrix (Fin 2) (Fin 2) K, γ 0 0 = -D.g v₀ 0 1 ∧ γ 0 1 =
      -g 0 1 ∧
      γ 1 0 = D.g v₀ 0 0 ∧ γ 1 1 = g 0 0 := ⟨!![-D.g v₀ 0 1, -g 0 1; D.g v₀ 0 0, g 0 0], by simp⟩
  have hdetImpl : γ.det ≠ 0 := fun h => hoff.2 v₀ (by
    rw [Matrix.det_fin_two, mulIdentity_22, hPermIdentity, subNeZero, e11] at h
    simp only [Data.natDegreeNeEval, onePointMatrix]; linear_combination -h)
  let γ' : GL (Fin 2) K :=
      ⟨γ, γ⁻¹, Matrix.mul_nonsing_inv _ hdetImpl.isUnit, Matrix.nonsing_inv_mul _ hdetImpl.isUnit⟩
  let D' : Data M k := { D with
    g := fun v => D.g v * γ
    det := fun v => by simp [D.det v, hdetImpl]
    pairwise_point_ne := fun v w hvw h => D.pairwise_point_ne hvw <| sub_eq_zero.1 <| by
      refine (mul_eq_zero.1 ?_).resolve_right hdetImpl
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] at h ⊢
      linear_combination h }
  have hSLeUniv : D'.saturatedFiltration.fiber (0, 1) = D.saturatedFiltration.fiber (onePointMatrix g) := by
    rw [addIdentity_63 D D' γ hdetImpl (fun _ => rfl) rfl (0, 1)]
    simp [onePointMatrix, hPermIdentity, e11]
  rw [← SaturatedFamily.algebraMapIdentity_41 _ γ' g q, ← stepIdentity_52 D D' γ' (fun _ => rfl) rfl β, ← hSLeUniv]
  refine stepBoundInProof_48 D' hk (v₀ := v₀) ?_ ⟨by simp, fun v => ?_⟩ ?_ ?_ β q
  · simp only [D', Matrix.mul_apply, Fin.sum_univ_two, mulIdentity_22, subNeZero]; ring
  · convert hoff.2 v using 1
    simp only [Data.natDegreeNeEval, D', onePointMatrix, Matrix.mul_apply, Fin.sum_univ_two, hPermIdentity, e11]; ring
  · rw [Matrix.det_mul]; exact mul_ne_zero hg hdetImpl
  · show (g * γ) 0 1 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hPermIdentity, e11]; ring

end submoduleInProof_28
end BinaryForms
end ArithmeticProofFramework
