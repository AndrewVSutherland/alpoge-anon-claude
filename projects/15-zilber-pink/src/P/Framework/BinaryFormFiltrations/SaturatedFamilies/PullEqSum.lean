module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Trunc

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
open SubmoduleSystem SubmoduleSystem.Sub

section ElimRowCondition
variable {u : Matrix (Fin 2) (Fin 2) K}

private def distBound_6 (u : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin q) K := fun i j =>
  (rowPolynomial u 0 ^ (j : ℕ) * rowPolynomial u 1 ^ (e - 1 - j)).coeff i

private theorem coeffIdentity_195 (hu : u 0 1 = 0) (i j n : ℕ) : (rowPolynomial u 0 ^ j * rowPolynomial u 1 ^ n).coeff i =
    if j ≤ i then u 0 0 ^ j * (rowPolynomial u 1 ^ n).coeff (i - j) else 0 := by
  rw [show rowPolynomial u 0 ^ j = C (u 0 0 ^ j) * X ^ j by simp [rowPolynomial, hu, mul_pow], mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem truncEqDistBound (hu : u 0 1 = 0) {q e : ℕ} (h : q ≤ e) :
    trunc K q e * symPowMatrix u e = distBound_6 u q e * trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc, boole_mul, mul_boole]
  rw [Finset.sum_eq_single ⟨i, i.2.trans_le h⟩ (by grind) (by simp)]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (by grind) (by simp)]
    simp [symPowMatrix, distBound_6]
  · rw [Finset.sum_eq_zero (by grind)]
    simp only [symPowMatrix, coeffIdentity_195 hu, ite_eq_right_iff]
    omega

private theorem distBoundNeZero (hu : u 0 1 = 0) (hd : u.det ≠ 0) (q e : ℕ) : (distBound_6 u q e).det ≠ 0 := by
  obtain ⟨h00Impl, h11Impl⟩ : u 0 0 ≠ 0 ∧ u 1 1 ≠ 0 := by simpa [Matrix.det_fin_two, hu] using hd
  rw [Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    simp [distBound_6, coeffIdentity_195 hu, coeff_zero_eq_eval_zero]
    simp [rowPolynomial, h00Impl, h11Impl]
  · intro i j hij
    simp only [distBound_6, coeffIdentity_195 hu, ite_eq_right_iff]
    exact fun h' => absurd h' (not_le.2 hij)

private theorem distBoundBound_6 (hu : u 0 1 = 0) (q e : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    (piSubspace fun i : Fin q => X i).map (distBound_6 u q e) ≤ piSubspace fun i : Fin q => X i := by
  refine SubmoduleSystem.Sub.iffIffConst.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  rw [iffEquivIdentity] at hx ⊢
  intro i
  simp only [arithmeticActionEqSum, ← Finset.sum_fn]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : (k : ℕ) ≤ i
  · exact Submodule.smul_mem _ _ (hX hk (hx k))
  · simp [distBound_6, coeffIdentity_195 hu, hk]
    exact Submodule.zero_mem _

private theorem mulBoundInProof_168 (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hu : u 0 1 = 0)
    (hd : u.det ≠ 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) : 𝔟.truncInProof (u * g) q X ≤ 𝔟.truncInProof g q X := by
  classical
  have hugImpl : (u * g).det ≠ 0 := by simp [hd, hg]
  set D : M.Sub (Fin q) := piSubspace fun i : Fin q => X i
  set A : ℕ → M.Sub (Fin q) := fun e => ((𝔟.b e).comap (symPowMatrix (u * g) e)).map (trunc K q e)
  have hA : Monotone A := 𝔟.monotoneGtComapSubmodule hugImpl q
  set F : ℕ → M.Sub (Fin q) := fun e => D ⊓ A e
  have hF : Monotone F := fun a b h => inf_le_inf_left D (hA h)
  have hbdImpl : ∀ e, FiniteMassSubmoduleSystem.rank (F e) ≤ 𝔟.truncInProof g q X := fun e => by
    refine (FiniteMassSubmoduleSystem.strictMono_rank.monotone (hF (Nat.le_add_right e q))).trans ?_
    rw [← FiniteMassSubmoduleSystem.subInfBotEq (SubmoduleSystem.Sub.comapSubmoduleEqBot (Matrix.nonsing_inv_mul _ (distBoundNeZero hu hd q (e + q)).isUnit))]
    refine FiniteMassSubmoduleSystem.strictMono_rank.monotone ((SubmoduleSystem.Sub.leInfInfLeLeftLe _ _ _).trans ?_)
    refine le_inf (inf_le_right.trans ?_) (inf_le_left.trans (distBoundBound_6 hu q _ hX))
    simp only [A, SubmoduleSystem.Sub.hIdentity, matrixIdentity_16, ← SubmoduleSystem.Sub.comapEqV]
    rw [← truncEqDistBound hu (Nat.le_add_left q e), ← SubmoduleSystem.Sub.hIdentity]
    exact (SubmoduleSystem.Sub.monoIdentity _ (SubmoduleSystem.Sub.comapSubmoduleLeB _ _)).trans (le_iSup_of_le (e + q) le_rfl)
  obtain ⟨b, hb, hlim⟩ := FiniteMassSubmoduleSystem.tendstoBound_6 F hF ⟨_, Set.forall_mem_range.2 hbdImpl⟩
  rw [SaturatedFamily.truncInProof, inf_comm]
  erw [CompleteRankLattice.infLeInfLeftRelBoundEq hA.directed_le D]
  exact (FiniteMassSubmoduleSystem.strictMono_rank.monotone (iSup_le hb)).trans (le_of_tendsto' hlim hbdImpl)

private theorem matrixNonsingInvMulCancelRightLe (𝔟 : SaturatedFamily M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.truncInProof g' q X ≤ 𝔟.truncInProof g q X := by
  have hgu : IsUnit g.det := hg.isUnit
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    simp only [Matrix.mul_apply, h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv g hgu]; simp
  simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul g hgu] using mulBoundInProof_168 𝔟 hg hu (by simp [hg, hg']) q hX

theorem SaturatedFamily.hgMatrixEq_3 (𝔟 : SaturatedFamily M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.truncInProof g' q X = 𝔟.truncInProof g q X := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp [Matrix.det_fin_two, congrFun h 0, congrFun h 1] at hg'
  refine le_antisymm (matrixNonsingInvMulCancelRightLe 𝔟 hg hg' h q hX) (matrixNonsingInvMulCancelRightLe 𝔟 hg' hg (a := a⁻¹) ?_ q hX)
  simp [h, smul_smul, ha]
end ElimRowCondition

theorem appIdentity_25 {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (piSubspace A) = piSubspace (M := N) fun j => φ.app Unit (A j) := by
  simp only [piSubspace, ← Finset.inf_univ_eq_iInf, SubmoduleSystem.Hom.appEqInf]
  congr 1; funext j; exact φ.app_comap _ _

theorem SaturatedFamily.appMatrix_4 (𝔟 : SaturatedFamily M) {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ)
    (X : ℕ → M.Sub Unit) : (𝔟.hom φ).truncInProof g q (fun i => φ.app Unit (X i)) = 𝔟.truncInProof g q X := by
  simp only [SaturatedFamily.truncInProof, SaturatedFamily.appIdentity_22 𝔟 φ hφ, ← appIdentity_25 φ fun i : Fin q => X i, ← SubmoduleSystem.Hom.appIdentity]
  exact appISupCongr φ hφ _ _

private theorem addLtTop {p m : ℕ} (j : Fin m) (r : Fin p) : p * j + r < p * m := by
  nlinarith [j.2, r.2]

private theorem frameIff {p m : ℕ} (a : GradedFamily M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, addLtTop j r⟩) ∈ (a m).1 := by
  simp only [GradedFamily.pull, FiniteMassSubmoduleSystem.iffIInfLeOfFinite, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction]
  refine forall_congr' fun r => ?_
  have hn : (p * m + p - 1 - r) / p = m := by
    exact Nat.div_eq_of_lt_le (by grind) (by grind)
  have hact : arithmeticAction M.W (comapEqValuation K p r (p * m)) x =
      (fun j : Fin m => x ⟨p * j + r, addLtTop j r⟩) ∘ Fin.cast hn := by
    funext j
    rw [arithmeticActionEqSum, Finset.sum_eq_single ⟨p * (Fin.cast hn j) + r, addLtTop _ r⟩]
    · simp [comapEqValuation]
    · intro i _ hi
      simp only [comapEqValuation, ite_smul, one_smul, zero_smul, ite_eq_right_iff]
      grind
    · simp
  rw [hact]
  clear hact
  generalize (p * m + p - 1 - r) / p = n at hn ⊢
  subst hn
  rfl

theorem SaturatedFamily.pullEqSum (𝔟 : SaturatedFamily M) (Λ : Frobenius K) (s : OnePoint K) (m : ℕ) (X : ℕ → M.Sub Unit) :
    (𝔟.pull Λ).truncInProof (toZeroMatrix s) (Λ.q * m) X =
      ∑ r : Fin Λ.q, 𝔟.truncInProof (toZeroMatrix (Λ.up 1 s)) m fun j => X (Λ.q * j + r) := by
  set q := Λ.q
  set J := 𝔟.supportMemIdeal (toZeroMatrix (Λ.up 1 s))
  let e : Fin m × Fin q ≃ Fin (q * m) := finProdFinEquiv.trans (finCongr (Nat.mul_comm m q))
  have he : ∀ y : Fin m × Fin q, ((e y : Fin (q * m)) : ℕ) = q * y.1 + y.2 := fun y => by
    simp [e, finProdFinEquiv_apply_val, add_comm]
  have hS : SubmoduleSystem.Sub.comap (selImpl K e.symm) (GradedFamily.pull q J (q * m) ⊓ piSubspace fun i : Fin (q * m) => X i) =
      SubmoduleSystem.Sub.pi fun r : Fin q => J m ⊓ piSubspace fun j : Fin m => X (q * j + r) := by
    ext y
    simp only [SubmoduleSystem.Sub.comapSubmoduleIff_2, SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf, SubmoduleSystem.Sub.submoduleSystemIff, frameIff, iffEquivIdentity,
      Function.comp_apply]
    have hy : ∀ (j : Fin m) (r : Fin q) (h), y (e.symm ⟨q * j + r, h⟩) = y (j, r) := fun j r h => by
      congr 1; rw [Equiv.symm_apply_eq]; exact Fin.ext (by rw [he])
    simp only [hy]
    rw [forall_and, ← e.forall_congr_right]
    simp [he, forall_comm (α := Fin m)]
  simp only [SaturatedFamily.truncInProof, SaturatedFamily.pullEqFam]
  rw [← FiniteMassSubmoduleSystem.comapSubmoduleSel e.symm, hS, FiniteMassSubmoduleSystem.submoduleSystemEqSum]

end BinaryForms
end ArithmeticProofFramework
