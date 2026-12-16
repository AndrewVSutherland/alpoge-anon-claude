module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoCofinite
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.CountEqProd
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubEqTop

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace DetFinTwoValSuccTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem ComapEqTruncTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem addIdentity_326 (p q : K[X]) (e e' : ℕ) : polyMulMatrix (p + q) e e' = polyMulMatrix p e e' + polyMulMatrix q e e' := by
  ext r i
  simp [polyMulMatrix, add_mul]

theorem mulIdentity_392 (c : K) (p : K[X]) (e e' : ℕ) : polyMulMatrix (C c * p) e e' = c • polyMulMatrix p e e' := by
  ext r i
  simp [polyMulMatrix, mul_assoc]

theorem powIdentity_389 (p : K × K) {d j : ℕ} (h : j ≤ d) : ValInjValAddNatTheory.val p d (X ^ j) = p.1 ^ j * p.2 ^ (d - j) := by
  rw [ValInjValAddNatTheory.rangeIdentity_11,
    Fin.sum_univ_eq_sum_range (fun i => p.1 ^ i * p.2 ^ (d - i) * (X ^ j : K[X]).coeff i)]
  simp [coeff_X_pow, Nat.lt_succ_of_le h]

theorem mulEqEval_2 (p : K × K) {q : K[X]} {m e e' : ℕ} (hq : q.natDegree ≤ m) (he : e' = e + m) :
    monomialRow p e' * polyMulMatrix q e e' = ValInjValAddNatTheory.val p m q • monomialRow p e := by
  subst he
  ext u ⟨i, hi⟩
  have key := ValInjValAddNatTheory.algebraMapInProof_2 p hq (f' := X ^ i) (d' := e - 1) (by rw [natDegree_X_pow]; omega)
  rw [powIdentity_389 p (by omega : i ≤ e - 1), ValInjValAddNatTheory.rangeIdentity_11 p (m + (e - 1)) (q * X ^ i),
    Fin.sum_univ_eq_sum_range (fun r : ℕ => p.1 ^ r * p.2 ^ (m + (e - 1) - r) * (q * X ^ i : K[X]).coeff r),
    show m + (e - 1) + 1 = e + m by omega] at key
  simp only [Matrix.mul_apply, monomialRow, polyMulMatrix, Matrix.smul_apply, smul_eq_mul]
  rw [show e + m - 1 = m + (e - 1) by omega,
    Fin.sum_univ_eq_sum_range (fun r : ℕ => p.1 ^ r * p.2 ^ (m + (e - 1) - r) * (q * X ^ i : K[X]).coeff r), ← key]

theorem powNeZero_6 {p : K × K} (hp : p ≠ 0) (m : ℕ) : ∃ j ≤ m, ValInjValAddNatTheory.val p m (X ^ j) ≠ 0 := by
  by_cases h2 : p.2 = 0
  · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h2)
    exact ⟨m, le_rfl, by simp [powIdentity_389, h1]⟩
  · exact ⟨0, Nat.zero_le m, by rw [powIdentity_389 p (Nat.zero_le m)]; simp [h2]⟩

theorem isHomogeneousEqAdd {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {n : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∃ (u : K[X]) (c : K), u.natDegree ≤ n ∧ p = rowPolynomial g 0 * u + C c * rowPolynomial g 1 ^ (n + 1) := by
  obtain ⟨y, hy⟩ := ValInjValAddNatTheory.xEqMatrix hg (ValInjValAddNatTheory.prodGt (n + 2) p)
  rw [ValInjValAddNatTheory.matrixEqProdGt_2] at hy
  have hpd : p.degree < (n + 2 : ℕ) :=
    (degree_le_of_natDegree_le hp).trans_lt (by norm_cast; omega)
  have hp' := ValInjValAddNatTheory.fIdentity_4 hpd (ValInjValAddNatTheory.matrixMatrixLtE_2 g y) hy
  refine ⟨∑ j : Fin (n + 1), C (y j.succ) * (rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (n - j)), y 0, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have := ValInjValAddNatTheory.natDegreeLeN g 0 j
    have := ValInjValAddNatTheory.natDegreeLeN g 1 (n - j)
    omega
  · rw [hp', Fin.sum_univ_succ, Finset.mul_sum, add_comm (C (y 0) * _)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, show n + 2 - 1 - ((j : ℕ) + 1) = n - j by omega, pow_succ]
      ring
    · simp

theorem comapSubmoduleEqSub_4 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q m : ℕ) :
    comap (matrixInProof_66 g q (m + q)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (polyMulMatrix (rowPolynomial g 0 ^ q) m (m + q)) := by
  refine comapSubmoduleEqTop_2 ?_ fun x hx => ?_
  · ext i j
    exact congrFun (ValInjValAddNatTheory.matrixEqZero_62 hg q (ValInjValAddNatTheory.degreeLtE_3 j)) i
  · obtain ⟨f, hf, rfl⟩ := ValInjValAddNatTheory.degreeEqProdGt x
    obtain ⟨u, hu, rfl⟩ := ValInjValAddNatTheory.analyticAtNeAnalyticOrderNatAt hg hf hx
    exact ⟨_, ValInjValAddNatTheory.matrixEqProdGt _ hu _⟩

section CMFieldPropertiesImpl
variable {𝒰 : Set (M.Sub Unit)} {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}

theorem submoduleSystemSub (h : ∀ j, SubmoduleSystem.GeneratedBy 𝒰 ι (A j)) : SubmoduleSystem.GeneratedBy 𝒰 ι (⨅ j, A j : M.Sub ι) := by
  rw [← Finset.inf_univ_eq_iInf]
  exact SubmoduleSystem.GeneratedBy.infGtPow _ fun j _ => h j

theorem submoduleSystemSub_12 (h : ∀ j, SubmoduleSystem.GeneratedBy 𝒰 ι (A j)) : SubmoduleSystem.GeneratedBy 𝒰 ι (⨆ j, A j : M.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup]
  exact SubmoduleSystem.GeneratedBy.subringMemSup _ fun j _ => h j
end CMFieldPropertiesImpl

section Maps
variable {ι κ J : Type} [Fintype ι] [Fintype κ]

private theorem addBound_21 (s t : Matrix κ ι K) (B : M.Sub ι) : B.map (s + t) ≤ B.map s ⊔ B.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticActionIdentity_5]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

private theorem matrixLeS (c : K) (t : Matrix κ ι K) (B : M.Sub ι) : B.map (c • t) ≤ B.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [actIdentity]
  exact Submodule.smul_mem _ c ⟨x, hx, rfl⟩

private theorem algebraMapIdentity_43 {c : K} (hc : c ≠ 0) (t : Matrix κ ι K) (B : M.Sub ι) : B.map (c • t) = B.map t :=
  le_antisymm (matrixLeS c t B) (by simpa [smul_smul, inv_mul_cancel₀ hc] using matrixLeS c⁻¹ (c • t) B)

private theorem comapSubmoduleIdentity_106 {c : K} (hc : c ≠ 0) (t : Matrix κ ι K) :
    comap (c • t) (⊥ : M.Sub κ) = comap t ⊥ := by
  ext x
  simp only [submoduleSystemIffArithmeticAction, actIdentity, subEqBot_3, Submodule.mem_bot, smul_eq_zero, hc, false_or]

private theorem sumLeB_2 (s : Finset J) (t : J → Matrix κ ι K) (B : M.Sub ι) {D : M.Sub κ}
    (h : ∀ j ∈ s, B.map (t j) ≤ D) : B.map (∑ j ∈ s, t j) ≤ D := by
  refine Finset.sum_induction _ (fun t => B.map t ≤ D) (fun _ _ h₁ h₂ => ?_) (by simp) h
  exact (addBound_21 _ _ _).trans (sup_le h₁ h₂)
end Maps

variable {e e' e'' : ℕ}

def isUnitGtElim (A : M.Sub (Fin e)) (e' : ℕ) : M.Sub (Fin e') :=
  ⨆ i : Fin (e' - e + 1), A.map (polyMulMatrix (X ^ (i : ℕ)) e e')

variable {A : M.Sub (Fin e)}

theorem atomBound (he : e ≤ e') {B : M.Sub (Fin e')}
    (h : ∀ i, i + e ≤ e' → A.map (polyMulMatrix (X ^ i) e e') ≤ B) : isUnitGtElim A e' ≤ B :=
  iSup_le fun i => h i (by omega)

theorem sumRangeLe {p : K[X]} (hp : p.natDegree + e ≤ e') : A.map (polyMulMatrix p e e') ≤ isUnitGtElim A e' := by
  have hmul : polyMulMatrix p e e' = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • polyMulMatrix (X ^ i) e e' := by
    ext r j
    simp only [polyMulMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_mul, finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, coeff_C_mul]
  rw [hmul]
  refine sumLeB_2 _ _ _ fun i hi => (matrixLeS _ _ _).trans ?_
  exact le_iSup_of_le (⟨i, by simp at hi; omega⟩ : Fin (e' - e + 1)) le_rfl

theorem aIdentity_22 (A : M.Sub (Fin e)) : isUnitGtElim A e = A := by
  refine le_antisymm (atomBound le_rfl fun i hi => ?_) ?_
  · obtain rfl : i = 0 := by omega
    rw [pow_zero, oneIdentity_11, SubmoduleSystem.Sub.matrixEqS]
  · simpa [oneIdentity_11] using sumRangeLe (A := A) (p := 1) (e' := e) (by simp)

theorem subEqBot_17 (e e' : ℕ) : isUnitGtElim (⊥ : M.Sub (Fin e)) e' = ⊥ :=
  bot_unique (iSup_le fun _ => (SubmoduleSystem.Sub.subEqBot_2 _).le)

theorem iSupMonoLe {A B : M.Sub (Fin e)} (h : A ≤ B) (e' : ℕ) : isUnitGtElim A e' ≤ isUnitGtElim B e' :=
  iSup_mono fun _ => SubmoduleSystem.Sub.monoIdentity _ h

theorem atomBoundNatDegreeXPowLe {a : GradedFamily M} (ha : a.FamIsSaturatedCondition) (he : e ≤ e') : isUnitGtElim (a e) e' ≤ a e' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  exact atomBound he fun i hi => powLeAdd_10 ha e d i (by omega)

theorem eBound_3 (he : e ≤ e') {q : K[X]} (hq : q.natDegree + e' ≤ e'') :
    (isUnitGtElim A e').map (polyMulMatrix q e' e'') ≤ isUnitGtElim A e'' := by
  rw [isUnitGtElim, FiniteMassSubmoduleSystem.submoduleSystemEqSub]
  refine iSup_le fun i => ?_
  have hi : (X ^ (i : ℕ) : K[X]).natDegree + e ≤ e' := by rw [natDegree_X_pow]; omega
  rw [SubmoduleSystem.Sub.hIdentity, eIdentity_2 q hi]
  have := natDegree_mul_le (p := q) (q := X ^ (i : ℕ))
  exact sumRangeLe (by omega)

theorem eBound_4 (he : e ≤ e') (heImpl : e' ≤ e'') : isUnitGtElim A e'' ≤ isUnitGtElim (isUnitGtElim A e') e'' := by
  refine atomBound (he.trans heImpl) fun i hi => ?_
  obtain ⟨i₁, i₂, rfl, h₁, h₂⟩ : ∃ i₁ i₂, i = i₂ + i₁ ∧ i₁ + e ≤ e' ∧ i₂ + e' ≤ e'' :=
    ⟨min i (e' - e), i - min i (e' - e), by omega, by omega, by omega⟩
  have h₁' : (X ^ i₁ : K[X]).natDegree + e ≤ e' := by rwa [natDegree_X_pow]
  have h₂' : (X ^ i₂ : K[X]).natDegree + e' ≤ e'' := by rwa [natDegree_X_pow]
  rw [pow_add, ← eIdentity_2 _ h₁', ← SubmoduleSystem.Sub.hIdentity]
  exact (SubmoduleSystem.Sub.monoIdentity _ (sumRangeLe h₁')).trans (sumRangeLe h₂')

theorem existsEqAddOfLeLeAntisymmEq {p : K × K} (hp : p ≠ 0) (he : e ≤ e') : (isUnitGtElim A e').map (monomialRow p e') = A.map (monomialRow p e) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  have hdegImpl : ∀ i ≤ d, (X ^ i : K[X]).natDegree ≤ d := fun i hi => by rwa [natDegree_X_pow]
  refine le_antisymm ?_ ?_
  · rw [isUnitGtElim, FiniteMassSubmoduleSystem.submoduleSystemEqSub]
    refine iSup_le fun i => ?_
    rw [SubmoduleSystem.Sub.hIdentity, mulEqEval_2 p (hdegImpl i (by omega)) rfl]
    exact matrixLeS _ _ _
  · obtain ⟨j, hj, hNeInProof⟩ := powNeZero_6 hp d
    rw [← algebraMapIdentity_43 hNeInProof, ← mulEqEval_2 p (hdegImpl j hj) rfl, ← SubmoduleSystem.Sub.hIdentity]
    exact SubmoduleSystem.Sub.monoIdentity _ (sumRangeLe (by rw [natDegree_X_pow]; omega))

section Pair
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem addLePow_97 (j : ℕ) : isUnitGtElim A (e + j + 1) ≤
    (isUnitGtElim A (e + j)).map (linearMulMatrix (g 0 0) (g 0 1) (e + j)) ⊔ A.map (polyMulMatrix (rowPolynomial g 1 ^ (j + 1)) e (e + j + 1)) := by
  refine atomBound (by omega) fun i hi => ?_
  obtain ⟨u, c, hu, singleInProof_50⟩ := isHomogeneousEqAdd hg (n := j) (p := X ^ i) (by rw [natDegree_X_pow]; omega)
  rw [singleInProof_50, addIdentity_326, mulIdentity_392]
  refine (addBound_21 _ _ _).trans (sup_le_sup ?_ (matrixLeS _ _ _))
  have hu' : u.natDegree + e ≤ e + j := by omega
  rw [← eIdentity_2 _ hu' (e + j + 1), ← SubmoduleSystem.Sub.hIdentity, matrixIdentity_30]
  exact SubmoduleSystem.Sub.monoIdentity _ (sumRangeLe hu')

theorem comapSubmoduleLeSub (n : ℕ) :
    comap (polyMulMatrix (rowPolynomial g 1 ^ n) (e + 1) (e + n + 1)) ((⊤ : M.Sub _).map (linearMulMatrix (g 0 0) (g 0 1) (e + n))) ≤
      (⊤ : M.Sub _).map (linearMulMatrix (g 0 0) (g 0 1) e) := by
  have hz : ((-g 0 1, g 0 0) : K × K) ≠ 0 := by
    intro h
    simp_all [Prod.ext_iff, Matrix.det_fin_two]
  have hr : ∀ k, (⊤ : M.Sub (Fin k)).map (linearMulMatrix (g 0 0) (g 0 1) k) = comap (monomialRow (-g 0 1, g 0 0) (k + 1)) ⊥ := by
    intro k
    rw [submoduleSystemSub_2 hz]
    simp
  have hvImpl : ValInjValAddNatTheory.val (-g 0 1, g 0 0) n (rowPolynomial g 1 ^ n) = g.det ^ n := by
    rw [ValInjValAddNatTheory.matrixMatrixEqPow, Matrix.det_fin_two]; dsimp only; ring
  rw [hr, hr, comapEqV, mulEqEval_2 _ (ValInjValAddNatTheory.natDegreeLeN g 1 n) (by omega), hvImpl,
    comapSubmoduleIdentity_106 (pow_ne_zero n hg)]

private theorem arithmeticActionEqF {k n : ℕ} (hk : k = e + n) {f : Fin (e + 1) → M.W} {f₁ : Fin k → M.W}
    (h : arithmeticAction M.W (polyMulMatrix (rowPolynomial g 1 ^ n) (e + 1) (k + 1)) f = arithmeticAction M.W (linearMulMatrix (g 0 0) (g 0 1) k) f₁) :
    ∃ f₂, arithmeticAction M.W (linearMulMatrix (g 0 0) (g 0 1) e) f₂ = f := by
  subst hk
  obtain ⟨f₂, -, hf₂⟩ := comapSubmoduleLeSub hg n ⟨f₁, trivial, h.symm⟩
  exact ⟨f₂, hf₂⟩

theorem addBound_175 {a : GradedFamily M} (ha : a.FamIsSaturatedCondition) (sat : FamDegNatDegreeTruncData a (rowPolynomial g 1) 1) (e j : ℕ) :
    isUnitGtElim (a e) (e + j + 1) ⊓ (a (e + j)).map (linearMulMatrix (g 0 0) (g 0 1) (e + j)) ≤
      (isUnitGtElim (a e) (e + j)).map (linearMulMatrix (g 0 0) (g 0 1) (e + j)) := by
  refine (inf_le_inf_right _ (addLePow_97 hg (A := a e) j)).trans ?_
  rw [sup_inf_assoc_of_le _ (SubmoduleSystem.Sub.monoIdentity _ (atomBoundNatDegreeXPowLe ha (Nat.le_add_right e j)))]
  refine sup_le le_rfl ?_
  rintro _ ⟨⟨f, -, rfl⟩, f₁, hmem, hy⟩
  refine ⟨f₁, ?_, hy⟩
  have hl : ((g 0 0, g 0 1) : K × K) ≠ 0 := by
    intro h
    simp_all [Prod.ext_iff, Matrix.det_fin_two]
  have inj : ∀ {k : ℕ}, Function.Injective (arithmeticAction M.W (linearMulMatrix (g 0 0) (g 0 1) k)) := by
    intro k x y h
    have hm : x - y ∈ (comap (linearMulMatrix (g 0 0) (g 0 1) k) (⊥ : M.Sub _)).1 := by
      rw [submoduleSystemIffArithmeticAction, map_sub, h, sub_self]; exact zero_mem _
    rwa [ValCastSuccValSuccTheory.comapSubmoduleEqBot_3 hl, subEqBot_3, Submodule.mem_bot, sub_eq_zero] at hm
  cases e with
  | zero =>
    obtain rfl : f₁ = 0 := inj (by rw [hy, Subsingleton.elim f 0, map_zero, map_zero])
    exact zero_mem _
  | succ e₀ =>
    obtain ⟨f₂, rfl⟩ := arithmeticActionEqF hg (e := e₀) (k := e₀ + 1 + j) (n := j + 1) (by omega) hy.symm
    have h1 : (C (g 0 0) * X + C (g 0 1)).natDegree + e₀ ≤ e₀ + 1 := by
      have := natDegreeLeOne (g 0 0) (g 0 1); omega
    have h2 : (rowPolynomial g 1 ^ (j + 1)).natDegree + e₀ ≤ e₀ + 1 + j := by
      have := ValInjValAddNatTheory.natDegreeLeN g 1 (j + 1); omega
    have h3 : (rowPolynomial g 1).natDegree + e₀ ≤ e₀ + 1 := by
      have := ValInjValAddNatTheory.natDegreeLeOne_2 g 1; omega
    have h4 : (rowPolynomial g 1 ^ j).natDegree + (e₀ + 1) ≤ e₀ + 1 + j := by
      have := ValInjValAddNatTheory.natDegreeLeN g 1 j; omega
    have hmat : polyMulMatrix (rowPolynomial g 1 ^ (j + 1)) (e₀ + 1) (e₀ + 1 + j + 1) * linearMulMatrix (g 0 0) (g 0 1) e₀ =
        linearMulMatrix (g 0 0) (g 0 1) (e₀ + 1 + j) * polyMulMatrix (rowPolynomial g 1 ^ (j + 1)) e₀ (e₀ + 1 + j) := by
      rw [matrixIdentity_30, matrixIdentity_30, eIdentity_2 _ h1, eIdentity_2 _ h2, mul_comm (rowPolynomial g 1 ^ (j + 1))]
    have hf₁ : f₁ = arithmeticAction M.W (polyMulMatrix (rowPolynomial g 1 ^ j) (e₀ + 1) (e₀ + 1 + j))
        (arithmeticAction M.W (polyMulMatrix (rowPolynomial g 1) e₀ (e₀ + 1)) f₂) := by
      rw [arithmeticActionIdentity_4, eIdentity_2 _ h3, ← pow_succ]
      exact inj (by rw [hy, arithmeticActionIdentity_4, arithmeticActionIdentity_4, hmat])
    rw [hf₁] at hmem ⊢
    have hmemImpl : arithmeticAction M.W (polyMulMatrix (rowPolynomial g 1) e₀ (e₀ + 1)) f₂ ∈ (a (e₀ + 1)).1 := by
      rwa [← (sat.pow j).comap_eq (e₀ + 1) (e₀ + 1 + j) rfl]
    exact sumRangeLe (A := a (e₀ + 1)) h4 ⟨_, hmemImpl, rfl⟩
end Pair

end DetFinTwoValSuccTheory
end BinaryForms
end ArithmeticProofFramework
