module
public import P.BinaryFormInterpolation.RationalMapPullbacks.GenFam
public import P.BinaryFormInterpolation.RationalMapPullbacks.CEqZero
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SatTendstoAtTopCiSup
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoCofinite
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinLSeries.SubalgebraAbsoluteValueCondition
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open ArithmeticProofFramework.BinaryForms.ComapEqTruncTheory ArithmeticProofFramework.BinaryForms.ValCastSuccValSuccTheory

section Helpers

variable {K : Type} [Field K]

theorem cNeMatrixIdentity_2 {x y : K} (h : (x, y) ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ((y, x) : K × K) = c • homogeneousCoords (matrixIdentity_3 x y) := by
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := fun hy => h (by simp [hy])
    refine ⟨y, hy, ?_⟩
    simp [matrixIdentity_3, homogeneousCoords]
  · refine ⟨x, hx, ?_⟩
    simp only [matrixIdentity_3, hx, ite_false, homogeneousCoords, OnePoint.elim_some, Prod.smul_mk, smul_eq_mul, mul_one]
    rw [mul_div_cancel₀ _ hx]

theorem matrixEqElim_4 {ι : Type} [Fintype ι] (f : ι → K[X]) {e : ℕ} (hf : ∀ j, (f j).natDegree < e)
    (s : OnePoint K) (j : ι) :
    (monomialRow (homogeneousCoords s) e * detNeZero_2 f e) () j = s.elim ((f j).coeff (e - 1)) fun a => (f j).eval a := by
  simp only [Matrix.mul_apply, monomialRow, detNeZero_2]
  induction s using OnePoint.rec with
  | infty =>
    simp only [homogeneousCoords, OnePoint.elim_infty, one_pow, one_mul]
    have he : 0 < e := (Nat.zero_le _).trans_lt (hf j)
    rw [Finset.sum_eq_single (⟨e - 1, by omega⟩ : Fin e)]
    · simp
    · intro i _ hi
      have h0 : e - 1 - (i : ℕ) ≠ 0 := by
        intro h0
        apply hi
        ext
        simp only
        omega
      simp [zero_pow h0]
    · simp
  | coe a =>
    simp only [homogeneousCoords, OnePoint.elim_some, one_pow, mul_one]
    rw [eval_eq_sum_range' (hf j), ← Fin.sum_univ_eq_sum_range (fun i => (f j).coeff i * a ^ i)]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem submoduleSystemIdentity_3 {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] {c : K} (hc : c ≠ 0)
    (t : Matrix κ ι K) (A : M.Sub ι) : A.map (c • t) = A.map t := by
  have key : ∀ (d : K) (t' : Matrix κ ι K), A.map (d • t') ≤ A.map t' := by
    intro d t'
    rw [SubmoduleSystem.Sub.iffIffConst]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
    refine SubmoduleSystem.Sub.specIffTop.2 ⟨d • x, A.1.smul_mem d hx, ?_⟩
    rw [actIdentity, map_smul]
  refine le_antisymm (key c t) ?_
  calc A.map t = A.map (c⁻¹ • c • t) := by rw [inv_smul_smul₀ hc]
    _ ≤ A.map (c • t) := key _ _

theorem submoduleSystemEqBot_9 {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {T : Matrix κ ι K} (hT : ∀ c, Matrix.mulVec T c = 0 → c = 0) : SubmoduleSystem.Sub.comap T (⊥ : M.Sub κ) = ⊥ := by
  have hkerImpl : LinearMap.ker (Matrix.toLin' T) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => hT c (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' T) hkerImpl
  have hL : LinearMap.toMatrix' g * T = 1 := by
    have h := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at h
  apply SubmoduleSystem.Sub.ext
  intro x
  simp only [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot]
  constructor
  · intro hx
    have h := congrArg (arithmeticAction M.W (LinearMap.toMatrix' g)) hx
    rwa [← arithmeticActionIdentity, hL, arithmeticActionEqEval, map_zero] at h
  · rintro rfl
    exact map_zero _

end Helpers

section Subst

variable {K : Type} [Field K] {F G : K[X]}

theorem mvPolynomialLeTotalDegree_17 (n i : ℕ) :
    (G ^ i * F ^ (n - 1 - i)).natDegree ≤ i * maxNatDegree F G + (n - 1 - i) * maxNatDegree F G :=
  natDegree_mul_le.trans (add_le_add (natDegree_pow_le_of_le _ (le_max_right _ _))
    (natDegree_pow_le_of_le _ (le_max_left _ _)))

theorem natDegreeLeMul_3 {n i : ℕ} (hi : i < n) :
    (G ^ i * F ^ (n - 1 - i)).natDegree ≤ maxNatDegree F G * (n - 1) := by
  refine (mvPolynomialLeTotalDegree_17 n i).trans (le_of_eq ?_)
  rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]

theorem evalNeZero_50 (hFG : IsCoprime F G) (a : K) : (F.eval a, G.eval a) ≠ 0 := by
  obtain ⟨p, q, hpq⟩ := hFG
  intro h
  have h1 : F.eval a = 0 := congrArg Prod.fst h
  have h2 : G.eval a = 0 := congrArg Prod.snd h
  have := congrArg (eval a) hpq
  simp [eval_add, eval_mul, h1, h2] at this

theorem coeffNeZero_21 (hδ : 1 ≤ maxNatDegree F G) : (F.coeff (maxNatDegree F G), G.coeff (maxNatDegree F G)) ≠ 0 := by
  intro h
  have h1 : F.coeff (maxNatDegree F G) = 0 := congrArg Prod.fst h
  have h2 : G.coeff (maxNatDegree F G) = 0 := congrArg Prod.snd h
  rcases le_total G.natDegree F.natDegree with hle | hle
  · have hd : maxNatDegree F G = F.natDegree := max_eq_left hle
    have hF : F ≠ 0 := by rintro rfl; simp [hd] at hδ
    rw [hd] at h1
    exact leadingCoeff_ne_zero.2 hF h1
  · have hd : maxNatDegree F G = G.natDegree := max_eq_right hle
    have hG : G ≠ 0 := by rintro rfl; simp [hd] at hδ
    rw [hd] at h2
    exact leadingCoeff_ne_zero.2 hG h2

theorem cNeMatrix_2 (hFG : IsCoprime F G) (hδ : 1 ≤ maxNatDegree F G) (s : OnePoint K) {n e : ℕ} {u : K[X]}
    (hu : u.natDegree + (maxNatDegree F G * (n - 1) + 1) ≤ e) :
    ∃ c : K, (s.elim (u.coeff (e - (maxNatDegree F G * (n - 1) + 1))) (fun a => u.eval a) ≠ 0 → c ≠ 0) ∧
      monomialRow (homogeneousCoords s) e * polyMulMatrix u (maxNatDegree F G * (n - 1) + 1) e * matrixInProof_367 F G (maxNatDegree F G) n =
        c • monomialRow (homogeneousCoords (onePoint_4 F G s)) n := by
  have hS : matrixInProof_367 F G (maxNatDegree F G) n =
      detNeZero_2 (fun i : Fin n => G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))) (maxNatDegree F G * (n - 1) + 1) := rfl
  rw [Matrix.mul_assoc, hS, mulIdentity_126 u (fun i => Nat.lt_succ_of_le (natDegreeLeMul_3 i.2)) e]
  have hdegImpl : ∀ i : Fin n, (u * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))).natDegree < e := fun i =>
    natDegree_mul_le.trans_lt (by have := natDegreeLeMul_3 (F := F) (G := G) i.2; omega)
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨w, hw, hptImpl⟩ := cNeMatrixIdentity_2 (coeffNeZero_21 hδ)
    refine ⟨u.coeff (e - (maxNatDegree F G * (n - 1) + 1)) * w ^ (n - 1),
      fun h => mul_ne_zero (by simpa using h) (pow_ne_zero _ hw), ?_⟩
    have hlv : onePoint_4 F G OnePoint.infty = matrixIdentity_3 (F.coeff (maxNatDegree F G)) (G.coeff (maxNatDegree F G)) := rfl
    rw [hlv]
    ext ⟨⟩ i
    have mulLeAdd := congrArg (fun p => monomialRow p n () i) hptImpl
    simp only [powIdentity_78, Matrix.smul_apply, smul_eq_mul] at mulLeAdd
    rw [matrixEqElim_4 _ hdegImpl, OnePoint.elim_infty, Matrix.smul_apply, smul_eq_mul]
    have hi : (i : ℕ) < n := i.2
    have hsum : (i : ℕ) * maxNatDegree F G + (n - 1 - i) * maxNatDegree F G = maxNatDegree F G * (n - 1) := by
      rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]
    have he1 : e - 1 = (e - (maxNatDegree F G * (n - 1) + 1)) + ((i : ℕ) * maxNatDegree F G + (n - 1 - i) * maxNatDegree F G) := by
      rw [hsum]
      omega
    have differentiableAtInProof_33 : G.natDegree ≤ maxNatDegree F G := le_max_right _ _
    have finiteDimensionalInProof_43 : F.natDegree ≤ maxNatDegree F G := le_max_left _ _
    rw [he1, coeff_mul_add_eq_of_natDegree_le (by omega) (mvPolynomialLeTotalDegree_17 n i),
      coeff_mul_add_eq_of_natDegree_le (natDegree_pow_le_of_le _ differentiableAtInProof_33) (natDegree_pow_le_of_le _ finiteDimensionalInProof_43),
      coeff_pow_of_natDegree_le differentiableAtInProof_33, coeff_pow_of_natDegree_le finiteDimensionalInProof_43]
    have hCoeffIdentity_28 : G.coeff (maxNatDegree F G) ^ (i : ℕ) * F.coeff (maxNatDegree F G) ^ (n - 1 - (i : ℕ)) =
        w ^ (n - 1) * monomialRow (homogeneousCoords (matrixIdentity_3 (F.coeff (maxNatDegree F G)) (G.coeff (maxNatDegree F G)))) n () i := mulLeAdd
    rw [hCoeffIdentity_28]
    ring
  | coe a =>
    obtain ⟨w, hw, hptImpl⟩ := cNeMatrixIdentity_2 (evalNeZero_50 hFG a)
    refine ⟨u.eval a * w ^ (n - 1), fun h => mul_ne_zero (by simpa using h) (pow_ne_zero _ hw), ?_⟩
    have hlv : onePoint_4 F G (a : OnePoint K) = matrixIdentity_3 (F.eval a) (G.eval a) := rfl
    rw [hlv]
    ext ⟨⟩ i
    have mulLeAdd := congrArg (fun p => monomialRow p n () i) hptImpl
    simp only [powIdentity_78, Matrix.smul_apply, smul_eq_mul] at mulLeAdd
    rw [matrixEqElim_4 _ hdegImpl, OnePoint.elim_some, Matrix.smul_apply, smul_eq_mul]
    have hCoeffIdentity_28 : G.eval a ^ (i : ℕ) * F.eval a ^ (n - 1 - (i : ℕ)) =
        w ^ (n - 1) * monomialRow (homogeneousCoords (matrixIdentity_3 (F.eval a) (G.eval a))) n () i := mulLeAdd
    rw [eval_mul, eval_mul, eval_pow, eval_pow, hCoeffIdentity_28]
    ring

end Subst

section Family

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {F G : K[X]}

theorem matrixLeOnePoint (hFG : IsCoprime F G) (hδ : 1 ≤ maxNatDegree F G) (𝔟 : SaturatedFamily M) (s : OnePoint K)
    (e : ℕ) : (famInProof_20 F G (maxNatDegree F G) 𝔟.b e).map (monomialRow (homogeneousCoords s) e) ≤ 𝔟.fiber (homogeneousCoords (onePoint_4 F G s)) := by
  unfold famInProof_20
  rw [FiniteMassSubmoduleSystem.submoduleSystemEqSub]
  refine iSup_le fun n => ?_
  rw [FiniteMassSubmoduleSystem.submoduleSystemEqSub]
  refine iSup_le fun u => ?_
  rw [FiniteMassSubmoduleSystem.submoduleSystemEqSub]
  refine iSup_le fun hu => ?_
  obtain ⟨c, -, hc⟩ := cNeMatrix_2 hFG hδ s hu
  rw [SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.hIdentity, hc]
  by_cases hc0 : c = 0
  · rw [hc0, zero_smul, SubmoduleSystem.Sub.matrixEqBot]
    exact bot_le
  · rw [submoduleSystemIdentity_3 hc0]
    exact le_iSup (fun m => (𝔟.b m).map (monomialRow (homogeneousCoords (onePoint_4 F G s)) m)) n

theorem matrixBound_246 (hFG : IsCoprime F G) (hδ : 1 ≤ maxNatDegree F G) (𝔟 : SaturatedFamily M) (s : OnePoint K)
    (n : ℕ) : (𝔟.b n).map (monomialRow (homogeneousCoords (onePoint_4 F G s)) n) ≤
      (famInProof_20 F G (maxNatDegree F G) 𝔟.b (maxNatDegree F G * (n - 1) + 1)).map
        (monomialRow (homogeneousCoords s) (maxNatDegree F G * (n - 1) + 1)) := by
  have hu : (1 : K[X]).natDegree + (maxNatDegree F G * (n - 1) + 1) ≤ maxNatDegree F G * (n - 1) + 1 := by simp
  obtain ⟨c, hc0, hc⟩ := cNeMatrix_2 hFG hδ s hu
  have hCoeffEqPosOfNeZero : c ≠ 0 := hc0 (by induction s using OnePoint.rec <;> simp)
  have hmem : ((𝔟.b n).map (matrixInProof_367 F G (maxNatDegree F G) n)).map (polyMulMatrix 1 (maxNatDegree F G * (n - 1) + 1)
      (maxNatDegree F G * (n - 1) + 1)) ≤ famInProof_20 F G (maxNatDegree F G) 𝔟.b (maxNatDegree F G * (n - 1) + 1) :=
    le_iSup_of_le n (le_iSup_of_le (1 : K[X]) (le_iSup_of_le hu le_rfl))
  refine le_trans ?_ (SubmoduleSystem.Sub.monoIdentity _ hmem)
  rw [SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.hIdentity, hc, submoduleSystemIdentity_3 hCoeffEqPosOfNeZero]

theorem cEqZero_28 (hFG : IsCoprime F G) (hδ : 1 ≤ maxNatDegree F G) {n e : ℕ} (he : maxNatDegree F G * n ≤ e)
    (c : Fin n × Fin (maxNatDegree F G) → K)
    (hc : Matrix.mulVec (detNeZero_2 (fun p : Fin n × Fin (maxNatDegree F G) =>
      X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))) e) c = 0) : c = 0 := by
  have hdegImpl : ∀ p : Fin n × Fin (maxNatDegree F G),
      (X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))).natDegree < e := by
    intro p
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_pow]
    have h1 := natDegreeLeMul_3 (F := F) (G := G) p.1.2
    have h2 : maxNatDegree F G * (n - 1) + maxNatDegree F G = maxNatDegree F G * n := by
      rw [← Nat.mul_succ]
      congr 1
      have := p.1.2
      omega
    have := p.2.2
    omega
  have aevalEqEvalEval : ∑ r : Fin (maxNatDegree F G), X ^ (r : ℕ) *
      ∑ i : Fin n, C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)) = 0 := by
    ext k
    rw [coeff_zero]
    have hcoeff : (∑ r : Fin (maxNatDegree F G), X ^ (r : ℕ) *
        ∑ i : Fin n, C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))).coeff k =
        ∑ p : Fin n × Fin (maxNatDegree F G),
          (X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))).coeff k * c p := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, finsetSum_coeff]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, finsetSum_coeff]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show X ^ (r : ℕ) * (C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))) =
        C (c (i, r)) * (X ^ (r : ℕ) * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))) by ring, coeff_C_mul, mul_comm]
    rw [hcoeff]
    by_cases hk : k < e
    · have := congrFun hc ⟨k, hk⟩
      simpa [Matrix.mulVec, dotProduct, detNeZero_2] using this
    · refine Finset.sum_eq_zero fun p _ => ?_
      rw [coeff_eq_zero_of_natDegree_lt (by have := hdegImpl p; omega), zero_mul]
  have h := cEqZero_15 hFG hδ (fun r i => c (i, r)) aevalEqEvalEval
  funext p
  exact congrFun (congrFun h p.2) p.1

theorem mulBoundInProof_304 (hFG : IsCoprime F G) (hδ : 1 ≤ maxNatDegree F G) (b : GradedFamily M) {n e : ℕ}
    (he : maxNatDegree F G * n ≤ e) : (maxNatDegree F G : ℝ) * FiniteMassSubmoduleSystem.rank (b n) ≤ FiniteMassSubmoduleSystem.rank (famInProof_20 F G (maxNatDegree F G) b e) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [valueEqZero_77, mul_zero]
    exact ENNReal.toReal_nonneg
  set T := detNeZero_2 (fun p : Fin n × Fin (maxNatDegree F G) =>
    X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))) e with hT
  have hcol : ∀ r : Fin (maxNatDegree F G), polyMulMatrix (X ^ (r : ℕ)) (maxNatDegree F G * (n - 1) + 1) e * matrixInProof_367 F G (maxNatDegree F G) n =
      detNeZero_2 (fun i : Fin n => X ^ (r : ℕ) * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))) e := fun r =>
    mulIdentity_126 _ (fun i => Nat.lt_succ_of_le (natDegreeLeMul_3 i.2)) e
  have hle : (SubmoduleSystem.Sub.pi fun _ : Fin (maxNatDegree F G) => b n).map T ≤ famInProof_20 F G (maxNatDegree F G) b e := by
    rw [SubmoduleSystem.Sub.iffIffConst]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
    have hx' := SubmoduleSystem.Sub.submoduleSystemIff.1 hx
    have hsplit : arithmeticAction M.W T x = ∑ r : Fin (maxNatDegree F G),
        arithmeticAction M.W (polyMulMatrix (X ^ (r : ℕ)) (maxNatDegree F G * (n - 1) + 1) e * matrixInProof_367 F G (maxNatDegree F G) n)
          (fun i => x (i, r)) := by
      simp_rw [hcol]
      funext k
      simp only [hT, arithmeticActionEqSum, Finset.sum_apply, detNeZero_2, Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [hsplit]
    refine Submodule.sum_mem _ fun r _ => ?_
    have hdegImpl : (X ^ (r : ℕ) : K[X]).natDegree + (maxNatDegree F G * (n - 1) + 1) ≤ e := by
      rw [natDegree_X_pow]
      have h2 : maxNatDegree F G * (n - 1) + maxNatDegree F G = maxNatDegree F G * n := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      have := r.2
      omega
    have hsub : ((b n).map (matrixInProof_367 F G (maxNatDegree F G) n)).map (polyMulMatrix (X ^ (r : ℕ)) (maxNatDegree F G * (n - 1) + 1) e) ≤
        famInProof_20 F G (maxNatDegree F G) b e :=
      le_iSup_of_le n (le_iSup_of_le (X ^ (r : ℕ)) (le_iSup_of_le hdegImpl le_rfl))
    refine SubmoduleSystem.Sub.iffIffConst.1 hsub ?_
    rw [SubmoduleSystem.Sub.hIdentity]
    exact SubmoduleSystem.Sub.specIffTop.2 ⟨_, hx' r, rfl⟩
  have hkerImpl : SubmoduleSystem.Sub.comap T (⊥ : M.Sub (Fin e)) = ⊥ :=
    submoduleSystemEqBot_9 fun c hc => cEqZero_28 hFG hδ he c hc
  have hlg := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker T (SubmoduleSystem.Sub.pi fun _ : Fin (maxNatDegree F G) => b n)
  rw [hkerImpl, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero, FiniteMassSubmoduleSystem.submoduleSystemEqSum] at hlg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlg
  rw [hlg]
  exact FiniteMassSubmoduleSystem.strictMono_rank.monotone hle

end Family

section Main

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {F G : K[X]} {𝔟 : SaturatedFamily M}

theorem onePointInftyLe (hFG : IsCoprime F G) (hδ : 1 ≤ maxNatDegree F G) (hConstBound : 𝔟.HasFiniteDegree) :
    (genFam F G (maxNatDegree F G) 𝔟).HasFiniteDegree ∧ (genFam F G (maxNatDegree F G) 𝔟).rank = 𝔟.rank ∧
      ∀ e, famInProof_20 F G (maxNatDegree F G) 𝔟.b e ≤ (genFam F G (maxNatDegree F G) 𝔟).b e := by
  have hENNRealIdentity_5 : 0 ≤ 𝔟.rank := by
    rw [← 𝔟.tendstoNhdsUniqueEq (valueNeZero_4 (OnePoint.infty : OnePoint K))]
    exact ENNReal.toReal_nonneg
  have torsionPoints : ∀ n : ℕ, (n : ℝ) * 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔟.b n) ≤ 𝔟.degree := fun n => le_ciSup hConstBound n
  have hValueNonneg : (0 : ℝ) ≤ maxNatDegree F G := Nat.cast_nonneg _
  obtain ⟨h1, h2, -, h4, -⟩ := SaturatedFamily.genBound_3 (famInProof_32 F G (maxNatDegree F G) 𝔟.b) 𝔟.rank
    (maxNatDegree F G * (𝔟.degree + 𝔟.rank))
    (fun s e => (FiniteMassSubmoduleSystem.strictMono_rank.monotone (matrixLeOnePoint hFG hδ 𝔟 s e)).trans
      (𝔟.tendstoNhdsUniqueEq (valueNeZero_4 _)).le)
    (fun e => by
      have hq := mulBoundInProof_304 hFG hδ 𝔟.b (Nat.mul_div_le e (maxNatDegree F G))
      have hd := torsionPoints (e / maxNatDegree F G)
      have hlt : (e : ℝ) < maxNatDegree F G * ((e / maxNatDegree F G : ℕ) + 1 : ℝ) := by
        exact_mod_cast Nat.lt_mul_div_succ e (by omega)
      nlinarith [mul_le_mul_of_nonneg_left hd hValueNonneg, mul_le_mul_of_nonneg_right hlt.le hENNRealIdentity_5])
  exact ⟨h1, h2, h4⟩

theorem genFam_2 (hFG : IsCoprime F G) (hδ : 1 ≤ maxNatDegree F G) (hConstBound : 𝔟.HasFiniteDegree) :
    (genFam F G (maxNatDegree F G) 𝔟).HasFiniteDegree :=
  (onePointInftyLe hFG hδ hConstBound).1

theorem genFamIdentity (hFG : IsCoprime F G) (hδ : 1 ≤ maxNatDegree F G) (hConstBound : 𝔟.HasFiniteDegree) :
    (genFam F G (maxNatDegree F G) 𝔟).rank = 𝔟.rank :=
  (onePointInftyLe hFG hδ hConstBound).2.1

theorem onePointIdentity_33 (hFG : IsCoprime F G) (hδ : 1 ≤ maxNatDegree F G) (hConstBound : 𝔟.HasFiniteDegree) (s : OnePoint K) :
    (genFam F G (maxNatDegree F G) 𝔟).fiber (homogeneousCoords s) = 𝔟.fiber (homogeneousCoords (onePoint_4 F G s)) := by
  obtain ⟨-, hrk, hle⟩ := onePointInftyLe hFG hδ hConstBound
  have hgeImpl : 𝔟.fiber (homogeneousCoords (onePoint_4 F G s)) ≤ (genFam F G (maxNatDegree F G) 𝔟).fiber (homogeneousCoords s) := by
    refine iSup_le fun n => (matrixBound_246 hFG hδ 𝔟 s n).trans
      ((SubmoduleSystem.Sub.monoIdentity _ (hle _)).trans ?_)
    exact le_iSup (fun e => ((genFam F G (maxNatDegree F G) 𝔟).b e).map (monomialRow (homogeneousCoords s) e)) _
  have heq : FiniteMassSubmoduleSystem.rank ((genFam F G (maxNatDegree F G) 𝔟).fiber (homogeneousCoords s)) = FiniteMassSubmoduleSystem.rank (𝔟.fiber (homogeneousCoords (onePoint_4 F G s))) := by
    rw [SaturatedFamily.tendstoNhdsUniqueEq _ (valueNeZero_4 _), SaturatedFamily.tendstoNhdsUniqueEq _ (valueNeZero_4 _), hrk]
  by_contra hNeInProof
  exact (FiniteMassSubmoduleSystem.strictMono_rank (lt_of_le_of_ne hgeImpl (Ne.symm hNeInProof))).ne heq.symm

theorem mulBoundInProof_233 (hFG : IsCoprime F G) (hδ : 1 ≤ maxNatDegree F G) (hConstBound : 𝔟.HasFiniteDegree) :
    (genFam F G (maxNatDegree F G) 𝔟).degree ≤ maxNatDegree F G * 𝔟.degree := by
  obtain ⟨-, hrk, hle⟩ := onePointInftyLe hFG hδ hConstBound
  have hValueNonneg : (0 : ℝ) ≤ maxNatDegree F G := Nat.cast_nonneg _
  refine ciSup_le fun e => ?_
  refine ((genFam F G (maxNatDegree F G) 𝔟).monotoneGtMul (Nat.le_mul_of_pos_left e hδ)).trans ?_
  have h1 : FiniteMassSubmoduleSystem.rank (famInProof_20 F G (maxNatDegree F G) 𝔟.b (maxNatDegree F G * e)) ≤
      FiniteMassSubmoduleSystem.rank ((genFam F G (maxNatDegree F G) 𝔟).b (maxNatDegree F G * e)) := FiniteMassSubmoduleSystem.strictMono_rank.monotone (hle _)
  have h2 := mulBoundInProof_304 hFG hδ 𝔟.b (le_refl (maxNatDegree F G * e))
  have h3 : (e : ℝ) * 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔟.b e) ≤ 𝔟.degree := le_ciSup hConstBound e
  have h4 := mul_le_mul_of_nonneg_left h3 hValueNonneg
  simp only [hrk, Nat.cast_mul]
  nlinarith

end Main

end ArtinLSeries.SubalgebraAbsoluteValueCondition
