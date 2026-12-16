module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointInfty
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.AppSub
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.MaximalIdealMembership

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.BinaryForms
namespace FinRotateCeilSubNatCastTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem arithmeticActionMembership_10 (t : Matrix κ ι K) {S : M.Sub Unit} {x : ι → M.W} (hx : x ∈ (piSubspace fun _ : ι => S).1) :
    arithmeticAction M.W t x ∈ (piSubspace fun _ : κ => S).1 := by
  refine (iffEquivIdentity _ _).2 fun j => ?_
  rw [show (fun _ : Unit => arithmeticAction M.W t x j) = ∑ i, t j i • fun _ : Unit => x i by
    funext; simp [arithmeticActionEqSum, Finset.sum_apply]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((iffEquivIdentity _ _).1 hx i)

theorem xMembership_23 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) {S : M.Sub Unit} {x : ι → M.W}
    (hx : arithmeticAction M.W t x ∈ (piSubspace fun _ : ι => S).1) : x ∈ (piSubspace fun _ : ι => S).1 := by
  have h := arithmeticActionMembership_10 t⁻¹ hx
  rwa [arithmeticActionIdentity_4, Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht), arithmeticActionEqEval] at h

theorem subBound_3 (t : Matrix κ ι K) (A : M.Sub ι) : rank (M := M) (A.map t) ≤ rank A := by
  linarith [rank_eq_rank_map_add_rank_inf_ker t A, valueNonneg_5 (A ⊓ SubmoduleSystem.Sub.comap t ⊥)]

theorem comapSubmoduleSupLeLe (t : Matrix κ ι K) {A : M.Sub ι} {B Z : M.Sub κ} (h : A.map t ≤ B ⊔ Z) :
    rank A ≤ rank (M := M) (A ⊓ Z.comap t) + rank B := by
  have h₂ := rank_eq_rank_map_add_rank_inf_ker t (A ⊓ Z.comap t)
  rw [SubmoduleSystem.Sub.comapSubmoduleIdentity_2, inf_assoc, inf_eq_right.2 (SubmoduleSystem.Sub.monotoneSetoid t bot_le)] at h₂
  linarith [rank_eq_rank_map_add_rank_inf_ker t A, rank_sup_add_rank_inf (A.map t) Z, rank_sup_add_rank_inf B Z, valueNonneg_5 (B ⊓ Z),
    powLePowLeftSuccLeSuccLe (sup_le h le_sup_right : A.map t ⊔ Z ≤ B ⊔ Z)]

theorem mulAddMulAssocLe {g g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K} (h : g 0 = c • g' 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) : submoduleInProof_28.maximalIdealMembership g A e ≤ submoduleInProof_28.maximalIdealMembership g' A e := by
  have hl : rowPolynomial g 0 = C c * rowPolynomial g' 0 := by
    simp only [rowPolynomial, congrFun h 0, congrFun h 1, Pi.smul_apply, smul_eq_mul, C_mul]; ring
  have hm := submoduleInProof_28.matrixBound_27 g hg' (A := A) (A' := A) LinearMap.id (e := e) (e' := e) id
    (fun i r hir => hA hir) fun i hi => ⟨C c ^ i * rowPolynomial g 1 ^ (e - 1 - i), submoduleInProof_28.degreeLtE ?_, ?_⟩
  · rwa [submoduleInProof_28.matrixEqOne_23, SubmoduleSystem.Sub.matrixEqS] at hm
  · refine (natDegree_mul_le.trans ?_).trans_lt (show e - 1 - i < e - id i by simp; omega)
    rw [← C_pow, natDegree_C, zero_add]
    exact submoduleInProof_28.natDegreeLeN g 1 _
  · rw [LinearMap.id_apply, submoduleInProof_28.linearIndependentMemSubmodule, hl, mul_pow, id]; ring

theorem rangeBound_14 {a : GradedFamily M} {p : K × K} (hp : p ≠ 0)
    (h : ∀ e, (a (e + 1)).comap (linearMulMatrix p.2 (-p.1) e) ≤ a e) (e : ℕ) :
    rank (a e) ≤ ∑ r ∈ Finset.range e, rank (M := M) ((a (r + 1)).map (monomialRow p (r + 1))) := by
  induction e with
  | zero => simp [show a 0 = ⊥ from Subtype.ext Submodule.eq_bot_of_subsingleton, FiniteMassSubmoduleSystem.rank_bot]
  | succ e ih =>
    have hk : a (e + 1) ⊓ comap (monomialRow p (e + 1)) ⊥ =
        (comap (linearMulMatrix p.2 (-p.1) e) (a (e + 1))).map (linearMulMatrix p.2 (-p.1) e) := by
      rw [submoduleSystemSub_2 hp, inf_comm, ← SubmoduleSystem.Sub.comapSubmoduleIdentity_2, top_inf_eq]
    have h₁ := rank_eq_rank_map_add_rank_inf_ker (monomialRow p (e + 1)) (a (e + 1))
    rw [hk] at h₁
    rw [Finset.sum_range_succ]
    linarith [subBound_3 (linearMulMatrix p.2 (-p.1) e) (comap (linearMulMatrix p.2 (-p.1) e) (a (e + 1))),
      powLePowLeftSuccLeSuccLe (h e)]

theorem mulEqEval_2 (s : K) {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') :
    monomialRow (s, 1) e' * polyMulMatrix q e e' = q.eval s • monomialRow (s, 1) e := by
  ext u i
  have hd : (q * X ^ (i : ℕ)).natDegree < e' :=
    (natDegree_mul_le.trans (by rw [natDegree_X_pow])).trans_lt (by omega)
  have hs : ∑ r : Fin e', s ^ (r : ℕ) * (q * X ^ (i : ℕ)).coeff r = (q * X ^ (i : ℕ)).eval s := by
    simp [eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range, mul_comm]
  simp only [Matrix.mul_apply, monomialRow, polyMulMatrix, one_pow, mul_one, Matrix.smul_apply, smul_eq_mul]
  rw [hs, eval_mul, eval_pow, eval_X]

variable {k : ℕ} (D : Data M k)

def matrixMatrix_14 (i : ℕ) : K[X] := ∏ v, rowPolynomial (D.g v) 0 ^ i

theorem natDegreeLeCard (s : Finset (Fin k)) (i : ℕ) : (∏ v ∈ s, rowPolynomial (D.g v) 0 ^ i).natDegree ≤ s.card * i := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul _ _ _ fun v _ => submoduleInProof_28.natDegreeLeN (D.g v) 0 i

theorem natDegreeLeMul (i : ℕ) : (matrixMatrix_14 D i).natDegree ≤ k * i := by
  simpa [matrixMatrix_14] using natDegreeLeCard D Finset.univ i

def mapDomainEqDegree (S : M.Sub Unit) (i : ℕ) : GradedFamily M := fun e =>
  (D.sections (k * i + e) ⊓ piSubspace fun _ => S).comap (polyMulMatrix (matrixMatrix_14 D i) e (k * i + e))

theorem xMembership_17 {S : M.Sub Unit} {i e : ℕ} {x : Fin e → M.W} (hS : x ∈ (piSubspace fun _ => S).1)
    (hx : ∀ v, x ∈ (submoduleInProof_28.maximalIdealMembership (D.g v) (fun r => (D.z v).step (D.R v - (i + r : ℕ))) e).1) : x ∈ (mapDomainEqDegree D S i e).1 := by
  refine Submodule.mem_inf.2 ⟨?_, arithmeticActionMembership_10 _ hS⟩
  rw [Data.sections, ← Finset.inf_univ_eq_iInf, SubmoduleSystem.Sub.infIdentity, Finset.inf_univ_eq_iInf,
    Submodule.mem_iInf]
  intro v
  have hle := submoduleInProof_28.matrixBound_27 (D.g v) (D.det v)
    (A := fun r => (D.z v).step (D.R v - (i + r : ℕ)))
    (A' := fun j : ℕ => (D.z v).step (D.R v - j))
    (LinearMap.mulLeft K (matrixMatrix_14 D i)) (e := e) (e' := k * i + e) (fun r => i + r)
    (fun r j hj => (D.z v).anti (by gcongr))
    fun r hr => ⟨(∏ w ∈ Finset.univ.erase v, rowPolynomial (D.g w) 0 ^ i) * rowPolynomial (D.g v) 1 ^ (e - 1 - r),
      submoduleInProof_28.degreeLtE ?_, ?_⟩
  · exact hle ⟨x, hx v, rfl⟩
  · refine (natDegree_mul_le.trans (add_le_add (natDegreeLeCard D _ i)
      (submoduleInProof_28.natDegreeLeN (D.g v) 1 _))).trans_lt ?_
    have := Nat.le_mul_of_pos_left i v.pos
    simp [Nat.sub_one_mul]
    omega
  · rw [LinearMap.mulLeft_apply, matrixMatrix_14, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), submoduleInProof_28.linearIndependentMemSubmodule,
      pow_add]; ring

private theorem matrixIdentity_908 {u v : K[X]} {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e') :
    polyMulMatrix v e' e'' * polyMulMatrix u e e' = polyMulMatrix (v * u) e e'' := by
  rw [submoduleInProof_28.matrixIdentity_180, submoduleInProof_28.matrixIdentity_180, submoduleInProof_28.matrixIdentity_180,
    submoduleInProof_28.matrixIdentity_164 _ _ _ fun i hi => submoduleInProof_28.degreeStrictBound le_rfl (submoduleInProof_28.degreeLtE_2 hi) h, LinearMap.mulLeft_mul]

variable [Infinite K]

theorem evalNeZero_10 : ∃ s : K, ∀ v, (rowPolynomial (D.g v) 0).eval s ≠ 0 := by
  have hNeInProof : ∏ v, rowPolynomial (D.g v) 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ hvImpl => D.det v (by
    have h₀ := congrArg (coeff · 0) hvImpl
    have h₁ := congrArg (coeff · 1) hvImpl
    simp [rowPolynomial] at h₀ h₁
    simp [Matrix.det_fin_two, h₀, h₁])
  by_contra! h
  exact hNeInProof (Polynomial.funext fun s => by simpa [eval_prod, Finset.prod_eq_zero_iff] using h s)

theorem rangeBound_17 (S : M.Sub Unit) (i : ℕ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    rank (mapDomainEqDegree D S i e) ≤ ∑ r ∈ Finset.range e, rank (M := M) (S ⊓ (D.saturatedFiltration.fiber p).step (D.sumR - (k * i + r : ℕ))) := by
  obtain ⟨s, hs⟩ := evalNeZero_10 D
  have hq : ((s, 1) : K × K) ≠ 0 := by simp
  have hP : (matrixMatrix_14 D i).eval s ≠ 0 := by simp [matrixMatrix_14, eval_prod, Finset.prod_eq_zero_iff, pow_eq_zero_iff', hs]
  have hoff : D.subalgebraMvPolynomial (-s, -1) := ⟨by simp,
    fun v hvImpl => hs v (by
      simp only [Data.natDegreeNeEval] at hvImpl
      simp [rowPolynomial]
      linear_combination -hvImpl)⟩
  have hsatImpl : ∀ e, (mapDomainEqDegree D S i (e + 1)).comap (linearMulMatrix 1 (-s) e) ≤ mapDomainEqDegree D S i e := fun e => by
    have hc : polyMulMatrix (matrixMatrix_14 D i) (e + 1) (k * i + e + 1) * linearMulMatrix 1 (-s) e =
        linearMulMatrix 1 (-s) (k * i + e) * polyMulMatrix (matrixMatrix_14 D i) e (k * i + e) := by
      rw [matrixIdentity_30, matrixIdentity_30,
        matrixIdentity_908 _ (by linarith [natDegree_linear_le (a := (1 : K)) (b := -s)]),
        matrixIdentity_908 _ (by linarith [natDegreeLeMul D i]), mul_comm (matrixMatrix_14 D i)]
    rw [mapDomainEqDegree, mapDomainEqDegree, ← add_assoc, SubmoduleSystem.Sub.comapEqV, hc, ← SubmoduleSystem.Sub.comapEqV, SubmoduleSystem.Sub.comapSubmoduleIdentity_3,
      D.comapSubmoduleIdentity_5 hoff,
      GradedFamily.famGt_2 S 1 (-s) (k * i + e) fun h => one_ne_zero (congrArg Prod.fst h)]
  refine (rangeBound_14 hq hsatImpl e).trans (Finset.sum_le_sum fun r _ => ?_)
  set n := k * i + (r + 1) with hn
  set b : SaturatedFamily M := (D.saturatedHull n).degreeOfLeN (SaturatedFamily.const S)
  have hvalImpl : (mapDomainEqDegree D S i (r + 1)).map (monomialRow (s, 1) (r + 1)) ≤ b.fiber (s, 1) := by
    refine le_trans ?_ (le_iSup (fun e => (b.b e).map (monomialRow (s, 1) e)) n)
    rintro _ ⟨f, hf, rfl⟩
    rw [← inv_smul_smul₀ hP (arithmeticAction M.W (monomialRow (s, 1) (r + 1)) f), ← actIdentity,
      ← mulEqEval_2 s (by linarith [natDegreeLeMul D i] : r + 1 + _ ≤ n), ← arithmeticActionIdentity_4]
    exact Submodule.smul_mem _ _ ⟨_, (inf_le_inf_right _ (D.leRflMonotoneLe le_rfl) : D.sections n ⊓ _ ≤ _) hf, rfl⟩
  have hSLeUniv : b.fiber p ≤ S ⊓ (D.saturatedFiltration.fiber p).step (D.sumR - (k * i + r : ℕ)) := by
    have hidx : D.sectionCoeffCountAt ((D.sumR : ℝ) - ((k * i + r : ℕ) : ℝ)) = n := by
      rw [Data.sectionCoeffCountAt, Int.ceil_sub_natCast, Int.ceil_natCast]
      omega
    rw [D.stepIdentity_4, hidx, inf_comm]
    exact le_inf (SaturatedFamily.iSupMonoSubmoduleSystemLe (SaturatedFamily.iffIffConst.2 fun _ => inf_le_left) p)
      ((SaturatedFamily.iSupMonoSubmoduleSystemLe (SaturatedFamily.iffIffConst.2 fun _ => inf_le_right) p).trans (SaturatedFamily.constEqS S p).le)
  calc _ ≤ rank (b.fiber (s, 1)) := powLePowLeftSuccLeSuccLe hvalImpl
    _ = rank (b.fiber p) := by rw [SaturatedFamily.tendstoNhdsUniqueEq b hq, SaturatedFamily.tendstoNhdsUniqueEq b hp]
    _ ≤ _ := powLePowLeftSuccLeSuccLe hSLeUniv

end FinRotateCeilSubNatCastTheory
end ArithmeticProofFramework.BinaryForms
