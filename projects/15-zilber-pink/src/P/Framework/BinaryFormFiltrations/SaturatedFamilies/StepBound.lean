module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoCofinite
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.MaximalIdealMembership
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
namespace AntiSumRangeSuccTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (D : Data M k)

theorem comapDistinctEqAdd (j : ℕ) : D.sectionCoeffCountAt (D.sumR - j) = j + 1 := by
  simp [Data.sectionCoeffCountAt]

theorem valueNeZero_82 (v : Fin k) : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h =>
  D.det v (by simp_all [Prod.ext_iff, Matrix.det_fin_two])

private theorem succPowSucc_35 {α β : K} (h : (α, β) ≠ 0) (n : ℕ) :
    ValCastSuccValSuccTheory.ConsDirectedCases ((C α * X + C β) ^ n) n := by
  induction n with
  | zero => exact ValCastSuccValSuccTheory.ConsDirectedCases.one
  | succ n ih => exact pow_succ' (C α * X + C β) n ▸ ValCastSuccValSuccTheory.ConsDirectedCases.cons h ih

private theorem comapSubmoduleIdentity_103 {a : GradedFamily M} (ha : a.IsSaturated) {q : K[X]} {m : ℕ} (hq : ValCastSuccValSuccTheory.ConsDirectedCases q m)
    (n : ℕ) : (a (n + m)).comap (polyMulMatrix q n (n + m)) = a n := by
  induction hq with
  | one =>
    show (a n).comap (polyMulMatrix 1 n n) = a n
    rw [submoduleInProof_28.matrixIdentity_180, LinearMap.mulLeft_one, submoduleInProof_28.matrixEqOne_23, SubmoduleSystem.Sub.comapIffValuation_4]
  | @cons α β h q m hq ih =>
    have hmul : polyMulMatrix ((C α * X + C β) * q) n (n + m + 1) = linearMulMatrix α β (n + m) * polyMulMatrix q n (n + m) := by
      rw [matrixIdentity_30, submoduleInProof_28.matrixIdentity_180, submoduleInProof_28.matrixIdentity_180, submoduleInProof_28.matrixIdentity_180,
        submoduleInProof_28.matrixIdentity_164 _ _ _ fun i hi => submoduleInProof_28.degreeStrictBound hq.minpolyBound (submoduleInProof_28.degreeLtE_2 hi) le_rfl, LinearMap.mulLeft_mul]
    show (a (n + m + 1)).comap (polyMulMatrix ((C α * X + C β) * q) n (n + m + 1)) = a n
    rw [hmul, ← SubmoduleSystem.Sub.comapEqV, ha _ _ _ h, ih]

theorem submoduleMemSum (j : Fin k → ℕ) {w : M.W} (hw : ∀ v, (fun _ => w) ∈ ((D.z v).step (D.R v - j v)).1) :
    submoduleInProof_28.inlIdentity (1 + ∑ v, j v) (∏ v, rowPolynomial (D.g v) 0 ^ j v) w ∈ (D.sections (1 + ∑ v, j v)).1 := by
  unfold Data.sections
  refine FiniteMassSubmoduleSystem.iffIInfLeOfFinite.2 fun v => ?_
  have hS := Finset.add_sum_erase Finset.univ j (Finset.mem_univ v)
  rw [← Finset.mul_prod_erase Finset.univ (fun u => rowPolynomial (D.g u) 0 ^ j u) (Finset.mem_univ v)]
  refine submoduleInProof_28.inlIdentityMembership (D.det v) (fun i : ℕ => (D.z v).step (D.R v - i)) (fun r hr => ?_) (submoduleInProof_28.degreeLtE ?_)
  · exact SubmoduleSystem.Sub.iffIffConst.1 ((D.z v).anti (by gcongr)) (hw v)
  · calc _ ≤ ∑ u ∈ Finset.univ.erase v, j u :=
          (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun u _ => submoduleInProof_28.natDegreeLeN _ _ _)
      _ < _ := by omega

variable [Infinite K]

theorem evalNeZero_10 : ∃ p, D.subalgebraMvPolynomial p := by
  classical
  have hNeInProof : ∀ v, rowPolynomial (D.g v) 0 ≠ 0 := fun v h => valueNeZero_82 D v <| by
    simpa [rowPolynomial, Prod.ext_iff] using And.intro (congrArg (coeff · 1) h) (congrArg (coeff · 0) h)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (∏ v, rowPolynomial (D.g v) 0).roots.toFinset
  simp [rowPolynomial, eval_prod, Finset.prod_eq_zero_iff] at hs hNeInProof
  exact ⟨(s, 1), by simp, fun v => by simpa [Data.natDegreeNeEval] using hs hNeInProof v⟩

theorem isSaturatedEqConst : D.saturatedHull 0 = SaturatedFamily.const ⊥ :=
  SaturatedFamily.ext <| funext fun e => (D.botIdentity_3 e).trans (SaturatedFamily.constEqBot_2 e).symm

theorem isSaturatedEqConst_2 {e : ℕ} (he : 2 * D.sumR < e) : D.saturatedHull e = SaturatedFamily.const ⊤ :=
  SaturatedFamily.ext <| funext fun e' => (D.topIdentity_5 he e').trans (SaturatedFamily.constEqTop e').symm

theorem isSaturatedBound_2 {e e' : ℕ} (h : e ≤ e') : D.saturatedHull e ≤ D.saturatedHull e' :=
  SaturatedFamily.iffIffConst.2 fun n => D.monotoneInProof_18 h n

theorem isSaturatedHs (𝔟 : SaturatedFamily M) (e : ℕ) : FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b (e + 1) ⊓ D.sections (e + 1)) ≤
    FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b e ⊓ D.sections e) + (𝔟.degreeOfLeN (D.saturatedHull (e + 1))).rank := by
  obtain ⟨p, hp⟩ := evalNeZero_10 D
  have hq : ((-p.1, -p.2) : K × K) ≠ 0 := neg_ne_zero.2 hp.1
  have hoff : D.subalgebraMvPolynomial (-((-p.1, -p.2) : K × K).1, -((-p.1, -p.2) : K × K).2) := by simpa using hp
  have key := ValCastSuccValSuccTheory.comapSubmoduleEq (M := M) hq (𝔟.b (e + 1) ⊓ D.sections (e + 1))
  rw [SubmoduleSystem.Sub.comapSubmoduleIdentity_3, 𝔟.sat _ _ _ (ValCastSuccValSuccTheory.valueNeZero_37 hq), D.comapSubmoduleIdentity_5 hoff] at key
  have hSLeUniv : _ ≤ (𝔟.degreeOfLeN (D.saturatedHull (e + 1))).fiber (-p.1, -p.2) :=
    (SubmoduleSystem.Sub.monoIdentity _ (inf_le_inf_left _ (D.leRflMonotoneLe le_rfl))).trans (le_iSup_of_le (e + 1) le_rfl)
  linarith [(FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe hSLeUniv).trans_eq (SaturatedFamily.tendstoNhdsUniqueEq _ hq)]

theorem rangeIsSaturated (𝔟 : SaturatedFamily M) {p : K × K} (hp : p ≠ 0) (e : ℕ) : FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b e ⊓ D.sections e) ≤
    ∑ j ∈ Finset.range e, FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber p ⊓ (D.saturatedHull (j + 1)).fiber p) := by
  induction e with
  | zero => exact (ValCastSuccValSuccTheory.valueEqZero_77 _).le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [isSaturatedHs D 𝔟 n, SaturatedFamily.leInfInfLeLeftLe_2 𝔟 (D.saturatedHull (n + 1)) hp]

theorem stepLeIsSaturated (j : Fin k → ℕ) (p : K × K) :
    ⨅ v, (D.z v).step (D.R v - j v) ≤ (D.saturatedHull (1 + ∑ v, j v)).fiber p := by
  have hF (s : Finset (Fin k)) :
      ValCastSuccValSuccTheory.ConsDirectedCases (∏ v ∈ s, rowPolynomial (D.g v) 0 ^ j v) (∑ v ∈ s, j v) := by
    induction s using Finset.induction_on with
    | empty => simpa using ValCastSuccValSuccTheory.ConsDirectedCases.one
    | insert v s hvImpl ih =>
      rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl, add_comm]
      exact (succPowSucc_35 (valueNeZero_82 D v) (j v)).mul ih
  intro x hx
  have h1 : (fun _ : Fin 1 => x ()) ∈ ((D.saturatedHull (1 + ∑ v, j v)).b 1).1 := by
    rw [← comapSubmoduleIdentity_103 (D.saturatedHull _).sat (hF Finset.univ) 1, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction]
    convert SubmoduleSystem.Sub.iffIffConst.1 (D.leRflMonotoneLe le_rfl)
      (submoduleMemSum D j (w := x ()) fun v => FiniteMassSubmoduleSystem.iffIInfLeOfFinite.1 hx v) using 1
    · rfl
    funext r
    simp [arithmeticActionEqSum, polyMulMatrix, submoduleInProof_28.inlIdentity]
  refine SubmoduleSystem.Sub.iffIffConst.1 (le_iSup (fun n => ((D.saturatedHull (1 + ∑ v, j v)).b n).map (monomialRow p n)) 1) ⟨_, h1, ?_⟩
  funext u
  simp [arithmeticActionEqSum, monomialRow]

theorem stepBoundInProof_30 (a : Fin k → ℝ) (p : K × K) : ⨅ v, (D.z v).step (a v) ≤ (D.saturatedFiltration.fiber p).step (∑ v, a v) := by
  by_cases hbig : ∃ v, (D.R v : ℤ) < ⌈a v⌉
  · obtain ⟨v, hvImpl⟩ := hbig
    refine (iInf_le _ v).trans ((le_of_le_of_eq ?_ (D.int v).2.2).trans bot_le)
    rw [(D.int v).1]
    exact (D.z v).anti (by exact_mod_cast hvImpl)
  push Not at hbig
  set j : Fin k → ℕ := fun v => ((D.R v : ℤ) - ⌈a v⌉).toNat
  have iooCarrier_5 : ∀ v, ((j v : ℕ) : ℤ) = (D.R v : ℤ) - ⌈a v⌉ := fun v => Int.toNat_of_nonneg (sub_nonneg.2 (hbig v))
  have hstepImpl : ∀ v, (D.z v).step (a v) = (D.z v).step (D.R v - j v) := fun v => by
    rw [(D.int v).1, show ⌈a v⌉ = (D.R v : ℤ) - j v by have := iooCarrier_5 v; omega]
    norm_cast
  have hceil : ⌈∑ v, a v⌉ ≤ ∑ v, ⌈a v⌉ := Int.ceil_le.2 (by push_cast; gcongr; apply Int.le_ceil)
  have hsum : ((∑ v, j v : ℕ) : ℤ) = D.sumR - ∑ v, ⌈a v⌉ := by simp [Data.sumR, iooCarrier_5, Finset.sum_sub_distrib]
  have hidx : 1 + ∑ v, j v ≤ D.sectionCoeffCountAt (∑ v, a v) := by rw [Data.sectionCoeffCountAt]; omega
  rw [iInf_congr hstepImpl, SaturatedFiltration.fiber, IsL2Filtration.stepEqApp]
  exact (stepLeIsSaturated D j p).trans (SaturatedFamily.iSupMonoSubmoduleSystemLe (isSaturatedBound_2 D hidx) p)

end AntiSumRangeSuccTheory
end BinaryForms
end ArithmeticProofFramework
