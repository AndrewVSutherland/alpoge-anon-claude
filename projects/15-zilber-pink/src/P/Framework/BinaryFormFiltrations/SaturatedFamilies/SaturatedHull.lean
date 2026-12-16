module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Data
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ExistsIdealMvPolynomial
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IsUnitGtElim

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

namespace Data
variable {k : ℕ} (D : Data M k)

private theorem monotoneGtStep (v : Fin k) : Monotone fun j : ℕ => (D.z v).step (D.R v - j) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

private theorem stepIdentity_68 (e : ℕ) :
    D.sections e = ⨅ v, DetFinTwoValSuccTheory.existsIdealMvPolynomial (D.g v) (fun j : ℕ => (D.z v).step (D.R v - j)) e := rfl

theorem comapSubmoduleIdentity_11 (e : ℕ) : D.sections e = ⨅ v, (mulEqPrime (D.z v) (D.R v)).comap (matrixInProof_66 (D.g v) (2 * D.R v) e) := by
  rw [stepIdentity_68]
  refine iInf_congr fun v => DetFinTwoValSuccTheory.comapSubmoduleIdentity_28 (D.det v) (D.monotoneGtStep v) ?_ e
  rw [← (D.int v).2.1]
  congr 1
  push_cast
  ring

theorem famInProof_28 : GradedFamily.FamIsSaturatedCondition D.sections := fun α β e =>
  le_iInf fun v => (SubmoduleSystem.Sub.monoIdentity _ (iInf_le _ v)).trans (DetFinTwoValSuccTheory.hIdentityMatrixIdentity (D.det v) (D.monotoneGtStep v) α β e)

private theorem comapSubmoduleIdentity_99 {α β : K} (h : ∀ v, D.g v 0 0 * β - D.g v 0 1 * α ≠ 0) (e : ℕ) :
    (D.sections (e + 1)).comap (linearMulMatrix α β e) = D.sections e := by
  rw [stepIdentity_68, stepIdentity_68, FiniteMassSubmoduleSystem.comap_iInfImpl]
  exact iInf_congr fun v => DetFinTwoValSuccTheory.comapSubmoduleIdentity_23 (D.det v) (D.monotoneGtStep v) (h v) e

theorem comapSubmoduleIdentity_5 {α β : K} (h : D.subalgebraMvPolynomial (β, -α)) (e : ℕ) : (D.sections (e + 1)).comap (linearMulMatrix α β e) = D.sections e :=
  D.comapSubmoduleIdentity_99 (fun v h0 => h.2 v (by simp only [natDegreeNeEval]; linear_combination h0)) e

private theorem comapSubmoduleIdentity_72 {p : K × K} (hp : D.subalgebraMvPolynomial p) (e : ℕ) :
    (D.sections (e + 1)).comap (linearMulMatrix p.2 (-p.1) e) = D.sections e :=
  D.comapSubmoduleIdentity_99 (fun v h0 => hp.2 v (by simp only [natDegreeNeEval]; linear_combination -h0)) e

private theorem mulEqSum_14 : 2 * D.sumR = ∑ v, 2 * D.R v := by rw [sumR, Finset.mul_sum]

private theorem natDegreeLeMul_2 : D.vanishingPoly.natDegree ≤ 2 * D.sumR := by
  rw [mulEqSum_14]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => ValInjValAddNatTheory.natDegreeLeN _ _ _)

private theorem submoduleSystemSub_21 (e : ℕ) : SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (polyMulMatrix D.vanishingPoly e (e + 2 * D.sumR)) ⊥ = ⊥ :=
  submoduleSystemSub_5 (ComapEqTruncTheory.prodNeZero (fun v => 2 * D.R v) D.det) e _ D.natDegreeLeMul_2

private theorem submoduleSystemSub_23 (e : ℕ) :
    SubmoduleSystem.Sub.map (M := M.toSubmoduleSystem) (ComapEqTruncTheory.matrixInProof_389 D.g (fun v => 2 * D.R v) (e + 2 * D.sumR)) ⊤ = ⊤ ∧
      SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (ComapEqTruncTheory.matrixInProof_389 D.g (fun v => 2 * D.R v) (e + 2 * D.sumR)) ⊥ =
        SubmoduleSystem.Sub.map (polyMulMatrix D.vanishingPoly e (e + 2 * D.sumR)) ⊤ := by
  rw [mulEqSum_14]
  exact matrixInProof_160 D.g D.det D.pairwise_point_ne _ e

private theorem lamIdentity_21 (e : ℕ) : D.sections e = (ComapEqTruncTheory.subInProof_132 (fun v => 2 * D.R v) fun v =>
    mulEqPrime (D.z v) (D.R v)).comap (ComapEqTruncTheory.matrixInProof_389 D.g (fun v => 2 * D.R v) e) := by
  rw [ComapEqTruncTheory.comapSubmoduleIdentity_36, comapSubmoduleIdentity_11]

theorem submoduleSystemSub_25 (e : ℕ) :
    SubmoduleSystem.Sub.map (M := M.toSubmoduleSystem) (polyMulMatrix D.vanishingPoly e (e + 2 * D.sumR)) ⊤ ≤ D.sections (e + 2 * D.sumR) := by
  rw [← (D.submoduleSystemSub_23 e).2, lamIdentity_21]
  exact SubmoduleSystem.Sub.monotoneSetoid _ bot_le

private theorem comapSubmoduleEqTop_3 (e : ℕ) : (D.sections (e + 2 * D.sumR)).comap (polyMulMatrix D.vanishingPoly e (e + 2 * D.sumR)) = ⊤ :=
  eq_top_iff.2 (SubmoduleSystem.Sub.comapSubmoduleIff.1 (D.submoduleSystemSub_25 e))

private theorem depEqConstantCoeff (p : K × K) (A : M.Sub (Fin 0)) : A.map (monomialRow p 0) = ⊥ := by
  rw [SubmoduleSystem.Sub.sIdentity_2 A ⊥, SubmoduleSystem.Sub.subEqBot_2]

theorem addEqSum_2 (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (D.sections (e + 2 * D.sumR)) = e * M.mass + ∑ v, ((D.z v).firstMoment + D.R v * M.mass) := by
  rw [ComapEqTruncTheory.comapSubmoduleInfCommEq (D.submoduleSystemSub_21 e) (D.submoduleSystemSub_23 e).2, comapSubmoduleEqTop_3, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass,
    lamIdentity_21, SubmoduleSystem.Sub.comapSubmoduleEqSub, (D.submoduleSystemSub_23 e).1, top_inf_eq, ComapEqTruncTheory.sumIdentity_140, Fintype.card_fin, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mulEqPrime, sumIdentity_7, (D.int v).addEqRange]
  exact Fin.sum_univ_eq_sum_range (fun i => FiniteMassSubmoduleSystem.rank ((D.z v).step (D.R v - i))) _

private theorem matrixZModIdentity_40 {e : ℕ} (he : 2 * D.sumR < e) : D.matrixZMod e = M.mass := by
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 + 2 * D.sumR := ⟨e - 1 - 2 * D.sumR, by omega⟩
  rw [matrixZMod, show n + 1 + 2 * D.sumR - 1 = n + 2 * D.sumR by omega, addEqSum_2, addEqSum_2]
  push_cast
  ring

theorem matrixZModIdentity_5 {p : K × K} (hp : D.subalgebraMvPolynomial p) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (M := M) ((D.sections e).map (monomialRow p e)) = D.matrixZMod e := by
  cases e with
  | zero => simp [depEqConstantCoeff, matrixZMod, FiniteMassSubmoduleSystem.rank_bot]
  | succ e =>
    rw [matrixZMod, ValCastSuccValSuccTheory.comapSubmoduleEq hp.1 (D.sections (e + 1)), D.comapSubmoduleIdentity_72 hp e, Nat.add_sub_cancel]
    ring

theorem monotoneGt_2 {p : K × K} (hp : p ≠ 0) : Monotone fun e => (D.sections e).map (monomialRow p e) :=
  ValCastSuccValSuccTheory.depMemFinsupp_2 D.famInProof_28 hp

theorem topIdentity_12 {p : K × K} (hp : D.subalgebraMvPolynomial p) {e : ℕ} (he : 2 * D.sumR < e) : (D.sections e).map (monomialRow p e) = ⊤ :=
  FiniteMassSubmoduleSystem.aEqB_4 le_top (by simp [D.matrixZModIdentity_5 hp, D.matrixZModIdentity_40 he, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass])

private theorem antitoneComapDistinct : Antitone D.sectionCoeffCountAt := fun a b h =>
  Int.toNat_le_toNat (by have := Int.ceil_mono h; omega)

private theorem iocEqComapDistinct (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.sectionCoeffCountAt s = D.sectionCoeffCountAt a :=
  ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => by
    have h : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    simp only [sectionCoeffCountAt, h]⟩

private theorem mulLtComapDistinct : 2 * D.sumR < D.sectionCoeffCountAt (-D.sumR) := by
  simp only [sectionCoeffCountAt, Int.ceil_neg, Int.floor_natCast]
  omega

private theorem comapDistinctEqZero_3 : D.sectionCoeffCountAt (D.sumR + 1) = 0 := by
  simp [sectionCoeffCountAt]

theorem stepGt_2 (p : K × K) (hp : D.subalgebraMvPolynomial p) : IsL2Filtration fun a => (D.sections (D.sectionCoeffCountAt a)).map (monomialRow p _) :=
  IsL2Filtration.lowInt (fun _ _ h => D.monotoneGt_2 hp.1 (D.antitoneComapDistinct h))
    (fun a => (D.iocEqComapDistinct a).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => by rw [h s hs]⟩)
    ⟨-D.sumR, D.topIdentity_12 hp D.mulLtComapDistinct⟩ ⟨D.sumR + 1, D.comapDistinctEqZero_3 ▸ depEqConstantCoeff p _⟩
open Classical in
def ringHomBound (p : K × K) : M.F := if hp : D.subalgebraMvPolynomial p then (D.stepGt_2 p hp).toL2Filtration else 0
theorem stepEqComapDistinct {p : K × K} (hp : D.subalgebraMvPolynomial p) (a : ℝ) : (D.ringHomBound p).step a = (D.sections (D.sectionCoeffCountAt a)).map (monomialRow p _) := by
  simp [ringHomBound, hp]

theorem aIdentityFamEq (e : ℕ) : D.generatedSections e e = D.sections e := DetFinTwoValSuccTheory.aIdentity_22 _
theorem famLe {e e' : ℕ} (h : e ≤ e') : D.generatedSections e e' ≤ D.sections e' :=
  DetFinTwoValSuccTheory.atomBoundNatDegreeXPowLe D.famInProof_28 h

private theorem matrixIdentity_837 {p : K × K} (hp : p ≠ 0) {e e' : ℕ} (h : e ≤ e') :
    (D.generatedSections e e').map (monomialRow p e') = (D.sections e).map (monomialRow p e) := DetFinTwoValSuccTheory.existsEqAddOfLeLeAntisymmEq hp h

private theorem mulNeZero_9 {p : K × K} (hp : D.subalgebraMvPolynomial p) : ValInjValAddNatTheory.val p (2 * D.sumR) D.vanishingPoly ≠ 0 := by
  have key : ∀ s : Finset (Fin k), ValInjValAddNatTheory.val p (∑ v ∈ s, 2 * D.R v)
      (∏ v ∈ s, rowPolynomial (D.g v) 0 ^ (2 * D.R v)) = ∏ v ∈ s, D.natDegreeNeEval v p ^ (2 * D.R v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ValInjValAddNatTheory.rangeIdentity_11]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ValInjValAddNatTheory.algebraMapInProof_2 p
        (ValInjValAddNatTheory.natDegreeLeN _ _ _) ((natDegree_prod_le _ _).trans
          (Finset.sum_le_sum fun v _ => ValInjValAddNatTheory.natDegreeLeN _ _ _)), ih,
        ValInjValAddNatTheory.matrixMatrixEqPow]; rfl
  rw [mulEqSum_14, vanishingPoly, key]
  exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hp.2 v)

private theorem minLeAdd_3 (e : ℕ) {e' : ℕ} (h : e' ≠ 0) : min e (2 * D.sumR + 1) ≤ e' + 2 * D.sumR := by
  omega

private theorem eqOrNeHeLe {p : K × K} (hp : D.subalgebraMvPolynomial p) (e e' : ℕ) :
    (D.saturatedHullFamily e e').map (monomialRow p e') ≤ (D.sections e).map (monomialRow p e) := by
  rcases Nat.eq_zero_or_pos e' with rfl | h
  · exact (depEqConstantCoeff p _).trans_le bot_le
  dsimp only [saturatedHullFamily]
  rw [← SubmoduleSystem.Sub.smulMemMapSmulEq (D.mulNeZero_9 hp).isUnit (monomialRow p e'),
    ← DetFinTwoValSuccTheory.mulEqEval_2 p D.natDegreeLeMul_2 (e := e') (e' := e' + 2 * D.sumR) rfl, ← SubmoduleSystem.Sub.hIdentity]
  refine (SubmoduleSystem.Sub.monoIdentity _ (SubmoduleSystem.Sub.comapSubmoduleLeB _ _)).trans ?_
  rw [D.matrixIdentity_837 hp.1 (D.minLeAdd_3 e h.ne')]
  exact D.monotoneGt_2 hp.1 (min_le_left _ _)

private theorem matrixIdentity_906 (α β : K) (e : ℕ) : polyMulMatrix D.vanishingPoly (e + 1) (e + 2 * D.sumR + 1) * linearMulMatrix α β e =
    linearMulMatrix α β (e + 2 * D.sumR) * polyMulMatrix D.vanishingPoly e (e + 2 * D.sumR) := by
  have := D.natDegreeLeMul_2
  have := ComapEqTruncTheory.natDegreeLeOne α β
  rw [matrixIdentity_30, matrixIdentity_30, ComapEqTruncTheory.eIdentity_2, ComapEqTruncTheory.eIdentity_2, mul_comm D.vanishingPoly] <;> omega

variable [Infinite K]

set_option linter.unusedSectionVars false in
theorem monotoneInProof_18 : Monotone D.saturatedHullFamily := fun e e₂ h e' => by
  rcases Nat.eq_zero_or_pos e' with rfl | heImpl
  · exact (SubmoduleSystem.Sub.sIdentity_2 _ _).le
  have h₁ := min_le_min_right (2 * D.sumR + 1) h
  exact SubmoduleSystem.Sub.monotoneSetoid _ ((DetFinTwoValSuccTheory.eBound_4 h₁ (D.minLeAdd_3 e₂ heImpl.ne')).trans
    (DetFinTwoValSuccTheory.iSupMonoLe (D.famLe h₁) _))

set_option linter.unusedSectionVars false in
theorem botIdentity_3 (e' : ℕ) : D.saturatedHullFamily 0 e' = ⊥ := by
  dsimp only [saturatedHullFamily]
  rw [Nat.zero_min]
  simp only [generatedSections, SubmoduleSystem.Sub.sIdentity_2 (D.sections 0) ⊥, SubmoduleSystem.Sub.subEqBot_2, iSup_bot, D.submoduleSystemSub_21]

set_option linter.unusedSectionVars false in
theorem submoduleSystem_2 {𝒰 : Set (M.Sub Unit)} (h : ∀ v a, SubmoduleSystem.GeneratedBy 𝒰 Unit ((D.z v).step a)) (e e' : ℕ) :
    SubmoduleSystem.GeneratedBy 𝒰 (Fin e') (D.saturatedHullFamily e e') ∧ SubmoduleSystem.GeneratedBy 𝒰 (Fin e') (D.sections e') := by
  have hG : ∀ n, SubmoduleSystem.GeneratedBy 𝒰 (Fin n) (D.sections n) := fun n =>
    DetFinTwoValSuccTheory.submoduleSystemSub fun v => .map _ (DetFinTwoValSuccTheory.submoduleSystemSub fun j => .comap _ (h v _))
  exact ⟨.comap _ (DetFinTwoValSuccTheory.submoduleSystemSub_12 fun i => .map _ (hG _)), hG e'⟩


private theorem evalNeZero_10 {α β : K} (h : (α, β) ≠ 0) : ∃ p, D.subalgebraMvPolynomial p ∧ α * p.1 + β * p.2 ≠ 0 := by
  have hvImpl : ∀ v, (D.g v 0 0, D.g v 0 1) ≠ 0 := fun v h0 => D.det v (by simp_all [Matrix.det_fin_two])
  obtain ⟨s, hs, hs'⟩ := ((ValCastSuccValSuccTheory.addNeZero_2 h).and
    (Filter.eventually_all.2 fun v => ValCastSuccValSuccTheory.addNeZero_2 (hvImpl v))).exists
  exact ⟨homogeneousCoords s, ⟨valueNeZero_4 s, hs'⟩, hs⟩

private theorem existsImp_2 : ∃ p, D.subalgebraMvPolynomial p :=
  (D.evalNeZero_10 (α := 1) (β := 0) (by simp)).imp fun _ h => h.1

theorem addIdentity_271 {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    D.generatedSections e (e' + 1) ⊓ (D.sections e').map (linearMulMatrix α β e') = (D.generatedSections e e').map (linearMulMatrix α β e') := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  obtain ⟨q, hq, hq'⟩ := D.evalNeZero_10 h
  have hg : (!![α, β; -q.2, q.1]).det ≠ 0 := by simpa [Matrix.det_fin_two_of] using hq'
  have hs : ComapEqTruncTheory.FamDegNatDegreeTruncData D.sections (rowPolynomial !![α, β; -q.2, q.1] 1) 1 := ⟨ValInjValAddNatTheory.natDegreeLeOne_2 _ _, by
    rintro n _ rfl
    rw [show rowPolynomial !![α, β; -q.2, q.1] 1 = C (-q.2) * X + C q.1 from rfl, ← matrixIdentity_30]
    exact D.comapSubmoduleIdentity_5 (by simpa using hq) n⟩
  refine le_antisymm (DetFinTwoValSuccTheory.addBound_175 hg D.famInProof_28 hs e j)
    (le_inf ?_ (SubmoduleSystem.Sub.monoIdentity _ (D.famLe he)))
  rw [matrixIdentity_30]
  exact DetFinTwoValSuccTheory.eBound_3 he (by have := ComapEqTruncTheory.natDegreeLeOne α β; omega)

private theorem comapSubmoduleIdentity_58 {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    (D.generatedSections e (e' + 1)).comap (linearMulMatrix α β e') ⊓ D.sections e' = D.generatedSections e e' := by
  refine le_antisymm ?_ (le_inf (SubmoduleSystem.Sub.comapSubmoduleIff.1 (le_inf_iff.1 (D.addIdentity_271 h he).ge).1) (D.famLe he))
  have h1 := SubmoduleSystem.Sub.monotoneSetoid (linearMulMatrix α β e') (D.addIdentity_271 h he).le
  rw [SubmoduleSystem.Sub.comapSubmoduleIdentity_3, SubmoduleSystem.Sub.algebraMapEqI, SubmoduleSystem.Sub.algebraMapEqI, ValCastSuccValSuccTheory.comapSubmoduleEqBot_3 h, sup_bot_eq, sup_bot_eq] at h1
  exact h1

private theorem comapSubmoduleIdentity_52 {p : K × K} (hp : D.subalgebraMvPolynomial p) {e e' : ℕ} (he : e ≤ e') :
    (D.generatedSections e (e' + 1)).comap (linearMulMatrix p.2 (-p.1) e') = D.generatedSections e e' := by
  rw [← D.comapSubmoduleIdentity_58 (ValCastSuccValSuccTheory.valueNeZero_37 hp.1) he, left_eq_inf, ← D.comapSubmoduleIdentity_72 hp e']
  exact SubmoduleSystem.Sub.monotoneSetoid _ (D.famLe (Nat.le_succ_of_le he))

theorem addEqMatrixZMod (e j : ℕ) : FiniteMassSubmoduleSystem.rank (D.generatedSections e (e + j)) = FiniteMassSubmoduleSystem.rank (D.sections e) + j * D.matrixZMod e := by
  obtain ⟨p, hp⟩ := D.existsImp_2
  induction j with
  | zero => simp [aIdentityFamEq]
  | succ j ih =>
    rw [← add_assoc, ValCastSuccValSuccTheory.comapSubmoduleEq hp.1, D.comapSubmoduleIdentity_52 hp (Nat.le_add_right e j), ih,
      D.matrixIdentity_837 hp.1 (by omega), D.matrixZModIdentity_5 hp]
    push_cast
    ring

private theorem matrixZModIdentity_52 {e e' : ℕ} (h : e ≤ e') :
    FiniteMassSubmoduleSystem.rank (D.generatedSections e e') = FiniteMassSubmoduleSystem.rank (D.sections e) + (e' - e : ℕ) * D.matrixZMod e := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [addEqMatrixZMod, Nat.add_sub_cancel_left]

private theorem famLeLeOfEqEq {e e' : ℕ} (he : 2 * D.sumR < e) (h : e ≤ e') : D.generatedSections e e' = D.sections e' := by
  refine FiniteMassSubmoduleSystem.aEqB_4 (D.famLe h) ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [addEqMatrixZMod, D.matrixZModIdentity_40 he]
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 2 * D.sumR := ⟨e - 2 * D.sumR, by omega⟩
  rw [show n + 2 * D.sumR + j = n + j + 2 * D.sumR by omega, addEqSum_2, addEqSum_2]
  push_cast
  linarith

theorem isSaturated_3 (e : ℕ) : (D.saturatedHullFamily e).IsSaturated := by
  intro α β e' h
  rcases Nat.eq_zero_or_pos e' with rfl | heImpl
  · exact SubmoduleSystem.Sub.sIdentity_2 _ _
  dsimp only [saturatedHullFamily]
  rw [show e' + 1 + 2 * D.sumR = e' + 2 * D.sumR + 1 by omega, SubmoduleSystem.Sub.comapEqV, matrixIdentity_906, ← SubmoduleSystem.Sub.comapEqV,
    ← D.comapSubmoduleIdentity_58 h (D.minLeAdd_3 e heImpl.ne'), SubmoduleSystem.Sub.comapSubmoduleIdentity_3, comapSubmoduleEqTop_3, inf_top_eq]

theorem topIdentity_5 {e : ℕ} (he : 2 * D.sumR < e) (e' : ℕ) : D.saturatedHullFamily e e' = ⊤ := by
  rcases Nat.eq_zero_or_pos e' with rfl | heImpl
  · exact SubmoduleSystem.Sub.sIdentity_2 _ _
  dsimp only [saturatedHullFamily]
  rw [min_eq_right he, D.famLeLeOfEqEq (by omega) (by omega), comapSubmoduleEqTop_3]

theorem ltOrGeLeTopLe {e e' : ℕ} (h : e ≤ e') : D.generatedSections e e' ≤ D.saturatedHullFamily e e' := by
  refine SubmoduleSystem.Sub.comapSubmoduleIff.1 ?_
  rcases le_or_gt e (2 * D.sumR + 1) with h2 | h2
  · rw [min_eq_left h2]
    exact DetFinTwoValSuccTheory.eBound_3 h (by have := D.natDegreeLeMul_2; omega)
  · rw [min_eq_right h2.le, D.famLeLeOfEqEq (e := 2 * D.sumR + 1) (e' := e' + 2 * D.sumR) (by omega) (by omega)]
    exact (SubmoduleSystem.Sub.monoIdentity _ le_top).trans (D.submoduleSystemSub_25 e')

theorem leRflMonotoneLe {e e' : ℕ} (h : e' ≤ e) : D.sections e' ≤ D.saturatedHullFamily e e' :=
  (D.aIdentityFamEq e').ge.trans ((D.ltOrGeLeTopLe le_rfl).trans (D.monotoneInProof_18 h e'))

def saturatedHull (e : ℕ) : SaturatedFamily M := ⟨D.saturatedHullFamily e, D.isSaturated_3 e⟩

theorem isSaturatedIdentity_2 (e : ℕ) {p : K × K} (hp : D.subalgebraMvPolynomial p) : (D.saturatedHull e).fiber p = (D.sections e).map (monomialRow p e) :=
  le_antisymm (iSup_le fun e' => D.eqOrNeHeLe hp e e')
    (le_iSup_of_le e (SubmoduleSystem.Sub.monoIdentity _ (D.leRflMonotoneLe le_rfl)))

theorem isSaturatedEqMatrixZMod (e : ℕ) : (D.saturatedHull e).rank = D.matrixZMod e := by
  obtain ⟨p, hp⟩ := D.existsImp_2
  rw [← SaturatedFamily.tendstoNhdsUniqueEq _ hp.1, D.isSaturatedIdentity_2 e hp, D.matrixZModIdentity_5 hp]

theorem isSaturated_2 (e : ℕ) : (D.saturatedHull e).HasFiniteDegree := by
  have hb : ∀ j, ((e + j : ℕ) : ℝ) * (D.saturatedHull e).rank - FiniteMassSubmoduleSystem.rank ((D.saturatedHull e).b (e + j)) ≤
      e * D.matrixZMod e - FiniteMassSubmoduleSystem.rank (D.sections e) := fun j => by
    have := FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (D.ltOrGeLeTopLe (Nat.le_add_right e j))
    rw [addEqMatrixZMod] at this
    rw [isSaturatedEqMatrixZMod]
    show _ - FiniteMassSubmoduleSystem.rank (D.saturatedHullFamily e (e + j)) ≤ _
    push_cast
    linarith
  refine ⟨e * D.matrixZMod e - FiniteMassSubmoduleSystem.rank (D.sections e), ?_⟩
  rintro _ ⟨e', rfl⟩
  rcases le_total e' e with h | h
  · exact (SaturatedFamily.monotoneGtMul _ h).trans (hb 0)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact hb j

theorem isSaturatedIdentity (e : ℕ) {p : K × K} (hp : p ≠ 0) : (D.saturatedHull e).fiber p = (D.saturatedHullFamily e e).map (monomialRow p e) := by
  obtain ⟨q, hq⟩ := D.existsImp_2
  have hlg : ∀ p : K × K, p ≠ 0 → FiniteMassSubmoduleSystem.rank (M := M) ((D.saturatedHullFamily e e).map (monomialRow p e)) =
      FiniteMassSubmoduleSystem.rank (D.saturatedHullFamily e e) - FiniteMassSubmoduleSystem.rank (D.saturatedHullFamily e (e - 1)) := fun p hp => by
    cases e with
    | zero => simp [depEqConstantCoeff, FiniteMassSubmoduleSystem.rank_bot]
    | succ e => exact SaturatedFamily.satAddSubCancelRight (D.saturatedHull (e + 1)) hp e
  have hq' : (D.saturatedHullFamily e e).map (monomialRow q e) = (D.sections e).map (monomialRow q e) :=
    le_antisymm (D.eqOrNeHeLe hq e e) (SubmoduleSystem.Sub.monoIdentity _ (D.leRflMonotoneLe le_rfl))
  refine (FiniteMassSubmoduleSystem.aEqB_4 (le_iSup_of_le e le_rfl) ?_).symm
  show FiniteMassSubmoduleSystem.rank ((D.saturatedHull e).fiber p) ≤ FiniteMassSubmoduleSystem.rank ((D.saturatedHullFamily e e).map (monomialRow p e))
  rw [SaturatedFamily.tendstoNhdsUniqueEq _ hp, isSaturatedEqMatrixZMod, hlg p hp, ← hlg q hq.1, hq', D.matrixZModIdentity_5 hq]

private theorem comapSubmoduleIdentity_75 {g : Matrix (Fin 2) (Fin 2) K} (hoff : D.subalgebraMvPolynomial (onePointMatrix g)) {e e' : ℕ} (he : e ≤ e')
    (q : ℕ) : (D.generatedSections e (e' + q)).comap (polyMulMatrix (rowPolynomial g 0 ^ q) e' (e' + q)) = D.generatedSections e e' := by
  induction q with
  | zero => simp [ComapEqTruncTheory.oneIdentity_11, SubmoduleSystem.Sub.comapIffValuation_4]
  | succ q ih =>
    have h := D.comapSubmoduleIdentity_52 hoff (he.trans (Nat.le_add_right e' q))
    simp only [onePointMatrix, neg_neg] at h
    rw [← add_assoc, pow_succ', ← ComapEqTruncTheory.eIdentity_2 (rowPolynomial g 0) (e := e') (e' := e' + q)
      (by have := ValInjValAddNatTheory.natDegreeLeN g 0 q; omega), ← SubmoduleSystem.Sub.comapEqV,
      show polyMulMatrix (rowPolynomial g 0) (e' + q) (e' + q + 1) = linearMulMatrix (g 0 0) (g 0 1) (e' + q) by rw [matrixIdentity_30]; rfl, h, ih]

theorem addEqIsSaturated {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D.subalgebraMvPolynomial (onePointMatrix g)) (e q j : ℕ) (hj : q ≤ j) :
    (D.generatedSections e (e + j)).map (matrixInProof_66 g q _) = (D.saturatedHull e).supportMemIdeal g q := by
  refine FiniteMassSubmoduleSystem.aEqB_4 ?_ ?_
  · rw [ComapEqTruncTheory.comapSubmoduleIdentity_19 hg]
    exact le_iSup_of_le (e + j) (SubmoduleSystem.Sub.monoIdentity _ (SubmoduleSystem.Sub.monotoneSetoid _ (D.ltOrGeLeTopLe (Nat.le_add_right e j))))
  obtain ⟨n, hn, residueEqZero_2⟩ : ∃ n, e + j = n + q ∧ e ≤ n := ⟨e + j - q, by omega, by omega⟩
  rw [SaturatedFamily.mulIdentity_17 _ hg, isSaturatedEqMatrixZMod, hn]
  have h1 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (matrixInProof_66 g q (n + q)) (D.generatedSections e (n + q))
  rw [DetFinTwoValSuccTheory.comapSubmoduleEqSub_4 hg, inf_comm, ← SubmoduleSystem.Sub.comapSubmoduleEqSub, ComapEqTruncTheory.subInfBotEq (submoduleSystemSub_5
    (pow_ne_zero _ (ValInjValAddNatTheory.matrixMatrixNeZero hg)) n q (ValInjValAddNatTheory.natDegreeLeN g 0 q)),
    D.comapSubmoduleIdentity_75 hoff residueEqZero_2, D.matrixZModIdentity_52 (by omega : e ≤ n + q), D.matrixZModIdentity_52 residueEqZero_2,
    show n + q - e = n - e + q by omega] at h1
  push_cast at h1
  linarith

theorem isSaturatedBound {e : ℕ} {𝔟 : SaturatedFamily M} (h : D.sections e ≤ 𝔟.b e) : D.saturatedHull e ≤ 𝔟 := by
  have key : ∀ E i, E + i = e → D.sections E ≤ 𝔟.b E := by
    rintro E i rfl
    rw [← (ComapEqTruncTheory.FamDegNatDegreeTruncData.polynomialMvPolynomial_16 𝔟.sat i).comap_eq E (E + i) rfl]
    exact SubmoduleSystem.Sub.comapSubmoduleIff.1 ((ComapEqTruncTheory.powLeAdd_10 D.famInProof_28 E i i le_rfl).trans h)
  refine SaturatedFamily.iffIffConst.2 fun e' => ?_
  rcases Nat.eq_zero_or_pos e' with rfl | heImpl
  · exact (SubmoduleSystem.Sub.sIdentity_2 _ _).le
  rw [← (ComapEqTruncTheory.satMkEqZero 𝔟 (fun v => 2 * D.R v) D.det).comap_eq e' (e' + 2 * D.sumR) (by rw [mulEqSum_14])]
  exact SubmoduleSystem.Sub.monotoneSetoid _ ((DetFinTwoValSuccTheory.iSupMonoLe (key _ (e - min e (2 * D.sumR + 1)) (by omega)) _).trans
    (DetFinTwoValSuccTheory.atomBoundNatDegreeXPowLe 𝔟.sat.mul (D.minLeAdd_3 e heImpl.ne')))

theorem rangeGtIsSaturated : (Set.range fun a => D.saturatedHull (D.sectionCoeffCountAt a)).Finite :=
  ((Set.finite_Iic (2 * D.sumR + 1)).image D.saturatedHull).subset (by
    rintro _ ⟨a, rfl⟩
    refine ⟨min (D.sectionCoeffCountAt a) _, Set.mem_Iic.2 (min_le_right _ _), ?_⟩
    ext1
    funext e'
    simp only [saturatedHull, saturatedHullFamily, min_assoc, min_self])
theorem antitoneGtIsSaturated : Antitone fun a => D.saturatedHull (D.sectionCoeffCountAt a) :=
  fun _ _ h => SaturatedFamily.iffIffConst.2 (D.monotoneInProof_18 (D.antitoneComapDistinct h))
theorem iocEqIsSaturated (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.saturatedHull (D.sectionCoeffCountAt s) = D.saturatedHull (D.sectionCoeffCountAt a) :=
  (D.iocEqComapDistinct a).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => by rw [h s hs]⟩
theorem isSaturatedEqConst_4 : ∃ a, D.saturatedHull (D.sectionCoeffCountAt a) = SaturatedFamily.const ⊤ :=
  ⟨-D.sumR, SaturatedFamily.ext (funext fun e' => (D.topIdentity_5 D.mulLtComapDistinct e').trans (SaturatedFamily.constEqTop e').symm)⟩
theorem isSaturatedEqConst_3 : ∃ a, D.saturatedHull (D.sectionCoeffCountAt a) = SaturatedFamily.const ⊥ :=
  ⟨D.sumR + 1, SaturatedFamily.ext (funext fun e' => by rw [D.comapDistinctEqZero_3]; exact (D.botIdentity_3 e').trans (SaturatedFamily.constEqBot_2 e').symm)⟩
def saturatedFiltration : SaturatedFiltration M :=
  ⟨fun a => D.saturatedHull (D.sectionCoeffCountAt a), D.rangeGtIsSaturated, fun _ => D.isSaturated_2 _, D.antitoneGtIsSaturated, D.iocEqIsSaturated, D.isSaturatedEqConst_4, D.isSaturatedEqConst_3⟩
abbrev h (D : Data M k) (hOneIdentity_23 : M.mass = 1) : SaturatedFiltration M := D.saturatedFiltration
end Data
end BinaryForms
end ArithmeticProofFramework
