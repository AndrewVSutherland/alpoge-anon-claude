module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SupUnivEqISupSub
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.FinInf
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.WithBotHomogenize
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators Kronecker
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
namespace KroneckerWordTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} {𝒰 𝒰' : Set (M.Sub Unit)}

theorem singleIdentityBound_4 {U U' hGt_10 : ℕ → M.Sub Unit} (hU : ∀ i j, U i ⊓ U' j ≤ hGt_10 (i + j)) (e e' n : ℕ) :
    ((piSubspace fun i : Fin e => U i).rectProd (piSubspace fun j : Fin e' => U' j)).map (finInf K e e' n) ≤
      piSubspace fun r : Fin n => hGt_10 r := by
  refine SubmoduleSystem.Sub.iffIffConst.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  have key : ∀ q : Fin e × Fin e', (fun _ : Unit => x q) ∈ (hGt_10 (q.1 + q.2)).1 := fun q =>
    SubmoduleSystem.Sub.iffIffConst.1 (hU _ _) (Submodule.mem_inf.2
      ⟨(iffEquivIdentity _ _).1 ((iffAndCongrSwap.1 hx).1 q.2) q.1, (iffEquivIdentity _ _).1 ((iffAndCongrSwap.1 hx).2 q.1) q.2⟩)
  refine (iffEquivIdentity _ _).2 fun r => ?_
  rw [show (fun _ : Unit => arithmeticAction M.W (finInf K e e' n) x r) =
      ∑ q, (if (r : ℕ) = q.1 + q.2 then (1 : K) else 0) • fun _ : Unit => x q from
    funext fun u => by simp only [arithmeticActionEqSum, finInf, Finset.sum_apply, Pi.smul_apply]]
  exact Submodule.sum_mem _ fun q _ => by split_ifs with hq <;> simp [hq, key q]

theorem submoduleSystem {J : Type} [Fintype J] {A : J → M.Sub Unit} (hA : ∀ j, SubmoduleSystem.GeneratedBy 𝒰 Unit (A j)) :
    SubmoduleSystem.GeneratedBy 𝒰 J (piSubspace A) := by
  rw [piSubspace, ← Finset.inf_univ_eq_iInf]
  exact SubmoduleSystem.GeneratedBy.infGtPow _ fun j _ => SubmoduleSystem.GeneratedBy.comap _ (hA j)

theorem natDegreeLtAdd (D : Data M k) (n : ℕ) : D.vanishingPoly.natDegree + n < n + 2 * D.sumR + 1 := by
  have : D.vanishingPoly.natDegree ≤ 2 * D.sumR := by
    rw [Data.vanishingPoly, Data.sumR, Finset.mul_sum]
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => ValInjValAddNatTheory.natDegreeLeN _ _ _)
  omega

theorem addEqComapSubmodule (D : Data M k) {d n m N : ℕ} (hm : m = min d (2 * D.sumR)) (hN : N = n + 2 * D.sumR) :
    D.saturatedHullFamily (d + 1) (n + 1) = (D.generatedSections (m + 1) (N + 1)).comap (polyMulMatrix D.vanishingPoly (n + 1) (N + 1)) := by
  subst hm hN
  simp only [Data.saturatedHullFamily]
  rw [show min (d + 1) (2 * D.sumR + 1) = min d (2 * D.sumR) + 1 by omega,
    show n + 1 + 2 * D.sumR = n + 2 * D.sumR + 1 by omega]

private theorem aevalIdentityLeRangeBound (D : Data M k) (v : Fin k) (e : ℕ) :
    D.sections e ≤ (piSubspace fun j : Fin e => (D.z v).step (D.R v - j)).map (symPowMatrix (D.g v) e) :=
  iInf_le (fun w => (piSubspace fun j : Fin e => (D.z w).step (D.R w - j)).map (symPowMatrix (D.g w) e)) v

private theorem aLeSub (D : Data M k) {a : ℝ} {d : ℕ} (h : D.sectionCoeffCountAt a = d + 1) : a ≤ D.sumR - d := by
  have : ⌈a⌉ ≤ (D.sumR : ℤ) - d := by simp only [Data.sectionCoeffCountAt] at h; omega
  exact (Int.le_ceil a).trans (by exact_mod_cast this)

private theorem singleIdentityBound_6 (S T : M.Sub Unit) : S ⊓ T ≤ (S.rectProd T).map (selImpl K fun _ : Unit => ((), ())) :=
  SubmoduleSystem.Sub.iffIffConst.2 fun u hu => SubmoduleSystem.Sub.selIff.2
    ⟨fun _ => u (), iffAndCongrSwap.2 ⟨fun _ => (Submodule.mem_inf.1 hu).1, fun _ => (Submodule.mem_inf.1 hu).2⟩, rfl⟩

structure UltrafilterTendstoTendstoCharZero (𝒰 𝒰' : Set (M.Sub Unit)) (D D' D'' : Data M k) : Prop where
  prod : SubSubmoduleSystemCondition 𝒰 𝒰'
  word : ∀ v a, SubmoduleSystem.GeneratedBy 𝒰 Unit ((D.z v).step a)
  submoduleSystemStep_2 : ∀ v a, SubmoduleSystem.GeneratedBy 𝒰' Unit ((D'.z v).step a)
  g' : D'.g = D.g
  g'' : D''.g = D.g
  z : ∀ v, D''.z v = D.z v ⊞₂ D'.z v
  R : ∀ v, D''.R v = D.R v + D'.R v

namespace UltrafilterTendstoTendstoCharZero
variable {D D' D'' : Data M k} (h : UltrafilterTendstoTendstoCharZero 𝒰 𝒰' D D' D'')
include h

theorem dEqAdd : D''.sumR = D.sumR + D'.sumR := by simp only [Data.sumR, h.R, Finset.sum_add_distrib]

theorem dEqMul : D''.vanishingPoly = D.vanishingPoly * D'.vanishingPoly := by
  simp only [Data.vanishingPoly, h.g', h.g'', h.R, mul_add, pow_add, Finset.prod_mul_distrib]

theorem singleIdentityLeD (d d' : ℕ) : ((D.sections (d + 1)).rectProd (D'.sections (d' + 1))).map (finInf K (d + 1) (d' + 1) (d + d' + 1)) ≤
    D''.sections (d + d' + 1) := by
  refine le_iInf fun v => ?_
  have hU : ∀ i j : ℕ, (D.z v).step ((D.R v : ℝ) - i) ⊓ (D'.z v).step ((D'.R v : ℝ) - j) ≤
      (D''.z v).step ((D''.R v : ℝ) - ((i + j : ℕ) : ℝ)) := fun i j => by
    rw [h.z, h.R]
    exact (L2Filtration.stepBoundInProof_3 _ _ _ _).trans_eq (by congr 1; push_cast; ring)
  refine (monoIdentity _ (singleIdentityBound_3 (aevalIdentityLeRangeBound D v _) (h.g' ▸ aevalIdentityLeRangeBound D' v _))).trans ?_
  rw [← h.prod.singleIdentityIdentity_4 (submoduleSystem fun j => h.word v _) (submoduleSystem fun j => h.submoduleSystemStep_2 v _), hIdentity,
    finInfEqMatrix, ← hIdentity, h.g'']
  exact monoIdentity _ (singleIdentityBound_4 (U := fun i => (D.z v).step ((D.R v : ℝ) - i))
    (U' := fun j => (D'.z v).step ((D'.R v : ℝ) - j)) (hGt_10 := fun r => (D''.z v).step ((D''.R v : ℝ) - r)) hU _ _ _)

variable [Infinite K]

theorem singleIdentityLeD_2 {d d' n n' : ℕ} (hn : d ≤ n) (hn' : d' ≤ n') :
    ((D.generatedSections (d + 1) (n + 1)).rectProd (D'.generatedSections (d' + 1) (n' + 1))).map (finInf K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.generatedSections (d + d' + 1) (n + n' + 1) := by
  have hW := (D.submoduleSystem_2 h.word 0 (d + 1)).2
  have hW' := (D'.submoduleSystem_2 h.submoduleSystemStep_2 0 (d' + 1)).2
  simp only [Data.generatedSections]
  rw [comapSubmoduleIff]
  refine h.prod.submoduleSystemLeB (fun i => SubmoduleSystem.GeneratedBy.map _ hW) (fun i => SubmoduleSystem.GeneratedBy.map _ hW') fun i i' => ?_
  rw [← comapSubmoduleIff, ← h.prod.singleIdentityIdentity_4 hW hW', hIdentity,
    finInfIdentity_2 (by simp; omega) (by simp; omega), ← hIdentity, ← pow_add]
  exact (monoIdentity _ (h.singleIdentityLeD d d')).trans (le_iSup_of_le (⟨i + i', by omega⟩ : Fin _) le_rfl)

theorem finInfLeD (d d' n n' : ℕ) :
    ((D.saturatedHullFamily (d + 1) (n + 1)).rectProd (D'.saturatedHullFamily (d' + 1) (n' + 1))).map (finInf K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.saturatedHullFamily (d + d' + 1) (n + n' + 1) := by
  have hR := h.dEqAdd
  refine le_trans ?_ (D''.monotoneInProof_18
    (show min d (2 * D.sumR) + min d' (2 * D'.sumR) + 1 ≤ d + d' + 1 by omega) (n + n' + 1))
  rw [addEqComapSubmodule D rfl rfl, addEqComapSubmodule D' rfl rfl, addEqComapSubmodule D'' (d := min d (2 * D.sumR) + min d' (2 * D'.sumR))
    (n := n + n') (m := min d (2 * D.sumR) + min d' (2 * D'.sumR)) (N := n + 2 * D.sumR + (n' + 2 * D'.sumR))
    (by omega) (by omega)]
  rw [← comapSubmoduleIff, hIdentity, h.dEqMul, ← finInfIdentity_2 (natDegreeLtAdd D n) (natDegreeLtAdd D' n'), ← hIdentity]
  exact (monoIdentity _ ((matrixBound_47 _ _ _ _).trans (singleIdentityBound_3 (comapSubmoduleIff.2 le_rfl) (comapSubmoduleIff.2 le_rfl)))).trans
    (h.singleIdentityLeD_2 (by omega) (by omega))

theorem ringHomBound {p : K × K} (hp : p ≠ 0) (d d' : ℕ) :
    (D.saturatedHull (d + 1)).fiber p ⊓ (D'.saturatedHull (d' + 1)).fiber p ≤ (D''.saturatedHull (d + d' + 1)).fiber p := by
  rw [D.isSaturatedIdentity _ hp, D'.isSaturatedIdentity _ hp, D''.isSaturatedIdentity _ hp]
  refine (singleIdentityBound_6 _ _).trans ?_
  rw [← h.prod.singleIdentityIdentity_4 (D.submoduleSystem_2 h.word _ _).1 (D'.submoduleSystem_2 h.submoduleSystemStep_2 _ _).1, hIdentity, ← finInfEqSel,
    ← hIdentity]
  exact monoIdentity _ (h.finInfLeD d d' d d')

theorem polynomialIdentity_2 {p : K × K} (hp : p ≠ 0) (a b : ℝ) :
    (D.saturatedFiltration.fiber p).step a ⊓ (D'.saturatedFiltration.fiber p).step b ≤ (D''.saturatedFiltration.fiber p).step (a + b) := by
  rw [D.stepIdentity_4, D'.stepIdentity_4]
  rcases h1 : D.sectionCoeffCountAt a with _ | d
  · simp [D.isSaturatedIdentity 0 hp, D.botIdentity_3]
  rcases h2 : D'.sectionCoeffCountAt b with _ | d'
  · simp [D'.isSaturatedIdentity 0 hp, D'.botIdentity_3]
  have hc : D''.sectionCoeffCountAt ((D''.sumR : ℝ) - d - d') = d + d' + 1 := by
    rw [Data.sectionCoeffCountAt, show ((D''.sumR : ℝ) - d - d') = (((D''.sumR : ℤ) - d - d' : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  refine (h.ringHomBound hp d d').trans ?_
  rw [← hc, ← D''.stepIdentity_4]
  exact (D''.saturatedFiltration.fiber p).anti (by rw [h.dEqAdd]; push_cast; linarith [aLeSub D h1, aLeSub D' h2])

theorem add {p : K × K} (hp : p ≠ 0) : D''.saturatedFiltration.fiber p = D.saturatedFiltration.fiber p ⊞₂ D'.saturatedFiltration.fiber p := by
  refine (L2Filtration.zIdentity_6 (h.polynomialIdentity_2 hp) (le_of_eq ?_)).symm
  rw [D''.sumIdentity_3 hp, D.sumIdentity_3 hp, D'.sumIdentity_3 hp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by rw [h.z, L2Filtration.addIdentity]
end UltrafilterTendstoTendstoCharZero

end KroneckerWordTheory
end BinaryForms
end ArithmeticProofFramework
