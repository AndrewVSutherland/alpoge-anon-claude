module

public import P.RationalPointApproximation.TruncationBounds.ValuationLamCondition
public import P.RationalPointApproximation.TruncationBounds.OnePoint

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction BinaryForms

variable {A : ArithmeticGaussianGeometry} (P : Nat.Primes)

open Classical in
def resSub_3 (𝔟 : SaturatedFamily A.M) (y : A.M.F) (R : ℕ) (s : OnePoint (AlgebraicClosureZMod P)) : (A.res P).M.Sub (Fin (2 * R)) :=
  if s = OnePoint.infty then mulEqPrime (A.reduceFiltration P y) R
  else ⨆ e, (famRes P 𝔟 e).map (matrixInProof_66 (toZeroMatrix s) (2 * R) e)

theorem redEqRes (y : A.M.F) (R : ℕ) : A.red P (mulEqPrime y R) = mulEqPrime (A.reduceFiltration P y) R := by
  simp only [mulEqPrime, ArithmeticGaussianGeometry.redEqSupportMonomial, ArithmeticGaussianGeometry.resEqRed]

theorem redLeResSub {𝔟 : SaturatedFamily A.M} (y : A.M.F) (R m : ℕ) (s : OnePoint (AlgebraicClosureZMod P)) :
    A.red P (𝔟.b m ⊓ (mulEqPrime y R).comap (matrixInProof_66 (toZeroMatrix (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) ≤
      (resSub_3 P 𝔟 y R s).comap (matrixInProof_66 (toZeroMatrix s) (2 * R) m) := by
  by_cases hs : s = OnePoint.infty
  · subst hs
    rw [matrixIdentity_314, matrixIdentity_314]
    unfold resSub_3
    rw [ite_eq_left rfl, ← redEqRes]
    exact (ArithmeticGaussianGeometry.redBound (P := P) (matrixInProof_363 (2 * R) m) (𝔟.b m) (mulEqPrime y R)).trans inf_le_right
  · unfold resSub_3
    rw [ite_eq_right hs]
    refine ((A.red P).monotone inf_le_left).trans ?_
    rw [← SubmoduleSystem.Sub.comapSubmoduleIff]
    exact le_iSup (fun e => (famRes P 𝔟 e).map (matrixInProof_66 (toZeroMatrix s) (2 * R) e)) m

theorem comapSubmoduleMatrix {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) (y : A.M.F) (R m : ℕ) :
    FiniteMassSubmoduleSystem.rank (M := A.M) (𝔟.b m ⊓ (mulEqPrime y R).comap (matrixInProof_66 (toZeroMatrix (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) ≤
      FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((resInProof_4 P 𝔟).b m ⊓ ⨅ i : Fin (onePoint_24 P).card,
        (resSub_3 P 𝔟 y R ((onePoint_24 P).equivFin.symm i).1).comap
          (matrixInProof_66 (toZeroMatrix ((onePoint_24 P).equivFin.symm i).1) (2 * R) m)) := by
  refine (A.rank_red P _).symm.le.trans (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe ?_)
  exact le_inf (((A.red P).monotone inf_le_left).trans ((resIdentity_11 P h).2.2.2 m))
    (le_iInf fun i => redLeResSub P y R m _)

theorem onePointCard_2 {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) (y : A.M.F) (R : ℕ) :
    ∑ i : Fin (onePoint_24 P).card, FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((resInProof_4 P 𝔟).supportMemIdeal
        (toZeroMatrix ((onePoint_24 P).equivFin.symm i).1) (2 * R) ⊓ resSub_3 P 𝔟 y R ((onePoint_24 P).equivFin.symm i).1) =
      (resInProof_4 P 𝔟).matrixLimUnder (toZeroMatrix OnePoint.infty) (A.reduceFiltration P y) R + R * 𝔟.rank +
        ∑ v : ZMod P, (2 * R * 𝔟.rank - valuationIdentity P 𝔟 v (2 * R)) := by
  rw [cardEqSum_4 (onePoint_24 P) (fun s => FiniteMassSubmoduleSystem.rank (M := (A.res P).M)
    ((resInProof_4 P 𝔟).supportMemIdeal (toZeroMatrix s) (2 * R) ⊓ resSub_3 P 𝔟 y R s)), onePointIdentity_24]
  congr 1
  · unfold resSub_3
    rw [ite_eq_left rfl, SaturatedFamily.matrixLimUnder, (resIdentity_11 P h).2.1]
    ring
  · refine Finset.sum_congr rfl fun v _ => ?_
    unfold resSub_3
    rw [ite_eq_right (onePointDistinct P v)]
    change FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((resInProof_4 P 𝔟).supportMemIdeal (toZeroMatrix (onePoint_9 P v)) (2 * R) ⊓ resSub_2 P 𝔟 v (2 * R)) = _
    rw [inf_eq_right.2 (resSubLeRes P h v (2 * R)), valuationIdentity]
    push_cast
    ring

theorem onePointEqAdd_6 (R : ℕ) : ∑ _i : Fin (onePoint_24 P).card, 2 * R = P * (2 * R) + 2 * R := by
  rw [cardEqSum_4 (onePoint_24 P) (fun _ => 2 * R), onePointIdentity_24, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul]
  ring

theorem matrixLeRes {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) (y : A.M.F) (R : ℕ) :
    𝔟.matrixLimUnder (toZeroMatrix OnePoint.infty) y R - 𝔟.degree + ∑ v : ZMod P, valuationIdentity P 𝔟 v (2 * R) ≤
      (resInProof_4 P 𝔟).matrixLimUnder (toZeroMatrix OnePoint.infty) (A.reduceFiltration P y) R - (resInProof_4 P 𝔟).degree := by
  obtain ⟨hfd, hrk, -, -⟩ := resIdentity_11 P h
  have hOnePointNeOneNeZero : ∀ s : OnePoint ℚ, (toZeroMatrix s).det ≠ 0 := fun s => by rw [matrixEqOne_2]; exact one_ne_zero
  have hMapMatrixNeMatrix : ∀ s : OnePoint (AlgebraicClosureZMod P), (toZeroMatrix s).det ≠ 0 := fun s => by rw [matrixEqOne_2]; exact one_ne_zero
  set hcoordEach : ℕ → ℝ := fun m => FiniteMassSubmoduleSystem.rank (M := A.M) (𝔟.b m ⊓ ⨅ _v : Fin 1,
    (mulEqPrime y R).comap (matrixInProof_66 (toZeroMatrix (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) with hF1Impl
  set NumberFieldLamCondition : ℕ → ℝ := fun m => FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((resInProof_4 P 𝔟).b m ⊓ ⨅ i : Fin (onePoint_24 P).card,
    (resSub_3 P 𝔟 y R ((onePoint_24 P).equivFin.symm i).1).comap
      (matrixInProof_66 (toZeroMatrix ((onePoint_24 P).equivFin.symm i).1) (2 * R) m)) with hMap_2
  have hQ := 𝔟.tendstoGt_5 (k := 1) (fun _ => toZeroMatrix OnePoint.infty) (fun _ => hOnePointNeOneNeZero _)
    (fun v w hvw => absurd (Subsingleton.elim v w) hvw) (fun _ => 2 * R) (fun _ => mulEqPrime y R)
  have hK := (resInProof_4 P 𝔟).tendstoGt_5 (fun i => toZeroMatrix ((onePoint_24 P).equivFin.symm i).1) (fun _ => hMapMatrixNeMatrix _)
    (ArithmeticProofFramework.ResidueGeometry.pairwiseNeEquivFin (onePoint_24 P)) (fun _ => 2 * R)
    (fun i => resSub_3 P 𝔟 y R ((onePoint_24 P).equivFin.symm i).1)
  have hS1 : ∑ _v : Fin 1, 2 * R = 2 * R := by simp
  have hQ' : Filter.Tendsto (fun e => hcoordEach (e + 2 * R) - FiniteMassSubmoduleSystem.rank (M := A.M) (𝔟.b e)) Filter.atTop
      (nhds (FiniteMassSubmoduleSystem.rank (M := A.M) (𝔟.supportMemIdeal (toZeroMatrix OnePoint.infty) (2 * R) ⊓ mulEqPrime y R))) := by
    have h1 : Filter.Tendsto (fun e => hcoordEach (e + ∑ _v : Fin 1, 2 * R) - FiniteMassSubmoduleSystem.rank (M := A.M) (𝔟.b e)) Filter.atTop
        (nhds (∑ _v : Fin 1, FiniteMassSubmoduleSystem.rank (M := A.M) (𝔟.supportMemIdeal (toZeroMatrix OnePoint.infty) (2 * R) ⊓ mulEqPrime y R))) := hQ
    rw [hS1, Fin.sum_univ_one] at h1
    exact h1
  set K' := P * (2 * R) with hK'
  have hAevalGt_2 : ∑ _i : Fin (onePoint_24 P).card, 2 * R = K' + 2 * R := onePointEqAdd_6 P R
  have hK2 : Filter.Tendsto (fun e => NumberFieldLamCondition (e + (K' + 2 * R)) - FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((resInProof_4 P 𝔟).b e))
      Filter.atTop (nhds ((resInProof_4 P 𝔟).matrixLimUnder (toZeroMatrix OnePoint.infty) (A.reduceFiltration P y) R + R * 𝔟.rank +
        ∑ v : ZMod P, (2 * R * 𝔟.rank - valuationIdentity P 𝔟 v (2 * R)))) := by
    have h2 : Filter.Tendsto (fun e => NumberFieldLamCondition (e + ∑ _i : Fin (onePoint_24 P).card, 2 * R) -
        FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((resInProof_4 P 𝔟).b e)) Filter.atTop
        (nhds (∑ i : Fin (onePoint_24 P).card, FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((resInProof_4 P 𝔟).supportMemIdeal
          (toZeroMatrix ((onePoint_24 P).equivFin.symm i).1) (2 * R) ⊓
            resSub_3 P 𝔟 y R ((onePoint_24 P).equivFin.symm i).1))) := hK
    rw [hAevalGt_2, onePointCard_2 P h y R] at h2
    exact h2
  have hA := hQ'.comp (Filter.tendsto_add_atTop_nat K')
  have hB := h.tendstoGtAtTop_5.comp (Filter.tendsto_add_atTop_nat K')
  have hD : Filter.Tendsto (fun e : ℕ => (e : ℝ) * 𝔟.rank - FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((resInProof_4 P 𝔟).b e))
      Filter.atTop (nhds (resInProof_4 P 𝔟).degree) := by
    have := hfd.tendstoGtAtTop_5
    rwa [hrk] at this
  have hle : ∀ e : ℕ, ((fun e => hcoordEach (e + 2 * R) - FiniteMassSubmoduleSystem.rank (M := A.M) (𝔟.b e)) ∘ (fun a => a + K')) e -
      ((fun e : ℕ => (e : ℝ) * 𝔟.rank - FiniteMassSubmoduleSystem.rank (M := A.M) (𝔟.b e)) ∘ (fun a => a + K')) e + K' * 𝔟.rank ≤
      (NumberFieldLamCondition (e + (K' + 2 * R)) - FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((resInProof_4 P 𝔟).b e)) -
        ((e : ℝ) * 𝔟.rank - FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((resInProof_4 P 𝔟).b e)) := by
    intro e
    simp only [Function.comp]
    have hm : e + K' + 2 * R = e + (K' + 2 * R) := by omega
    have h12 : hcoordEach (e + (K' + 2 * R)) ≤ NumberFieldLamCondition (e + (K' + 2 * R)) := by
      simp only [hF1Impl, hMap_2, iInf_const]
      exact comapSubmoduleMatrix P h y R _
    rw [hm]
    push_cast
    linarith
  have hlim := le_of_tendsto_of_tendsto' ((hA.sub hB).add_const ((K' : ℝ) * 𝔟.rank)) (hK2.sub hD) hle
  have hc : FiniteMassSubmoduleSystem.rank (M := A.M) (𝔟.supportMemIdeal (toZeroMatrix OnePoint.infty) (2 * R) ⊓ mulEqPrime y R) =
      𝔟.matrixLimUnder (toZeroMatrix OnePoint.infty) y R + R * 𝔟.rank := by
    rw [SaturatedFamily.matrixLimUnder]; ring
  rw [hc] at hlim
  have hsum : ∑ v : ZMod P, (2 * R * 𝔟.rank - valuationIdentity P 𝔟 v (2 * R)) =
      (K' : ℝ) * 𝔟.rank - ∑ v : ZMod P, valuationIdentity P 𝔟 v (2 * R) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hK']
    push_cast
    ring
  rw [hsum] at hlim
  linarith

theorem matrixBound_50 {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) {y : A.M.F} {R : ℕ} (hy : IsIntegerStepWithin y R) (q : ℕ)
    {p : AlgebraicClosureZMod P × AlgebraicClosureZMod P} (hp : p ≠ 0) :
    𝔟.matrixLimUnder (toZeroMatrix OnePoint.infty) y R - 𝔟.degree + ∑ v : ZMod P, valuationIdentity P 𝔟 v q ≤
      conePairing (L2Filtration.ofLatticeElement ((resInProof_4 P 𝔟).fiber p)) (A.reduceFiltration P y) := by
  obtain ⟨hfd, -, -, -⟩ := resIdentity_11 P h
  set R' := max R q with hR'
  have hyR : IsIntegerStepWithin y R' := hy.mono (le_max_left _ _)
  have hIsIntegralIdentity : IsIntegerStepWithin (A.reduceFiltration P y) R' := ArithmeticGaussianGeometry.supportMonomialRes P hyR
  have hOnePointNeOneNeZero : (toZeroMatrix (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero
  have hMapMatrixNeMatrix : (toZeroMatrix (OnePoint.infty : OnePoint (AlgebraicClosureZMod P))).det ≠ 0 := by
    rw [matrixEqOne_2]; exact one_ne_zero
  have hc : 𝔟.matrixLimUnder (toZeroMatrix OnePoint.infty) y R = 𝔟.matrixLimUnder (toZeroMatrix OnePoint.infty) y R' := by
    rw [← SaturatedFamily.natAbsInlBoundEq hOnePointNeOneNeZero 𝔟 hy, SaturatedFamily.natAbsInlBoundEq hOnePointNeOneNeZero 𝔟 hyR]
  have hordImpl : ∑ v : ZMod P, valuationIdentity P 𝔟 v q ≤ ∑ v : ZMod P, valuationIdentity P 𝔟 v (2 * R') :=
    Finset.sum_le_sum fun v _ => monotoneGtValuationIdentity P h v (by omega)
  have key := matrixLeRes P h y R'
  let D : Data (A.res P).M 1 :=
    { g := fun _ => toZeroMatrix OnePoint.infty
      det := fun _ => hMapMatrixNeMatrix
      pairwise_point_ne := fun v w hvw => absurd (Subsingleton.elim v w) hvw
      z := fun _ => A.reduceFiltration P y
      R := fun _ => R'
      int := fun _ => hIsIntegralIdentity }
  have hD := D.leOfTendstoTendstoGtLe hfd hp
  rw [sumIdentitySumUnivOneEq D p hp] at hD
  have hdegImpl : D.matrixInProof_240 (resInProof_4 P 𝔟) =
      (resInProof_4 P 𝔟).matrixLimUnder (toZeroMatrix OnePoint.infty) (A.reduceFiltration P y) R' - (resInProof_4 P 𝔟).degree := by
    simp [Data.matrixInProof_240, D]
  rw [hdegImpl] at hD
  linarith

end ZeroFreeHalfPlane
