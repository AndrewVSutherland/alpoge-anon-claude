module

public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.ValuationBound
public import P.RationalPointApproximation.FamilyResidueBounds.OnePoint

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.BinaryForms

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

theorem lastBound_2 (D : Data M k) (D' : Data M (k + 1)) (hg : ∀ v : Fin k, D'.g v.castSucc = D.g v)
    (hz : ∀ v : Fin k, D'.z v.castSucc = D.z v) (hR : ∀ v : Fin k, D'.R v.castSucc = D.R v)
    {p : K × K} (hp : p ≠ 0) :
    (radius (D'.saturatedFiltration.fiber p) ^ 2 - radius (D.saturatedFiltration.fiber p) ^ 2) / 2 - radius (D'.z (Fin.last k)) ^ 2 ≤
      D.saturatedFiltration.matrixLimUnder (D'.g (Fin.last k)) (D'.z (Fin.last k)) (D'.R (Fin.last k)) := by
  classical
  let D0Impl : Data M (k + 1) :=
    { D' with
      z := fun v => if v = Fin.last k then 0 else D'.z v
      int := fun v => by
        show IsIntegerStepWithin (if v = Fin.last k then 0 else D'.z v) (D'.R v)
        by_cases h : v = Fin.last k
        · rw [if_pos h]
          exact IsIntegerStepWithin.aevalIff.mono (Nat.zero_le _)
        · rw [if_neg h]
          exact D'.int v }
  have hgcImpl : ∀ v : Fin k, ∃ c : K, D0Impl.g (Fin.castSuccEmb v) 0 = c • D.g v 0 := fun v =>
    ⟨1, by simp [D0Impl, hg v]⟩
  have hzcImpl : ∀ v : Fin k, D0Impl.z (Fin.castSuccEmb v) = (D.z v).shift (((fun _ : Fin k => (0 : ℤ)) v : ℤ) : ℝ) := by
    intro v
    simp [D0Impl, hz v]
  have rangeCondition_9 : ∀ w ∉ Set.range (Fin.castSuccEmb : Fin k ↪ Fin (k + 1)), D0Impl.z w = 0 := by
    intro w hw
    have hwl : w = Fin.last k := by
      by_contra hNeInProof
      exact hw ⟨w.castPred hNeInProof, by simp⟩
    simp [D0Impl, hwl]
  have hD0 : D0Impl.saturatedFiltration = D.saturatedFiltration := by
    apply cIdentity_21
    funext a
    have := stepIdentity_55 D D0Impl Fin.castSuccEmb (fun _ => (0 : ℤ)) hgcImpl hzcImpl rangeCondition_9 a
    simpa using this
  set nd : Fin (k + 1) → OnePoint K := fun v => onePoint_19 (D'.g v) with hnd
  have hinj : Function.Injective nd := injectiveGtOnePoint_3 D'
  set N : Finset (OnePoint K) := Finset.univ.image nd with hXIdentity_2
  let z' : OnePoint K → M.F := fun s => if h : ∃ v, nd v = s then D'.z h.choose else 0
  let z0 : OnePoint K → M.F := fun s => if s = nd (Fin.last k) then 0 else z' s
  have hz' : ∀ v, D'.z v = z' (nd v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    show D'.z v = if h : ∃ w, nd w = nd v then D'.z h.choose else 0
    rw [dif_pos h, hinj h.choose_spec]
  have hz0Impl : ∀ v, D0Impl.z v = z0 (nd v) := by
    intro v
    show (if v = Fin.last k then 0 else D'.z v) = (if nd v = nd (Fin.last k) then 0 else z' (nd v))
    by_cases hvImpl : v = Fin.last k
    · rw [if_pos hvImpl, if_pos (by rw [hvImpl])]
    · have hNeInProof : nd v ≠ nd (Fin.last k) := fun h => hvImpl (hinj h)
      rw [if_neg hvImpl, if_neg hNeInProof]
      exact hz' v
  have hN : ∀ s, s ∈ N ↔ s ∈ Set.range nd := by
    intro s
    simp [hXIdentity_2]
  have hSupportCard : ∀ v, D'.natDegreeNeEval v (homogeneousCoords (nd v)) = 0 := fun v => onePointEqZero_3 (D'.g v)
  have hEvalIdentity_20 : ∀ v, D0Impl.natDegreeNeEval v (homogeneousCoords (nd v)) = 0 := hSupportCard
  have H0 := Data.eRealSubmonoidEnd D0Impl (Frobenius.ackMembership K) N z0 nd hN hEvalIdentity_20 hz0Impl
  have H' := Data.eRealSubmonoidEnd D' (Frobenius.ackMembership K) N z' nd hN hSupportCard hz'
  have hCardEqMono := (H0.powLeDist_2 H').2
  rw [hD0] at hCardEqMono
  have hNBound_6 : nd (Fin.last k) ∈ N := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hx : z' (nd (Fin.last k)) = D'.z (Fin.last k) := (hz' _).symm
  have hLastEqIfPos : z0 (nd (Fin.last k)) = 0 := if_pos rfl
  have hoff : ∀ s, s ≠ nd (Fin.last k) → z0 s = z' s := fun s hs => if_neg hs
  have hdist : ∑ s ∈ N, dist (z0 s) (z' s) = radius (D'.z (Fin.last k)) := by
    rw [Finset.sum_eq_single_of_mem (nd (Fin.last k)) hNBound_6]
    · rw [hLastEqIfPos, hx]
      have := distIdentity_4 (0 : M.F) (D'.z (Fin.last k))
      rwa [xIdentity] at this
    · intro s _ hs
      rw [hoff s hs, dist_self]
  have lKCondition : submonoidEnd.TotalDegreeTopCondition N z' (D.saturatedFiltration.submonoidEnd_3 (Frobenius.ackMembership K) 0) - submonoidEnd.TotalDegreeTopCondition N z0 (D.saturatedFiltration.submonoidEnd_3 (Frobenius.ackMembership K) 0) =
      submonoidEnd.isIntegralToSubring (nd (Fin.last k)) (D'.z (Fin.last k)) (D.saturatedFiltration.submonoidEnd_3 (Frobenius.ackMembership K) 0) := by
    unfold submonoidEnd.TotalDegreeTopCondition
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem (nd (Fin.last k)) hNBound_6]
    · rw [hLastEqIfPos, hx, submonoidEnd.valueEqZero_29, sub_zero]
    · intro s _ hs
      rw [hoff s hs, sub_self]
  have hcon : submonoidEnd.isIntegralToSubring (nd (Fin.last k)) (D'.z (Fin.last k)) (D.saturatedFiltration.submonoidEnd_3 (Frobenius.ackMembership K) 0) =
      D.saturatedFiltration.matrixLimUnder (D'.g (Fin.last k)) (D'.z (Fin.last k)) (D'.R (Fin.last k)) := by
    have oneLeExpExp : (Frobenius.ackMembership K).down 0 (nd (Fin.last k)) = nd (Fin.last k) := sIdentity_9 _ _
    rw [SaturatedFiltration.constSubmonoidEndEq, oneLeExpExp]
    simp only [Frobenius.ackMembershipEqOne, one_smul, NNReal.coe_one, div_one]
    show D.saturatedFiltration.isIntegralToSubring (toZeroMatrix (onePoint_19 (D'.g (Fin.last k)))) (D'.z (Fin.last k)) = _
    rw [matrixIdentity_544 D.saturatedFiltration (D'.det _), SaturatedFiltration.natAbsInlBoundEq (D'.det _) D.saturatedFiltration (D'.int _)]
  have hn1 : radius (D'.saturatedFiltration.submonoidEnd_3 (Frobenius.ackMembership K) 0) ^ 2 = radius (D'.saturatedFiltration.fiber p) ^ 2 := by
    rw [← matrixEqPow, SaturatedFiltration.matrixIdentity_123, SaturatedFiltration.powIdentity_8 _ hp]
  have hn2 : radius (D.saturatedFiltration.submonoidEnd_3 (Frobenius.ackMembership K) 0) ^ 2 = radius (D.saturatedFiltration.fiber p) ^ 2 := by
    rw [← matrixEqPow, SaturatedFiltration.matrixIdentity_123, SaturatedFiltration.powIdentity_8 _ hp]
  rw [lKCondition, hdist, hcon, hn1, hn2] at hCardEqMono
  linarith

theorem powBoundInProof_101 (D : Data M k) {ζ : ℝ} (hζ : ∀ v, radius (D.z v) ≤ ζ) {p : K × K} (hp : p ≠ 0) :
    D.saturatedFiltration.ringHomEqSupport ≤ ((k : ℝ) ^ 2 * ζ ^ 2 - radius (D.saturatedFiltration.fiber p) ^ 2) / 2 := by
  have hdegImpl := D.onePointInftyEq
  unfold Data.TotalDegreeTopCondition at hdegImpl
  rw [D.saturatedFiltration.powIdentity_8 hp] at hdegImpl
  have elimNode : ∀ v, D.saturatedFiltration.matrixLimUnder (D.g v) (D.z v) (D.R v) ≤ ζ * radius (D.saturatedFiltration.fiber p) := by
    intro v
    have h1 := (limUnderLeMatrix (D.det v) D.saturatedFiltration (D.z v) (D.R v) (D.int v)).2
    have hp' : ((-(D.g v) 0 1, (D.g v) 0 0) : K × K) ≠ 0 := by
      intro h
      apply D.det v
      have h01Impl : (D.g v) 0 1 = 0 := by simpa using congrArg Prod.fst h
      have h00Impl : (D.g v) 0 0 = 0 := by simpa using congrArg Prod.snd h
      rw [Matrix.det_fin_two, h01Impl, h00Impl]
      ring
    have e1 := D.saturatedFiltration.powIdentity_8 hp
    have e2 := D.saturatedFiltration.powIdentity_8 hp'
    have h2 : radius (D.saturatedFiltration.fiber (-(D.g v) 0 1, (D.g v) 0 0)) ≤ radius (D.saturatedFiltration.fiber p) := by
      nlinarith [valueNonneg (D.saturatedFiltration.fiber (-(D.g v) 0 1, (D.g v) 0 0)), valueNonneg (D.saturatedFiltration.fiber p)]
    calc D.saturatedFiltration.matrixLimUnder (D.g v) (D.z v) (D.R v) ≤ conePairing (D.z v) (D.saturatedFiltration.fiber (-(D.g v) 0 1, (D.g v) 0 0)) := h1
      _ ≤ |conePairing (D.z v) (D.saturatedFiltration.fiber (-(D.g v) 0 1, (D.g v) 0 0))| := le_abs_self _
      _ ≤ radius (D.z v) * radius (D.saturatedFiltration.fiber (-(D.g v) 0 1, (D.g v) 0 0)) := matrixLeMul _ _
      _ ≤ ζ * radius (D.saturatedFiltration.fiber p) :=
        mul_le_mul (hζ v) h2 (valueNonneg _) ((valueNonneg _).trans (hζ v))
  have hsum : ∑ v, D.saturatedFiltration.matrixLimUnder (D.g v) (D.z v) (D.R v) ≤ k * (ζ * radius (D.saturatedFiltration.fiber p)) := by
    calc ∑ v, D.saturatedFiltration.matrixLimUnder (D.g v) (D.z v) (D.R v) ≤ ∑ _v : Fin k, ζ * radius (D.saturatedFiltration.fiber p) :=
          Finset.sum_le_sum fun v _ => elimNode v
      _ = k * (ζ * radius (D.saturatedFiltration.fiber p)) := by simp
  nlinarith [sq_nonneg ((k : ℝ) * ζ - radius (D.saturatedFiltration.fiber p))]

end ZeroFreeHalfPlane
