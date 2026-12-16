module
public import P.ThetaIntegralModels.ThetaConstants.ContDiffOnFderiv
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

noncomputable section

namespace Arithmetic.MatrixConditionSubmonoidSingleData

open TopologicalSpace

variable {ι : Type}

private theorem mvPolynomialIdentity_9 [Fintype ι] {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (f : ι → A)
    (P : MvPolynomial ι ℂ) :
    D (MvPolynomial.aeval f P) = ∑ s, MvPolynomial.aeval f (MvPolynomial.pderiv s P) * D (f s) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h2 : ∑ s, MvPolynomial.aeval f (p * MvPolynomial.pderiv s (MvPolynomial.X i)) * D (f s) =
        MvPolynomial.aeval f p * D (f i) := by
      rw [Finset.sum_eq_single i (fun s _ hs => by rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hs)]; simp)
        (by simp)]
      simp
    simp only [MvPolynomial.pderiv_mul, map_add, add_mul, Finset.sum_add_distrib, h2]
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    simp only [map_mul, MvPolynomial.aeval_X]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring

private theorem mvPolynomialLtTotalDegree {P : MvPolynomial ι ℂ} {s : ι} (h : MvPolynomial.pderiv s P ≠ 0) :
    (MvPolynomial.pderiv s P).totalDegree < P.totalDegree := by
  have key : ∀ m ∈ (MvPolynomial.pderiv s P).support, (m.sum fun _ e => e) < P.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hm' : m + Finsupp.single s 1 ∈ P.support := MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hm)
    have hle := MvPolynomial.le_totalDegree hm'
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
    omega
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h)
  rw [MvPolynomial.totalDegree]
  exact (Finset.sup_lt_iff (lt_of_le_of_lt (Nat.zero_le _) (key m hm))).2 key

private theorem aevalEqMvPolynomial_2 {P : MvPolynomial ι ℂ} (h : P.totalDegree ≠ 0) :
    ∃ s, MvPolynomial.pderiv s P ≠ 0 := by
  obtain ⟨m, hm, hm0⟩ : ∃ m ∈ P.support, m ≠ 0 := by
    by_contra! H
    refine h (Nat.eq_zero_of_le_zero ?_)
    rw [MvPolynomial.totalDegree]
    exact Finset.sup_le fun m hm => by simp [H m hm]
  obtain ⟨s, hs⟩ : ∃ s, m s ≠ 0 := by
    by_contra! H
    exact hm0 (Finsupp.ext H)
  refine ⟨s, fun h0 => ?_⟩
  have hle : Finsupp.single s 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hs)
  have hc := congrArg (fun q : MvPolynomial ι ℂ => q.coeff (m - Finsupp.single s 1)) h0
  rw [MvPolynomial.coeff_pderiv, tsub_add_cancel_of_le hle, AddMonoidAlgebra.coeff_zero] at hc
  exact mul_ne_zero (MvPolynomial.mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _) hc

private theorem eEqZero [Fintype ι] {U : Opens (ι → ℂ)} (hU : IsPreconnected (U : Set (ι → ℂ)))
    {a b : subalgebraInProof_12 U} (h : a * b = 0) (ha : a ≠ 0) : b = 0 := by
  obtain ⟨x, hx⟩ : ∃ x : U, a.1 x ≠ 0 := by
    by_contra! H
    exact ha (Subtype.ext (funext H))
  set S : Set (ι → ℂ) := {y | ∀ᶠ z in nhds y, subalgebraInProof_12.castSuccEqLast b z = 0} with hS
  have hSo : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hxS : (x : ι → ℂ) ∈ S := by
    have hc : ContinuousAt (subalgebraInProof_12.castSuccEqLast a) x := (subalgebraInProof_12.differentiableAtSubalgebra a x.2).continuousAt
    have hax : subalgebraInProof_12.castSuccEqLast a x ≠ 0 := by rwa [subalgebraInProof_12.subalgebraIdentity]
    filter_upwards [hc.eventually_ne hax, U.isOpen.mem_nhds x.2] with z hz hzUImpl
    have h1 : a.1 ⟨z, hzUImpl⟩ * b.1 ⟨z, hzUImpl⟩ = 0 := congrArg (fun k : subalgebraInProof_12 U => k.1 ⟨z, hzUImpl⟩) h
    have e1 := subalgebraInProof_12.subalgebraIdentity a ⟨z, hzUImpl⟩
    have e2 := subalgebraInProof_12.subalgebraIdentity b ⟨z, hzUImpl⟩
    change subalgebraInProof_12.castSuccEqLast a z = _ at e1
    change subalgebraInProof_12.castSuccEqLast b z = _ at e2
    rw [← e1, ← e2] at h1
    exact (mul_eq_zero.1 h1).resolve_left hz
  set T : Set (ι → ℂ) := {y | y ∈ U ∧ y ∉ S} with hT
  have isOpenInProof_32 : IsOpen T := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyU, hyS⟩
    obtain ⟨r, hr, hrUImpl⟩ := Metric.isOpen_iff.1 U.isOpen y hyU
    refine ⟨r, hr, fun z hz => ⟨hrUImpl hz, fun hCoeffMemS => hyS ?_⟩⟩
    let B : Opens (ι → ℂ) := ⟨Metric.ball y r, Metric.isOpen_ball⟩
    have hBUImpl : Set.MapsTo id (B : Set (ι → ℂ)) U := fun w hw => hrUImpl hw
    have logHeightLeFinrank : ∀ᶠ w in nhds (⟨z, hz⟩ : B), subalgebraInProof_12.castSuccEqLast b w.1 = 0 :=
      (continuous_subtype_val.continuousAt (x := (⟨z, hz⟩ : B))).eventually hCoeffMemS
    have hg0 : subalgebraInProof_12.preimageImpl id contDiffOn_id hBUImpl b = 0 :=
      subalgebraInProof_12.fEqZero_7 (convex_ball y r) _ ⟨z, hz⟩ (by
        filter_upwards [logHeightLeFinrank] with w hw
        exact (subalgebraInProof_12.subalgebraIdentity b ⟨w.1, hBUImpl w.2⟩).symm.trans hw)
    filter_upwards [Metric.ball_mem_nhds y hr] with w hw
    have hw0 : b.1 ⟨w, hrUImpl hw⟩ = 0 :=
      congrArg (fun k : subalgebraInProof_12 B => k.1 ⟨w, hw⟩) hg0
    exact (subalgebraInProof_12.subalgebraIdentity b ⟨w, hrUImpl hw⟩).trans hw0
  have hallImpl : ∀ y ∈ (U : Set (ι → ℂ)), y ∈ S := by
    by_contra! H
    obtain ⟨y, hyU, hyS⟩ := H
    obtain ⟨z, -, hCoeffMemS, hzT⟩ := hU S T hSo isOpenInProof_32
      (fun w hw => by
        by_cases hwS : w ∈ S
        exacts [Or.inl hwS, Or.inr ⟨hw, hwS⟩])
      ⟨x, x.2, hxS⟩ ⟨y, hyU, hyU, hyS⟩
    exact hzT.2 hCoeffMemS
  apply Subtype.ext
  funext y
  change b.1 y = 0
  rw [← subalgebraInProof_12.subalgebraIdentity]
  exact (hallImpl y y.2).self_of_nhds

theorem subalgebraInProof_12.algebraicIndependent_7 {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : TopologicalSpace.Opens (ι → ℂ)} (hU : IsPreconnected (U : Set (ι → ℂ))) {f : ι → subalgebraInProof_12 U}
    (hf : subalgebraInProof_12.matrixDependent f ≠ 0) : AlgebraicIndependent ℂ f := by
  classical
  rw [algebraicIndependent_iff]
  by_contra! H
  obtain ⟨P₀, hPderiv_7, hP₀⟩ := H
  have hex : ∃ n, ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧ MvPolynomial.aeval f P = 0 ∧ P.totalDegree = n :=
    ⟨_, P₀, hP₀, hPderiv_7, rfl⟩
  obtain ⟨P, hP, hPf, hSumMemRange⟩ := Nat.find_spec hex
  have hminImpl : ∀ Q : MvPolynomial ι ℂ, Q ≠ 0 → MvPolynomial.aeval f Q = 0 → Nat.find hex ≤ Q.totalDegree :=
    fun Q hQ hQf => Nat.find_min' hex ⟨Q, hQ, hQf, rfl⟩
  have hdegImpl : P.totalDegree ≠ 0 := by
    intro h0
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h0
    have hc : P.coeff 0 ≠ 0 := fun hc => hP (by rw [hC, hc, map_zero])
    rw [hC, MvPolynomial.aeval_C] at hPf
    have h1 : (1 : subalgebraInProof_12 U) = 0 := by
      rw [← map_one (algebraMap ℂ (subalgebraInProof_12 U)), ← inv_mul_cancel₀ hc, map_mul, hPf, mul_zero]
    exact hf (by rw [← mul_one (subalgebraInProof_12.matrixDependent f), h1, mul_zero])
  obtain ⟨s, hs⟩ := aevalEqMvPolynomial_2 hdegImpl
  have hvImpl : MvPolynomial.aeval f (MvPolynomial.pderiv s P) ≠ 0 := fun h0 => by
    have h1 := hminImpl _ hs h0
    have h2 := mvPolynomialLtTotalDegree hs
    omega
  let J : Matrix ι ι (subalgebraInProof_12 U) := Matrix.of fun s t : ι => subalgebraInProof_12.derivationAdicCompletion U (Pi.single t 1) (f s)
  have hkerImpl : J.transpose.mulVec (fun s => MvPolynomial.aeval f (MvPolynomial.pderiv s P)) = 0 := by
    funext t
    rw [Matrix.mulVec_transpose]
    simp only [Matrix.vecMul, dotProduct, J, Matrix.of_apply, Pi.zero_apply]
    rw [← mvPolynomialIdentity_9, hPf, map_zero]
  have hdetImpl := Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hkerImpl (i := s)
    (mem_nonZeroDivisors_iff_right.2 fun a ha => eEqZero hU (by rw [mul_comm]; exact ha) hvImpl)
  rw [Matrix.det_transpose] at hdetImpl
  exact hf hdetImpl

end Arithmetic.MatrixConditionSubmonoidSingleData
