module
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WeightedTotalDegreeMemVars
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.PolynomialMvPolynomial
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ResultantNeZero
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.RangePos

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

namespace MvPolynomialCertIsHomogeneousData

theorem natDegreeBound_21 {σ k : Type*} [CommRing k] [DecidableEq σ] (y : σ)
    {P : MvPolynomial σ k} {a : σ →₀ ℕ} (ha : a ∈ P.support) : a y ≤ (polynomialMvPolynomial y P).natDegree := by
  refine Polynomial.le_natDegree_of_ne_zero fun h => mem_support_iff.mp ha ?_
  have h1 := coeffIdentity_68 y P (a y) (a.erase y)
  rw [h] at h1
  simpa [Finsupp.erase_add_single] using h1.symm
theorem polynomialIdentity_74 {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ] {rk : σ → ℕ}
    (hrk : Function.Injective rk) {l : ℕ} {y : σ} (hy : rk y = l)
    {τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k} (hτ : ConstVarSaturationData rk τ)
    {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) :
    polynomialMvPolynomial y (τ P) = Polynomial.taylor (τ (X y) - X y)
      ((polynomialMvPolynomial y P).map (τ : MvPolynomial σ k →+* MvPolynomial σ k)) := by
  have hr : τ (X y) - X y ∈ supported k {v | rk v < l} := hy ▸ hτ y
  have uniformPoints_2 : y ∉ {v | rk v < l} := by simp [hy]
  rw [supported_eq_adjoin_X] at hP
  induction hP using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, hvImpl, rfl⟩ := hx
    by_cases hvy : v = y
    · subst hvy
      rw [mvPolynomialEqPolynomial_6, Polynomial.map_X, Polynomial.taylor_X]
      conv_lhs => rw [← add_sub_cancel (X v) (τ (X v))]
      rw [map_add, mvPolynomialEqPolynomial_6, polynomialIdentity_37 uniformPoints_2 hr]
    · have hvl : rk v < l :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp hvImpl) fun h => hvy (hrk (h.trans hy.symm))
      have hMulIdentity_12 : τ (X v) ∈ supported k {u | rk u < l} := by
        have h1 : X v ∈ supported k {u | rk u < l} := X_mem_supported.mpr hvl
        have h2 : τ (X v) - X v ∈ supported k {u | rk u < l} :=
          supported_mono (fun u (hu : rk u < rk v) => hu.trans hvl) (hτ v)
        simpa only [add_sub_cancel] using add_mem h1 h2
      rw [polynomialIdentity_37 uniformPoints_2 hMulIdentity_12, mvPolynomialEqPolynomial_4 hvy, Polynomial.map_C, Polynomial.taylor_C]
      rfl
  | algebraMap a => simp [algebraMap_eq, mvPolynomialEqPolynomial_5]
  | add x z _ _ hx hz => simp only [map_add, Polynomial.map_add, hx, hz]
  | mul x z _ _ hx hz => simp only [map_mul, Polynomial.map_mul, hx, hz, Polynomial.taylor_mul]
end MvPolynomialCertIsHomogeneousData

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem elim (hw : ∀ v, 0 < w v) (hrk : Function.Injective rk) {P Q : MvPolynomial σ k}
    {N s M l : ℕ} (hP : P ≠ 0) (hPQ : IsRelPrime P Q)
    (hPl : P ∈ supported k {v | rk v < l + 1}) (hQl : Q ∈ supported k {v | rk v < l + 1})
    (hPN : PolynomialCondition w N P) (polynomialCondition_12 : PolynomialCondition w N Q) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧ PolynomialCondition w N' R ∧
      0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
      ∀ τ, ConstVarSaturationData rk τ → SupportFinsuppCondition w s (τ P) → SupportFinsuppCondition w s (τ Q) → SupportFinsuppCondition w s' (τ R) := by
  classical
  have hM' : M ≤ 8 * (M + 1) ^ 2 := by nlinarith
  by_cases hl : P ∈ supported k {v | rk v < l}
  · exact ⟨P, N, s, hP, hl, hPN, hs, hM.trans (Nat.mul_le_mul_right s hM'), fun _ _ h _ => h⟩
  obtain ⟨y, hy⟩ : ∃ y, rk y = l := by
    by_contra h
    push_neg at h
    exact hl (supported_mono (fun v (hvImpl : rk v < l + 1) =>
      (lt_of_le_of_ne (Nat.lt_succ_iff.mp hvImpl) (h v) : rk v < l)) hPl)
  have hm : 0 < (MvPolynomialCertIsHomogeneousData.polynomialMvPolynomial y P).natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => hl ?_
    rw [mem_supported] at hPl ⊢
    intro v hvImpl
    obtain ⟨a, ha, hav⟩ := (mem_vars v).1 hvImpl
    refine lt_of_le_of_ne (Nat.lt_succ_iff.mp (hPl hvImpl)) fun hvl => ?_
    have h1 := MvPolynomialCertIsHomogeneousData.natDegreeBound_21 y ha
    rw [h0, ← hrk (hvl.trans hy.symm)] at h1
    exact Finsupp.mem_support_iff.mp hav (Nat.le_zero.mp h1)
  have hR : Polynomial.resultant (MvPolynomialCertIsHomogeneousData.polynomialMvPolynomial y P) (MvPolynomialCertIsHomogeneousData.polynomialMvPolynomial y Q) ≠ 0 := by
    have e : Polynomial.resultant (MvPolynomialCertIsHomogeneousData.polynomialMvPolynomial y P) (MvPolynomialCertIsHomogeneousData.polynomialMvPolynomial y Q) =
        rename Subtype.val (Polynomial.resultant (MvPolynomialCertIsHomogeneousData.mvPolynomialInProof_12 (k := k) y P) (MvPolynomialCertIsHomogeneousData.mvPolynomialInProof_12 y Q)) := by
      simp only [MvPolynomialCertIsHomogeneousData.natDegreeEqMvPolynomial]
      rw [MvPolynomialCertIsHomogeneousData.mvPolynomialRename_4 y P, MvPolynomialCertIsHomogeneousData.mvPolynomialRename_4 y Q, Polynomial.resultant_map_map]
      rfl
    have hfg : IsRelPrime (MvPolynomialCertIsHomogeneousData.mvPolynomialInProof_12 (k := k) y P) (MvPolynomialCertIsHomogeneousData.mvPolynomialInProof_12 y Q) := fun d hdP hMvPolynomialIdentity_8 => by
      have h1 := map_dvd (MvPolynomialCertIsHomogeneousData.mvPolynomialInProof_12 (k := k) y).symm hdP
      have h2 := map_dvd (MvPolynomialCertIsHomogeneousData.mvPolynomialInProof_12 (k := k) y).symm hMvPolynomialIdentity_8
      simp only [AlgEquiv.symm_apply_apply] at h1 h2
      simpa using (hPQ h1 h2).map (MvPolynomialCertIsHomogeneousData.mvPolynomialInProof_12 (k := k) y)
    have hf : MvPolynomialCertIsHomogeneousData.mvPolynomialInProof_12 (k := k) y P ≠ 0 := fun h => hP ((MvPolynomialCertIsHomogeneousData.mvPolynomialInProof_12 y).injective (by simp [h]))
    rw [e]
    exact fun h => MvPolynomialCertIsHomogeneousData.resultantNeZero_2 hf hfg
      (rename_injective _ Subtype.val_injective (h.trans (map_zero _).symm))
  have hMulBound_36 : ((MvPolynomialCertIsHomogeneousData.polynomialMvPolynomial y P).natDegree + (MvPolynomialCertIsHomogeneousData.polynomialMvPolynomial y Q).natDegree) * w y ≤ 2 * N := by
    have h1 := MvPolynomialCertIsHomogeneousData.natDegreeLeN_6 (y := y) hPN
    have h2 := MvPolynomialCertIsHomogeneousData.natDegreeLeN_6 (y := y) polynomialCondition_12
    rw [add_mul]
    linarith
  obtain ⟨hs', hN'⟩ := MvPolynomialCertIsHomogeneousData.rangePos (by omega) (hw y) hs hM hMulBound_36
  refine ⟨_, _, _, hR, MvPolynomialCertIsHomogeneousData.resultantMembership (supported k {v | rk v < l}).toSubring
    (MvPolynomialCertIsHomogeneousData.coeffMemSupported hrk hy hPl) (MvPolynomialCertIsHomogeneousData.coeffMemSupported hrk hy hQl) _ _,
    MvPolynomialCertIsHomogeneousData.polynomialConditionResultant (fun i => (MvPolynomialCertIsHomogeneousData.polynomialConditionCoeff hPN i).mono (Nat.sub_le _ _))
      (fun i => (MvPolynomialCertIsHomogeneousData.polynomialConditionCoeff polynomialCondition_12 i).mono (Nat.sub_le _ _)) _ _, hs', hN', ?_⟩
  intro τ hτ hPBound_7 hAlgebraMapIdentity_16
  have e : τ (Polynomial.resultant (MvPolynomialCertIsHomogeneousData.polynomialMvPolynomial y P) (MvPolynomialCertIsHomogeneousData.polynomialMvPolynomial y Q)) = Polynomial.resultant
      (MvPolynomialCertIsHomogeneousData.polynomialMvPolynomial y (τ P)) (MvPolynomialCertIsHomogeneousData.polynomialMvPolynomial y (τ Q)) (MvPolynomialCertIsHomogeneousData.polynomialMvPolynomial y P).natDegree (MvPolynomialCertIsHomogeneousData.polynomialMvPolynomial y Q).natDegree := by
    rw [MvPolynomialCertIsHomogeneousData.polynomialIdentity_74 hrk hy hτ hPl, MvPolynomialCertIsHomogeneousData.polynomialIdentity_74 hrk hy hτ hQl,
      MvPolynomialCertIsHomogeneousData.resultantIdentity _ _ _ Polynomial.natDegree_map_le Polynomial.natDegree_map_le,
      Polynomial.resultant_map_map]
    rfl
  rw [e]
  exact MvPolynomialCertIsHomogeneousData.sumMemRange_4 (fun i => MvPolynomialCertIsHomogeneousData.coeffInProof_11 hPBound_7 i) (fun i => MvPolynomialCertIsHomogeneousData.coeffInProof_11 hAlgebraMapIdentity_16 i) _ _
end WittVectorDegrees
