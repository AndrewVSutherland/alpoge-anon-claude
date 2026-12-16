module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition
public import P.DiophantineApplications.FunctionSizeBounds.HsizeUniv
public import P.DiophantineApplications.FunctionSizeBounds.MvPolynomial
public import P.DiophantineApplications.FunctionSizeBounds.IsHomogeneousEntry
public import P.DiophantineApplications.FunctionSizeBounds.MvPolynomialAeval
public import P.DiophantineApplications.CurveDerivativeSizes.CharZeroCharZeroOfInjectiveAlgebra3

@[expose] public section

noncomputable section
namespace Corollaries.Curves

namespace CorollariesCurvesCondition

open MvPolynomial Arithmetic.V.EffectiveForm LiftCondition_50

private theorem mvPolynomialEqPolynomial_36 {L J : Type} [Field L] [DecidableEq J] (j₀ : J) (γ : J →₀ ℕ)
    (a : L) :
    mvPolynomialInProof_92 j₀ (monomial γ a) =
      Polynomial.C (monomial (γ.erase j₀) a) * (Polynomial.X + Polynomial.C (X j₀)) ^ γ j₀ := by
  have hγ : γ = γ.erase j₀ + Finsupp.single j₀ (γ j₀) := by
    ext j
    by_cases hj : j = j₀
    · simp [hj]
    · simp [hj, Finsupp.erase_ne]
  have hrestImpl : mvPolynomialInProof_92 j₀ (monomial (γ.erase j₀) a) = Polynomial.C (monomial (γ.erase j₀) a) := by
    rw [mvPolynomialInProof_92, aeval_monomial, monomial_eq, map_mul, Finsupp.prod, Finsupp.prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : j ≠ j₀ := by
      rintro rfl
      exact Finsupp.mem_support_iff.mp hj Finsupp.erase_same
    rw [ite_eq_right hj', add_zero, map_pow]
  have hsplit : monomial γ a = monomial (γ.erase j₀) a * X j₀ ^ γ j₀ := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← hγ]
  have hX : mvPolynomialInProof_92 j₀ (X j₀ : MvPolynomial J L) = Polynomial.X + Polynomial.C (X j₀) := by
    rw [mvPolynomialInProof_92, aeval_X, ite_eq_left rfl, add_comm]
  rw [hsplit, map_mul, map_pow, hrestImpl, hX]

private theorem mvPolynomialEqCoeff_38 {L J : Type} [Field L] [DecidableEq J] (j₀ : J)
    (F : MvPolynomial J L)
    (i : ℕ) (β : J →₀ ℕ) :
    ((mvPolynomialInProof_92 j₀ F).coeff i).coeff β = ((β j₀ + i).choose i : L) * F.coeff
        (β + Finsupp.single j₀ i) := by
  conv_lhs => rw [F.as_sum, map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  conv_rhs => rw [F.as_sum, coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [mvPolynomialEqPolynomial_36, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, X_pow_eq_monomial,
    ← map_natCast (C : L →+* MvPolynomial J L), mul_comm
        (monomial _ (1 : L)), C_mul_monomial, mul_one,
    monomial_mul_monomial, coeff_monomial, coeff_monomial]
  by_cases hik : i ≤ γ j₀
  · have key : γ.erase j₀ + Finsupp.single j₀ (γ j₀ - i) = β ↔ γ = β + Finsupp.single j₀ i := by
      constructor
      · rintro rfl
        ext j
        by_cases hj : j = j₀
        · simp only [hj, Finsupp.add_apply, Finsupp.erase_same, Finsupp.single_eq_same]
          omega
        · simp [hj, Finsupp.erase_ne]
      · rintro rfl
        ext j
        by_cases hj : j = j₀
        · simp [hj]
        · simp [hj, Finsupp.erase_ne]
    by_cases h : γ = β + Finsupp.single j₀ i
    · rw [ite_eq_left (key.mpr h), ite_eq_left h]
      have hβ : β j₀ + i = γ j₀ := by rw [h]; simp
      rw [hβ, mul_comm]
    · rw [ite_eq_right (mt key.mp h), ite_eq_right h, mul_zero]
  · have hch : (γ j₀).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h : γ ≠ β + Finsupp.single j₀ i := by
      intro h
      have := congrArg (fun f : J →₀ ℕ => f j₀) h
      simp at this
      omega
    rw [hch, ite_eq_right h]
    simp

private theorem supportLeTotalDegree {L J : Type} [Field L] [Fintype J] {n : ℕ} {F : MvPolynomial J L}
    (hF : F.IsHomogeneous n) : F.support.card ≤ (n + 1) ^ Fintype.card J := by
  classical
  have hle : ∀ β ∈ F.support, ∀ j, β j ≤ n := by
    intro β hβ j
    have hdegImpl : Finsupp.degree β = n := by
      by_contra h
      exact (mem_support_iff.mp hβ) (hF.coeff_eq_zero h)
    exact hdegImpl ▸ Finsupp.le_degree j β
  calc F.support.card ≤ (Finset.univ : Finset (J → Fin (n + 1))).card := by
        refine Finset.card_le_card_of_injOn
            (fun β j => (⟨min (β j) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1))) (by
          intro β _
          exact Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
        intro β hβ γ hγ h
        ext j
        have := congrFun h j
        simp only [Fin.mk.injEq] at this
        rwa [min_eq_left (hle β hβ j), min_eq_left (hle γ hγ j)] at this
    _ = (n + 1) ^ Fintype.card J := by simp

private theorem mvPolynomialLeSupport_7 {L J : Type} [Field L] [DecidableEq J] (j₀ : J)
    (F : MvPolynomial J L) (i : ℕ) : ((mvPolynomialInProof_92 j₀ F).coeff i).support.card ≤ F.support.card := by
  refine Finset.card_le_card_of_injOn (fun β => β + Finsupp.single j₀ i) ?_ ?_
  · intro β hβ
    simp only [Finset.mem_coe, mem_support_iff] at hβ ⊢
    rw [mvPolynomialEqCoeff_38] at hβ
    exact right_ne_zero_of_mul hβ
  · intro β _ γ _ h
    exact add_right_cancel h

private theorem mvPolynomialMemSum (hsum : CardNatAbsCondition_2) {L M J : Type} [Field L] [CharZero L]
    [DecidableEq J]
    {K : ℕ} (S : ProjectiveVarietiesCondition_2 L M K) (wt : J → M → ℤ) (j₀ : J) {n : ℕ} {F : MvPolynomial J L}
    (hF : F.IsHomogeneous n) {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    (hFc : ∀ β : J →₀ ℕ, F.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ l) (i : ℕ) (β : J →₀ ℕ) :
    ((mvPolynomialInProof_92 j₀ F).coeff i).coeff β ∈ S.V (α + i • wt j₀ + β.sum fun j k => k • wt j) ρ
    (l + n) := by
  rw [mvPolynomialEqCoeff_38]
  by_cases h0 : F.coeff (β + Finsupp.single j₀ i) = 0
  · rw [h0, mul_zero]
    exact S.zero_mem _ _ _
  have hdegImpl : Finsupp.degree (β + Finsupp.single j₀ i) = n := by
    by_contra h
    exact h0 (hF.coeff_eq_zero h)
  have hle : β j₀ + i ≤ n := by
    have := Finsupp.le_degree j₀ (β + Finsupp.single j₀ i)
    simpa [hdegImpl] using this
  have hch : (((β j₀ + i).choose i : ℤ) : L) ∈ S.V 0 0 n :=
    (hsum L M K S).2.1 _ n (by
      simpa using (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hle))
  have hmul := S.mul_mem _ _ _ _ _ _ _ _ hch (hFc (β + Finsupp.single j₀ i))
  have hw : (0 : M → ℤ) + (α + (β + Finsupp.single j₀ i).sum fun j k => k • wt j) =
      α + i • wt j₀ + β.sum fun j k => k • wt j := by
    rw [Finsupp.sum_add_index' (h := fun j k => k • wt j) (fun _ => zero_smul ℕ _)
      (fun _ _ _ => add_smul _ _ _), Finsupp.sum_single_index (h := fun j k => k • wt j)
          (zero_smul ℕ _)]
    abel
  rw [Int.cast_natCast, hw, zero_add, add_comm n l] at hmul
  exact hmul

private theorem coeffMemSum_3 (hsum : CardNatAbsCondition_2) {L M J : Type} [Field L] [CharZero L] {K : ℕ}
    (S : ProjectiveVarietiesCondition_2 L M K) (wt : J → M → ℤ) {l : ℕ} (P : Fin l → MvPolynomial J L) (c : Fin l → ℕ)
    (α : M → ℤ)
    (ρ : ℝ) (lam toSubringInProof flipCondition : ℕ) (hc : ∀ i, c i ≤ 2 ^ toSubringInProof) (hl : l ≤ 2 ^ flipCondition)
    (hP : ∀ i (β : J →₀ ℕ), (P i).coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ lam)
    (β : J →₀ ℕ) :
    (∑ i, (c i : L) • P i).coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ (lam + toSubringInProof + flipCondition) := by
  obtain ⟨hs, hz, -⟩ := hsum L M K S
  rw [coeff_sum]
  refine hs (Fin l) Finset.univ (fun i => ((c i : L) • P i).coeff β) _ ρ (lam + toSubringInProof) flipCondition
      (by simpa using hl)
    fun i _ => ?_
  have h1 : ((c i : ℤ) : L) ∈ S.V 0 0 toSubringInProof := hz (c i) toSubringInProof (by simpa using hc i)
  have h2 := S.mul_mem _ _ _ _ _ _ _ _ h1 (hP i β)
  rw [Int.cast_natCast, zero_add, zero_add, add_comm toSubringInProof lam] at h2
  simpa [coeff_smul, smul_eq_mul] using h2

private theorem polynomialMemPow (hsum : CardNatAbsCondition_2) {R M : Type} [CommRing R] [Algebra ℚ R] {K : ℕ}
    (S' : ProjectiveVarietiesCondition_2 R M K) (w : M → ℤ) {f g : Polynomial R} (n : ℕ) {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    (hf : ∀ i : ℕ, f.coeff i ∈ S'.V (α + i • w) ρ l)
        (hg : ∀ i : ℕ, g.coeff i ∈ S'.V (α + i • w) ρ l) :
    Polynomial.resultant f g n n ∈ S'.V ((2 * n) • α + n ^ 2 • w) (2 * n * ρ)
        ((n + n) * (l + (n + n))) := by
  have h := (hsum R M K S').2.2 (Fin (n + n)) (Polynomial.sylvester f g n n)
    (fun i => (i : ℕ) • w)
    (fun j => α - (Fin.addCases (motive := fun _ => ℕ) (fun j₁ : Fin n => (j₁ : ℕ))
      (fun j₁ : Fin n => (j₁ : ℕ)) j) • w)
    (fun _ => 0) (fun _ => ρ) l ?_
  · rw [Fintype.card_fin] at h
    rw [Polynomial.resultant]
    convert h using 2
    · funext m
      simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, LiftCondition_50.sumIdentity_384,
        Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      push_cast
      simp only [nsmul_eq_mul]
      push_cast
      ring
    · simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  · intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, zero_add]
      split_ifs with hi
      · have e : (i : ℕ) • w + (α - (j₁ : ℕ) • w) = α + ((i : ℕ) - j₁) • w := by
          have : (i : ℕ) • w = ((i : ℕ) - j₁) • w + (j₁ : ℕ) • w := by
            rw [← add_smul, Nat.sub_add_cancel hi.1]
          rw [this]
          abel
        rw [e]
        exact hg _
      · exact S'.zero_mem _ _ _
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, zero_add]
      split_ifs with hi
      · have e : (i : ℕ) • w + (α - (j₁ : ℕ) • w) = α + ((i : ℕ) - j₁) • w := by
          have : (i : ℕ) • w = ((i : ℕ) - j₁) • w + (j₁ : ℕ) • w := by
            rw [← add_smul, Nat.sub_add_cancel hi.1]
          rw [this]
          abel
        rw [e]
        exact hf _
      · exact S'.zero_mem _ _ _

private theorem polynomialMemSum (hsum : CardNatAbsCondition_2) (hcoefImpl : MvPolynomialCoeffCondition_2) {L M J : Type}
    [Field L]
    [CharZero L] [Fintype J] [DecidableEq J] {K : ℕ} (S : ProjectiveVarietiesCondition_2 L M K) (wt : J → M → ℤ) (j₀ : J)
    (n : ℕ)
    {l' : ℕ} (P₁ : MvPolynomial J L) (P : Fin l' → MvPolynomial J L) (c : Fin l' → ℕ) (α : M → ℤ)
    (ρ : ℝ)
    (lam : ℕ) (hc : ∀ i, c i ≤ (n * l') ^ l') (isHomogeneousInProof_98 : P₁.IsHomogeneous n)
        (houseInProof_7 : ∀ i, (P i).IsHomogeneous n)
    (hP₁ : ∀ β : J →₀ ℕ, P₁.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ lam)
    (hP : ∀ i (β : J →₀ ℕ), (P i).coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ lam)
    (β : J →₀ ℕ) :
    (Polynomial.resultant (mvPolynomialInProof_92 j₀ P₁) (mvPolynomialInProof_92 j₀ (∑ i, (c i : L) • P i)) n n).coeff β ∈
      S.V ((2 * n) • α + n ^ 2 • wt j₀ + β.sum fun j k => k • wt j) (2 * n * ρ)
        ((n + n) * (lam + (n * l') ^ l' + l' + n + (n + 1) ^ Fintype.card J + (n + n))) := by
  have hQ := coeffMemSum_3 hsum S wt P c α ρ lam ((n * l') ^ l') l'
    (fun i => (hc i).trans ((n * l') ^ l').lt_two_pow_self.le) l'.lt_two_pow_self.le hP
  have hCoeffMemSum : ∀ β : J →₀ ℕ, P₁.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ
      (lam + (n * l') ^ l' + l') :=
    fun β => S.mono _ _ _ _ _ le_rfl (by omega) (hP₁ β)
  have multinomialInProof_2 : (∑ i, (c i : L) • P i).IsHomogeneous n :=
    IsHomogeneous.sum _ _ _ fun i _ => by
      rw [smul_eq_C_mul]
      exact (houseInProof_7 i).C_mul _
  obtain ⟨S', -, -, hinImpl, hout⟩ := hcoefImpl L M K S ((n + 1) ^ Fintype.card J) J wt
  have entry : ∀ F : MvPolynomial J L, F.IsHomogeneous n →
      (∀ β : J →₀ ℕ, F.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ (lam + (n * l') ^ l' + l')) →
        ∀ i : ℕ, (mvPolynomialInProof_92 j₀ F).coeff i ∈ S'.V (α + i • wt j₀) ρ
          (lam + (n * l') ^ l' + l' + n + (n + 1) ^ Fintype.card J) := by
    intro F hF hFc i
    refine hinImpl _ _ _ _ (mvPolynomialMemSum hsum S wt j₀ hF hFc i) ?_
    exact (mvPolynomialLeSupport_7 j₀ F i).trans ((supportLeTotalDegree hF).trans
      ((n + 1) ^ Fintype.card J).lt_two_pow_self.le)
  exact hout _ _ _ _ (polynomialMemPow hsum S' (wt j₀) n (entry P₁ isHomogeneousInProof_98 hCoeffMemSum) (entry _ multinomialInProof_2 hQ)) β

private theorem submoduleEqArithmetic (L : Type) [Field L] [CharZero L] (g : ℕ) (W : Submodule L (Fin g → L))
    (n : ℕ)
    (hn : 0 < n) (ℋ : Finset (MvPolynomial (Fin g) L)) (v : Fin g → L) (hs : IsThetaGenEvalIdentityActionData W n ℋ)
    (hvImpl : v ∉ W) :
    ∃ (i₁ : Fin ℋ.card) (mvPolynomialInProof_1034 : Finset (MvPolynomial (Fin g) L)),
      IsThetaGenEvalIdentityActionData (W ⊔ Submodule.span L {v}) (n ^ 2) mvPolynomialInProof_1034 ∧ mvPolynomialInProof_1034.card ≤ n * ℋ.card ∧
        ∀ H' ∈ mvPolynomialInProof_1034, ∃ κ : Fin (n * ℋ.card), H' = Arithmetic.CurveFunctionFields.mvPolynomialInProof_263 n v
          (ℋ.equivFin.symm i₁ : MvPolynomial (Fin g) L)
              (fun i => (ℋ.equivFin.symm i : MvPolynomial (Fin g) L)) κ := by
  classical
  let rangeInProof_4 : Fin ℋ.card → MvPolynomial (Fin g) L := fun i =>
      (ℋ.equivFin.symm i : MvPolynomial (Fin g) L)
  have hRankLtAleph0IffIdentity : ∀ i, rangeInProof_4 i ∈ ℋ := fun i => (ℋ.equivFin.symm i).2
  have hsurj : ∀ H ∈ ℋ, ∃ i, rangeInProof_4 i = H := fun H hH => ⟨ℋ.equivFin ⟨H, hH⟩, by simp [rangeInProof_4]⟩
  have hzeroImpl : ∀ y : Fin g → AlgebraicClosure L,
      (∀ i, MvPolynomial.aeval y (rangeInProof_4 i) = 0) ↔ y ∈ Arithmetic.CurveFunctionFields.submoduleInProof_222
          (AlgebraicClosure L) W := by
    intro y
    refine ⟨fun h => hs.zeros y fun H hH => ?_, fun h i => ?_⟩
    · obtain ⟨i, rfl⟩ := hsurj H hH
      exact h i
    · exact mvPolynomialEqZero_15 hn W (rangeInProof_4 i) (hs.homogeneous _ (hRankLtAleph0IffIdentity i))
        (hs.invariant _ (hRankLtAleph0IffIdentity i)) h
  obtain ⟨i₁, hv₁⟩ : ∃ i, MvPolynomial.eval v (rangeInProof_4 i) ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    refine hvImpl (vMemW_4 (Ω := AlgebraicClosure L) W v ((hzeroImpl _).mp fun i => ?_))
    have e : ∀ P : MvPolynomial (Fin g) L,
        MvPolynomial.aeval (fun a => algebraMap L (AlgebraicClosure L) (v a)) P =
          algebraMap L (AlgebraicClosure L) (MvPolynomial.eval v P) := by
      intro P
      induction P using MvPolynomial.induction_on <;> simp_all
    rw [e, hcon i, map_zero]
  let H₂ : Fin (n * ℋ.card) → MvPolynomial (Fin g) L := fun κ =>
    ∑ j : Fin ℋ.card, (((κ : ℕ) + 1 : ℕ) : L) ^ ((j : ℕ) + 1) • rangeInProof_4 j
  have hH₂ : ∀ κ, (H₂ κ).IsHomogeneous n := fun κ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      rw [MvPolynomial.smul_eq_C_mul]
      exact (hs.homogeneous _ (hRankLtAleph0IffIdentity j)).C_mul _
  have hform : ∀ κ, Arithmetic.CurveFunctionFields.mvPolynomialInProof_263 n v (rangeInProof_4 i₁) rangeInProof_4 κ =
      Arithmetic.CurveFunctionFields.mvPolynomialInProof_177 n v (rangeInProof_4 i₁) (H₂ κ) := fun κ => rfl
  refine ⟨i₁, Finset.univ.image (Arithmetic.CurveFunctionFields.mvPolynomialInProof_263 n v (rangeInProof_4 i₁) rangeInProof_4), ⟨?_, ?_, ?_⟩,
    Finset.card_image_le.trans (by simp), fun H' hHImpl => ?_⟩
  · intro G hG
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    rw [hform, sq]
    exact Arithmetic.CurveFunctionFields.isHomogeneousEntry L g n v _ _ (hs.homogeneous _ (hRankLtAleph0IffIdentity i₁)) (hH₂ κ)
  · intro G hG w hw
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨w₀, hw₀, z, hz', rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have hinv := Arithmetic.CurveFunctionFields.mvPolynomialAeval_35 L g n v _ _ (hs.homogeneous _ (hRankLtAleph0IffIdentity i₁)) (hH₂ κ)
    have ti₂ : Arithmetic.CurveFunctionFields.MvPolynomialAevalCondition_16 (H₂ κ) w₀ := by
      unfold Arithmetic.CurveFunctionFields.MvPolynomialAevalCondition_16
      simp only [H₂, map_sum, map_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [hs.invariant _ (hRankLtAleph0IffIdentity j) w₀ hw₀]
    rw [hform]
    exact arithmeticInProof_203 (hinv.2 w₀ (hs.invariant _ (hRankLtAleph0IffIdentity i₁) w₀ hw₀) ti₂) (hinv.1 c)
  · intro y hy
    exact (Arithmetic.CurveFunctionFields.charZeroCharZeroOfInjectiveAlgebra_25 L (AlgebraicClosure L) g n ℋ.card rangeInProof_4 W v i₁
      (fun j => hs.homogeneous _ (hRankLtAleph0IffIdentity j)) hzeroImpl hv₁ y).mp
      fun κ => hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ κ))
  · obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hHImpl
    exact ⟨κ, rfl⟩

private theorem filterIdentity_43 {L A J : Type} [Field L] [Fintype J] {l : ℕ} (u : J → A → L)
    (a : Fin l → L)
    (F : Fin l → MvPolynomial A L) : filterInProof_3 u (∑ i, a i • F i) = ∑ i, a i • filterInProof_3 u (F i) := by
  simp only [filterInProof_3, map_sum, map_smul]

private theorem polynomialIdentity_2 (L A : Type) [Field L] [CharZero L] [Finite A] (W : Submodule L (A → L))
    (n : ℕ)
    (hn : 0 < n) (ℋ : Finset (MvPolynomial A L)) (v : A → L) (hs : IsThetaGenEvalIdentityActionData W n ℋ) (hvImpl : v ∉ W) :
    ∃ mvPolynomialInProof_1034 : Finset (MvPolynomial A L), IsThetaGenEvalIdentityActionData (W ⊔ Submodule.span L {v}) (n ^ 2) mvPolynomialInProof_1034 ∧
      ∃ l ≤ ℋ.card, mvPolynomialInProof_1034.card ≤ n * l ∧ ∀ H' ∈ mvPolynomialInProof_1034, ∃ (H₁ : MvPolynomial A L)
          (rangeInProof_4 : Fin l → MvPolynomial A L)
        (c : Fin l → ℕ), H₁ ∈ ℋ ∧ (∀ i, rangeInProof_4 i ∈ ℋ) ∧ (∀ i, c i ≤ (n * l) ^ l) ∧
        ∀ (J : Type) [Fintype J] [DecidableEq J] (u : J → A → L) (j₀ : J), u j₀ = v →
          filterInProof_3 u H' = Polynomial.resultant (mvPolynomialInProof_92 j₀ (filterInProof_3 u H₁))
            (mvPolynomialInProof_92 j₀ (∑ i, (c i : L) • filterInProof_3 u (rangeInProof_4 i))) n n := by
  classical
  have := Fintype.ofFinite A
  let e := Fintype.equivFin A
  let φ : (A → L) →ₗ[L] (Fin (Fintype.card A) → L) := LinearMap.funLeft L L e.symm
  have incInProof : φ v ∉ W.map φ := by
    rintro ⟨w, hw, hwv⟩
    have hWEqSubtype : w = v := funext fun a => by simpa [φ] using congrFun hwv (e a)
    exact hvImpl (hWEqSubtype ▸ hw)
  obtain ⟨i₁, hLiftConditionPolyMembership, hsF, hUnivEqBy, hInvariant_2⟩ := submoduleEqArithmetic L _ (W.map φ) n hn
    (ℋ.image (MvPolynomial.rename e)) (φ v) (linearMapFunLeft_2 e hs) incInProof
  have hpre : ∀ i : Fin (ℋ.image (MvPolynomial.rename e)).card, ∃ H ∈ ℋ,
      MvPolynomial.rename e H =
          ((ℋ.image (MvPolynomial.rename e)).equivFin.symm i : MvPolynomial _ L) :=
    fun i => Finset.mem_image.mp ((ℋ.image (MvPolynomial.rename e)).equivFin.symm i).2
  choose rangeInProof_4 hRankLtAleph0IffIdentity rangeInProof_123 using hpre
  refine ⟨hLiftConditionPolyMembership.image (MvPolynomial.rename e.symm), ?_, _, Finset.card_image_le,
    Finset.card_image_le.trans hUnivEqBy, fun H' hHImpl => ?_⟩
  · have hcomp : (LinearMap.funLeft L L e.symm.symm).comp φ = LinearMap.id :=
      LinearMap.ext fun x => funext fun a => by simp [φ]
    have hW : (W.map φ ⊔ Submodule.span L {φ v}).map (LinearMap.funLeft L L e.symm.symm) =
        W ⊔ Submodule.span L {v} := by
      rw [Submodule.map_sup, ← Submodule.map_comp, hcomp, Submodule.map_id, Submodule.map_span,
        Set.image_singleton, ← LinearMap.comp_apply, hcomp, LinearMap.id_apply]
    rw [← hW]
    exact linearMapFunLeft_2 e.symm hsF
  obtain ⟨submoduleInProof_65, errInProof_15, rfl⟩ := Finset.mem_image.mp hHImpl
  obtain ⟨κ, rfl⟩ := hInvariant_2 submoduleInProof_65 errInProof_15
  have hκ : (κ : ℕ) + 1 ≤ n * (ℋ.image (MvPolynomial.rename e)).card := κ.isLt
  refine ⟨rangeInProof_4 i₁, rangeInProof_4, fun i => ((κ : ℕ) + 1) ^ ((i : ℕ) + 1), hRankLtAleph0IffIdentity i₁, hRankLtAleph0IffIdentity, fun i => ?_, ?_⟩
  · exact (Nat.pow_le_pow_left hκ _).trans (Nat.pow_le_pow_right (by omega) i.isLt)
  · intro J _ _ u j₀ hu
    have hback : ∀ H : MvPolynomial A L,
        filterInProof_3 (fun j => u j ∘ e.symm) (MvPolynomial.rename e H) = filterInProof_3 u H := by
      intro H
      rw [filterIdentity_8]
      congr 1
      funext j a
      simp
    rw [filterIdentity_8, Arithmetic.CurveFunctionFields.mvPolynomialInProof_263,
      filterEqPolynomial (fun j => u j ∘ e.symm) (φ v) j₀ (by rw [hu]; rfl), filterIdentity_43]
    congr 2
    · rw [← rangeInProof_123 i₁, hback]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← rangeInProof_123 i, hback, Nat.cast_pow]

private theorem addLePow_240 (hB : ValuationConditionJumpCondition) {G : ℕ → ℕ} (hG : ValuationCondition G) {i b x y : ℕ}
    (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  obtain ⟨-, -, -, -, h, -⟩ := hB G hG
  obtain ⟨h1, h2, h3, -⟩ := h i b x y hx hy
  exact ⟨h1, h2, h3⟩

private theorem logBound_43 (hB : ValuationConditionJumpCondition) {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b x : ℕ}
    (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b := by
  obtain ⟨-, -, -, h, -⟩ := hB G hG
  exact hx.trans (h i j b b hij le_rfl)

private theorem expBound_33 (hB : ValuationConditionJumpCondition) {G : ℕ → ℕ} (hG : ValuationCondition G) {x N l lam c : ℕ} (hN : N ≤ x)
    (hl : l ≤ x) (hlam : lam ≤ x) (hc : c ≤ x) :
    N ^ 2 ≤ G^[99] x ∧ N * l ≤ G^[99] x ∧
      (N + N) * (lam + (N * l) ^ l + l + N + (N + 1) ^ c + (N + N)) ≤ G^[99] x := by
  have z : ∀ y, y ≤ x → y ≤ G^[0] x := fun y hy => by simpa using hy
  have up : ∀ {i j y}, y ≤ G^[i] x → i ≤ j → y ≤ G^[j] x := fun hy hij => logBound_43 hB hG hy hij
  have one : 1 ≤ G^[1] x := by
    obtain ⟨h, -⟩ := hB G hG
    have := h x
    simp only [Function.iterate_one]
    omega
  have hN1 : N ≤ G^[1] x := up (z N hN) (by norm_num)
  have hl1Impl : l ≤ G^[1] x := up (z l hl) (by norm_num)
  have hNl : N * l ≤ G^[1] x := (addLePow_240 hB hG (z N hN) (z l hl)).2.1
  have hNN : N + N ≤ G^[1] x := (addLePow_240 hB hG (z N hN) (z N hN)).1
  have hpowImpl : (N * l) ^ l ≤ G^[2] x := (addLePow_240 hB hG hNl hl1Impl).2.2
  have hLogEqDivLeSelf : N + 1 ≤ G^[2] x := (addLePow_240 hB hG hN1 one).1
  have hpc : (N + 1) ^ c ≤ G^[3] x := (addLePow_240 hB hG hLogEqDivLeSelf (up (z c hc) (by norm_num))).2.2
  have s1 : lam + (N * l) ^ l ≤ G^[3] x := (addLePow_240 hB hG (up (z lam hlam) (by norm_num)) hpowImpl).1
  have s2 : lam + (N * l) ^ l + l ≤ G^[4] x := (addLePow_240 hB hG s1 (up (z l hl) (by norm_num))).1
  have s3Impl : lam + (N * l) ^ l + l + N ≤ G^[5] x :=
      (addLePow_240 hB hG s2 (up (z N hN) (by norm_num))).1
  have s4Impl : lam + (N * l) ^ l + l + N + (N + 1) ^ c ≤ G^[6] x :=
    (addLePow_240 hB hG s3Impl (up hpc (by norm_num))).1
  have cardGt : lam + (N * l) ^ l + l + N + (N + 1) ^ c + (N + N) ≤ G^[7] x :=
    (addLePow_240 hB hG (up s4Impl (by norm_num)) (up hNN (by norm_num))).1
  have synthInstanceCheckSynthOrder := (addLePow_240 hB hG (up hNN (by norm_num)) cardGt).2.1
  refine ⟨up ?_ (by norm_num : 1 ≤ 99), up hNl (by norm_num), up synthInstanceCheckSynthOrder (by norm_num)⟩
  rw [sq]
  exact (addLePow_240 hB hG (z N hN) (z N hN)).2.1

private theorem systemEqDomain (hB : ValuationConditionJumpCondition) (hsum : CardNatAbsCondition_2) (hcoefImpl : MvPolynomialCoeffCondition_2)
    {G : ℕ → ℕ}
    (hG : ValuationCondition G) {L A : Type} [Field L] [CharZero L] [Fintype A] (n g : ℕ) (hn : 0 < n)
    (ℋ : Finset (MvPolynomial A L)) (v : Module.Basis A L (A → L)) (h₀ : IsThetaGenEvalIdentityActionData ⊥ n ℋ)
    (hng : n ≤ g)
    (hCardLeG_4 : ℋ.card ≤ g) (s : Finset A) :
    ∃ (N : ℕ) (mvPolynomialInProof_1034 : Finset (MvPolynomial A L)) (e : A → ℕ), 0 < N ∧
      IsThetaGenEvalIdentityActionData (Submodule.span L (v '' ↑s)) N mvPolynomialInProof_1034 ∧ (∀ b, e b + N ≤ 2 ^ s.card * N) ∧
      N ≤ G^[99 * s.card] g ∧ mvPolynomialInProof_1034.card ≤ G^[99 * s.card] g ∧
      ∀ (M J : Type) [Fintype J] (K : ℕ) (S : ProjectiveVarietiesCondition_2 L M K) (wt : J → M → ℤ) (u : J → A → L)
          (j : A → J)
        (η : ℝ), Fintype.card J ≤ g → (∀ b, u (j b) = v b) →
        (∀ H ∈ ℋ, ∀ β : J →₀ ℕ, (filterInProof_3 u H).coeff β ∈ S.V (β.sum fun i k => k • wt i) (η * n) g) →
          ∀ H ∈ mvPolynomialInProof_1034, ∀ β : J →₀ ℕ, (filterInProof_3 u H).coeff β ∈
            S.V (∑ b, e b • wt (j b) + β.sum fun i k => k • wt i) (2 ^ s.card * η * N)
                (G^[99 * s.card] g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨n, ℋ, 0, hn, by simpa using h₀, fun b => by simp, by simpa using hng,
        by simpa using hCardLeG_4, ?_⟩
    intro M J _ K S wt u j η _ _ invariantInProof H hH β
    simpa using invariantInProof H hH β
  | insert b s hb ih =>
    obtain ⟨N, mvPolynomialInProof_1034, e, hN, hAevalIdentity_6, he, hMulIdentityEqSqrt, hcb, hsize⟩ := ih
    obtain ⟨hHformPolynomialIdentity, hSysIdentity, l, hl, hCardEqBy_66, hform⟩ := polynomialIdentity_2 L A _ N hN mvPolynomialInProof_1034 (v b) hAevalIdentity_6
      (v.linearIndependent.notMem_span_image (by simpa using hb))
    have hgx : g ≤ G^[99 * s.card] g := logBound_43 hB hG (i := 0) (by simp) (Nat.zero_le _)
    have hiterImpl : G^[99 * (insert b s).card] g = G^[99] (G^[99 * s.card] g) := by
      rw [Finset.card_insert_of_notMem hb, ← Function.iterate_add_apply]
      congr 1
      ring
    have hstepImpl := fun c (hc : c ≤ G^[99 * s.card] g) =>
      expBound_33 hB hG (lam := G^[99 * s.card] g) hMulIdentityEqSqrt (hl.trans hcb) le_rfl hc
    refine ⟨N ^ 2, hHformPolynomialIdentity, fun c => 2 * N * e c + if c = b then N ^ 2 else 0, by positivity, ?_, ?_,
        ?_, ?_, ?_⟩
    · have hspanImpl : Submodule.span L (v '' ↑(insert b s)) =
          Submodule.span L (v '' ↑s) ⊔ Submodule.span L {v b} := by
        rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
      rw [hspanImpl]
      exact hSysIdentity
    · intro c
      rw [Finset.card_insert_of_notMem hb, pow_succ 2 s.card]
      dsimp only
      have h2 := Nat.mul_le_mul_left (2 * N) (he c)
      split_ifs <;> nlinarith
    · rw [hiterImpl]
      exact (hstepImpl 0 (Nat.zero_le _)).1
    · rw [hiterImpl]
      exact hCardEqBy_66.trans (hstepImpl 0 (Nat.zero_le _)).2.1
    · intro M J _ K S wt u j η hJImpl hu invariantInProof H hH β
      obtain ⟨H₁, rangeInProof_4, c, hH₁, hRankLtAleph0IffIdentity, hc, hrel⟩ := hform H hH
      rw [hrel J u (j b) (hu b)]
      have h := polynomialMemSum hsum hcoefImpl S wt (j b) N (filterInProof_3 u H₁) (fun i => filterInProof_3 u (rangeInProof_4 i)) c
        (∑ c, e c • wt (j c)) (2 ^ s.card * η * N) (G^[99 * s.card] g) hc
        (LiftConditionCondition_17.filterIsHomogeneous u (hAevalIdentity_6.homogeneous _ hH₁))
        (fun i => LiftConditionCondition_17.filterIsHomogeneous u (hAevalIdentity_6.homogeneous _ (hRankLtAleph0IffIdentity i)))
        (hsize M J K S wt u j η hJImpl hu invariantInProof _ hH₁)
            (fun i => hsize M J K S wt u j η hJImpl hu invariantInProof _ (hRankLtAleph0IffIdentity i)) β
      have hα : (2 * N) • ∑ c, e c • wt (j c) + N ^ 2 • wt (j b) =
          ∑ c, (2 * N * e c + if c = b then N ^ 2 else 0) • wt (j c) := by
        simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hρ : 2 * (N : ℝ) * (2 ^ s.card * η * N) = 2 ^ (insert b s).card * η *
          ((N ^ 2 : ℕ) : ℝ) := by
        rw [Finset.card_insert_of_notMem hb]
        push_cast
        ring
      rw [hα, hρ] at h
      refine S.mono _ _ _ _ _ le_rfl ?_ h
      rw [hiterImpl]
      exact (hstepImpl _ (hJImpl.trans hgx)).2.2

end CorollariesCurvesCondition

open CorollariesCurvesCondition MvPolynomial in
theorem hcoefHsize : CorollariesCurvesCondition := by
  classical
  intro hB hsum hcoefImpl G G' hcoefInProof_2 F A _ _ _ _ n g ℋ v a hn h₀ hg
  have hG := hcoefInProof_2.1
  obtain ⟨m, mvPolynomialInProof_1034, e, hm, hAevalIdentity_6, he, -, -, hsize⟩ := systemEqDomain hB hsum hcoefImpl hG n g hn ℋ v h₀
      (by omega)
    (by omega) (Finset.univ.erase a)
  obtain ⟨R, hR, hRLeA⟩ := LiftConditionCondition_17.evalNeZero v a hAevalIdentity_6
  have hcard : (Finset.univ.erase a).card ≤ Fintype.card A := Finset.card_erase_le
  refine ⟨eval (v a) R, m, e, hRLeA, hm, fun b => ?_, ?_⟩
  · calc e b ≤ 2 ^ (Finset.univ.erase a).card * m := by have := he b; omega
      _ ≤ 2 ^ Fintype.card A * m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hcard)
  · intro M J _ K S wt u j η hη hMulIdentity_10 hu invariantInProof i
    have h := hsize M J K S wt u j η hMulIdentity_10 hu invariantInProof R hR (Finsupp.single i m)
    rw [Finsupp.sum_single_index (zero_smul ℕ (wt i)),
      LiftConditionCondition_17.coeffEqEval_5 (LiftConditionCondition_17.filterIsHomogeneous u (hAevalIdentity_6.homogeneous R hR)),
      LiftConditionCondition_17.evalIdentity_206,
      LiftConditionCondition_17.evalIdentity_184 v a (hAevalIdentity_6.homogeneous R hR) (hAevalIdentity_6.invariant R hR)] at h
    refine S.mono _ _ _ _ _ ?_ ?_ h
    · have h2 : (2 : ℝ) ^ (Finset.univ.erase a).card ≤ 2 ^ Fintype.card A :=
        pow_le_pow_right₀ (by norm_num) hcard
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hη hm0)
      nlinarith
    · obtain ⟨-, -, -, hmono, -, -, lamTop, -⟩ := hB G hG
      have hFactorialBound : Fintype.card A ≤ g := by omega
      have hk : (Finset.univ.erase a).card ≤ G^[97] g :=
        (hcard.trans hFactorialBound).trans (hmono 0 97 g g (by norm_num) le_rfl)
      have hx := lamTop g (Finset.univ.erase a).card (fun k => G^[99 * k] g) hk
        (hmono 0 99 g g (by norm_num) le_rfl) (fun k _ => by
          rw [← Function.iterate_add_apply]
          exact le_of_eq (by congr 1; ring))
      have hJ2 := hcoefInProof_2.2 g
      rw [Function.iterate_one] at hJ2
      exact (hmono 0 99 _ _ (by norm_num) le_rfl).trans (hx.trans hJ2)

end Corollaries.Curves
