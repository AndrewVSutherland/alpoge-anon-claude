import P.NumberFieldAbc.WittAuxiliaryPolynomials.Shift
import P.NumberFieldAbc.WittAuxiliaryPolynomials.MonotoneLeRfl
import P.NumberFieldAbc.WittAuxiliaryPolynomials.ElimInrFinsupp
import P.NumberFieldAbc.WittAuxiliaryPolynomials.Pre
import P.NumberFieldAbc.WittAuxiliaryPolynomials.Arithmetic
import P.NumberFieldAbc.WittAuxiliaryPolynomials.ArithmeticCondition
import P.NumberFieldAbc.WittAuxiliaryPolynomials.AevalX
import P.NumberFieldAbc.WittAuxiliaryPolynomials.AevalCoeff
import P.NumberFieldAbc.WittAuxiliaryPolynomials.SubalgebraCharP
import P.NumberFieldAbc.WittAuxiliaryPolynomials.HlengthCharP
import P.NumberFieldAbc.WittAuxiliaryPolynomials.UnivCoeffIdentity
import P.NumberFieldAbc.WittAuxiliaryPolynomials.InrSuccPos
import P.NumberFieldAbc.WittAuxiliaryPolynomials.Count
import P.NumberFieldAbc.WittAuxiliaryPolynomials.SelectWittVector
import P.NumberFieldAbc.WittAuxiliaryPolynomials.CoordBlowupSubst
import P.NumberFieldAbc.WittAuxiliaryPolynomials.FinsuppSingle
import P.NumberFieldAbc.WittAuxiliaryPolynomials.MvPolynomial2
import P.NumberFieldAbc.WittAuxiliaryPolynomials.MvPolynomial

section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section Weighted
variable {σ R M : Type} [CommRing R] [AddCommMonoid M] [LinearOrder M] (ω : σ → M)

private def BelowInProof (w : M) (P : MvPolynomial σ R) : Prop :=
  ∀ e ∈ P.support, Finsupp.weight ω e < w

private def BelowFinsuppCondition (γ : R) (e : σ →₀ ℕ) (P : MvPolynomial σ R) : Prop :=
  BelowInProof ω (Finsupp.weight ω e) (P - monomial e γ)

private lemma belowMembership {ι : Type} {w : M} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (h : ∀ i ∈ s, BelowInProof ω w (f i)) : BelowInProof ω w (∑ i ∈ s, f i) := by
  classical
  intro e he
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.1 (support_sum he)
  exact h i hi e he

private lemma finsuppBound_11 {γ : R} {e d : σ →₀ ℕ} (hd : d ∈ (monomial e γ).support) :
    Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]

private lemma eEqFinsupp {c : R} {s : σ} {e : σ →₀ ℕ}
    (he : e ∈ (C c * X s).support) : e = Finsupp.single s 1 := by
  classical
  rw [C_mul_X_eq_monomial] at he
  exact Finset.mem_singleton.1 (support_monomial_subset he)

private lemma BelowFinsuppCondition.finsuppBound {γ : R} {e d : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : BelowFinsuppCondition ω γ e P) (hd : d ∈ P.support) : Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  classical
  have hsum : P = (P - monomial e γ) + monomial e γ := by ring
  rw [hsum] at hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact (hP d h).le
  · exact finsuppBound_11 ω h

private lemma belowInProof_13 [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R} (hP : BelowInProof ω w P)
    (hQ : ∀ e ∈ Q.support, Finsupp.weight ω e ≤ w') : BelowInProof ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_lt_of_le (hP a ha) (hQ b hb)

private lemma belowInProof_16 [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R}
    (hP : ∀ e ∈ P.support, Finsupp.weight ω e ≤ w) (hQ : BelowInProof ω w' Q) :
    BelowInProof ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_le_of_lt (hP a ha) (hQ b hb)

private lemma BelowFinsuppCondition.mul [IsOrderedCancelAddMonoid M]
    {γ δ : R} {e f : σ →₀ ℕ} {P Q : MvPolynomial σ R}
    (hP : BelowFinsuppCondition ω γ e P) (hQ : BelowFinsuppCondition ω δ f Q) : BelowFinsuppCondition ω (γ * δ) (e + f) (P * Q) := by
  classical
  have key : P * Q - monomial (e + f) (γ * δ) =
      (P - monomial e γ) * Q + monomial e γ * (Q - monomial f δ) := by
    rw [← monomial_mul_monomial]; ring
  unfold BelowFinsuppCondition
  rw [key, map_add]
  intro d hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact belowInProof_13 ω hP (fun _ h' => hQ.finsuppBound ω h') d h
  · exact belowInProof_16 ω (fun _ h' => finsuppBound_11 ω h') hQ d h

private lemma mvPolynomialInProof_391 : BelowFinsuppCondition ω (1 : R) 0 (1 : MvPolynomial σ R) := by
  intro e he
  simp at he

private lemma prodMemSum_3 [IsOrderedCancelAddMonoid M]
    {ι : Type} (s : Finset ι) (γ : ι → R) (e : ι → σ →₀ ℕ)
    (P : ι → MvPolynomial σ R) (h : ∀ i ∈ s, BelowFinsuppCondition ω (γ i) (e i) (P i)) :
    BelowFinsuppCondition ω (∏ i ∈ s, γ i) (∑ i ∈ s, e i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolynomialInProof_391 ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul ω
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma BelowFinsuppCondition.pow [IsOrderedCancelAddMonoid M]
    {γ : R} {e : σ →₀ ℕ} {P : MvPolynomial σ R} (hP : BelowFinsuppCondition ω γ e P)
    (k : ℕ) : BelowFinsuppCondition ω (γ ^ k) (k • e) (P ^ k) := by
  induction k with
  | zero => simpa using mvPolynomialInProof_391 ω
  | succ k ih => rw [pow_succ, pow_succ, succ_nsmul]; exact ih.mul ω hP

private lemma prodGtMonomial [IsOrderedCancelAddMonoid M]
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (c : σ → R)
    (h : ∀ v, BelowFinsuppCondition ω (c v) (Finsupp.single v 1) (φ (X v))) (d : σ →₀ ℕ) :
    BelowFinsuppCondition ω (d.prod fun v k => c v ^ k) d (φ (monomial d 1)) := by
  classical
  have hφ : φ (monomial d 1) = ∏ v ∈ d.support, φ (X v) ^ d v := by
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp
  have hd : ∑ v ∈ d.support, d v • Finsupp.single v 1 = d := by
    simp_rw [Finsupp.smul_single_one]
    exact Finsupp.sum_single d
  have := prodMemSum_3 ω d.support (fun v => c v ^ d v) (fun v => d v • Finsupp.single v 1)
    (fun v => φ (X v) ^ d v) fun v _ => (h v).pow ω (d v)
  rw [hd] at this
  rw [hφ]
  exact this

private lemma BelowFinsuppCondition.coeffIdentity_5 [DecidableEq σ] {γ : R} {d e : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : BelowFinsuppCondition ω γ d P) (hde : Finsupp.weight ω d ≤ Finsupp.weight ω e) :
    P.coeff e = if d = e then γ else 0 := by
  have h0 : (P - monomial d γ).coeff e = 0 := by
    by_contra hNeInProof
    exact absurd (hP e (mem_support_iff.2 hNeInProof)) (not_lt.2 hde)
  rw [coeff_sub, sub_eq_zero, coeff_monomial] at h0
  exact h0

end Weighted

private def lexInProof (p n m : ℕ) (v : elimInr fun _ : Fin n => m + 1) : Lex (Fin n → ℕ) :=
  toLex fun l => if v.1.1 = l then p ^ v.1.2 else 0

private lemma finsuppEqToLex (p n m : ℕ) (I : ProjectiveVarietiesCondition fun _ : Fin n => m + 1) :
    Finsupp.weight (lexInProof p n m) I = toLex (mapDomainEqDegree p I) := by
  rw [← toLex_ofLex (Finsupp.weight (lexInProof p n m) I)]
  congr 1
  funext l
  simp only [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum]
  change (∑ x ∈ I.support, I x • (ofLex (lexInProof p n m x) : Fin n → ℕ)) l = _
  simp [Finset.sum_apply, lexInProof]

private lemma prodIdentity_42 (p m : ℕ) {n : ℕ} {S : Type} [CommRing S]
    (I : ProjectiveVarietiesCondition fun _ : Fin n => m + 1) (a : Fin n → Fin n → S) :
    (I.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k) = ∏ i, a i i ^ mapDomainEqDegree p I i := by
  classical
  simp only [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm, Finsupp.prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1.1]
  · simp [← pow_mul, mul_comm]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem outPrime_9 : FromBlocksDetCondition := by
  intro p _ m n S _ P I a hI ha
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hw : ∀ w, Finsupp.weight (lexInProof p n m) (Finsupp.single w 1) = lexInProof p n m w := by
    intro w; simp [Finsupp.weight_apply]
  have hX : ∀ v, BelowFinsuppCondition (lexInProof p n m) (a v.1.1 v.1.1 ^ p ^ v.1.2) (Finsupp.single v 1)
      (natDegreeNeEval p m a (X v)) := by
    intro v
    have hsplit : natDegreeNeEval p m a (X v) - monomial (Finsupp.single v 1) (a v.1.1 v.1.1 ^ p ^ v.1.2) =
        ∑ k ∈ Finset.univ.erase v.1.1, C (a v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
      have hm : ∀ b : S, C b * X v = monomial (Finsupp.single v 1) b := fun b => C_mul_X_eq_monomial
      rw [natDegreeNeEval, aeval_X, ← Finset.add_sum_erase _ _ (Finset.mem_univ v.1.1), ← hm]
      exact add_sub_cancel_left _ _
    unfold BelowFinsuppCondition
    rw [hsplit, hw]
    refine belowMembership _ _ _ fun k hk => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hlt | hgt
    · rw [ha _ _ hlt, zero_pow (pow_ne_zero _ hp.ne'), C_0, zero_mul]
      intro e he
      simp at he
    · intro e he
      rw [eEqFinsupp he]
      refine lt_of_eq_of_lt (hw _) ?_
      exact ⟨v.1.1, fun i hi => by simp [lexInProof, hi.ne', (hi.trans hgt).ne'],
        by simp [lexInProof, hgt.ne', hp]⟩
  have hle : ∀ d ∈ P.support,
      Finsupp.weight (lexInProof p n m) d ≤ Finsupp.weight (lexInProof p n m) I := by
    intro d hd
    rw [finsuppEqToLex, finsuppEqToLex]
    exact hI d hd
  have hC : ∀ b, natDegreeNeEval p m a (C b) = C b := fun b => by simp [natDegreeNeEval]
  have htermImpl : ∀ d ∈ P.support, (natDegreeNeEval p m a (monomial d (P.coeff d))).coeff I =
      if d = I then P.coeff d * d.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k else 0 := by
    intro d hd
    rw [← mul_one (P.coeff d), ← C_mul_monomial, map_mul, hC, coeff_C_mul,
      (prodGtMonomial _ (natDegreeNeEval p m a) _ hX d).coeffIdentity_5 _ (hle d hd), mul_one, mul_ite, mul_zero]
  conv_lhs => rw [as_sum P]
  rw [map_sum, coeff_sum, Finset.sum_congr rfl htermImpl, Finset.sum_ite_eq', prodIdentity_42]
  split_ifs with h
  · ring
  · simp only [mem_support_iff, not_not] at h
    rw [h, mul_zero]

end Arithmetic.V.GrowthSteps

end

end

section

namespace Arithmetic.V.GrowthSteps

theorem arithmeticInProof_17 : MonotoneConditionCondition := monotoneLeRfl

theorem arithmeticInProof_164 : PrimeENNRealCondition := unfoldLtOrGe

theorem heightOneSpectrumValuation_7 : ComputableAddSubgroupCondition :=
  hZtopHtail
    (fun p _ => Arithmetic.WittVectorMethod.CharPAuxiliary.arithmeticSubmoduleMatrix_33 p (Arithmetic.WittVectorMethod.CharPAuxiliary.primeArithmetic_2 p)
      (Arithmetic.WittVectorMethod.CharPAuxiliary.primeArithmetic_3 p) (Arithmetic.WittVectorMethod.CharPAuxiliary.primeArithmetic_5 p))
    arithmeticInProof_164

theorem arithmeticInProof_101 : PrimeCharPCondition_29 := eqZeroOrPos_3

theorem arithmeticSubmoduleMatrix_7 : PrimeCharPCondition_24 :=
  arithmeticInProof_81
    (fun p _ K _ _ => ⟨Arithmetic.WittVectorMethod.CharPAuxiliary.coordBlowupSubst p K,
      Arithmetic.WittVectorMethod.BlowupSubstitution.primeCharP_5 p K Arithmetic.WittVectorMethod.BlowupSubstitution.rangeNatDegree,
      Arithmetic.WittVectorMethod.BlowupSubstitution.primeCharP_6 p K (Arithmetic.WittVectorMethod.BlowupSubstitution.primeInProof_4 p) Arithmetic.WittVectorMethod.BlowupSubstitution.rangeNatDegree,
      Arithmetic.WittVectorMethod.BlowupSubstitution.primeCharP_4 p K (Arithmetic.WittVectorMethod.BlowupSubstitution.primeInProof_4 p) Arithmetic.WittVectorMethod.BlowupSubstitution.rangeNatDegree⟩)
    heightOneSpectrumValuation_7 arithmeticInProof_101

theorem arithmeticInProof_143 : PrimeShiftCondition := aevalWittVector

theorem aevalX_2 : PrimeCharPCondition_4 := aevalX

theorem aevalCoeff_4 : PrimeCharPCondition_58 := aevalCoeff_2 aevalX_2

theorem aevalCoeff : PrimeCharPCondition_9 := arithmeticCondition_17 aevalCoeff_4

theorem evalIdentity_25 : PrimeCharPCondition_13 := subalgebraCharP aevalX_2 arithmeticInProof_143

theorem aevalCoeff_3 : PrimeCharPCondition_61 := hlengthCharP aevalX_2 arithmeticInProof_143 aevalCoeff_4

theorem polyInProof_3 : FromBlocksDetCondition := outPrime_9

theorem aevalXArithmetic : PrimeCharPCondition_12 := univCoeffIdentity aevalX_2 arithmeticInProof_143

theorem evalIdentityAevalCoeff : PrimeCharPCondition_7 :=
  hspanCharP evalIdentity_25 aevalCoeff_3 polyInProof_3 aevalXArithmetic

end Arithmetic.V.GrowthSteps

end
