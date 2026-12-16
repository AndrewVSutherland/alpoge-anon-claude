module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.NumberFieldMvPolynomialCondition2
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Derivation
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial ApplyEqIffEqSymmApplyValDivEqDivTheory AlgebraEqOfMemReplicateTheory Arithmetic.V.LastSumUnivCastSuccTheory

namespace IsSquareIffEqOfMemReplicateTheory

section existsHyperfilterGerm
variable {t : ℕ}

theorem aMemO_3 {L : Type} [Field L] (O : ValuationSubring L) {a : L} {n : ℕ} (hn : n ≠ 0)
    (h : a ^ n ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_pow, pow_le_one_iff hn] at h

theorem powIdentity_1188 {L : Type} [Field L] (w : Fin t → Lˣ) (n : ℕ) : imLmEqReLm (w ^ n) = fun l => imLmEqReLm w l ^ n :=
  fEqG_19 (by simp) (fun i => by simp) fun i => by simp [inv_pow]

theorem smulApplySmulEqMulEq_12 {L : Type} [Field L] {c : L} (hc : c ≠ 0) (x : Fin (t + t + 1) → L) (hx : x 0 = 1)
    (l : Fin (t + t + 1)) : (c • x) l / (c • x) 0 = x l := by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hx, mul_one, mul_div_cancel_left₀ _ hc]

end existsHyperfilterGerm

section divisor

def mvPolynomialInProof_705 : MvPolynomial (Fin (1 + 1 + 1)) ℚ := X (castAddSucc 0) + X (natAddSucc 0) - C 3 * X 0

theorem mvPolynomialIsHomogeneous_43 : mvPolynomialInProof_705.IsHomogeneous 1 :=
  ((isHomogeneous_X ℚ _).add (isHomogeneous_X ℚ _)).sub (isHomogeneous_C_mul_X _ _)

private theorem oneLeValuation_8 {K : Type} [Field K] [Algebra ℚ K] (O : ValuationSubring K)
    (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) (D : Derivation ℚ K K) (f : K) (c₀ c₁ c₂ : ℚ)
    (h : algebraMap ℚ K c₀ * f + algebraMap ℚ K c₁ * D f + algebraMap ℚ K c₂ * D (D f) = 1) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n D).foldr (fun D g => D g) f) := by
  by_contra hNeInProof
  push_neg at hNeInProof
  have htermImpl : ∀ (c : ℚ) (g : K), O.valuation g < 1 → O.valuation (algebraMap ℚ K c * g) < 1 := fun c g hg => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO c))) hg
  have h0 := htermImpl c₀ f (hNeInProof 0)
  have h1 := htermImpl c₁ (D f) (hNeInProof 1)
  have h2 := htermImpl c₂ (D (D f)) (hNeInProof 2)
  have hlt := O.valuation.map_add_lt (O.valuation.map_add_lt h0 h1) h2
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem powIdentity_17 (O : ValuationSubring (FractionRingMvPolynomialCarrier_3 1)) (hO : ∀ c : ℚ, algebraMap ℚ (FractionRingMvPolynomialCarrier_3 1) c ∈ O)
    {b : Fin (1 + 1 + 1)} (hb : b = 0 ∨ b = castAddSucc 0 ∨ b = natAddSucc 0) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n (derivationInProof_45 1 0)).foldr (fun D g => D g)
      (aeval (fun l => replicateInProof 1 l / replicateInProof 1 b) mvPolynomialInProof_705)) := by
  set P := (unitsAlgebraMap 1 0 : FractionRingMvPolynomialCarrier_3 1)
  have hP0 : P ≠ 0 := (unitsAlgebraMap 1 0).ne_zero
  have hP : derivationInProof_45 1 0 P = P := derivationIdentity_63 0
  have hQ : derivationInProof_45 1 0 P⁻¹ = -P⁻¹ := derivationIdentity_51 0
  have h3 : derivationInProof_45 1 0 (3 : FractionRingMvPolynomialCarrier_3 1) = 0 := by
    simpa using (derivationInProof_45 1 0).map_natCast 3
  have hf : aeval (fun l => replicateInProof 1 l / replicateInProof 1 b) mvPolynomialInProof_705 =
      P / replicateInProof 1 b + P⁻¹ / replicateInProof 1 b - 3 * (1 / replicateInProof 1 b) := by
    simp only [mvPolynomialInProof_705, map_add, map_sub, map_mul, aeval_X, aeval_C, map_ofNat, replicateInProof,
      consSuccAppendRightEq, consSuccAppendRightEq_2, yIdentityEq]
    rfl
  rcases hb with rfl | rfl | rfl
  · have hf' : aeval (fun l => replicateInProof 1 l / replicateInProof 1 0) mvPolynomialInProof_705 = P + P⁻¹ - 3 := by
      rw [hf, show replicateInProof 1 0 = 1 from yIdentityEq _]
      ring
    rw [hf']
    refine oneLeValuation_8 O hO _ _ (-1 / 3) 0 (1 / 3) ?_
    simp only [map_add, map_sub, map_neg, hP, hQ, h3, map_div₀, map_one, map_zero, map_ofNat]
    ring
  · have hf' : aeval (fun l => replicateInProof 1 l / replicateInProof 1 (castAddSucc 0)) mvPolynomialInProof_705 =
        1 + P⁻¹ * P⁻¹ - 3 * P⁻¹ := by
      rw [hf, show replicateInProof 1 (castAddSucc 0) = P from consSuccAppendRightEq _ _, div_self hP0]
      ring
    rw [hf']
    refine oneLeValuation_8 O hO _ _ 1 (3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hQ, h3, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring
  · have hf' : aeval (fun l => replicateInProof 1 l / replicateInProof 1 (natAddSucc 0)) mvPolynomialInProof_705 =
        P * P + 1 - 3 * P := by
      rw [hf, show replicateInProof 1 (natAddSucc 0) = P⁻¹ from consSuccAppendRightEq_2 _ _, div_self (inv_ne_zero hP0)]
      field_simp
    rw [hf']
    refine oneLeValuation_8 O hO _ _ 1 (-3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hP, h3, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring

theorem formsGtMvPolynomial_2 : (formsImpl ℚ 1).ValuationSubringAlgebraMapCondition_8 0 (replicateInProof 1) (fun _ : Unit => mvPolynomialInProof_705) := by
  intro O b hO _ _
  have hb : b = 0 ∨ b = castAddSucc 0 ∨ b = natAddSucc 0 := by
    rcases lIdentity_4 b with h | ⟨a, h⟩ | ⟨a, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [h, Fin.fin_one_eq_zero a]))
    · exact Or.inr (Or.inr (by rw [h, Fin.fin_one_eq_zero a]))
  obtain ⟨n, hn⟩ := powIdentity_17 O hO hb
  exact ⟨(), List.replicate n (derivationInProof_45 1 0), fun D hD a' =>
    (List.eq_of_mem_replicate hD) ▸ formsMemAlgebraMap 0 a', hn⟩

def polynomialInProof_24 : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1

theorem irreduciblePolynomial_3 : Irreducible polynomialInProof_24 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
  · have h : polynomialInProof_24.natDegree = 2 := by unfold polynomialInProof_24; compute_degree!
    rw [h]
    decide
  · have h : x ^ 2 - 3 * x + 1 = 0 := by simpa [polynomialInProof_24] using hx
    have hsq : IsSquare (5 : ℚ) := ⟨2 * x - 3, by linear_combination (-4) * h⟩
    have h5 : IsSquare (5 : ℤ) := by simpa using (Rat.isSquare_iff.1 hsq).1
    obtain ⟨r, hr⟩ := h5
    have h1 : r ≤ 2 := by nlinarith
    have h2 : -2 ≤ r := by nlinarith
    interval_cases r <;> norm_num at hr

instance : Fact (Irreducible polynomialInProof_24) := ⟨irreduciblePolynomial_3⟩

theorem adjoinRootEqOne : AdjoinRoot.root polynomialInProof_24 * (3 - AdjoinRoot.root polynomialInProof_24) = 1 := by
  have h : Polynomial.eval₂ (AdjoinRoot.of polynomialInProof_24) (AdjoinRoot.root polynomialInProof_24)
      (Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1) = 0 := AdjoinRoot.eval₂_root polynomialInProof_24
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one] at h
  rw [map_ofNat] at h
  linear_combination -h

def adjoinRoot : (AdjoinRoot polynomialInProof_24)ˣ := Units.mkOfMulEqOne _ _ adjoinRootEqOne

def adjoinRootPolynomial : Fin (1 + 1 + 1) → AdjoinRoot polynomialInProof_24 := imLmEqReLm fun _ => adjoinRoot

theorem oneIdentity_358 : adjoinRootPolynomial 0 = 1 := yIdentityEq _

theorem adjoinRootIdentity_11 : adjoinRootPolynomial (castAddSucc 0) = AdjoinRoot.root polynomialInProof_24 := consSuccAppendRightEq _ _

theorem adjoinRootIdentity_5 : adjoinRootPolynomial (natAddSucc 0) = 3 - AdjoinRoot.root polynomialInProof_24 := by
  rw [adjoinRootPolynomial, consSuccAppendRightEq_2]
  exact inv_eq_of_mul_eq_one_right adjoinRootEqOne

def aevalIdentity_19 (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) : MvPolynomial (Fin (1 + 1 + 1)) ℚ :=
  ∑ d ∈ Finset.range (p.totalDegree + 1), X 0 ^ (p.totalDegree - d) * homogeneousComponent d p

theorem aevalIdentityIsHomogeneous (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) :
    (aevalIdentity_19 p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have h := ((isHomogeneous_X ℚ (0 : Fin (1 + 1 + 1))).pow (p.totalDegree - d)).mul
    (homogeneousComponent_isHomogeneous d p)
  rwa [one_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd))] at h

theorem aevalIdentity_38 {L : Type} [CommRing L] [Algebra ℚ L] {x : Fin (1 + 1 + 1) → L} (hx : x 0 = 1)
    (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) : aeval x (aevalIdentity_19 p) = aeval x p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp only [aevalIdentity_19, map_sum, map_mul, map_pow, aeval_X, hx, one_pow, one_mul]

theorem aevalEqZero_106 {p : MvPolynomial (Fin (1 + 1 + 1)) ℚ} (hp : aeval (replicateInProof 1) p = 0) :
    aeval adjoinRootPolynomial p = 0 := by
  have h : aeval (replicateInProof 1) (aevalIdentity_19 p) = 0 := by
    rw [aevalIdentity_38 (x := replicateInProof 1) (yIdentityEq _), hp]
  rw [← aevalIdentity_38 (x := adjoinRootPolynomial) oneIdentity_358]
  exact aevalEqZero_83 (aevalIdentityIsHomogeneous p) h _

theorem aevalEqZero_117 : aeval adjoinRootPolynomial mvPolynomialInProof_705 = 0 := by
  simp only [mvPolynomialInProof_705, map_add, map_sub, map_mul, aeval_X, aeval_C, map_ofNat, oneIdentity_358,
    adjoinRootIdentity_11, adjoinRootIdentity_5]
  ring

abbrev idealMvPolynomial_66 : Ideal (MvPolynomial (Fin (1 + 1 + 1)) ℚ) :=
  RingHom.ker (aeval (R := ℚ) (replicateInProof 1)) ⊔ Ideal.span {mvPolynomialInProof_705}

theorem ringHomBound_17 : idealMvPolynomial_66 ≤ RingHom.ker (aeval (R := ℚ) adjoinRootPolynomial) :=
  sup_le (fun _ hp => RingHom.mem_ker.2 (aevalEqZero_106 (RingHom.mem_ker.1 hp)))
    (Ideal.span_le.2 (Set.singleton_subset_iff.2 (RingHom.mem_ker.2 aevalEqZero_117)))

def polynomialInProof_103 (l : Fin (1 + 1 + 1)) : Polynomial ℚ :=
  if l = castAddSucc 0 then Polynomial.X else if l = natAddSucc 0 then 3 - Polynomial.X else 1

theorem ringHomKer_31 : RingHom.ker (aeval (R := ℚ) adjoinRootPolynomial) ≤ idealMvPolynomial_66 := by
  intro p hp
  rw [RingHom.mem_ker] at hp
  let σ : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin (1 + 1 + 1)) ℚ := Polynomial.aeval (X (castAddSucc 0))
  let m := Ideal.Quotient.mk idealMvPolynomial_66
  have hkerImpl : ∀ q, aeval (replicateInProof 1) q = 0 → m q = 0 := fun q hq =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (RingHom.mem_ker.2 hq))
  have hg0 : replicateInProof 1 0 = 1 := yIdentityEq _
  have hgu : replicateInProof 1 (castAddSucc 0) = unitsAlgebraMap 1 0 := consSuccAppendRightEq _ _
  have hgvImpl : replicateInProof 1 (natAddSucc 0) = (unitsAlgebraMap 1 0 : FractionRingMvPolynomialCarrier_3 1)⁻¹ := consSuccAppendRightEq_2 _ _
  have h0 : m (X 0) = 1 := by
    have := hkerImpl (X 0 - 1) (by simp [hg0])
    rwa [map_sub, map_one, sub_eq_zero] at this
  have huv : m (X (castAddSucc 0)) * m (X (natAddSucc 0)) = 1 := by
    have := hkerImpl (X (castAddSucc 0) * X (natAddSucc 0) - 1) (by simp [hgu, hgvImpl, (unitsAlgebraMap 1 0).ne_zero])
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at this
  have hs : m (X (castAddSucc 0)) + m (X (natAddSucc 0)) - 3 * m (X 0) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span rfl) : mvPolynomialInProof_705 ∈ idealMvPolynomial_66)
    rwa [mvPolynomialInProof_705, show (C 3 : MvPolynomial (Fin (1 + 1 + 1)) ℚ) = 3 from map_ofNat C 3, map_sub, map_add,
      map_mul, map_ofNat] at this
  have fIdentity : (Ideal.Quotient.mkₐ ℚ idealMvPolynomial_66).comp (σ.comp (aeval polynomialInProof_103)) = Ideal.Quotient.mkₐ ℚ idealMvPolynomial_66 := by
    refine MvPolynomial.algHom_ext fun l => ?_
    have hvu : natAddSucc (0 : Fin 1) ≠ castAddSucc 0 := by decide
    rcases lIdentity_4 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [AlgHom.comp_apply, aeval_X, polynomialInProof_103, if_neg (valueNeZero_315 0).symm,
        if_neg (valueNeZero_204 0).symm, map_one, Ideal.Quotient.mkₐ_eq_mk]
      exact h0.symm
    · obtain rfl := Fin.fin_one_eq_zero i
      simp [σ, polynomialInProof_103]
    · obtain rfl := Fin.fin_one_eq_zero i
      have hc : polynomialInProof_103 (natAddSucc 0) = 3 - Polynomial.X := by simp [polynomialInProof_103, hvu]
      simp only [AlgHom.comp_apply, aeval_X, hc, Ideal.Quotient.mkₐ_eq_mk, σ, map_sub, map_ofNat, Polynomial.aeval_X]
      linear_combination -hs - 3 * h0
  have hp' : m p = m (σ (aeval polynomialInProof_103 p)) := by
    have := congrArg (fun f => f p) fIdentity
    simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using this.symm
  have hσ : ∀ q, aeval adjoinRootPolynomial (σ q) = AdjoinRoot.mk polynomialInProof_24 q := fun q => by
    change aeval adjoinRootPolynomial (Polynomial.aeval (X (castAddSucc 0)) q) = _
    rw [← Polynomial.aeval_algHom_apply, aeval_X, adjoinRootIdentity_11]
    exact AdjoinRoot.aeval_eq q
  have hdiff : aeval adjoinRootPolynomial (p - σ (aeval polynomialInProof_103 p)) = 0 :=
    RingHom.mem_ker.1 (ringHomBound_17 (Ideal.Quotient.eq.1 hp'))
  rw [map_sub, hp, zero_sub, neg_eq_zero, hσ, AdjoinRoot.mk_eq_zero] at hdiff
  obtain ⟨r, hr⟩ := hdiff
  have hq : m (σ polynomialInProof_24) = 0 := by
    simp only [polynomialInProof_24, σ, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat,
      map_one]
    linear_combination m (X (castAddSucc 0)) * hs - huv + 3 * m (X (castAddSucc 0)) * h0
  refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
  rw [hp', hr, map_mul, map_mul, hq, zero_mul]

theorem formsMvPolynomial_3 : (formsImpl ℚ 1).MatrixIsSymmHermiteHermiteData (replicateInProof 1) mvPolynomialInProof_705 := by
  intro b hb _
  obtain rfl := indexInsertIff.1 hb
  have hξ : (fun l => replicateInProof 1 l / replicateInProof 1 0) = replicateInProof 1 := by
    funext l
    rw [show replicateInProof 1 0 = 1 from yIdentityEq _, div_one]
  rw [hξ]
  change idealMvPolynomial_66.IsRadical
  rw [le_antisymm ringHomBound_17 ringHomKer_31]
  exact (RingHom.ker_isPrime _).isRadical

end divisor

end IsSquareIffEqOfMemReplicateTheory

open IsSquareIffEqOfMemReplicateTheory in
theorem primeCondition_17 (k : Type) [Field k] (t : ℕ) (G : (formsImpl k t).GroupLaw)
    (hG : ∀ (L : Type) [Field L] [Algebra k L], ∃ e : G.Point L ≃+ Additive (Fin t → Lˣ),
      ∀ P w, e P = .ofMul w ↔ P.SrcCompatAevalIffTgtData (imLmEqReLm w)) : G.PrimeCondition_9 := by
  refine ⟨∅, fun L _ _ O _ n P x y hn hx hy ⟨o, ho, _, hyO⟩ => ?_⟩
  obtain rfl := indexInsertIff.1 ho
  obtain ⟨e, he⟩ := hG L
  have hP : P.SrcCompatAevalIffTgtData (imLmEqReLm (Additive.toMul (e P))) := (he P _).1 rfl
  have hnPImpl : (n • P).SrcCompatAevalIffTgtData (imLmEqReLm (Additive.toMul (e P) ^ n)) :=
    (he _ _).1 (by rw [map_nsmul, ofMul_pow, ofMul_toMul])
  obtain ⟨c, hc, rfl⟩ := hP.existsAlgebraMapRange hx
  obtain ⟨d, hd, rfl⟩ := hnPImpl.existsAlgebraMapRange hy
  refine ⟨0, indexInsertIff.2 rfl, by simpa using hc, fun l => ?_⟩
  have hl := hyO l
  rw [smulApplySmulEqMulEq_12 hd _ (yIdentityEq _), powIdentity_1188] at hl
  rw [smulApplySmulEqMulEq_12 hc _ (yIdentityEq _)]
  exact aMemO_3 O hn hl

open IsSquareIffEqOfMemReplicateTheory in
theorem formsGtMvPolynomial : ∃ ξ : Fin (1 + 1 + 1) → FractionRingMvPolynomialCarrier_3 1, (formsImpl ℚ 1).IntermediateFieldAdjoinCondition_4 0 ξ ∧
    mvPolynomialInProof_705.IsHomogeneous 1 ∧ (formsImpl ℚ 1).MatrixIsSymmHermiteHermiteData ξ mvPolynomialInProof_705 ∧
    (formsImpl ℚ 1).ValuationSubringAlgebraMapCondition_8 0 ξ (fun _ : Unit => mvPolynomialInProof_705) :=
  ⟨replicateInProof 1, formsInProof_4 1, mvPolynomialIsHomogeneous_43, formsMvPolynomial_3, formsGtMvPolynomial_2⟩

end Corollaries.LogCotangent
