import P.AbcPolynomialMethod.Specialization.ArithmeticCondition
import P.AbcPolynomialMethod.EtaleChartSizes.ComapDomainSumElim
import P.AbcPolynomialMethod.Specialization.ExistsDenCof

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)

section SystemLeadCondition
variable {γ ι φ : Type}

private def supportCoeff_2 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem supportCoeffEqCoeff {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : supportCoeff_2 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem supportCoeffBound_6 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff (support_add (p := P) (q := Q)),
    supportCoeffEqCoeff (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem supportCoeffLeNatAbs_2 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    supportCoeff_2 (monomial m c) = c.natAbs := by
  classical
  unfold supportCoeff_2
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem supportCoeffBound_4 {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, supportCoeff_2 (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeff_2]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (supportCoeffBound_6 _ _).trans (Nat.add_le_add_left ih _)

private def elimInl_3 : γ ⊕ ι → Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

private def sumElimInProof_2 (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v

private def sumElimInProof (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v

private theorem sumElimEqSum (s : γ ⊕ ι →₀ ℕ) :
    sumElimInProof_2 s + sumElimInProof s = s.sum fun _ e => e := by
  unfold sumElimInProof_2 sumElimInProof
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp

private def mapDomainElimInl (K : ℕ) (s : γ ⊕ ι →₀ ℕ) : Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ →₀ ℕ :=
  s.mapDomain elimInl_3 + Finsupp.single (.inl none) (K - sumElimInProof_2 s) +
    Finsupp.single (.inr (.inl none)) (K - sumElimInProof s)

private def evalDistinct_2 (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ) ℤ :=
  ∑ s ∈ P.support, monomial (mapDomainElimInl K s) (P.coeff s)

private theorem derivationEqProd {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    mvPolynomialInProof_13 c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [mvPolynomialInProof_13, eval₂_monomial]

private theorem prodEqSumElim {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ sumElimInProof_2 s * M ^ sumElimInProof s := by
  unfold sumElimInProof_2 sumElimInProof Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp

private theorem derivationEqInl (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ → R) (c : γ → R) (t
        : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    mvPolynomialInProof_13 c' x (evalDistinct_2 φ K P) = (c' none * x (.inl none)) ^ K * mvPolynomialInProof_13 c t P := by
  have hvImpl : ∀ v, Sum.elim c' x (elimInl_3 (φ := φ) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [elimInl_3, hc, hx]
  have hmonImpl : ∀ s ∈ P.support, mvPolynomialInProof_13 c' x (monomial (mapDomainElimInl K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * mvPolynomialInProof_13 c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := sumElimEqSum s
    have e1 : c' none ^ sumElimInProof_2 s * c' none ^ (K - sumElimInProof_2 s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ sumElimInProof s * x (.inl none) ^ (K - sumElimInProof s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [derivationEqProd, derivationEqProd, mapDomainElimInl,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [hvImpl, mul_pow, Finsupp.prod_mul, prodEqSumElim, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [evalDistinct_2, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl hmonImpl

private theorem boundedDegreeEvalDistinct (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded K P) :
    Bounded (2 * K) (evalDistinct_2 φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := sumElimEqSum s
    rw [mapDomainElimInl, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : supportCoeff_2 (evalDistinct_2 φ K P) ≤ supportCoeff_2 P :=
      (supportCoeffBound_4 _ _).trans_eq (by simp only [supportCoeffLeNatAbs_2]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

end SystemLeadCondition

section Laws
variable {σ κ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem boundedDegree_47 (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  (EffectiveFormSteps.monoAevalIff σ σ g g' P 0).1 h hP

private theorem boundedDegreeMvPolynomial_33 (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (EffectiveFormSteps.monoAevalIff σ σ 0 0 0 0).2.2.1 i

private theorem sizeIdentity_2 (hP : Bounded g P) : Bounded g (-P) :=
  (EffectiveFormSteps.monoAevalIff σ σ g 0 P 0).2.2.2.2.1 hP

private theorem sizeLeMax (hP : Bounded g P) (hQ : Bounded g Q) : Bounded (g + 1) (P + Q) :=
  (EffectiveFormSteps.monoAevalIff σ σ g 0 P Q).2.2.2.2.2.1 hP hQ

private theorem sizeIdentity (hP : Bounded g P) (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) :=
  (EffectiveFormSteps.monoAevalIff σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem sizeBound_7 (hP : Bounded g P) (k : ℕ) : Bounded (k * g) (P ^ k) :=
  (EffectiveFormSteps.monoAevalIff σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k

private theorem sizeBound_5 (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (g + s.card) (∑ i ∈ s, f i) :=
  ((EffectiveFormSteps.monoAevalIff σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem sizeBound_9 (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (s.card * g) (∏ i ∈ s, f i) :=
  ((EffectiveFormSteps.monoAevalIff σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2

private theorem boundedDegreeEval {q : Polynomial (MvPolynomial σ ℤ)} {r : MvPolynomial σ ℤ}
    (hq : NatDegreeBoundedDegreeCondition g q) (hr : Bounded g r) : Bounded ((g + 1) ^ 2) (q.eval r) := by
  rw [Polynomial.eval_eq_sum_range]
  have htermImpl : ∀ i ∈ Finset.range (q.natDegree + 1), Bounded (g + g * g) (q.coeff i * r ^ i) :=
    fun i hi => boundedDegree_47 (Nat.add_le_add_left (Nat.mul_le_mul_right g
      (by have := Finset.mem_range.mp hi; have := hq.1; omega)) g)
      (sizeIdentity (hq.2 i) (sizeBound_7 hr i))
  refine boundedDegree_47 ?_ (sizeBound_5 _ _ htermImpl)
  rw [Finset.card_range]
  have := hq.1
  nlinarith

end Laws

section System
variable {γ ι ζ φ : Type} [Fintype φ]

private def mvPolynomialInProof_238 (K A : ℕ) (mkSingle : MvPolynomial (Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ) ℤ)
    (mvPolynomialInProof_1023 optionInProof_2 : φ → MvPolynomial (Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ) ℤ) : MvPolynomial (Option γ ⊕
             AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ) ℤ :=
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * mkSingle * (∏ f, mvPolynomialInProof_1023 f) *
      (∏ f, (X (.inr (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f true)) * X (.inr
          (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f true)) ^ A
          * optionInProof_2 f)

private def mvPolynomialInProof_397 (K e : ℕ) (mkSingle polynomialMvPolynomial_6 : MvPolynomial (Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ) ℤ)
    (mvPolynomialInProof_1023 : φ → MvPolynomial (Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ) ℤ) : MvPolynomial (Option γ ⊕
             AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ) ℤ :=
  X (.inl none) * X (.inr (.inl none)) * polynomialMvPolynomial_6 * mkSingle * (∏ f, mvPolynomialInProof_1023 f) *
    (∏ f, (X (.inr (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f true)) * X (.inr
        (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e

private def mvPolynomialInProof_189 (K A : ℕ) (mkSingle : MvPolynomial (Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ) ℤ)
    (mvPolynomialInProof_1023 optionInProof_2 : φ → MvPolynomial (Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ) ℤ)
    (subringZMod : φ × ζ → MvPolynomial (Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ) ℤ) :
    AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_7 ζ φ → MvPolynomial (Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ) ℤ :=
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * mkSingle * (∏ f, mvPolynomialInProof_1023 f) *
        (∏ f, (X (.inr (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f true)) * X (.inr
            (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f true))
              ^ A * optionInProof_2 f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f false))
              ^ A * optionInProof_2 f))
    fun inlInr_146 => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, mvPolynomialInProof_1023 f) *
        (∏ f, (X (.inr (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f true)) * X (.inr
            (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f true)) ^
            A * optionInProof_2 f) *
      (X (.inr (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 inlInr_146.1 inlInr_146.2.1)) * subringZMod (inlInr_146.1, inlInr_146.2.2))

open Classical in
private theorem mvPolynomialMkSingle (𝒜 : MvPolynomialPolynomialMonicRootData γ ι ζ φ) (hW : 𝒜.W.natDegree = 1) (K A e : ℕ)
    (mkSingle polynomialMvPolynomial_6 : MvPolynomial (Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ) ℤ)
    (mvPolynomialInProof_1023 optionInProof_2 : φ → MvPolynomial (Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ) ℤ)
    (subringZMod : φ × ζ → MvPolynomial (Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        mvPolynomialInProof_13 c' x mkSingle = (c' none * x (.inl none)) ^ K * mvPolynomialInProof_13 c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        mvPolynomialInProof_13 c' x polynomialMvPolynomial_6 =
          (c' none * x (.inl none)) ^ K * mvPolynomialInProof_13 c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, mvPolynomialInProof_13 c' x (mvPolynomialInProof_1023 f) =
          (c' none * x (.inl none)) ^ K * mvPolynomialInProof_13 c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hZImpl : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ → R) (c : γ
             → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ singleMembership : φ × ζ, mvPolynomialInProof_13 c' x (subringZMod singleMembership) =
          (c' none * x (.inl none)) ^ K * mvPolynomialInProof_13 c t ((𝒜.z singleMembership.1 singleMembership.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, mvPolynomialInProof_13 c' x (optionInProof_2 f) = (c' none * x (.inl none)) ^ K *
          mvPolynomialInProof_13 c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    AbcToolkit.AlgOfSizeQuotOfSizeCondition.XIdentityGetCondition 𝒜 A e (mvPolynomialInProof_238 K A mkSingle mvPolynomialInProof_1023 optionInProof_2) (mvPolynomialInProof_397 K e mkSingle polynomialMvPolynomial_6 mvPolynomialInProof_1023) (mvPolynomialInProof_189 K A mkSingle mvPolynomialInProof_1023 optionInProof_2
        subringZMod) := by
  intro R _ c' x
  refine ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [mvPolynomialInProof_238, map_mul, map_pow, AbcToolkit.AlgOfSizeQuotOfSizeCondition.derivationEqElim, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have oneLeExpExp := AbcToolkit.AlgOfSizeQuotOfSizeCondition.derivationIdentity_10 𝒜 hW c t Θ hΘ
    have hBallMembership_2 : ∀ j s, mvPolynomialInProof_13 c' x
          (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f s)) ^
              A * optionInProof_2 f) =
        (c' none * x (.inl none)) ^ K *
          AbcToolkit.AlgOfSizeQuotOfSizeCondition.inrInl_2 A x (mvPolynomialInProof_13 c t 𝒜.D)
            (fun f => mvPolynomialInProof_13 c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, AbcToolkit.AlgOfSizeQuotOfSizeCondition.derivationEqElim, Sum.elim_inr, hE R c' x c t hc
          hx, map_prod,
        AbcToolkit.AlgOfSizeQuotOfSizeCondition.inrInl_2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [mvPolynomialInProof_238, mvPolynomialInProof_397, oneLeExpExp, map_mul, map_pow, map_prod, AbcToolkit.AlgOfSizeQuotOfSizeCondition.derivationEqElim,
        Sum.elim_inl,
      Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [mvPolynomialInProof_189, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, AbcToolkit.AlgOfSizeQuotOfSizeCondition.derivationEqElim, Sum.elim_inl,
              Sum.elim_inr,
            hB R c' x c t hc hx,
            hZImpl R c' x c t hc hx, hBallMembership_2] at h'
          exact (AbcToolkit.AlgOfSizeQuotOfSizeCondition.mulIff_6 hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [mvPolynomialInProof_189, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, AbcToolkit.AlgOfSizeQuotOfSizeCondition.derivationEqElim, Sum.elim_inl,
              Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2] at h'
          exact (AbcToolkit.AlgOfSizeQuotOfSizeCondition.mulIffAdd hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [mvPolynomialInProof_189, Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, AbcToolkit.AlgOfSizeQuotOfSizeCondition.derivationEqElim, Sum.elim_inl,
              Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2]
          exact (AbcToolkit.AlgOfSizeQuotOfSizeCondition.mulIffAdd hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [mvPolynomialInProof_189, Option.elim]
          simp only [map_mul, map_pow, map_prod, AbcToolkit.AlgOfSizeQuotOfSizeCondition.derivationEqElim, Sum.elim_inl,
              Sum.elim_inr,
            hB R c' x c t hc hx,
            hZImpl R c' x c t hc hx, hBallMembership_2]
          exact (AbcToolkit.AlgOfSizeQuotOfSizeCondition.mulIff_6 hu hD' (by ring)).mpr (hs f s i)

end System

section Bounds
variable {γ ι ζ φ : Type} [Fintype φ]

private theorem boundedDegreeMvPolynomial_37 {g H K A e : ℕ} (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g) (hK : K ≤ H)
    {mkSingle polynomialMvPolynomial_6 : MvPolynomial (Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ) ℤ}
    {mvPolynomialInProof_1023 optionInProof_2 : φ → MvPolynomial (Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ) ℤ}
    {subringZMod : φ × ζ → MvPolynomial (Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ) ℤ} (hD : Bounded H mkSingle) (hP :
             Bounded H polynomialMvPolynomial_6)
    (hB : ∀ f, Bounded H (mvPolynomialInProof_1023 f)) (hE : ∀ f, Bounded H (optionInProof_2 f)) (hZImpl : ∀ singleMembership, Bounded H (subringZMod singleMembership)) :
    Bounded (4 * (g + 2) * (H + 2)) (mvPolynomialInProof_238 K A mkSingle mvPolynomialInProof_1023 optionInProof_2) ∧
      Bounded (4 * (g + 2) * (H + 2)) (mvPolynomialInProof_397 K e mkSingle polynomialMvPolynomial_6 mvPolynomialInProof_1023) ∧
      ∀ l, Bounded (4 * (g + 2) * (H + 2)) (mvPolynomialInProof_189 K A mkSingle mvPolynomialInProof_1023 optionInProof_2 subringZMod l) := by
  have hCLeH : card φ * H ≤ g * H := Nat.mul_le_mul_right H hφ
  have ecInProof_2 : ∀ u v : Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ, Bounded (1 + 1) (X u * X v :
      MvPolynomial _ ℤ) :=
    fun u v => sizeIdentity (boundedDegreeMvPolynomial_33 u) (boundedDegreeMvPolynomial_33 v)
  have hBoundedDegreeEqBy_2 : Bounded (card φ * H) (∏ f, mvPolynomialInProof_1023 f) := by
    simpa using sizeBound_9 Finset.univ mvPolynomialInProof_1023 fun f _ => hB f
  have hBoundedDegreeCard : Bounded (card φ * (1 + 1))
      (∏ f, (X (.inr (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f true)) * X (.inr
          (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f false)) :
        MvPolynomial (Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ) ℤ)) := by
    simpa using sizeBound_9 Finset.univ _ fun f _ => ecInProof_2 _ _
  have hclosedInProof : ∀ (j : Fin 4) (s : Bool), Bounded (1 + A * 1 + H + card φ)
      (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f s)) ^ A *
          optionInProof_2 f :
        MvPolynomial (Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier ι φ) ℤ) := by
    intro j s
    simpa using sizeBound_5 Finset.univ _ fun f _ =>
      sizeIdentity (sizeIdentity (boundedDegreeMvPolynomial_33 _) (sizeBound_7 (boundedDegreeMvPolynomial_33 _) A)) (hE f)
  have dualCondition_6 : Bounded (A * 1 + H + card φ * H + card φ * (1 + 1) + 1 + 1)
      (X (.inr (.inl none)) ^ A * mkSingle * (∏ f, mvPolynomialInProof_1023 f) *
        (∏ f, (X (.inr (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f true)) * X (.inr
            (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1)))) :=
    sizeIdentity (sizeIdentity (sizeIdentity (sizeIdentity (sizeIdentity (sizeBound_7 (boundedDegreeMvPolynomial_33 _) A) hD) hBoundedDegreeEqBy_2) hBoundedDegreeCard)
      (boundedDegreeMvPolynomial_33 _)) (boundedDegreeMvPolynomial_33 _)
  refine ⟨boundedDegree_47 ?_ (sizeIdentity (sizeBound_7 (ecInProof_2 _ _) (K + 1)) (sizeIdentity dualCondition_6 (hclosedInProof 2 true))),
    boundedDegree_47 ?_ (sizeIdentity (sizeIdentity (sizeIdentity (sizeIdentity (sizeIdentity (sizeIdentity (sizeIdentity
      (ecInProof_2 _ _) hP) hD) hBoundedDegreeEqBy_2) hBoundedDegreeCard) (boundedDegreeMvPolynomial_33 _)) (sizeBound_7 (ecInProof_2 _ _) K))
      (sizeBound_7 (boundedDegreeMvPolynomial_33 _) e)),
    ?_⟩
  · nlinarith
  · nlinarith
  rintro (_ | ⟨f, s, i⟩)
  · have hsub := sizeLeMax (boundedDegree_47 (le_max_left _ (1 + (1 + A * 1 + H + card φ)))
      (sizeIdentity (boundedDegreeMvPolynomial_33 (.inr (.inr (.inr 1)))) (hclosedInProof 2 true)))
      (boundedDegree_47 (le_max_right (1 + (1 + A * 1 + H + card φ)) _)
        (sizeIdentity_2 (sizeIdentity (boundedDegreeMvPolynomial_33 (.inr (.inr (.inr 0)))) (hclosedInProof 3 false))))
    rw [← sub_eq_add_neg, max_self] at hsub
    have hComputableIdentity := sizeIdentity (sizeIdentity (sizeIdentity (sizeIdentity
      (sizeBound_7 (boundedDegreeMvPolynomial_33 (.inr (.inl none))) A) hD) hBoundedDegreeEqBy_2) hBoundedDegreeCard) (boundedDegreeMvPolynomial_33 (.inr (.inr (.inr 1))))
    refine boundedDegree_47 ?_ (sizeIdentity (sizeIdentity (sizeBound_7 (ecInProof_2 _ _) (K + 1)) hComputableIdentity) hsub)
    nlinarith
  · have hComputableIdentity := sizeIdentity (sizeIdentity (sizeIdentity (sizeIdentity
      (sizeBound_7 (boundedDegreeMvPolynomial_33 (.inr (.inl none))) A) hBoundedDegreeEqBy_2) hBoundedDegreeCard)
      (boundedDegreeMvPolynomial_33 (.inr (.inr (.inr 0))))) (boundedDegreeMvPolynomial_33 (.inr (.inr (.inr 1))))
    refine boundedDegree_47 ?_ (sizeIdentity (sizeIdentity (sizeBound_7 (ecInProof_2 _ _) (K + 1))
      (sizeIdentity hComputableIdentity (hclosedInProof 2 true))) (sizeIdentity (boundedDegreeMvPolynomial_33 _) (hZImpl _)))
    nlinarith

private theorem hmonoLeSelfPowLe {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') (b : ℕ) :
    arithmeticInProof a b ≤ G' b := by
  obtain ⟨⟨hmono, hcastInProof⟩, hG'⟩ := h
  have hself : ∀ y, y ≤ G y := fun y =>
    (Nat.lt_of_lt_of_le (by omega : y < a + y + 2)
      (Nat.le_self_pow (by positivity) (a + y + 2))).le.trans (hcastInProof y)
  have hidImpl : ∀ n y, y ≤ G^[n] y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply']; exact (ih y).trans (hself _)
  calc arithmeticInProof a b ≤ G b := hcastInProof b
    _ ≤ G (G^[8] b) := hmono (hidImpl 8 b)
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := hG' b

private theorem powBoundInProof_482 (a g : ℕ) : 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ arithmeticInProof a g := by
  have h1 : (g + 1) ^ 3 ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (g + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : 16 ≤ (g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  calc 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ 16 * (g + 2) ^ 4 := by nlinarith
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 4 := Nat.mul_le_mul_right _ h3
    _ = (g + 2) ^ 8 := by ring
    _ ≤ (a + g + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num : 8 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))

end Bounds

open Classical in
private theorem existsDenCof {γ ι ζ φ : Type} [Fintype φ] (𝒜 : MvPolynomialPolynomialMonicRootData γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1) (K A e g : ℕ) (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g)
    (algebraMapInProof_152 : Bounded K 𝒜.D) (hPK : Bounded K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hBK : ∀ f, Bounded K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (boundedDegree_145 : ∀ singleMembership : φ × ζ, Bounded K ((𝒜.z singleMembership.1 singleMembership.2).eval (-𝒜.W.coeff 0)))
    (hBoundedDegreeMemUniv : ∀ f, Bounded K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    ∃ den cof num, Bounded (4 * (g + 2) * (2 * K + 2)) den ∧
      Bounded (4 * (g + 2) * (2 * K + 2)) cof ∧
      (∀ l, Bounded (4 * (g + 2) * (2 * K + 2)) (num l)) ∧ AbcToolkit.AlgOfSizeQuotOfSizeCondition.XIdentityGetCondition 𝒜 A e den cof
          num := by
  have hb := boundedDegreeMvPolynomial_37 (ζ := ζ) (H := 2 * K) (K := K) hφ hA he (by omega)
    (boundedDegreeEvalDistinct (φ := φ) K algebraMapInProof_152) (boundedDegreeEvalDistinct (φ := φ) K hPK)
    (fun f => boundedDegreeEvalDistinct (φ := φ) K (hBK f)) (fun f => boundedDegreeEvalDistinct (φ := φ) K (hBoundedDegreeMemUniv f))
    (fun singleMembership => boundedDegreeEvalDistinct (φ := φ) K (boundedDegree_145 singleMembership))
  refine ⟨_, _, _, hb.1, hb.2.1, hb.2.2, mvPolynomialMkSingle 𝒜 hW K A e (evalDistinct_2 φ K 𝒜.D)
    (evalDistinct_2 φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => evalDistinct_2 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => evalDistinct_2 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
    (fun singleMembership => evalDistinct_2 φ K ((𝒜.z singleMembership.1 singleMembership.2).eval (-𝒜.W.coeff 0))) ?_ ?_ ?_ ?_ ?_⟩
  · exact fun R _ c' x c t hc hx => derivationEqInl K _ algebraMapInProof_152.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx => derivationEqInl K _ hPK.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => derivationEqInl K _ (hBK f).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx singleMembership => derivationEqInl K _ (boundedDegree_145 singleMembership).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => derivationEqInl K _ (hBoundedDegreeMemUniv f).1 c' x c t hc hx

theorem HeightResidueShortCoversData.hstepHsize : IntermediateFieldSubmoduleMatrixData EffectiveFormSteps.NatDegreeCardCondition := by
  intro a G G' hstepImpl γ ι ζ φ _ _ 𝒜 A e g hW hsize hcov
  classical
  obtain ⟨hCastSuccIdentity, hTotalDegreeLeG, hMulIdentity_13, hHC⟩ := hcov
  have hφ : card φ ≤ g := by omega
  have hr : Bounded g (-𝒜.W.coeff 0) := sizeIdentity_2 (hTotalDegreeLeG.2 0)
  have hβ : ∀ f, Bounded ((g + 1) ^ 2) ((𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    fun f => boundedDegreeEval (hHC f) hr
  have hgb : g ≤ (g + 1) ^ 2 := by nlinarith
  have hValueEqZero_18 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hPK : Bounded ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) := by
    refine boundedDegree_47 ?_ (sizeBound_9 Finset.univ _ fun f _ => hβ f)
    rw [Finset.card_univ]
    calc card φ * (g + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (g + 1) ^ 3 := by ring
  have hBoundedDegreeMemUniv : ∀ f, Bounded ((g + 1) ^ 3)
      (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := by
    intro f
    refine boundedDegree_47 ?_ (sizeIdentity hCastSuccIdentity (sizeBound_9 _ _ fun f' _ => hβ f'))
    have hc : (Finset.univ.erase f).card ≤ g := (Finset.card_le_univ _).trans hφ
    calc g + (Finset.univ.erase f).card * (g + 1) ^ 2 ≤ (g + 1) ^ 2 + g * (g + 1) ^ 2 :=
          Nat.add_le_add hgb (Nat.mul_le_mul_right _ hc)
      _ = (g + 1) ^ 3 := by ring
  obtain ⟨den, cof, num, h1, h2, h3, hp⟩ :=
    existsDenCof 𝒜 hW ((g + 1) ^ 3) A e g hφ (by omega) (by omega)
    (boundedDegree_47 (hgb.trans hValueEqZero_18) hCastSuccIdentity) hPK (fun f => boundedDegree_47 hValueEqZero_18 (hβ f))
    (fun singleMembership => boundedDegree_47 hValueEqZero_18 (boundedDegreeEval (hMulIdentity_13 singleMembership.1 singleMembership.2) hr)) hBoundedDegreeMemUniv
  have hT := (powBoundInProof_482 a g).trans (hmonoLeSelfPowLe hstepImpl g)
  exact ⟨den, cof, num, boundedDegree_47 hT h1, boundedDegree_47 hT h2,
    fun l => boundedDegree_47 hT (h3 l), hp⟩

end ExplicitBounds.NumberFieldAbc.GrowthSteps
