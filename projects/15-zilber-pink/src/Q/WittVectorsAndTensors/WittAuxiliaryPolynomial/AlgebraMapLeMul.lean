module
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.MvPolynomial2
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.Count
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.CenterInvariant

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

namespace EmbDomainInjectiveTsumSumTheory

def maxIdentity (n m : ℕ) : Fin n × Fin (m + 1) ↪ V n :=
  ⟨fun v => (v.1, v.2.val), fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)⟩

def supIdentity {n m : ℕ} (a : ProjectiveVarietiesCondition n m) : V n →₀ ℕ :=
  Finsupp.embDomain (maxIdentity n m) (Finsupp.equivFunOnFinite.symm a)

variable {n m : ℕ}

theorem injectiveSupIdentity : Function.Injective (supIdentity (n := n) (m := m)) := by
  exact (Finsupp.embDomain_injective _).comp Finsupp.equivFunOnFinite.symm.injective
theorem supIdentityEqAlgebraMap (a : ProjectiveVarietiesCondition n m) (v : Fin n × Fin (m + 1)) : supIdentity a (v.1, v.2.val) = a v := by
  change Finsupp.embDomain (maxIdentity n m) (Finsupp.equivFunOnFinite.symm a) (maxIdentity n m v) = a v
  rw [Finsupp.embDomain_apply_self]
  simp
theorem finsuppIdentity_24 (w : V n → ℕ) (a : ProjectiveVarietiesCondition n m) : Finsupp.weight w (supIdentity a) = a.wt w := by
  rw [Finsupp.weight_apply, supIdentity, Finsupp.sum_embDomain,
    Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [ProjectiveVarietiesCondition.wt, maxIdentity, smul_eq_mul]
  rfl
theorem strictMonoEqValuation {d : V n →₀ ℕ} (hd : ∀ v ∈ d.support, v.2 ≤ m) : ∃ a : ProjectiveVarietiesCondition n m, supIdentity a = d := by
  refine ⟨fun v => d (v.1, v.2.val), ?_⟩
  ext ⟨i, j⟩
  by_cases hj : j ≤ m
  · exact supIdentityEqAlgebraMap _ (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  · have hr : ((i, j) : V n) ∉ Set.range (maxIdentity n m) := by
      rintro ⟨v, hvImpl⟩
      have h2 : (v.2 : ℕ) = j := congrArg Prod.snd hvImpl
      have := v.2.isLt
      omega
    rw [supIdentity, Finsupp.embDomain_of_notMem_range _ _ _ hr]
    by_contra h
    exact hj (hd _ (Finsupp.mem_support_iff.2 (Ne.symm h)))
theorem supIdentityEqD {k : Type*} [CommRing k] {Q : MvPolynomial (V n) k}
    (hQ : Q ∈ supported k {v : V n | v.2 ≤ m}) {d : V n →₀ ℕ} (hd : d ∈ Q.support) :
    ∃ a : ProjectiveVarietiesCondition n m, supIdentity a = d := by
  refine strictMonoEqValuation fun v hvImpl => ?_
  exact (mem_supported.1 hQ) (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨d, hd, hvImpl⟩))
theorem sumEqSingleInjEqEq (a : ProjectiveVarietiesCondition n m) (i : Fin n) : a.wt (finsuppStrictBound i) = a (i, 0) := by
  unfold ProjectiveVarietiesCondition.wt
  rw [Finset.sum_eq_single (i, 0)]
  · simp [finsuppStrictBound]
  · intro v _ hvImpl
    have hNeInProof : ((v.1, v.2.val) : V n) ≠ (i, 0) := fun h => hvImpl (by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Fin.ext (by simpa using h.2)))
    simp only [finsuppStrictBound, if_neg hNeInProof, mul_zero]
  · simp
theorem depEqSum (p : ℕ) (a : ProjectiveVarietiesCondition n m) : a.wt (depInProof_15 p) = ∑ i, a.wt (wittVector_8 p i) := by
  simp only [ProjectiveVarietiesCondition.wt, depInProof_15, wittVector_8]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [mul_ite]
theorem monomialInProof_2 {k : Type*} [CommRing k] (w : V n → ℕ) (a : ProjectiveVarietiesCondition n m) :
    PolynomialCondition w (a.wt w) (monomial (supIdentity a) (1 : k)) := by
  intro d hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), finsuppIdentity_24]

private theorem mBound_29 (a : ProjectiveVarietiesCondition n m) {v : V n} (hvImpl : v ∈ (supIdentity a).support) : v.2 ≤ m := by
  by_contra h
  have hr : v ∉ Set.range (maxIdentity n m) := by
    rintro ⟨w, rfl⟩
    exact h (Nat.le_of_lt_succ w.2.isLt)
  exact Finsupp.mem_support_iff.1 hvImpl (Finsupp.embDomain_of_notMem_range _ _ _ hr)
section Poly
variable {k : Type*} [CommRing k]

def starRingEndEqPadicAlgCl (u : ProjectiveVarietiesCondition n m →₀ k) : MvPolynomial (V n) k :=
  ∑ a ∈ u.support, monomial (supIdentity a) (u a)

theorem minpolyEqAeval_2 (u : ProjectiveVarietiesCondition n m →₀ k) (a : ProjectiveVarietiesCondition n m) :
    AddMonoidAlgebra.coeff (starRingEndEqPadicAlgCl u) (supIdentity a) = u a := by
  classical
  simp [starRingEndEqPadicAlgCl, coeff_sum, coeff_monomial, injectiveSupIdentity.eq_iff]
  exact fun h => h.symm
theorem valueNeZero_61 {u : ProjectiveVarietiesCondition n m →₀ k} (hu : u ≠ 0) : starRingEndEqPadicAlgCl u ≠ 0 := by
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 hu
  intro h
  apply ha
  rw [← minpolyEqAeval_2 u a, h]
  simp
theorem supportedMembership_4 (u : ProjectiveVarietiesCondition n m →₀ k) : starRingEndEqPadicAlgCl u ∈ supported k {v : V n | v.2 ≤ m} := by
  refine Subalgebra.sum_mem _ fun a _ => ?_
  rw [mem_supported]
  intro v hvImpl
  obtain ⟨d, hd, hValuationPolynomial⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 hvImpl)
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)] at hValuationPolynomial
  exact mBound_29 a hValuationPolynomial
theorem addMonoidAlgebraEqSum (φ : MvPolynomial (V n) k →ₐ[k] MvPolynomial (V n) k) (u : ProjectiveVarietiesCondition n m →₀ k)
    (d : V n →₀ ℕ) :
    AddMonoidAlgebra.coeff (φ (starRingEndEqPadicAlgCl u)) d =
      u.sum fun a t => t * AddMonoidAlgebra.coeff (φ (monomial (supIdentity a) 1)) d := by
  simp only [starRingEndEqPadicAlgCl, map_sum, coeff_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : monomial (supIdentity a) (u a) = u a • monomial (supIdentity a) (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]
end Poly

section IsCMCondition_2
variable (p n m l c T : ℕ)

abbrev isCMCondition := Σ i : Fin n, {a : ProjectiveVarietiesCondition n m // a.wt (wittVector_8 p i) < l * T}
abbrev isCMConditionIsCMCondition := Σ i : Fin n, {a : ProjectiveVarietiesCondition n m // (l + c) * T < a.wt (wittVector_8 p i)}
abbrev isCMConditionIsCMCondition_2 := Σ (e : Fin n → ℕ) (i0 : Fin n),
  {a : ProjectiveVarietiesCondition n m // (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (wyImpl p i0)}
abbrev IsCMCondition_2 := isCMCondition p n m l T ⊕ isCMConditionIsCMCondition p n m l c T ⊕ isCMConditionIsCMCondition_2 p n m l c T

def subMembership : IsCMCondition_2 p n m l c T → ℕ
  | .inl x => x.2.1.wt (wittVector_10 p)
  | .inr (.inl x) => x.2.1.wt (wittVector_10 p)
  | .inr (.inr x) => x.2.2.1.wt (wittVector_18 p)

def algebraMapLeMul [Fact p.Prime] {k : Type*} [CommRing k] (BbImpl : Matrix (Fin n) (Fin n) (WittVector p k)) :
    IsCMCondition_2 p n m l c T → ProjectiveVarietiesCondition n m → k
  | .inl x, a' => AddMonoidAlgebra.coeff (ev k (arithmeticActionImpl BbImpl (aevalIdentity p k)) (monomial (supIdentity a') 1)) (supIdentity x.2.1)
  | .inr (.inl x), a' =>
    AddMonoidAlgebra.coeff (ev k (arithmeticActionImpl BbImpl (aevalIdentity p k)) (monomial (supIdentity a') 1)) (supIdentity x.2.1)
  | .inr (.inr x), a' =>
    AddMonoidAlgebra.coeff
      (ev k (arithmeticActionImpl BbImpl (chartImpl p x.1 x.2.1 (X : V n → MvPolynomial (V n) k))) (monomial (supIdentity a') 1))
      (supIdentity x.2.2.1)

theorem sumIdentity_233 (x : ℝ≥0∞) (w : V n → ℕ) (P : ProjectiveVarietiesCondition n m → Prop) :
    ∑' a : {a : ProjectiveVarietiesCondition n m // P a}, x ^ a.1.wt w = eNNRealLeMetric x w P := by
  unfold eNNRealLeMetric
  refine (tsum_subtype {a : ProjectiveVarietiesCondition n m | P a} fun a => x ^ a.wt w).trans (tsum_congr fun a => ?_)
  by_cases h : P a <;> simp [Set.indicator_apply, h]
theorem isCMConditionEqSum (q : ℕ) (x : ℝ≥0∞) :
    ∑' cc : Option (Fin q) × IsCMCondition_2 p n m l c T, x ^ subMembership p n m l c T cc.2 =
      ((q + 1 : ℕ) : ℝ≥0∞) *
        (∑ i : Fin n, eNNRealLeMetric (m := m) x (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T)
        + ∑ i : Fin n, eNNRealLeMetric (m := m) x (wittVector_10 p) (fun a => (l + c) * T < a.wt (wittVector_8 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) x (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + c) * T + 2 * T * ∑ i, e i < a.wt (wyImpl p i0))) := by
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_option,
    Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,
    Summable.tsum_sum ENNReal.summable ENNReal.summable, ← add_assoc]
  simp only [subMembership, ENNReal.tsum_sigma', tsum_fintype, sumIdentity_233]
end IsCMCondition_2

section Main
variable {p : ℕ} [Fact p.Prime] {n m l c T : ℕ} {k : Type*} [Field k] [CharP k p]

theorem subMembershipBound_2 (BbImpl : Matrix (Fin n) (Fin n) (WittVector p k)) (cc : IsCMCondition_2 p n m l c T)
    (a' : ProjectiveVarietiesCondition n m) (h : algebraMapLeMul p n m l c T BbImpl cc a' ≠ 0) : subMembership p n m l c T cc ≤ a'.wt (wittVector_10 p) := by
  have hw := monomialInProof_2 (k := k) (wittVector_10 p) a'
  rcases cc with x | x | x
  · have := polynomialConditionArithmetic_3 BbImpl hw (supIdentity x.2.1) (mem_support_iff.2 h)
    rwa [finsuppIdentity_24] at this
  · have := polynomialConditionArithmetic_3 BbImpl hw (supIdentity x.2.1) (mem_support_iff.2 h)
    rwa [finsuppIdentity_24] at this
  · have := polynomialConditionArithmetic_4 BbImpl x.1 x.2.1 hw (supIdentity x.2.2.1) (mem_support_iff.2 h)
    rwa [finsuppIdentity_24] at this
variable {BbImpl : Matrix (Fin n) (Fin n) (WittVector p k)} {u : ProjectiveVarietiesCondition n m →₀ k}

theorem polynomialConditionArithmetic (hu : ∀ cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T BbImpl cc a) = 0) (i : Fin n) :
    PolynomialCondition (wittVector_8 p i) ((l + c) * T) (ev k (arithmeticActionImpl BbImpl (aevalIdentity p k)) (starRingEndEqPadicAlgCl u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := supIdentityEqD (arithmeticActionMemSupported (aevalIdentityMemSupported m) BbImpl (supportedMembership_4 u)) hd
  rw [finsuppIdentity_24]
  by_contra hlt
  refine mem_support_iff.1 hd ?_
  rw [addMonoidAlgebraEqSum]
  exact hu (.inr (.inl ⟨i, a, not_le.1 hlt⟩))
theorem insertGtMul (hu : ∀ cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T BbImpl cc a) = 0) (i : Fin n) :
    SupportFinsuppCondition (wittVector_8 p i) (l * T) (ev k (arithmeticActionImpl BbImpl (aevalIdentity p k)) (starRingEndEqPadicAlgCl u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := supIdentityEqD (arithmeticActionMemSupported (aevalIdentityMemSupported m) BbImpl (supportedMembership_4 u)) hd
  rw [finsuppIdentity_24]
  by_contra hlt
  refine mem_support_iff.1 hd ?_
  rw [addMonoidAlgebraEqSum]
  exact hu (.inl ⟨i, a, not_le.1 hlt⟩)
theorem polynomialConditionArithmetic_2 (hu : ∀ cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T BbImpl cc a) = 0)
    (e : Fin n → ℕ) (i0 : Fin n) :
    PolynomialCondition (wyImpl p i0) ((l + c) * T + 2 * T * ∑ i, e i)
      (ev k (arithmeticActionImpl BbImpl (chartImpl p e i0 (X : V n → MvPolynomial (V n) k))) (starRingEndEqPadicAlgCl u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ :=
    supIdentityEqD (arithmeticActionMemSupported (mvPolynomialMemSupported m e i0) BbImpl (supportedMembership_4 u)) hd
  rw [finsuppIdentity_24]
  by_contra hlt
  have hlo : ∀ i, l * T ≤ a (i, 0) := fun i => by
    have := arithmeticActionChart BbImpl e i0 i (insertGtMul hu i) (supIdentity a) hd
    rwa [finsuppIdentity_24, sumEqSingleInjEqEq] at this
  refine mem_support_iff.1 hd ?_
  rw [addMonoidAlgebraEqSum]
  exact hu (.inr (.inr ⟨e, i0, a, hlo, not_le.1 hlt⟩))
end Main

end EmbDomainInjectiveTsumSumTheory

open EmbDomainInjectiveTsumSumTheory in
theorem existsPrimeCharP (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (T : ℕ),
    (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
      (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)),
      ∃ P, elimInProof_2 B' m (l * T) ((l + c) * T) T P := by
  obtain ⟨c, hc⟩ := countImpl n (q + 1)
  refine ⟨c, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ T hT k _ _ B' => ?_⟩
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : Nat.Prime p).pos T hT
  let M : Option (Fin q) × IsCMCondition_2 p n m l c T → ProjectiveVarietiesCondition n m → k :=
    fun cc a => algebraMapLeMul p n m l c T (cc.1.elim 1 B') cc.2 a
  obtain ⟨u, hu0, hu⟩ := actionEqY (fun a : ProjectiveVarietiesCondition n m => a.wt (wittVector_10 p))
    (fun cc : Option (Fin q) × IsCMCondition_2 p n m l c T => subMembership p n m l c T cc.2) hx0 hx1
    (by rw [isCMConditionEqSum]; convert hx using 1; simp [eNNRealLeMetric]) M
    (fun cc a h => subMembershipBound_2 _ cc.2 a h)
  have hB : ∀ (o : Option (Fin q)) (cc : IsCMCondition_2 p n m l c T),
      (u.sum fun a t => t * algebraMapLeMul p n m l c T (o.elim 1 B') cc a) = 0 :=
    fun o cc => hu (o, cc)
  refine ⟨starRingEndEqPadicAlgCl u, valueNeZero_61 hu0, supportedMembership_4 u, ?_, fun b i => polynomialConditionArithmetic (hB (some b)) i,
    fun b e i0 i => arithmeticActionChart _ e i0 i (insertGtMul (hB (some b)) i),
    fun b e i0 => polynomialConditionArithmetic_2 (hB (some b)) e i0⟩
  have hupImpl : ∀ i, PolynomialCondition (wittVector_8 p i) ((l + c) * T) (starRingEndEqPadicAlgCl u) := fun i => by
    have := polynomialConditionArithmetic (BbImpl := 1) (hB none) i
    rwa [arithmeticActionEqEval, depEqQ] at this
  intro d hd
  obtain ⟨a, rfl⟩ := supIdentityEqD (supportedMembership_4 u) hd
  rw [finsuppIdentity_24, depEqSum]
  calc ∑ i, a.wt (wittVector_8 p i) ≤ ∑ _i : Fin n, (l + c) * T :=
        Finset.sum_le_sum fun i _ => by
          have := hupImpl i (supIdentity a) hd
          rwa [finsuppIdentity_24] at this
    _ = n * ((l + c) * T) := by simp
end WittVectorDegrees
