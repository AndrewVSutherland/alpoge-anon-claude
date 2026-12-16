import P.AbcPolynomialMethod.BinaryFormAbc.BetaWittVector2

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (mvPolynomialInProof_221)
open Arithmetic.BinaryForms.WittVectorWeights (PrimeCharPCondition_14 PrimeDepCondition PrimeDepCondition_3 supportFilter residualByPow)

namespace RootSubPowCharPowTheory

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
def CoeffSubmoduleDepCondition (ω : IhCases r → ℝ) (lam : ℝ) (x : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K ω (lam * p ^ j / p ^ m)

theorem depBound {ω : IhCases r → ℝ} {γ γ' : ℝ} {Q : idealMvPowerSeries K (arithmeticInProof_2 r m)}
    (h : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hγ

theorem CoeffSubmoduleDepCondition.mono {ω : IhCases r → ℝ} {lam mvPolynomialInProof_1020 : ℝ} {x : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))}
    (h : CoeffSubmoduleDepCondition p K r m ω lam x) (hle : lam ≤ mvPolynomialInProof_1020) : CoeffSubmoduleDepCondition p K r m ω mvPolynomialInProof_1020 x := fun j hj =>
  depBound (h j hj) (by gcongr)

variable {ω : IhCases r → ℝ}

theorem CoeffSubmoduleDepCondition.mul (hW : PrimeDepCondition) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))}
    (hlam : 0 ≤ lam) (hmuImpl : 0 ≤ mu) (hx : CoeffSubmoduleDepCondition p K r m ω lam x) (hy : CoeffSubmoduleDepCondition p K r m ω mu y) :
    CoeffSubmoduleDepCondition p K r m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (arithmeticInProof_2 r m) m ω hω).1 x y lam mu hlam hmuImpl hx hy j hj).1

theorem CoeffSubmoduleDepCondition.add (hW : PrimeDepCondition) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))}
    (hlam : 0 ≤ lam) (hmuImpl : 0 ≤ mu) (hx : CoeffSubmoduleDepCondition p K r m ω lam x) (hy : CoeffSubmoduleDepCondition p K r m ω mu y) :
    CoeffSubmoduleDepCondition p K r m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (arithmeticInProof_2 r m) m ω hω).1 x y lam mu hlam hmuImpl hx hy j hj).2.1

theorem CoeffSubmoduleDepCondition.intermediateFieldGt (hW : PrimeDepCondition) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))}
    (hlam : 0 ≤ lam) (hmuImpl : 0 ≤ mu) (hx : CoeffSubmoduleDepCondition p K r m ω lam x) (hy : CoeffSubmoduleDepCondition p K r m ω mu y) :
    CoeffSubmoduleDepCondition p K r m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (arithmeticInProof_2 r m) m ω hω).1 x y lam mu hlam hmuImpl hx hy j hj).2.2

theorem CoeffSubmoduleDepCondition.const (hW : PrimeDepCondition) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    CoeffSubmoduleDepCondition p K r m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (arithmeticInProof_2 r m) m ω hω).2.2.1 c j

theorem CoeffSubmoduleDepCondition.aevalIdentity (hW : PrimeDepCondition) (hω : ∀ l, 0 ≤ ω l) (l : IhCases r) :
    CoeffSubmoduleDepCondition p K r m ω (ω l) (aevalIdentity p (arithmeticInProof_2 r m) K l) :=
  (hW p K (arithmeticInProof_2 r m) m ω hω).2.2.2 l rfl

theorem CoeffSubmoduleDepCondition.lamWittVector (hW : PrimeDepCondition) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam)
    {c : idealMvPowerSeries K (arithmeticInProof_2 r m)}
    (hc : c ∈ submoduleDep p (arithmeticInProof_2 r m) K ω (lam / p ^ m)) :
        CoeffSubmoduleDepCondition p K r m ω lam (WittVector.teichmuller p c) :=
  (hW p K (arithmeticInProof_2 r m) m ω hω).2.1 c lam hlam hc

omit [Fact p.Prime] in
theorem CoeffSubmoduleDepCondition.hahnSeriesEqPowerSeries {lam : ℝ} {x : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))}
    (h : CoeffSubmoduleDepCondition p K r m ω lam x) :
    x.coeff 0 ∈ submoduleDep p (arithmeticInProof_2 r m) K ω (lam / p ^ m) := by
  simpa using h 0 (Nat.zero_le m)

theorem CoeffSubmoduleDepCondition.pow (hW : PrimeDepCondition) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam)
    {x : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))} (hx : CoeffSubmoduleDepCondition p K r m ω lam x) (n : ℕ) :
    CoeffSubmoduleDepCondition p K r m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := CoeffSubmoduleDepCondition.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) hlam hx

theorem CoeffSubmoduleDepCondition.inlMemInr (hW : PrimeDepCondition) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hlam : 0 ≤ lam) {ι : Type}
    (s : Finset ι) (f : ι → WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)))
    (hf : ∀ i ∈ s, CoeffSubmoduleDepCondition p K r m ω lam (f i)) :
    CoeffSubmoduleDepCondition p K r m ω (s.card * lam) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := CoeffSubmoduleDepCondition.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_one_mul,
        add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul hW hω hlam (by positivity)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Degrees

section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (r m) in
abbrev elimInr_25 : elimInr (arithmeticInProof_2 r m) := ⟨(IhCases.beta, 0), Nat.succ_pos m⟩

variable (p K r m) in
def subringWittVector_3 : Subring (WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))) :=
  (WittVector.map (supported K {v : elimInr (arithmeticInProof_2 r m) | v ≠ elimInr_25 r m}).val.toRingHom).range

theorem coeffIff_5 {x : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))} :
    x ∈ subringWittVector_3 p K r m ↔ ∀ j, x.coeff j ∈ supported K
        {v : elimInr (arithmeticInProof_2 r m) | v ≠ elimInr_25 r m} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

theorem elimInrNotMemCoeff {x : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))} (hx : x ∈ subringWittVector_3 p K r m)
    (j : ℕ) :
    elimInr_25 r m ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (coeffIff_5.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl

theorem wittVectorMembership (c : WittVector p K) :
    WittVector.map (C : K →+* idealMvPowerSeries K (arithmeticInProof_2 r m)) c ∈ subringWittVector_3 p K r m :=
  coeffIff_5.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _

theorem aevalIdentityMembership_4 {l : IhCases r} (hl : l ≠ IhCases.beta) :
    aevalIdentity p (arithmeticInProof_2 r m) K l ∈ subringWittVector_3 p K r m :=
  coeffIff_5.2 fun j => by
    simp only [aevalIdentity, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he =>
          hl (congrArg (fun v : elimInr (arithmeticInProof_2 r m) => v.1.1) he)
    · exact zero_mem _

theorem wittVectorMembership_2 {c : idealMvPowerSeries K (arithmeticInProof_2 r m)}
    (hc : c ∈ supported K {v : elimInr (arithmeticInProof_2 r m) | v ≠ elimInr_25 r m}) :
    WittVector.teichmuller p c ∈ subringWittVector_3 p K r m :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩

end Free

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem existsWittVectorTruncate [CharP K p] (hInv : PrimeCharPCondition_14) (y : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))) :
    ∃ w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ (ω : IhCases r → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) → CoeffSubmoduleDepCondition p K r m ω lam y →
        CoeffSubmoduleDepCondition p K r m ω (m * lam) w) ∧
      (y ∈ subringWittVector_3 p K r m → w ∈ subringWittVector_3 p K r m) := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (arithmeticInProof_2 r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1)
        (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro ω lam hlam hω hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 ω lam hlam hω hy j hj
  · intro hy
    refine coeffIff_5.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v hvImpl => ?_
      rintro rfl
      exact h3 (elimInr_25 r m) (fun i _ => elimInrNotMemCoeff hy i) j hj hvImpl
    · exact zero_mem _

theorem prodEqWittVector {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) :
    wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C g₀ * ∏ u, (aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring -
        WittVector.map C (θ u) * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) := by
  simp [wittVector_16, aevalIdentity_29, eval₂_prod]

theorem wittVectorIdentity_20 {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    aevalAevalIdentity p K r m (mvPolynomialWittVector_4 p K r K' g₀ θ s₀ n₀ M) 0 =
      WittVector.map C s₀ ^ r * wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        aevalIdentity p (arithmeticInProof_2 r m) K IhCases.beta ^ r * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.sMemEval := by
  rw [prodEqWittVector]
  simp [aevalAevalIdentity, mvPolynomialWittVector_4, mvPolynomialInProof_33, eval₂_prod]

theorem grpOverEqWittVector [CharP K p] {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) :
    grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring]
            (mvPolynomialInProof_221 (residualByPow p K m g₀) (fun w => residualByPow p K m (θ w)) v)) =
      (wittVector_14 p K r m g₀ θ v).coeff 0 ^ p ^ m := by
  have key : ∀ x : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)), x.coeff 0 ^ p ^ m =
      ((iterateFrobenius (idealMvPowerSeries K (arithmeticInProof_2 r m)) p m).comp WittVector.constantCoeff) x := fun x => by
    simp [iterateFrobenius_def]
  rw [key, wittVector_14, map_mul, map_prod]
  simp [mvPolynomialInProof_221, residualByPow, iterateFrobenius_def, grpOver, map_prod]
  left
  refine Finset.prod_congr rfl fun x _ => ?_
  have hsub : ∀ a b : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)), (a - b).coeff 0 = a.coeff 0 - b.coeff 0 :=
    fun a b => map_sub WittVector.constantCoeff a b
  rw [hsub, WittVector.mul_coeff_zero, sub_pow_char_pow, mul_pow]
  simp [WittVector.map_coeff]

end Algebra

section Bounds
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : IhCases r → ℝ}

theorem maxBetaNonneg (hτ : ∀ l, 0 ≤ τ l) : 0 ≤ maxBeta q r τ :=
  (hτ _).trans (le_max_left _ _)

theorem maxBetaBound : τ IhCases.polynomialMvPolynomial_4 ≤ maxBeta q r τ := le_max_left _ _

theorem maxBetaBound_2 : τ IhCases.valuationEqSubring ≤ maxBeta q r τ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem betaLeMaxBeta (hq : 1 ≤ q) :
    r * τ IhCases.beta + τ IhCases.sMemEval ≤ q * maxBeta q r τ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h : (r * τ IhCases.beta + τ IhCases.sMemEval) / q ≤ maxBeta q r τ :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ hq'] at h
  linarith

theorem maxBetaAevalIdentity (hW : PrimeDepCondition) (hτ : ∀ l, 0 ≤ τ l) (θ : WittVector p K) :
    CoeffSubmoduleDepCondition p K r m τ (maxBeta q r τ) (aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring -
      WittVector.map C θ * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) := by
  have h := (CoeffSubmoduleDepCondition.aevalIdentity (p := p) (K := K) (m := m) hW hτ IhCases.valuationEqSubring).intermediateFieldGt hW hτ (hτ _)
    (by simpa using hτ IhCases.polynomialMvPolynomial_4) ((CoeffSubmoduleDepCondition.const hW hτ θ).mul hW hτ le_rfl (hτ _)
        (CoeffSubmoduleDepCondition.aevalIdentity hW hτ IhCases.polynomialMvPolynomial_4))
  refine h.mono (max_le maxBetaBound_2 ?_)
  simpa using maxBetaBound

theorem maxBetaWittVector (hW : PrimeDepCondition) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    CoeffSubmoduleDepCondition p K r m τ (((q : ℝ) - 1) * maxBeta q r τ) (wittVector_14 p K r m g₀ θ v) := by
  have hχ := maxBetaNonneg (q := q) hτ
  have h := (CoeffSubmoduleDepCondition.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (CoeffSubmoduleDepCondition.inlMemInr hW hτ hχ (Finset.univ.erase v) _ fun u _ => maxBetaAevalIdentity hW hτ (θ u))
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hq, Nat.cast_one, zero_add] at h
  exact h

theorem maxBetaWittVector_4 (hW : PrimeDepCondition) (hτ : ∀ l, 0 ≤ τ l) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) :
    CoeffSubmoduleDepCondition p K r m τ (q * maxBeta q r τ)
        (wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
  have hχ := maxBetaNonneg (q := q) hτ
  have h := (CoeffSubmoduleDepCondition.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (CoeffSubmoduleDepCondition.inlMemInr hW hτ hχ Finset.univ _ fun u _ => maxBetaAevalIdentity hW hτ (θ u))
  rw [Finset.card_univ, Fintype.card_fin, zero_add] at h
  rw [prodEqWittVector]
  exact h

theorem maxBetaWittVector_3 (hW : PrimeDepCondition) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (c : WittVector p K) :
    CoeffSubmoduleDepCondition p K r m τ (q * maxBeta q r τ)
      (WittVector.map C c * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.beta ^ r * aevalIdentity p
          (arithmeticInProof_2 r m) K IhCases.sMemEval) := by
  have hb : 0 ≤ (r : ℝ) * τ IhCases.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  have h := ((CoeffSubmoduleDepCondition.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl hb
    ((CoeffSubmoduleDepCondition.aevalIdentity hW hτ IhCases.beta).pow hW hτ (hτ _) r)).mul hW hτ (by linarith) (hτ _)
      (CoeffSubmoduleDepCondition.aevalIdentity hW hτ IhCases.sMemEval)
  exact h.mono (by linarith [betaLeMaxBeta (τ := τ) hq])

theorem maxBetaWittVector_2 (hW : PrimeDepCondition) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (K' : ℕ)
    (c : WittVector p K)
    (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    CoeffSubmoduleDepCondition p K r m τ (q * maxBeta q r τ)
      (WittVector.map C c * aevalAevalIdentity p K r m (mvPolynomialWittVector_4 p K r K' g₀ θ s₀ n₀ M) 0) := by
  have hχ : 0 ≤ (q : ℝ) * maxBeta q r τ :=
      mul_nonneg (Nat.cast_nonneg _) (maxBetaNonneg hτ)
  have hb : 0 ≤ (r : ℝ) * τ IhCases.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  rw [wittVectorIdentity_20, ← map_pow]
  have h1 := (CoeffSubmoduleDepCondition.const (r := r) (m := m) hW hτ (s₀ ^ r)).mul hW hτ le_rfl hχ
    (maxBetaWittVector_4 hW hτ g₀ θ)
  have h2 := ((CoeffSubmoduleDepCondition.aevalIdentity (p := p) (K := K) (m := m) hW hτ IhCases.beta).pow hW hτ
      (hτ _) r).mul hW hτ
    hb (hτ _) (CoeffSubmoduleDepCondition.aevalIdentity hW hτ IhCases.sMemEval)
  have h3 := h1.intermediateFieldGt hW hτ (by linarith) (by linarith [hτ IhCases.sMemEval]) h2
  have h4 := (CoeffSubmoduleDepCondition.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl
      (le_max_of_le_left (by linarith)) h3
  refine h4.mono ?_
  rw [zero_add, zero_add]
  exact max_le le_rfl (betaLeMaxBeta hq)

end Bounds

section Root
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : IhCases r → ℝ}

theorem coeffMemSubmoduleDep_2 (hW : PrimeDepCondition) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))} (θ : WittVector p K)
    (hy : CoeffSubmoduleDepCondition p K r m τ (((q : ℝ) - 1) * maxBeta q r τ) y)
    (hw : CoeffSubmoduleDepCondition p K r m τ (m * (((q : ℝ) - 1) * maxBeta q r τ)) w)
    (hY : CoeffSubmoduleDepCondition p K r m τ (q * maxBeta q r τ) Y)
    (hZImpl : CoeffSubmoduleDepCondition p K r m τ (q * maxBeta q r τ) Z) :
    y.coeff 0 ^ (m + 1) ∈ submoduleDep p (arithmeticInProof_2 r m) K τ
        ((m + 1) * (((q : ℝ) - 1) * maxBeta q r τ) / p ^ m) ∧
    CoeffSubmoduleDepCondition p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) ∧
    CoeffSubmoduleDepCondition p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ)
      (WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalIdentity p
          (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) +
        Y * w) ∧
    CoeffSubmoduleDepCondition p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ) (Z * w) := by
  have hχ : 0 ≤ maxBeta q r τ := maxBetaNonneg hτ
  have hq1Impl : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h0 : 0 ≤ ((q : ℝ) - 1) * maxBeta q r τ := mul_nonneg hq1Impl hχ
  have h1 : 0 ≤ (m + 1 : ℝ) * (((q : ℝ) - 1) * maxBeta q r τ) := mul_nonneg (by positivity) h0
  have h2 : 0 ≤ (m : ℝ) * (((q : ℝ) - 1) * maxBeta q r τ) := mul_nonneg (by positivity) h0
  have h3 : 0 ≤ (q : ℝ) * maxBeta q r τ := mul_nonneg (Nat.cast_nonneg _) hχ
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ :=
    mul_nonneg (by nlinarith) hχ
  have hc : y.coeff 0 ^ (m + 1) ∈ submoduleDep p (arithmeticInProof_2 r m) K τ
      ((m + 1) * (((q : ℝ) - 1) * maxBeta q r τ) / p ^ m) := by
    have := powMemDep hy.hahnSeriesEqPowerSeries (m + 1)
    rw [mul_div_assoc]
    push_cast at this
    exact this
  have hL := (CoeffSubmoduleDepCondition.lamWittVector hW hτ h1 hc).mul hW hτ h1 (hτ _) (CoeffSubmoduleDepCondition.aevalIdentity hW hτ IhCases.polynomialMvPolynomial_4)
  have hL' : CoeffSubmoduleDepCondition p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) :=
    hL.mono (by nlinarith [maxBetaBound (q := q) (τ := τ)])
  have hMulEqAevalIdentity := hY.mul hW hτ h3 h2 hw
  have hPointIdentity := hZImpl.mul hW hτ h3 h2 hw
  have hIsIntegralIdentity_4 := (CoeffSubmoduleDepCondition.const (r := r) (m := m) hW hτ θ).mul hW hτ le_rfl hΛ hL'
  refine ⟨hc, hL', ?_, hPointIdentity.mono (le_of_eq (by ring))⟩
  refine (hIsIntegralIdentity_4.add hW hτ (by linarith) (by linarith) hMulEqAevalIdentity).mono ?_
  rw [zero_add]
  exact max_le le_rfl (le_of_eq (by ring))

theorem coeffMemSubmoduleDep (hW : PrimeDepCondition) (betaInProof_4 : PrimeDepCondition_3) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))} (θ : WittVector p K)
    (hy : CoeffSubmoduleDepCondition p K r m τ (((q : ℝ) - 1) * maxBeta q r τ) y)
    (hw : CoeffSubmoduleDepCondition p K r m τ (m * (((q : ℝ) - 1) * maxBeta q r τ)) w)
    (hY : CoeffSubmoduleDepCondition p K r m τ (q * maxBeta q r τ) Y)
    (hZImpl : CoeffSubmoduleDepCondition p K r m τ (q * maxBeta q r τ) Z)
    (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (N₀ D : ℕ) (hP : P ∈ submoduleDep p _ K 1 ((N₀ : ℝ) / p ^ m))
    (hN : N₀ ≤ p ^ m * D) :
    (y.coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
        supportFilter p K m P
          ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4,
            WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalIdentity p
                (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) +
              Y * w]
          ![0, Z * w] ∈
      submoduleDep p (arithmeticInProof_2 r m) K τ ((((q : ℝ) - 1) * ((m + 1) * D) + D) * maxBeta q r τ) := by
  obtain ⟨hc, hL, hx1, hPointIdentity⟩ := coeffMemSubmoduleDep_2 hW hτ hq θ hy hw hY hZImpl
  have hχ : 0 ≤ maxBeta q r τ := maxBetaNonneg hτ
  have hq1Impl : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ := mul_nonneg (by nlinarith) hχ
  have hlowImpl := betaInProof_4 p K (arithmeticInProof_2 r m) m τ P
    ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4,
      WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * aevalIdentity p
          (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) +
        Y * w] ![0, Z * w] _ _ hΛ hτ ?_ hP
  · refine depBound (mulMemDep (powMemDep hc (p ^ m * D - N₀)) hlowImpl) ?_
    have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have key : (N₀ : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast hN
    rw [Nat.cast_sub hN, ← sub_nonneg]
    push_cast
    have : (((q : ℝ) - 1) * ((m + 1) * D) + D) * maxBeta q r τ -
        (((p : ℝ) ^ m * D - N₀) * ((m + 1) * (((q : ℝ) - 1) * maxBeta q r τ) / p ^ m) +
          ((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r τ * (N₀ / p ^ m)) =
        maxBeta q r τ * ((p : ℝ) ^ m * D - N₀) / p ^ m := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (mul_nonneg hχ (sub_nonneg.2 key)) hp0.le
  · intro i j hj
    fin_cases i
    · refine ⟨hL j hj, ?_⟩
      simp
    · exact ⟨hx1 j hj, hPointIdentity j hj⟩

end Root

end RootSubPowCharPowTheory
end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
