import P.NumberFieldAbc.FixedDegreeInequality.Chart
import P.NumberFieldAbc.FixedDegreeInequality.Matrix2
import P.NumberFieldAbc.FixedDegreeInequality.MulLeMax

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition PrimeCharPCondition_2)
open Arithmetic.FixedDegree.TeichmullerCoeffPosOneCoeffZeroTheory

namespace WittVectorCondition_7

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

theorem mulMemSubmodule_4 (hL : PrimeCharPCondition_2) (w : η → WittVector p S) (𝔅 : Submodule K S) {a b : ℝ}
    {y y' : S}
    (hy : y ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w a) (hy' : y' ∈ submoduleInProof_17 p K (m + 1) w b) :
    y * y' ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w (a + b) := by
  have h := Submodule.mul_mem_mul hy hy'
  rw [mul_assoc] at h
  refine (Submodule.mul_le.2 fun c hc d hd => Submodule.mul_mem_mul hc ?_) h
  exact (Submodule.mul_le.2 fun c hc d hd => mulMemAdd hL w hc hd) hd

theorem depMemFinsupp (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {α β : Type} {c : ℕ}
    (a : Matrix α β (WittVector p S)) (ha : ∀ i k, OfEquivEquivCondition p K (m + 1) w c (a i k))
    (b : ProjectiveVarietiesCondition fun _ : α × β => m + 1) :
    ev K (fun _ : α × β => m + 1) (fun q => a q.1 q.2) (monomial b 1) ∈ submoduleInProof_17 p K (m + 1) w
      ((c : ℝ) * (Finsupp.weight (fun v : elimInr (fun _ : α × β => m + 1) => p ^ v.1.2) b : ℕ) /
          p ^ m) := by
  obtain ⟨hmono, h1, hmul, -, -, -, -, -⟩ := hL p K (m + 1) η S w
  have hprodImpl := PrimeCharPCondition_5.prodMemSupport (submoduleInProof_17 p K (m + 1) w) h1 hmul
    (fun v : elimInr (fun _ : α × β => m + 1) => (a v.1.1.1 v.1.1.2).coeff v.1.2)
    (fun v => (c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1)) (fun v => ha _ _ _ v.2) b
  have logHeightLeFinrank : ev K (fun _ : α × β => m + 1) (fun q => a q.1 q.2) (monomial b 1) =
      b.prod fun v e => (a v.1.1.1 v.1.1.2).coeff v.1.2 ^ e := by
    simp [ev, aeval_monomial]
  rw [logHeightLeFinrank]
  refine hmono (le_of_eq ?_) hprodImpl
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

omit [Fact p.Prime] in
theorem expBoundEqIci {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (b : ProjectiveVarietiesCondition fun _ : κ × μ => m + 1) (I : ProjectiveVarietiesCondition fun _ : μ => m + 1)
    (hcol : ∀ k, ∑ i, mapDomainEqDegree p b (i, k) = mapDomainEqDegree p I k) :
    Finsupp.weight (fun v : elimInr (fun _ : κ × μ => m + 1) => p ^ v.1.2) b =
      Finsupp.weight (fun v : elimInr (fun _ : μ => m + 1) => p ^ v.1.2) I := by
  rw [← PrimeCharPCondition_5.sumEqFinsupp, ← PrimeCharPCondition_5.sumEqFinsupp, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => hcol k

theorem monomialMemSubmodule {Γ θ : ℕ} (hL : PrimeCharPCondition_2) (hΓ : 2 * m + 2 ≤ Γ)
    (w : η → WittVector p S)
    {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] {c : ℕ}
    (a : Matrix κ μ (WittVector p S)) (ha : ∀ i k, OfEquivEquivCondition p K (m + 1) w c (a i k))
    (b : ProjectiveVarietiesCondition fun _ : κ × μ => m + 1)
    (I : ProjectiveVarietiesCondition fun _ : μ => m + 1) (hcol : ∀ k, ∑ i, mapDomainEqDegree p b (i, k) = mapDomainEqDegree p I k)
    (hI : index p m Γ I < θ * p ^ m) :
    ev K (fun _ : κ × μ => m + 1) (fun q => a q.1 q.2) (monomial b 1) ∈ submoduleInProof_17 p K (m + 1) w
        ((c * θ : ℕ) : ℝ) := by
  refine monotoneInProof_3 hL w ?_ (depMemFinsupp hL w a ha b)
  have hW := PrimeCharPCondition_5.finsuppLeIndex_2 (p := p) (m := m) (Γ := Γ) (by omega) I
  rw [expBoundEqIci b I hcol]
  have hle : (Finsupp.weight (fun v : elimInr (fun _ : μ => m + 1) => p ^ v.1.2) I : ℝ) ≤
      θ * p ^ m := by
    exact_mod_cast (by omega : Finsupp.weight (fun v : elimInr (fun _ : μ => m + 1) => p ^ v.1.2) I ≤
                         θ * p ^ m)
  have hpos : (0 : ℝ) < p ^ m := by have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
                                    positivity
  rw [div_le_iff₀ hpos]
  have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
  push_cast
  linarith

theorem filterMemSubmodule (hL : PrimeCharPCondition_2) (lin : PrimeCharPCondition_19) {Γ θ c : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    {ι μ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] (Q : MatrixCoeffCarrier K (m + 1) ι) (x : Pt p ι S)
    (ν : Matrix ι μ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
    (hν : ∀ l i, OfEquivEquivCondition p K (m + 1) w c (ν l i)) (hlowImpl : SubmoduleCondition p m Γ θ x Q 𝔅)
    (I : ProjectiveVarietiesCondition fun _ : μ => m + 1)
    (hI : index p m Γ I < θ * p ^ m) :
    (filterInProof_3 p m x ν Q).coeff I ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w ((c * θ : ℕ) : ℝ) := by
  obtain ⟨M, hM, hM'⟩ := lin p m Γ K ι μ (by omega)
  rw [(hM' S ν I).2 x Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  obtain ⟨-, hcol, hidx⟩ := hM I' I b hb
  rw [show monomial b ((M I' I).coeff b) = (M I' I).coeff b • monomial b (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (hlowImpl I' (by omega))
    (monomialMemSubmodule hL hΓ w ν hν b I hcol hI))

theorem mulEqAdd_40 {A : Type} [CommRing A] [Algebra K A] {E₁ E₂ submoduleInProof_701 : Submodule K A}
    {U V U' V' X Y β C N : A}
    (hU : U * U' = 1) (hV : V * V' = 1) (hXY : X * Y = β * U * V)
    (hC : U * C ∈ Submodule.span K {X} * E₁ ⊔ submoduleInProof_701) (hN : V * N ∈ Submodule.span K {Y} * E₂) :
    ∃ e₁ ∈ E₁, ∃ e₂ ∈ E₂, ∃ b ∈ submoduleInProof_701, C * N = β * (e₁ * e₂) + b * (U' * N) := by
  obtain ⟨y, hy, b, hb, hyb⟩ := Submodule.mem_sup.1 hC
  obtain ⟨e₁, he₁, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  obtain ⟨e₂, he₂, he⟩ := Submodule.mem_span_singleton_mul.1 hN
  refine ⟨e₁, he₁, e₂, he₂, b, hb, ?_⟩
  linear_combination (-U' * N) * hyb - C * N * hU - U' * X * e₁ * N * hV - U' * X * e₁ * V' * he +
    U' * V' * e₁ * e₂ * hXY + β * e₁ * e₂ * V * V' * hU + β * e₁ * e₂ * hV

theorem natAbsBound_2 {ι : Type} [Fintype ι] (κ : DepTauCardDepData ι) {D W : ℕ} (h : κ.ShiftCondition W) :
    κ.valuationEqOne_2 D W ≤ D + 1 + W + 3 * (Fintype.card ι * W) := by
  have hs : ∑ l, (κ.e l).natAbs ≤ Fintype.card ι * W := by
    calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : ι, W := Finset.sum_le_sum fun l _ => h.1 l
      _ = Fintype.card ι * W := by simp
  have hk : ∀ i : Fin 3, ![0, D + 2 * ∑ l, (κ.e l).natAbs + 1, W + ∑ l, (κ.e l).natAbs] i ≤
      D + 1 + W + 3 * ∑ l, (κ.e l).natAbs := by
    intro i
    fin_cases i <;> simp <;> omega
  unfold DepTauCardDepData.valuationEqOne_2
  exact (hk κ.kind).trans (by omega)

theorem mulLePow_63 {a : ℕ} (h1 : 1 ≤ a) : 3 * (a * a) ≤ 4 * a ^ 3 := by
  have : a * a * 1 ≤ a * a * a := Nat.mul_le_mul_left _ h1
  calc 3 * (a * a) = 3 * (a * a * 1) := by ring
    _ ≤ 3 * (a * a * a) := Nat.mul_le_mul_left _ this
    _ ≤ 4 * a ^ 3 := by ring_nf; omega

theorem addLePow_47 {a : ℕ} (h2 : 2 ≤ a) : 4 * a ^ 3 ≤ a ^ 5 ∧ a ^ 5 ≤ a ^ 10 := by
  refine ⟨?_, Nat.pow_le_pow_right (by omega) (by norm_num)⟩
  have : 4 ≤ a ^ 2 := by nlinarith
  calc 4 * a ^ 3 ≤ a ^ 2 * a ^ 3 := Nat.mul_le_mul_right _ this
    _ = a ^ 5 := by ring

end WittVectorCondition_7

open WittVectorCondition_7 in
theorem linAevalIdentity : WittVectorCondition_7 := by
  intro hL lin aevalIdentity triImpl hWD hIntegrableGtMul hCD p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f
      I hC hΓ hk finrankLog_3 hB
    hI adicAbvInProof hIMembership
  obtain ⟨-, -, -, hShape, hσ, -⟩ := hC.addLtCard
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨hxE, -, hE⟩ := hC.elements
  obtain ⟨-, elimSym_2⟩ := hC.completionIdentityGt
  obtain ⟨-, -, hFEqMvPolynomial⟩ := elimSym_2 f
  obtain ⟨-, hzeroImpl, hfr, hβ⟩ := hFEqMvPolynomial j
  obtain ⟨⟨-, u', huu', hu'⟩, ⟨hvImpl, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have hsize := hC.size
  have hbalanced := hC.degree_lt
  have hT : 1 ≤ T := by omega
  have submoduleInProof_683 : θ' ≤ k := by omega
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  have hinv : Ring.inverse (z.u (P.shape f).real) = u' := by
    calc Ring.inverse (z.u (P.shape f).real) =
          Ring.inverse (z.u (P.shape f).real) * (z.u (P.shape f).real * u') := by
          rw [huu', mul_one]
      _ = u' := by rw [← mul_assoc, mul_comm (Ring.inverse _), hu, one_mul]
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, OfEquivEquivCondition p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have hspanImpl : ∀ i k, OfEquivEquivCondition p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact gcongrInProof hL w (by exact_mod_cast Nat.add_le_add_left
                                       (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (lenInProof hL w (hb (i, k)) (wittVectorSucc hL w hv' (P.σ j k)))
  have hShapeEqMulPow : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by
    rw [← mul_pow, hvv', one_pow]
  have hcol : P.matrixInProof_75 z j = P.chartImpl z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [ShapeKindData.matrixInProof_75, ShapeKindData.chartImpl, Matrix.mul_apply, ha]
    calc z.x l * P.fieldIdentity z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.fieldIdentity z j l k) := by
          linear_combination (-(z.x l * P.fieldIdentity z j l k *
              (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.fieldIdentity z j l k * hShapeEqMulPow (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have hy : ∀ q, OfEquivEquivCondition p K (m + 1) w g (z.y j f q) := fun q => hE (some j) f (Sum.inl (Sum.inr q))
  have hch : ∀ l i, OfEquivEquivCondition p K (m + 1) w (g + (g + g) : ℕ) (P.chartImpl z j f l i) := fun l i => by
    unfold ShapeKindData.chartImpl
    rw [hinv]
    refine lenInProof hL w (hxE l).1 (arithmeticFixedDegree hL w ?_ ?_)
    · exact gcongrInProof hL w (by exact_mod_cast Nat.le_add_right g g) (hy _)
    · have h := lenInProof hL w (lenInProof hL w (wittVector_40 (K := K) hL w 0 ((P.shape f).e l))
          (hy (none, i))) hu'
      simpa using h
  obtain ⟨M, hM, hM'⟩ := lin p m Γ K (Fin (s + r)) (Fin (s + r)) (by omega)
  rw [hcol, (hM' S a I).1 _ z.x (P.chartImpl z j f) Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hbMImpl => ?_
  obtain ⟨mulLeAdd, hPolyEqBy, hidx⟩ := hM I' I b hbMImpl
  rw [show monomial b ((M I' I).coeff b) = (M I' I).coeff b • monomial b (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  have hI' : index p m Γ I' < (θ' + 1) * p ^ m := by omega
  have hN := monomialMemSubmodule hL hΓ w a hspanImpl b I hPolyEqBy hI
  have hDLeN : (g + g * g) * (θ' + 1) ≤ (g + k + 2) ^ 3 := by
    calc (g + g * g) * (θ' + 1) ≤ ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
          Nat.mul_le_mul (by nlinarith) (by omega)
      _ = (g + k + 2) ^ 3 := by ring
  have hK := addLePow_47 (a := g + k + 2) (by omega)
  have hright : ∀ d : ℕ, d ≤ (g + k + 2) ^ 5 →
      (filterInProof_3 p m z.x (P.chartImpl z j f) Q).coeff I' ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w (d : ℝ) →
      (filterInProof_3 p m z.x (P.chartImpl z j f) Q).coeff I' * ev K _ (fun q => a q.1 q.2) (monomial b 1) ∈
        Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
          submoduleInProof_17 p K (m + 1) (P.evalIdentity_2 z (some j) f) (2 * (g + k + 2) ^ 10 : ℕ) ⊔
        𝔅 * submoduleInProof_17 p K (m + 1) w (2 * (g + k + 2) ^ 10 : ℕ) := by
    intro d hd carrierInProof_16
    refine Submodule.mem_sup_right ?_
    have h := mulMemSubmodule_4 hL w 𝔅 carrierInProof_16 hN
    refine (Submodule.mul_le.2 fun c hc d' hd' =>
        Submodule.mul_mem_mul hc (monotoneInProof_3 hL w ?_ hd')) h
    exact_mod_cast (by omega : d + (g + g * g) * (θ' + 1) ≤ 2 * (g + k + 2) ^ 10)
  have hsr : s + r ≤ g + k + 2 := by omega
  have hToNatIdentity : g ≤ g + k + 2 := by omega
  by_cases hlo : index p m Γ I' < θ' * p ^ m
  · refine hright _ ?_ (filterMemSubmodule hL lin hΓ Q z.x (P.chartImpl z j f) w 𝔅 hch finrankLog_3 I' hlo)
    calc (g + (g + g)) * θ' ≤ (3 * (g + k + 2)) * (g + k + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * ((g + k + 2) * (g + k + 2)) := by ring
      _ ≤ 4 * (g + k + 2) ^ 3 := mulLePow_63 (by omega)
      _ ≤ (g + k + 2) ^ 5 := hK.1
  by_cases hUc : ∃ i, T * p ^ m ≤ mapDomainEqDegree p I' i
  · obtain ⟨i, hi⟩ := hUc
    have hQ : Q ∈ submoduleDep p _ K 1 (((s + r) * (D + 1) : ℕ) : ℝ) :=
        hWD p m K (Fin s ⊕ Fin r) Q _ fun b hb => by
      calc ∑ l, mapDomainEqDegree p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
            Finset.sum_le_sum fun l _ => hC.primeCharP_3.2.1 b hb l
        _ = (s + r) * (D + 1) * p ^ m := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, mul_assoc]
    have hspecInProof : 2 * Fintype.card (Fin s ⊕ Fin r) * ((s + r) * (D + 1)) < B := by
      have := hC.normLePow
      simp only [Fintype.card_sum, Fintype.card_fin]
      calc 2 * (s + r) * ((s + r) * (D + 1)) = 2 * (s + r) ^ 2 * (D + 1) := by ring
        _ < B := this
    have h := aevalIdentity p m Γ θ' B (T - 1) ((s + r) * (D + 1)) (g + (g + g)) K S (Fin s ⊕ Fin r)
        (Fin (s + r)) η Q z.x
      (P.chartImpl z j f) w 𝔅 I' i (by omega)
          (by have := hC.hGLtP; omega) hspecInProof hQ hC.aevalPderiv hch finrankLog_3 hI'
      (by rwa [Nat.sub_add_cancel hT])
    refine hright _ ?_ h
    calc (g + (g + g)) * ((s + r) * (D + 1)) ≤ (3 * (g + k + 2)) * ((g + k + 2) * (g + k + 2)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul hsr (by omega))
      _ = 3 * (g + k + 2) ^ 3 := by ring
      _ ≤ 4 * (g + k + 2) ^ 3 := by omega
      _ ≤ (g + k + 2) ^ 5 := hK.1
  by_cases hDrestrict : ∑ i : Fin (s + r) with j.val ≤ i.val,
      mapDomainEqDegree p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m
  · exact hright _ le_rfl (hCD p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f hC hΓ hk finrankLog_3
        hB I' hI' hDrestrict)
  simp only [not_exists, not_le] at hUc
  have hv0Impl : (z.v (P.shape f).real).coeff 0 ≠ 0 :=
      (isUnitCoeff ⟨hvImpl, v', hvv', hv'⟩).ne_zero
  have hw2Impl : 2 * Finsupp.weight (fun q : elimInr (fun _ : Fin (s + r) × Fin (s + r) => m + 1) =>
      q.1.2 * p ^ q.1.2) b <
      p ^ m := by
    have : (θ' + 1) * p ^ m = θ' * p ^ m + p ^ m := by ring
    omega
  have htriImpl := triImpl p m (s + r) j T (P.y j) (P.G j) (Finset.univ.sup (P.σ j)) K S
      (fun q => a q.1 q.2) (z.b j f)
    (z.v (P.shape f).real) (P.σ j) b hv0Impl
        (fun q => by rw [ha]; linear_combination z.b j f q * hShapeEqMulPow (P.σ j q.2))
    (fun q hq => hzeroImpl q hq) (fun k => Finset.le_sup (Finset.mem_univ k)) hw2Impl
        (fun i => by rw [mulLeAdd i]; exact (hUc i).le)
    (fun k => by rw [hPolyEqBy k]; exact adicAbvInProof k) (by simp only [mulLeAdd]; exact not_lt.1 hDrestrict)
        (by simp only [hPolyEqBy]; exact hIMembership)
  have hcc := hIntegrableGtMul p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f I' hC hΓ hk finrankLog_3 hI'
  have hXY : (∏ l, (z.x l).coeff 0) ^ (D * p ^ m) *
      (∏ i : Fin (s + r) with (j : ℕ) ≤ i.val,
          (z.b j f (i, i)).coeff 0) ^ ((T - 2 * P.y j - 1) * p ^ m) =
      (z.β (some j) f).coeff 0 ^ p ^ m *
          (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).valuationEqOne_2 D W * p ^ m) *
        (z.v (P.shape f).real).coeff 0 ^ (P.G j * p ^ m) := by
    have h0 := congrArg (fun x => WittVector.constantCoeff x ^ p ^ m) hβ
    simp only [map_mul, map_pow, map_prod, WittVector.constantCoeff_apply] at h0
    rw [pow_mul, pow_mul, pow_mul, pow_mul, ← mul_pow, ← h0, mul_pow, mul_pow]
  have extInProof : (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).valuationEqOne_2 D W * p ^ m) *
      u'.coeff 0 ^ ((P.shape f).valuationEqOne_2 D W * p ^ m) = 1 := by
    rw [← mul_pow, coeffEqOne_5 huu', one_pow]
  have hV1 : (z.v (P.shape f).real).coeff 0 ^ (P.G j * p ^ m) * v'.coeff
      0 ^ (P.G j * p ^ m) = 1 := by
    rw [← mul_pow, coeffEqOne_5 hvv', one_pow]
  obtain ⟨e₁, he₁, e₂, he₂, b₁, hb₁, heq⟩ := mulEqAdd_40 extInProof hV1 hXY hcc htriImpl
  rw [heq]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
    have hNormLeX : ∀ o : Option (Fin (s + r) × Fin (s + r)),
        OfEquivEquivCondition p K (m + 1) (P.evalIdentity_2 z (some j) f) ((1 : ℕ) : ℝ)
            (o.elim (z.v (P.shape f).real) (z.b j f)) := by
      intro o
      rcases o with _ | q
      · simpa [ShapeKindData.evalIdentity_2] using arithmeticFixedDegree_9 (K := K) (n := m + 1) hL (P.evalIdentity_2 z (some j) f)
            (Sum.inr none)
      · simpa [ShapeKindData.evalIdentity_2] using arithmeticFixedDegree_9 (K := K) (n := m + 1) hL (P.evalIdentity_2 z (some j) f)
            (Sum.inr (some q))
    have hTMemRange_3 := submoduleBound_24 hL (P.evalIdentity_2 z (some j) f) _ hNormLeX _ he₂
    refine monotoneInProof_3 hL _ ?_ (mulMemAdd hL _ he₁ hTMemRange_3)
    have hFInProof := (hσ j).1
    have hsTImpl : (s + r) * T ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul hsr (by omega)
    have hsq := Nat.le_mul_self (g + k + 2)
    have h3 := mulLePow_63 (a := g + k + 2) (by omega)
    have hPowEqLeSelfPow_5 : (k + 2) ^ 10 ≤ (g + k + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
    exact_mod_cast (by omega : (k + 2) ^ 10 + 1 * (P.G j + (s + r) * T) ≤ 2 * (g + k + 2) ^ 10)
  · have hu0 : u'.coeff 0 ∈ submoduleInProof_17 p K (m + 1) w (g * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
        hu' 0 (by omega)
    have hU'' := powMemMul hL w hu0 ((P.shape f).valuationEqOne_2 D W * p ^ m)
    have h := mulMemSubmodule_4 hL w 𝔅 hb₁ (mulMemAdd hL w hU'' hN)
    refine (Submodule.mul_le.2 fun c hc d' hd' =>
        Submodule.mul_mem_mul hc (monotoneInProof_3 hL w ?_ hd')) h
    have valuationWithZero_4 := natAbsBound_2 (P.shape f) (D := D) (hShape f)
    simp only [Fintype.card_sum, Fintype.card_fin] at valuationWithZero_4
    have hpg : (P.shape f).valuationEqOne_2 D W * g ≤ 4 * (g + k + 2) ^ 3 := by
      have : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
      have hsq := Nat.le_mul_self (g + k + 2)
      have hgg : g * g ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul hToNatIdentity hToNatIdentity
      have h1 : (P.shape f).valuationEqOne_2 D W ≤ 4 * ((g + k + 2) * (g + k + 2)) := by omega
      calc (P.shape f).valuationEqOne_2 D W * g ≤ 4 * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
            Nat.mul_le_mul h1 hToNatIdentity
        _ = 4 * (g + k + 2) ^ 3 := by ring
    have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have e1 : (((P.shape f).valuationEqOne_2 D W * p ^ m : ℕ) : ℝ) * (g * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) =
        (((P.shape f).valuationEqOne_2 D W * g : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [e1]
    have dualCondition_5 : (g + k + 2) ^ 3 ≤ (g + k + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hPowEqBy_146 : 2 * (g + k + 2) ^ 5 ≤ (g + k + 2) ^ 10 := by
      have h2 : 2 ≤ (g + k + 2) ^ 5 := le_trans (by norm_num)
          (Nat.pow_le_pow_left (by omega : 2 ≤ g + k + 2) 5)
      calc 2 * (g + k + 2) ^ 5 ≤ (g + k + 2) ^ 5 * (g + k + 2) ^ 5 := Nat.mul_le_mul_right _ h2
        _ = (g + k + 2) ^ 10 := by ring
    exact_mod_cast (by omega :
      (g + k + 2) ^ 10 + ((P.shape f).valuationEqOne_2 D W * g + (g + g * g) * (θ' + 1)) ≤ 2 * (g + k + 2) ^ 10)

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem gcongrInProof (h : Arithmetic.V.UniformlyEncardCondition.PrimeCharPCondition_2) {c c' : ℝ} (hc : c ≤ c')
    {a : WittVector p S}
    (ha : OfEquivEquivCondition p K n w c a) : OfEquivEquivCondition p K n w c' a := by
  intro j hj
  exact (h p K n η S w).1 (by gcongr) (ha j hj)

private theorem wittVector_40 (h : Arithmetic.V.UniformlyEncardCondition.PrimeCharPCondition_2) (c : ℕ) (k : ℤ) :
    OfEquivEquivCondition p K n w (c : ℝ) (k : WittVector p S) :=
  gcongrInProof h (Nat.cast_nonneg c) ((h p K n η S w).2.2.2.2.1 k)

private theorem sumMembership_4 (h : Arithmetic.V.UniformlyEncardCondition.PrimeCharPCondition_2) {ι : Type} (u : Finset ι)
    (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, OfEquivEquivCondition p K n w (c : ℝ) (f i)) : OfEquivEquivCondition p K n w (c : ℝ) (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using wittVector_40 (K := K) (w := w) h c 0
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h p K n η S w).2.2.2.2.2.1 c _ _ (hf i (by simp))
        (ih fun k hk => hf k (by simp [hk]))).1

private theorem cardMembership_2 (h : Arithmetic.V.UniformlyEncardCondition.PrimeCharPCondition_2) {ι : Type} (u : Finset ι)
    (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, OfEquivEquivCondition p K n w (c : ℝ) (f i)) :
    OfEquivEquivCondition p K n w ((u.card * c : ℕ) : ℝ) (∏ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using wittVector_40 (K := K) (w := w) h 0 1
  | insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, show (u.card + 1) * c =
        c + u.card * c by ring]
    exact (h p K n η S w).2.2.2.2.2.2.1 c (u.card * c) _ _ (hf i (by simp))
        (ih fun k hk => hf k (by simp [hk]))

private theorem cardDet (h : Arithmetic.V.UniformlyEncardCondition.PrimeCharPCondition_2) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, OfEquivEquivCondition p K n w (c : ℝ) (A a b)) :
    OfEquivEquivCondition p K n w ((Fintype.card ι * c : ℕ) : ℝ) A.det := by
  rw [Matrix.det_apply]
  refine sumMembership_4 h _ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have := (h p K n η S w).2.2.2.2.2.2.1 0 (Finset.univ.card * c) _ _
    (wittVector_40 h 0 (Equiv.Perm.sign σ : ℤ))
    (cardMembership_2 h Finset.univ (fun i => A (σ i) i) c fun i _ => hA _ _)
  rw [Finset.card_univ, zero_add] at this
  exact this

private theorem cardAdjugate (h : Arithmetic.V.UniformlyEncardCondition.PrimeCharPCondition_2) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, OfEquivEquivCondition p K n w (c : ℝ) (A a b))
    (i l : ι) :
    OfEquivEquivCondition p K n w ((Fintype.card ι * c : ℕ) : ℝ) (A.adjugate i l) := by
  rw [Matrix.adjugate_apply]
  refine cardDet h _ c fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using wittVector_40 (K := K) (w := w) h c 1
    · simpa using wittVector_40 (K := K) (w := w) h c 0
  · exact hA a b
end

theorem unitsElements : WittVectorCondition_9 := by
  intro h p _ m D W T θ B e t g K S η _ _ _ _ s r φ P ρ Q z w j hc
  obtain ⟨hx, -, hdetImpl⟩ := hc.units
  obtain ⟨hOneIdentity_13, -, -⟩ := hc.elements
  set F : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S) :=
    (P.fieldIdentity z j).submatrix finSumFinEquiv.symm id with hF
  obtain ⟨-, δ, hδ, hTotalDegreeLeS⟩ := (hdetImpl j).1
  choose x' hx' hxInProof_2 using fun l => (hx l).2
  have hC : P.matrixInProof_75 z j = Matrix.diagonal z.x * F.submatrix finSumFinEquiv id := by
    ext l k
    simp [ShapeKindData.matrixInProof_75, F, Matrix.diagonal_mul]
  have hxx : Matrix.diagonal (fun l => x' l * z.x l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [mul_comm, hx' l]
  have hxx' : Matrix.diagonal (fun l => z.x l * x' l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [hx' l]
  have hSubIdentity_3 : ∀ a b, OfEquivEquivCondition p K (m + 1) w (g : ℝ) (F a b) := by
    intro a b
    simp only [F, Matrix.submatrix_apply, id, ShapeKindData.fieldIdentity]
    split_ifs
    · exact (hOneIdentity_13 _).2 _
    · simpa using wittVector_40 (K := K) (w := w) (n := m + 1) h g 1
    · simpa using wittVector_40 (K := K) (w := w) (n := m + 1) h g 0
  have hsr : s + r ≤ g := by have := hc.size; omega
  refine ⟨(δ • F.adjugate).submatrix id finSumFinEquiv * Matrix.diagonal x', ?_, ?_, ?_⟩
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal x'),
        Matrix.diagonal_mul_diagonal, hxx,
      Matrix.one_mul, Matrix.submatrix_mul_equiv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
          mul_comm, hδ,
      one_smul, Matrix.submatrix_id_id]
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (F.submatrix _ _),
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_smul,
      Matrix.mul_adjugate, smul_smul, mul_comm, hδ, one_smul, Matrix.submatrix_one_equiv,
          Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, hxx']
  · intro i l
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul]
    have hadj := cardAdjugate (n := m + 1) h F g hSubIdentity_3 i (finSumFinEquiv l)
    rw [Fintype.card_fin] at hadj
    have := (h p K (m + 1) η S w).2.2.2.2.2.2.1 _ g _ _
      ((h p K (m + 1) η S w).2.2.2.2.2.2.1 g _ _ _ hTotalDegreeLeS hadj) (hxInProof_2 l)
    refine gcongrInProof h ?_ this
    have : (s + r) * g ≤ g * g := Nat.mul_le_mul_right g hsr
    exact_mod_cast (by nlinarith : g + (s + r) * g + g ≤ (g + 2) ^ 3)

end Arithmetic.FixedDegree

end
