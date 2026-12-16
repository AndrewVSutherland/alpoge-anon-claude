import P.NumberFieldAbc.FixedDegreeInequality.ErwWittVector
import P.NumberFieldAbc.FixedDegreeInequality.Specialise

noncomputable section
namespace Arithmetic.FixedDegree.MapCoeffCoeffXTheory
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

section CoeffCondition
variable {K S μ : Type} [Field K] [CommRing S] [Algebra K S]

def submoduleInProof_487 (L : ℤ) (n : ℤ) (U : ℕ) : Submodule K S :=
  if L * U ≤ n then ⊤ else ⊥

private theorem mvPolynomialIffCoeff {p m : ℕ} {Ψ : ℤ → ℕ → Submodule K S} {n : ℤ}
    {f : idealMvPowerSeries S fun _ : μ => m + 1} :
    f ∈ mvPolynomialInProof_29 p m Ψ n ↔
      ∀ d, f.coeff d ∈ Ψ n (Finsupp.weight (fun v : elimInr fun _ : μ => m + 1 => p ^ v.1.2) d) :=
  Iff.rfl

theorem mvPolynomialInProof_637 (p m : ℕ) (L : ℤ) :
    SubmoduleMonoMonotoneErwData (mvPolynomialInProof_29 (μ := μ) p m (submoduleInProof_487 (K := K) (S := S) L)) := by
  refine mvPolynomialInProof_188 (fun U a b hab => ?_) ?_ (fun a b U U' => ?_)
  · unfold submoduleInProof_487
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hab) h2
    · exact bot_le
    · exact le_rfl
  · simp [submoduleInProof_487]
  · unfold submoduleInProof_487
    split_ifs with h1 h2 h3 <;> simp_all
    push_cast
    linarith

theorem mvPolynomialMembership_4 {p m : ℕ} {L n : ℤ} (hn : 0 ≤ n) (s : S) :
    (C s : idealMvPowerSeries S fun _ : μ => m + 1) ∈ mvPolynomialInProof_29 p m (submoduleInProof_487 (K := K) L) n := by
  classical
  rw [mvPolynomialIffCoeff]
  intro d
  rw [coeff_C]
  split_ifs with h
  · subst h
    simp [submoduleInProof_487, hn]
  · exact zero_mem _

theorem mvPolynomialMembership_3 {p m : ℕ} {L n : ℤ} (v : elimInr fun _ : μ => m + 1)
    (hn : L * p ^ v.1.2 ≤ n) :
    (X v : idealMvPowerSeries S fun _ : μ => m + 1) ∈ mvPolynomialInProof_29 p m (submoduleInProof_487 (K := K) L) n := by
  classical
  rw [mvPolynomialIffCoeff]
  intro d
  rw [coeff_X']
  split_ifs with h
  · subst h
    simp [submoduleInProof_487, Finsupp.weight_single, hn]
  · exact zero_mem _
end CoeffCondition

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

def arithmeticFixedDegree_21 (A : Finset κ) (L : ℤ) (v : elimInr fun _ : κ => m + 1) : ℤ :=
  if v.1.1 ∈ A then L * p ^ v.1.2 else 0

theorem finsuppWeight_20 (A : Finset κ) (L : ℤ) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    Finsupp.weight (arithmeticFixedDegree_21 (p := p) A L) I = L * ∑ a ∈ A, (mapDomainEqDegree p I a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, mapDomainEqDegree, Nat.cast_sum, Finset.mul_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [arithmeticFixedDegree_21, Nat.cast_mul, Nat.cast_ite, Nat.cast_pow, Nat.cast_zero, mul_ite,
    mul_zero]
  rw [Finset.sum_ite_eq, nsmul_eq_mul]
  split_ifs <;> ring

theorem submoduleCompletionMvPolynomial_3 {R : Type} [CommRing R] {L : ℤ} {A : Finset κ}
    (f : R →+* ArithmeticFixedDegreeCarrier_3 m S ν κ A) (hf : ∀ r, ∃ s : S, f r = C (C s)) (y : WittVector p R) :
    submoduleCompletion p m (mvPolynomialInProof_29 (μ := ν × A) p m (submoduleInProof_487 (K := K) L)) (arithmeticFixedDegree_21 (p := p) A L) 0
      (WittVector.map f y) := by
  classical
  intro j _ I
  rw [WittVector.map_coeff]
  obtain ⟨s, hs⟩ := hf (y.coeff j)
  rw [hs, coeff_C]
  split_ifs with h
  · subst h
    refine mvPolynomialMembership_4 ?_ s
    simp only [map_zero, zero_sub]
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    linarith
  · exact zero_mem _

theorem submoduleCompletionMvPolynomial (hSub : PhaseSurjectiveSurjectivePhaseData) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) {L : ℤ}
    (hL : 0 ≤ L) (l : σ ⊕ ν) :
    submoduleCompletion p m (mvPolynomialInProof_29 (μ := ν × A) p m (submoduleInProof_487 (K := K) L)) (arithmeticFixedDegree_21 (p := p) A L) 0
      (elimWittVector_2 ρ x v A l) := by
  have hΦ := mvPolynomialInProof_637 (K := K) (S := S) (μ := ν × A) p m L
  have hWittVector_8 : ∀ {a b : WittVector p (ArithmeticFixedDegreeCarrier_3 m S ν κ A)},
      submoduleCompletion p m (mvPolynomialInProof_29 (μ := ν × A) p m (submoduleInProof_487 (K := K) L)) (arithmeticFixedDegree_21 (p := p) A L) 0 a →
      submoduleCompletion p m (mvPolynomialInProof_29 (μ := ν × A) p m (submoduleInProof_487 (K := K) L)) (arithmeticFixedDegree_21 (p := p) A L) 0 b →
      submoduleCompletion p m (mvPolynomialInProof_29 (μ := ν × A) p m (submoduleInProof_487 (K := K) L)) (arithmeticFixedDegree_21 (p := p) A L) 0
        (a * b) := fun ha hb => by
    have := submoduleCompletion.mul hSub hΦ ha hb
    rwa [zero_add] at this
  have hK : ∀ b : WittVector p K, submoduleCompletion p m (mvPolynomialInProof_29 (μ := ν × A) p m (submoduleInProof_487 (K := K) L))
      (arithmeticFixedDegree_21 (p := p) A L) 0 (WittVector.map (algebraMap K (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) b) :=
    submoduleCompletionMvPolynomial_3 _ fun r => ⟨algebraMap K S r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hS : ∀ s : WittVector p S, submoduleCompletion p m (mvPolynomialInProof_29 (μ := ν × A) p m (submoduleInProof_487 (K := K) L))
      (arithmeticFixedDegree_21 (p := p) A L) 0 (WittVector.map (algebraMap S (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) s) :=
    submoduleCompletionMvPolynomial_3 _ fun r => ⟨r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hu : ∀ a : κ, submoduleCompletion p m (mvPolynomialInProof_29 (μ := ν × A) p m (submoduleInProof_487 (K := K) L))
      (arithmeticFixedDegree_21 (p := p) A L) 0 (aevalIdentity p (fun _ : κ => m + 1) (idealMvPowerSeries S fun _ : ν × A => m + 1) a) :=
    fun a => submoduleCompletion.aevalIdentity hΦ a fun j hj => by
      have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j * L := by positivity
      simp only [arithmeticFixedDegree_21]
      split_ifs <;> nlinarith
  have hfr : ∀ l, submoduleCompletion p m (mvPolynomialInProof_29 (μ := ν × A) p m (submoduleInProof_487 (K := K) L))
      (arithmeticFixedDegree_21 (p := p) A L) 0 (wittVector_51 (m := m) v A l) := fun l =>
    submoduleCompletion.mprInProof hSub hΦ _ _ fun a _ => hWittVector_8 (hS _) (hu a)
  have logHeightLeFinrank : ∀ z : σ ⊕ ν → WittVector p (ArithmeticFixedDegreeCarrier_3 m S ν κ A),
      (∀ l, submoduleCompletion p m (mvPolynomialInProof_29 (μ := ν × A) p m (submoduleInProof_487 (K := K) L)) (arithmeticFixedDegree_21 (p := p) A L) 0
        (z l)) → ∀ F : MvPolynomial (σ ⊕ ν) (WittVector p K),
      submoduleCompletion p m (mvPolynomialInProof_29 (μ := ν × A) p m (submoduleInProof_487 (K := K) L)) (arithmeticFixedDegree_21 (p := p) A L) 0
        (eval₂ (WittVector.map (algebraMap K (ArithmeticFixedDegreeCarrier_3 m S ν κ A))) z F) :=
    fun z hz F => submoduleCompletion.eval hSub hΦ _ z hK hz F
  have hx : ∀ l, submoduleCompletion p m (mvPolynomialInProof_29 (μ := ν × A) p m (submoduleInProof_487 (K := K) L))
      (arithmeticFixedDegree_21 (p := p) A L) 0 (WittVector.map (algebraMap S (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) (x l)) :=
    fun l => hS _
  cases l with
  | inl s => exact hfr _
  | inr i =>
    have hT : ∀ a : A, submoduleCompletion p m (mvPolynomialInProof_29 (μ := ν × A) p m (submoduleInProof_487 (K := K) L))
        (arithmeticFixedDegree_21 (p := p) A L) (-L)
        (WittVector.map C (wittVector_49 (m := m) ρ x v A (i, a))) := fun a =>
      submoduleCompletion.algebraMapIdentity_31 _ fun j hj => by
        simp only [wittVector_49, WittVector.coeff_mk, dif_pos (show j < m + 1 by omega)]
        refine mvPolynomialMembership_3 _ ?_
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        nlinarith
    have hMem_23 : ∀ a : A, submoduleCompletion p m (mvPolynomialInProof_29 (μ := ν × A) p m (submoduleInProof_487 (K := K) L))
        (arithmeticFixedDegree_21 (p := p) A L) L
        (aevalIdentity p (fun _ : κ => m + 1) (idealMvPowerSeries S fun _ : ν × A => m + 1) a) := fun a =>
      submoduleCompletion.aevalIdentity hΦ (a : κ) fun j hj => by
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        simp only [arithmeticFixedDegree_21, if_pos a.2]
        nlinarith
    show submoduleCompletion _ _ _ _ _ (_ + _ + _)
    refine (submoduleCompletion.add hSub hΦ (submoduleCompletion.add hSub hΦ ?_ ?_).1 ?_).1
    · exact submoduleCompletion.intermediateFieldGt hSub hΦ (submoduleCompletion.intermediateFieldGt hSub hΦ (logHeightLeFinrank _ (fun l => (submoduleCompletion.add hSub hΦ (hx l) (hfr l)).1) _)
        (logHeightLeFinrank _ hx _)) (submoduleCompletion.mprInProof hSub hΦ _ _ fun l _ => hWittVector_8 (logHeightLeFinrank _ hx _) (hfr l))
    · exact submoduleCompletion.mprInProof hSub hΦ _ _ fun a _ =>
        hWittVector_8 (submoduleCompletion.mprInProof hSub hΦ _ _ fun l _ => hWittVector_8 (logHeightLeFinrank _ hx _) (hS _)) (hu a)
    · refine submoduleCompletion.mprInProof hSub hΦ _ _ fun a _ => ?_
      have := submoduleCompletion.mul hSub hΦ (hT a) (hMem_23 a)
      rwa [neg_add_cancel] at this

theorem finsuppLeSum (hSub : PhaseSurjectiveSurjectivePhaseData)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1)
    (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) (d : ProjectiveVarietiesCondition fun _ : ν × A => m + 1)
    (h : ((ev (idealMvPowerSeries S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (elimWittVector_2 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    Finsupp.weight (fun q : elimInr fun _ : ν × A => m + 1 => p ^ q.1.2) d ≤ ∑ a ∈ A, mapDomainEqDegree p I a := by
  set E : ℤ := Finsupp.weight (fun w : elimInr fun _ : σ ⊕ ν => m + 1 =>
      (p : ℤ) ^ w.1.2 * (2 * w.1.2)) I'
    with hE
  have hE0 : 0 ≤ E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hEImpl : Finsupp.weight (fun w : elimInr fun _ : σ ⊕ ν => m + 1 =>
      (p : ℤ) ^ w.1.2 * ((fun _ => (0 : ℤ)) w.1.1 - 2 * w.1.2)) I' = -E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hΦ := mvPolynomialInProof_637 (K := K) (S := S) (μ := ν × A) p m (E + 1)
  have hmem := submoduleCompletion.monomialMemFinsupp hSub hΦ (fun _ => (0 : ℤ)) (elimWittVector_2 ρ x v A)
    (submoduleCompletionMvPolynomial hSub ρ x v A (by linarith)) I' I
  rw [mvPolynomialIffCoeff] at hmem
  have hd := hmem d
  rw [hEImpl, finsuppWeight_20] at hd
  unfold submoduleInProof_487 at hd
  split_ifs at hd with hc
  · have hT : (0 : ℤ) ≤ ∑ a ∈ A, (mapDomainEqDegree p I a : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
    have key : ((Finsupp.weight (fun q : elimInr fun _ : ν × A => m + 1 => p ^ q.1.2) d  : ℕ) : ℤ) ≤
        ∑ a ∈ A, (mapDomainEqDegree p I a : ℤ) := by
      by_contra hlt
      push_neg at hlt
      have h1 : ∑ a ∈ A, (mapDomainEqDegree p I a : ℤ) + 1 ≤
          ((Finsupp.weight (fun q : elimInr fun _ : ν × A => m + 1 => p ^ q.1.2) d : ℕ) : ℤ) := by
        omega
      nlinarith
    exact_mod_cast key
  · exact absurd (by simpa using hd) h
end Frame

end Arithmetic.FixedDegree.MapCoeffCoeffXTheory

end

noncomputable section
namespace Arithmetic.FixedDegree.MapCoeffCoeffXTheory
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

private theorem pderivEqZero {ι R : Type} [CommRing R] (i : ι) (f : MvPolynomial ι R) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  classical
  refine Finset.sup_le fun a ha => ?_
  rw [mem_support_iff, coeff_pderiv] at ha
  have h1 : a + Finsupp.single i 1 ∈ f.support := mem_support_iff.2 (left_ne_zero_of_mul ha)
  refine le_trans ?_ (le_totalDegree h1)
  show a.degree ≤ (a + Finsupp.single i 1).degree
  rw [map_add]; exact Nat.le_add_right _ _

section Span
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K] {S η μ : Type} [CommRing S] [Algebra K S]

def submoduleInProof_268 (w : η → WittVector p S) (c : ℕ) : ℤ → Submodule K (idealMvPowerSeries S fun _ : μ => m + 1) :=
  mvPolynomialInProof_29 p m fun n _ => submoduleInProof_17 p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m)

variable {p m K}

theorem submoduleIffCoeff {w : η → WittVector p S} {c : ℕ} {n : ℤ} {f : idealMvPowerSeries S fun _ : μ => m + 1} :
    f ∈ submoduleInProof_268 p m K w c n ↔ ∀ d, f.coeff d ∈ submoduleInProof_17 p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m) :=
  Iff.rfl

theorem submoduleInProof_443 [CharP K p] (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) (w : η → WittVector p S) (c : ℕ) :
    SubmoduleMonoMonotoneErwData (submoduleInProof_268 p m K (μ := μ) w c) := by
  obtain ⟨hmono, h1, hmul, -⟩ := hSLImpl p K (m + 1) η S w
  refine mvPolynomialInProof_188 (fun U a b hab => hmono ?_) ?_ (fun a b U U' => ?_)
  · have : (a : ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  · simpa using h1
  · rw [Submodule.mul_le]
    intro y hy z hz
    have := hmul _ _ y z hy hz
    convert this using 2
    push_cast
    ring

theorem addMemSubmodule_2 {w : η → WittVector p S} {c : ℕ} {n : ℤ} {s : S}
    (hs : s ∈ submoduleInProof_17 p K (m + 1) w ((c : ℝ) * n / (p : ℝ) ^ m)) :
    (C s : idealMvPowerSeries S fun _ : μ => m + 1) ∈ submoduleInProof_268 p m K w c n := by
  classical
  rw [submoduleIffCoeff]
  intro d
  rw [coeff_C]
  split_ifs
  · exact hs
  · exact zero_mem _

theorem addMemSubmodule_6 [CharP K p] (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) {w : η → WittVector p S} {c : ℕ} {n : ℤ}
    (hn : 0 ≤ n) (v : elimInr fun _ : μ => m + 1) :
        (X v : idealMvPowerSeries S fun _ : μ => m + 1) ∈ submoduleInProof_268 p m K w c n := by
  classical
  obtain ⟨hmono, h1, -⟩ := hSLImpl p K (m + 1) η S w
  rw [submoduleIffCoeff]
  intro d
  rw [coeff_X']
  split_ifs
  · refine hmono ?_ h1
    have : (0 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  · exact zero_mem _
end Span

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ] {η : Type}

theorem submoduleCompletionSubmodule (w : η → WittVector p S) (c : ℕ) (A : Finset κ) {R : Type} [CommRing R]
    (f : R →+* ArithmeticFixedDegreeCarrier_3 m S ν κ A) (g : R → S) (hf : ∀ r, f r = C (C (g r))) {γ : ℤ}
    (y : WittVector p R) (hy : ∀ j ≤ m, g (y.coeff j) ∈
      submoduleInProof_17 p K (m + 1) w ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - γ)) / (p : ℝ) ^ m)) :
    submoduleCompletion p m (submoduleInProof_268 p m K (μ := ν × A) w c) 0 γ (WittVector.map f y) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, hf, coeff_C]
  split_ifs with h
  · subst h
    refine addMemSubmodule_2 ?_
    convert hy j hj using 3
    simp only [map_zero, zero_sub]
    push_cast
    ring
  · exact zero_mem _

theorem coeffMemPow_5 (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (ha : OfEquivEquivCondition p K (m + 1) w c a) {j : ℕ} (hj : j ≤ m) :
    a.coeff j ∈ submoduleInProof_17 p K (m + 1) w
      ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - ((-1 : ℤ) : ℝ))) / (p : ℝ) ^ m) := by
  obtain ⟨hmono, -⟩ := hSLImpl p K (m + 1) η S w
  refine hmono ?_ (ha j (Nat.lt_succ_of_le hj))
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  calc (c : ℝ) * (p : ℝ) ^ (j + 1) * (p : ℝ) ^ m = c * p ^ j * p ^ m * p * 1 := by ring
    _ ≤ c * p ^ j * p ^ m * p * (2 * j + 1) := by gcongr; linarith
    _ = c * (p ^ j * (2 * j - ((-1 : ℤ) : ℝ))) * p ^ (m + 1) := by push_cast; ring

theorem monomialMemPow (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) (hSub : PhaseSurjectiveSurjectivePhaseData) {η : Type}
    (w : η → WittVector p S) {c k : ℕ}
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1)
    (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) (d : ProjectiveVarietiesCondition fun _ : ν × A => m + 1)
    (hk : m + 2 ≤ k) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hx : ∀ l, OfEquivEquivCondition p K (m + 1) w c (x l) ∧ ∀ a, OfEquivEquivCondition p K (m + 1) w c (v l a))
    (hI : Finsupp.weight (fun q : elimInr fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' ≤ k * p ^ m) :
    ((ev (idealMvPowerSeries S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (elimWittVector_2 ρ x v A)
      (monomial I' 1)).coeff I).coeff d ∈ submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 4 : ℕ) := by
  classical
  have hΦ : SubmoduleMonoMonotoneErwData (submoduleInProof_268 p m K (μ := ν × A) w c) := submoduleInProof_443 hSLImpl w c
  obtain ⟨hmono, h1, -⟩ := hSLImpl p K (m + 1) η S w
  have hAddBound_44 : ∀ {γ γ' δ : ℤ} {a b : WittVector p (ArithmeticFixedDegreeCarrier_3 m S ν κ A)}, δ ≤ γ + γ' →
      submoduleCompletion p m (submoduleInProof_268 p m K (μ := ν × A) w c) 0 γ a →
      submoduleCompletion p m (submoduleInProof_268 p m K (μ := ν × A) w c) 0 γ' b →
      submoduleCompletion p m (submoduleInProof_268 p m K (μ := ν × A) w c) 0 δ (a * b) :=
    fun h ha hb => submoduleCompletion.mono hΦ h (submoduleCompletion.mul hSub hΦ ha hb)
  have hK : ∀ b : WittVector p K, submoduleCompletion p m (submoduleInProof_268 p m K (μ := ν × A) w c) 0 0
      (WittVector.map (algebraMap K (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) b) := fun b =>
    submoduleCompletionSubmodule w c A _ (algebraMap K S) (fun r => by simp [MvPolynomial.algebraMap_apply]) b
      fun j _ => by
        refine hmono ?_ (by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ h1)
        simp only [Int.cast_zero, sub_zero]
        positivity
  have hS : ∀ s : WittVector p S, (∀ j ≤ m, s.coeff j ∈ submoduleInProof_17 p K (m + 1) w
      ((c : ℝ) * ((p : ℝ) ^ j * (2 * j - ((-1 : ℤ) : ℝ))) / (p : ℝ) ^ m)) →
      submoduleCompletion p m (submoduleInProof_268 p m K (μ := ν × A) w c) 0 (-1)
        (WittVector.map (algebraMap S (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) s) := fun s hs =>
    submoduleCompletionSubmodule w c A _ id (fun r => by simp [MvPolynomial.algebraMap_apply]) s hs
  have hX : ∀ l, submoduleCompletion p m (submoduleInProof_268 p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) (x l)) := fun l =>
    hS _ fun j hj => coeffMemPow_5 hSLImpl (hx l).1 hj
  have hV : ∀ l a, submoduleCompletion p m (submoduleInProof_268 p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) (v l a)) := fun l a =>
    hS _ fun j hj => coeffMemPow_5 hSLImpl ((hx l).2 a) hj
  have hu : ∀ a : κ, submoduleCompletion p m (submoduleInProof_268 p m K (μ := ν × A) w c) 0 0
      (aevalIdentity p (fun _ : κ => m + 1) (idealMvPowerSeries S fun _ : ν × A => m + 1) a) := fun a =>
    submoduleCompletion.aevalIdentity hΦ a fun j _ => by
      change (p : ℤ) ^ j * ((0 : ℤ) - 2 * j) ≤ 0
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * j := by positivity
      nlinarith
  have hT : ∀ q, submoduleCompletion p m (submoduleInProof_268 p m K (μ := ν × A) w c) 0 0
      (WittVector.map C (wittVector_49 (m := m) ρ x v A q)) := fun q =>
    submoduleCompletion.algebraMapIdentity_31 (κ := κ) (ω := 0) _ fun j hj => by
      rw [wittVector_49, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj)]
      refine addMemSubmodule_6 hSLImpl ?_ _
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * j := by positivity
      nlinarith
  have hfr : ∀ l, submoduleCompletion p m (submoduleInProof_268 p m K (μ := ν × A) w c) 0 (-1) (wittVector_51 (m := m) v A l) :=
    fun l => submoduleCompletion.mprInProof hSub hΦ _ _ fun a _ => hAddBound_44 (by norm_num) (hV l a) (hu a)
  have hE : ∀ z : σ ⊕ ν → WittVector p (ArithmeticFixedDegreeCarrier_3 m S ν κ A),
      (∀ l, submoduleCompletion p m (submoduleInProof_268 p m K (μ := ν × A) w c) 0 (-1) (z l)) →
      ∀ F : MvPolynomial (σ ⊕ ν) (WittVector p K), F.totalDegree ≤ k →
      submoduleCompletion p m (submoduleInProof_268 p m K (μ := ν × A) w c) 0 (-(k : ℤ))
        (eval₂ (WittVector.map (algebraMap K (ArithmeticFixedDegreeCarrier_3 m S ν κ A))) z F) :=
    fun z hz F hF => submoduleCompletion.submoduleCompletionEval_2 hSub hΦ _ z hK hz F hF
  have hsum : ∀ l, submoduleCompletion p m (submoduleInProof_268 p m K (μ := ν × A) w c) 0 (-1)
      (WittVector.map (algebraMap S (ArithmeticFixedDegreeCarrier_3 m S ν κ A)) (x l) + wittVector_51 (m := m) v A l) :=
    fun l => (submoduleCompletion.add hSub hΦ (hX l) (hfr l)).1
  have hptImpl : ∀ l, submoduleCompletion p m (submoduleInProof_268 p m K (μ := ν × A) w c) 0 (-((k : ℤ) + 1))
      (elimWittVector_2 ρ x v A l) := by
    intro l
    cases l with
    | inl s =>
      simp only [elimWittVector_2, Sum.elim_inl]
      exact submoduleCompletion.mono hΦ (by linarith) (hfr (.inl s))
    | inr i =>
      simp only [elimWittVector_2, Sum.elim_inr]
      refine (submoduleCompletion.add hSub hΦ (submoduleCompletion.add hSub hΦ (submoduleCompletion.intermediateFieldGt hSub hΦ (submoduleCompletion.intermediateFieldGt hSub hΦ ?_ ?_) ?_) ?_).1 ?_).1
      · exact submoduleCompletion.mono hΦ (by linarith) (hE _ hsum _ (hρ i))
      · exact submoduleCompletion.mono hΦ (by linarith) (hE _ hX _ (hρ i))
      · exact submoduleCompletion.mprInProof hSub hΦ _ _ fun l _ =>
          hAddBound_44 (by linarith) (hE _ hX _ ((pderivEqZero _ _).trans (hρ i))) (hfr l)
      · exact submoduleCompletion.mprInProof hSub hΦ _ _ fun a _ => hAddBound_44 (δ := -((k : ℤ) + 1)) (by linarith)
          (submoduleCompletion.mprInProof hSub hΦ _ _ fun l _ => hAddBound_44 (δ := -((k : ℤ) + 1)) (by linarith)
            (hE _ hX _ ((pderivEqZero _ _).trans (hρ i))) (hV l a)) (hu a)
      · exact submoduleCompletion.mprInProof hSub hΦ _ _ fun a _ => hAddBound_44 (by linarith) (hT _) (hu a)
  have hmonImpl := submoduleCompletion.monomialMemFinsupp hSub hΦ (fun _ => -((k : ℤ) + 1)) (elimWittVector_2 ρ x v A) hptImpl I' I
  rw [submoduleIffCoeff] at hmonImpl
  refine hmono ?_ (hmonImpl d)
  beta_reduce
  have h0 : Finsupp.weight (0 : (elimInr fun _ : κ => m + 1) → ℤ) I = 0 := by
    simp [Finsupp.weight_apply]
  have hN : -Finsupp.weight (fun v : elimInr fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I' ≤
      ((k : ℤ) + 1 + 2 * m) *
        ((Finsupp.weight (fun q : elimInr fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' : ℕ) : ℤ) := by
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, smul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have hq : (q.1.2 : ℤ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ q.2
    have hIP : (0 : ℤ) ≤ (I' q : ℤ) * (p : ℤ) ^ q.1.2 := by positivity
    nlinarith [mul_nonneg hIP (sub_nonneg.mpr hq)]
  have hW : ((Finsupp.weight (fun q : elimInr fun _ : σ ⊕ ν => m + 1 => p ^ q.1.2) I' : ℕ) : ℤ) ≤
      k * p ^ m := by exact_mod_cast hI
  have aevalEqEvalEval : c * (k + 1 + 2 * m) * k ≤ (c + k + 2) ^ 4 := by
    have e1 : c * (k + 1 + 2 * m) * k ≤ (c + k + 2) * (3 * (c + k + 2)) * (c + k + 2) := by
      gcongr <;> omega
    have h3 : 3 ≤ c + k + 2 := by omega
    calc c * (k + 1 + 2 * m) * k ≤ (c + k + 2) * (3 * (c + k + 2)) * (c + k + 2) := e1
      _ = 3 * ((c + k + 2) * (c + k + 2) * (c + k + 2)) := by ring
      _ ≤ (c + k + 2) * ((c + k + 2) * (c + k + 2) * (c + k + 2)) := Nat.mul_le_mul_right _ h3
      _ = (c + k + 2) ^ 4 := by ring
  have hZImpl : (c : ℤ) * (Finsupp.weight (0 : (elimInr fun _ : κ => m + 1) → ℤ) I -
      Finsupp.weight (fun v : elimInr fun _ : σ ⊕ ν => m + 1 =>
        (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I') ≤
      (((c + k + 2) ^ 4 : ℕ) : ℤ) * (p : ℤ) ^ m := by
    rw [h0, zero_sub]
    have hc : (0 : ℤ) ≤ c := by positivity
    have hk0Impl : (0 : ℤ) ≤ (k : ℤ) + 1 + 2 * m := by positivity
    have hPowEqBy_120 : (c : ℤ) * (k + 1 + 2 * m) * k ≤ (((c + k + 2) ^ 4 : ℕ) : ℤ) := by
      exact_mod_cast aevalEqEvalEval
    have hpmImpl : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
    calc (c : ℤ) * -Finsupp.weight (fun v : elimInr fun _ : σ ⊕ ν => m + 1 =>
          (p : ℤ) ^ v.1.2 * (-((k : ℤ) + 1) - 2 * v.1.2)) I'
        ≤ c * (((k : ℤ) + 1 + 2 * m) * (k * p ^ m)) :=
          mul_le_mul_of_nonneg_left (hN.trans (mul_le_mul_of_nonneg_left hW hk0Impl)) hc
      _ = (c * (k + 1 + 2 * m) * k) * p ^ m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hPowEqBy_120 hpmImpl
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  rw [div_le_iff₀ hp]
  have := (Int.cast_le (R := ℝ)).mpr hZImpl
  push_cast at this ⊢
  linarith

end Frame

end Arithmetic.FixedDegree.MapCoeffCoeffXTheory

end
