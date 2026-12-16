import P.FixedDegreeWittMethod.WittVectorFiltrations.ErwWittVector
import P.FixedDegreeWittMethod.WittVectorFiltrations.Specialise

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
  set E : ℤ := Finsupp.weight (fun w : elimInr fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 * (2 * w.1.2)) I'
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
