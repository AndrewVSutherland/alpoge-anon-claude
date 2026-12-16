import P.NumberFieldHouses.FixedDegreeWittVectors.Chart

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

namespace PrimeConditionCondition_7

private lemma mulBoundInProof_174 {K S : Type} [Field K] [CommRing S] [Algebra K S] {M N M' N' : Submodule K S}
    (h₁ : M ≤ M') (h₂ : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

private lemma submoduleBound_43 (hS : UniformlyEncardCondition.PrimeCharPCondition_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (a b : ℝ) :
    submoduleInProof_17 p K n w a * submoduleInProof_17 p K n w b ≤ submoduleInProof_17 p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hS p K n η S w).2.2.1 a b _ _ hy hz

private lemma submoduleBound_53 (hS : UniformlyEncardCondition.PrimeCharPCondition_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (A : Submodule K S) {a b c : ℝ}
    (h : a + b ≤ c) : A * submoduleInProof_17 p K n w a * submoduleInProof_17 p K n w b ≤ A * submoduleInProof_17 p K n w c := by
  rw [mul_assoc]
  exact mulBoundInProof_174 le_rfl ((submoduleBound_43 hS p K n w a b).trans ((hS p K n η S w).1 h))

private lemma submoduleBound_68 (hS : UniformlyEncardCondition.PrimeCharPCondition_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (n : ℕ) {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (A R : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : A * submoduleInProof_17 p K n w a ⊔ R ≤ (A ⊔ R) * submoduleInProof_17 p K n w a := by
  refine sup_le (mulBoundInProof_174 le_sup_left le_rfl) fun x hx => ?_
  have h := Submodule.mul_mem_mul (le_sup_right (a := A) hx) ((hS p K n η S w).1 ha (hS p K n η S w).2.1)
  rwa [mul_one] at h

private lemma gcongrInProof (hS : UniformlyEncardCondition.PrimeCharPCondition_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : OfEquivEquivCondition p K n w c a) (hc : c ≤ c') : OfEquivEquivCondition p K n w c' a := fun j hj =>
  (hS p K n η S w).1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
    (by positivity)) (h j hj)

private lemma powBoundInProof_740 {a b : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) : a ^ 10 + b ^ 5 + 2 * b ^ 10 ≤ a ^ 11 := by
  have h₁ : b ^ 5 ≤ a ^ 10 := (Nat.pow_le_pow_left hb 5).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h₂ : b ^ 10 ≤ a ^ 10 := Nat.pow_le_pow_left hb 10
  have h₃ : 4 * a ^ 10 ≤ a * a ^ 10 := Nat.mul_le_mul_right _ ha
  rw [pow_succ]
  linarith

private lemma powBoundInProof_945 {a b x y z : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) (hx : x ≤ a) (hy : y ≤ a) (hz : z ≤ a) :
    b ^ 5 + x * (y * z) ≤ a ^ 11 := by
  have h₀ : x * (y * z) ≤ a * (a * a) := Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)
  have h₁ : a * (a * a) ≤ a ^ 10 := by
    rw [← pow_two, ← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have h₂ := powBoundInProof_740 ha hb
  calc b ^ 5 + x * (y * z) ≤ b ^ 5 + a ^ 10 := Nat.add_le_add_left (h₀.trans h₁) _
    _ ≤ a ^ 10 + b ^ 5 + 2 * b ^ 10 := by rw [Nat.add_comm (b ^ 5)]; exact Nat.le_add_right _ _
    _ ≤ a ^ 11 := h₂

end PrimeConditionCondition_7

open PrimeConditionCondition_7 in
theorem hcomapEqSubmodule : PrimeConditionCondition_7 := by
  intro hS hU hW hTop hCS hcomapEq p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔄 j f hc hΓ hk finrankLog_3
    hj₁ isAbovePlace_4
  set R := submoduleInProof_161 p m k ρ z
  set J := submoduleInProof_17 p K (m + 1) w
  have hg : 1 ≤ g := by have := hc.degree_lt; have := hc.size; omega
  have hT : 1 ≤ T := by have := hc.degree_lt; omega
  have ha4 : 4 ≤ 2 * g + k + 2 := by omega
  have hba : g + k + 2 ≤ 2 * g + k + 2 := by omega
  have hmono := (hS p K (m + 1) η S w).1
  have hPj : ∀ I' : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1, index p m Γ I' < (θ' + 1) * p ^ m →
      ∑ i : Fin (s + r) with j.val ≤ i.val, mapDomainEqDegree p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      (filterInProof_3 p m z.x (P.matrixInProof_75 z j) Q).coeff I' ∈
        (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ) := by
    intro I' hI' hn
    rcases Nat.lt_or_ge (j : ℕ) s with hjs | hjs
    · have h := hcomapEq p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔄 j hc hΓ hk hj₁ hjs
        (isAbovePlace_4 (j + 1) (by omega) (by omega)) I' hI' hn
      exact mulBoundInProof_174 le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) h
    · have hLeAntisymmIdentity : (j : ℕ) = s := le_antisymm (Nat.lt_succ_iff.1 j.isLt) hjs
      simp only [hLeAntisymmIdentity, Nat.add_sub_cancel_left] at hn
      have h := hTop p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w _ I' hc hΓ hk finrankLog_3 hI' hn
      have hcs : P.matrixInProof_75 z (j : ℕ) = P.matrixInProof_75 z s := by rw [hLeAntisymmIdentity]
      rw [hcs]
      have h' := mulBoundInProof_174 (submoduleBound_68 hS p K (m + 1) w 𝔄 R (by positivity)) le_rfl h
      refine submoduleBound_53 hS p K (m + 1) w _ ?_ h'
      push_cast
      linarith
  intro c hc'
  obtain ⟨I, hI, hK, rfl⟩ := hc'
  by_cases hcol : ∃ i, T * p ^ m ≤ mapDomainEqDegree p I i
  ·
    obtain ⟨i, hi⟩ := hcol
    have hQ : Q ∈ submoduleDep p _ K 1 (((s + r) * (D + 1) : ℕ) : ℝ) := hW p m K (Fin s ⊕ Fin r) Q _ fun b hb => by
      calc ∑ l, mapDomainEqDegree p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
            Finset.sum_le_sum fun l _ => hc.primeCharP_3.2.1 b hb l
        _ = (s + r) * (D + 1) * p ^ m := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, mul_assoc]
    have hframe : ∀ l a, OfEquivEquivCondition p K (m + 1) w (g : ℝ) (P.fieldIdentity z j l a) := by
      intro l a
      unfold ShapeKindData.fieldIdentity
      split_ifs
      · exact (hc.elements.1 l).2 _
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 1
        rw [Int.cast_one] at h
        exact gcongrInProof hS h (by positivity)
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 0
        rw [Int.cast_zero] at h
        exact gcongrInProof hS h (by positivity)
    have hcols : ∀ l a, OfEquivEquivCondition p K (m + 1) w ((g + g : ℕ) : ℝ) (P.matrixInProof_75 z j l a) := fun l a =>
      (hS p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ (hc.elements.1 l).1 (hframe l a)
    have hspecInProof : 2 * Fintype.card (Fin s ⊕ Fin r) * ((s + r) * (D + 1)) < B := by
      have := hc.normLePow
      simp only [Fintype.card_sum, Fintype.card_fin]
      calc 2 * (s + r) * ((s + r) * (D + 1)) = 2 * (s + r) ^ 2 * (D + 1) := by ring
        _ < B := this
    have h := hU p m Γ θ' B (T - 1) ((s + r) * (D + 1)) (g + g) K S (Fin s ⊕ Fin r) (Fin (s + r)) η Q z.x
      (P.matrixInProof_75 z j) w _ I i (by omega) (by have := hc.size; have := hc.hGLtP; omega) hspecInProof hQ hc.aevalPderiv
      hcols finrankLog_3 hI (by rwa [Nat.sub_add_cancel hT])
    refine Submodule.mem_sup_right ?_
    have h' := mulBoundInProof_174 (mulBoundInProof_174 (le_sup_left : 𝔄 ≤ 𝔄 ⊔ R) le_rfl) le_rfl h
    refine submoduleBound_53 hS p K (m + 1) w _ ?_ h'
    have hsize := hc.size
    have hbalanced := hc.degree_lt
    exact_mod_cast powBoundInProof_945 ha4 hba (by omega) (by omega) (by omega)
  · simp only [not_exists, not_le] at hcol
    rcases hK with ⟨i, hi⟩ | hK | hK
    · exact absurd hi (not_le.2 (hcol i))
    ·
      have hb := powBoundInProof_740 ha4 hba
      refine Submodule.mem_sup_right (mulBoundInProof_174 le_rfl (hmono ?_) (hPj I hI hK))
      exact_mod_cast (Nat.le_add_right _ _).trans hb
    ·
      set 𝔅 := (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ)
      have hSubmoduleEqBy_5 : SubmoduleCondition p m Γ θ' z.x Q 𝔅 := fun I' hI' =>
        mulBoundInProof_174 le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) (finrankLog_3 I' hI')
      have h := hCS p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f I hc hΓ hk hSubmoduleEqBy_5 hPj hI
        (fun i => (hcol i).le) hK
      have hE := (hS p K (m + 1) _ S (P.evalIdentity_2 z (some j) f)).1
      have hb := powBoundInProof_740 ha4 hba
      refine sup_le_sup (mulBoundInProof_174 le_rfl (hE ?_)) (submoduleBound_53 hS p K (m + 1) w _ ?_) h
      · exact_mod_cast (Nat.le_add_left _ _).trans hb
      · exact_mod_cast hb

end Arithmetic.FixedDegree
