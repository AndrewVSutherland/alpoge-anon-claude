import P.AbcPolynomialMethod.AllDegreesAbcConstants.RelativeLogHeight

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField
open Arithmetic.modularFormCard (varLocalHeight)
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof mvPolynomialSupport mvPolynomialSupport_3 zilberPinkHeightsIdentity traceEqMul mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPolynomial)

def NumberFieldMaxCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  (x ≠ 0 → 1 ≤ house (x : F)) ∧ (∀ w : InfinitePlace F, w (x : F) ≤ house (x : F)) ∧
  (∃ w : InfinitePlace F, house (x : F) = w (x : F)) ∧
  0 ≤ normFinrank x ∧ normFinrank x ≤ varLocalHeight x ∧ normFinrank (x * y) ≤ normFinrank x + normFinrank y

def MvPolynomialCondition_3 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l, (mvPolynomialSupport n k : ℝ) * τ l ≤ zilberPinkHeightsIdentity n k τ l ∧ zilberPinkHeightsIdentity n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ l : ArithmeticCarrier ι Unit s, 0 ≤ mvPolynomialInProof_70 (s := s) n k τ u l ∧ mvPolynomialInProof_70 (s := s) n k τ u l ≤ 1 / 4) ∧
  ∀ j : Fin s, mvPolynomialInProof_70 (s := s) n k τ u (inrInProof j () 1) = zilberPinkHeightsIdentity n k τ (u j) * subgroupInProof_14 n k

def NumberFieldCondition_30 : Prop := NumberFieldMaxCondition → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normFinrank (z (u j)) / J)) →
    M ≠ 0 → normFinrank M ≤ k * J →
  (∀ j < s, g j ≤ traceEqMul k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ arithmeticAllDegreesForm_3 s z u M ∧ normFinrank (z (u j)) ≤ mvPolynomialSupport_2 k * J / 4 ∧
    0 ≤ inrAevalIff_2 k γ j ∧ inrAevalIff_2 k γ j + 1 / (traceEqMul k : ℝ) ≤ g j * (normFinrank (z (u j)) / (mvPolynomialSupport_2 k * J)) ∧ γ j ≤
        (k : ℝ) ^ 2 / 4) ∧
  arithmeticAllDegreesForm_3 s z u M ≠ 0 ∧ normFinrank (arithmeticAllDegreesForm_3 s z u M) ≤ traceEqMul k * (mvPolynomialSupport_2 k * J)

def NumberFieldPrimeCondition_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ mvPolynomialSupport_3 k * J → (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l : ι, inlInr_20 (s := s) n k q J τ z u (Sum.inl l) * Real.log q ≤
      mvPolynomialInProof_70 (s := s) n k τ u (Sum.inl l) * (mvPolynomialSupport_2 k * J) ∧
    Q' * (varLocalHeight (inlInr_19 (s := s) n k q J z u c (Sum.inl l)) - inlInr_20 (s := s) n k q J τ z u
        (Sum.inl l) * Real.log q) ≤
      mvPolynomialSupport_2 k * J) ∧
  inlInr_20 (s := s) n k q J τ z u aevalIff_5 * Real.log q ≤ mvPolynomialInProof_70 (s := s) n k τ u aevalIff_5 * (mvPolynomialSupport_2 k * J) ∧
    Q' * (varLocalHeight (inlInr_19 (s := s) n k q J z u c aevalIff_5) - inlInr_20 (s := s) n k q J τ z u aevalIff_5 * Real.log q) ≤
        mvPolynomialSupport_2 k * J

def NumberFieldPrimeCondition_14 : Prop := NumberFieldMaxCondition → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ mvPolynomialSupport_3 k * J → Q' * Real.log q ≤ mvPolynomialSupport_2 k * J →
        (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 0 ∨ a = 1 →
    inlInr_20 (s := s) n k q J τ z u (inrInProof j () a) * Real.log q ≤
        mvPolynomialInProof_70 (s := s) n k τ u (inrInProof j () a) * (mvPolynomialSupport_2 k * J) ∧
    Q' * (varLocalHeight (inlInr_19 (s := s) n k q J z u c (inrInProof j () a)) - inlInr_20 (s := s) n k q J τ z u
        (inrInProof j () a) * Real.log q) ≤
      mvPolynomialSupport_2 k * J

def NumberFieldPrimeCondition_10 : Prop := NumberFieldMaxCondition → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ mvPolynomialSupport_3 k * J → Q' * Real.log q ≤ mvPolynomialSupport_2 k * J → Q' * Real.log (3 + finrankExp_2 F) ≤
        mvPolynomialSupport_2 k * J →
    (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    (∀ j : Fin s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (logMvPolynomial n k q J + eeInProof q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          finrankExp_2 F * w (z (u j) : F)) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 2 ∨ a = 3 →
    inlInr_20 (s := s) n k q J τ z u (inrInProof j () a) * Real.log q ≤
        mvPolynomialInProof_70 (s := s) n k τ u (inrInProof j () a) * (mvPolynomialSupport_2 k * J) ∧
    Q' * (varLocalHeight (inlInr_19 (s := s) n k q J z u c (inrInProof j () a)) - inlInr_20 (s := s) n k q J τ z u
        (inrInProof j () a) * Real.log q) ≤
      mvPolynomialSupport_2 k * J

def NumberFieldMvPolynomialCondition_73 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (AevalIdentitySubmoduleSystem Q' : ℕ) (J : ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ), 0 < J →
      Q' + 1 ≤ AevalIdentitySubmoduleSystem →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, TotalDegreeCoeffCondition k AevalIdentitySubmoduleSystem J (ρ i)) →
  ∀ i : ArithmeticCarrier_3 κ Unit s, TotalDegreeCoeffCondition (traceEqMul k) Q' (mvPolynomialSupport_2 k * J) (relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ) ρ u i)

def NumberFieldMvPolynomialCondition_50 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ)
  (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
  (c : ℕ → 𝓞 F), q.Prime →
    (∀ i, eval z (ρ i) = 0) →
  (∀ i : ArithmeticCarrier_3 κ Unit s,
    aeval (fun l => (inlInr_19 n k q J z u c l : F) / (q : F) ^ inlInr_20 n k q J τ z u l)
        (relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, inlInr_19 n k q J z u c (arithmeticAllDegreesForm_6 (ι := ι) s j) = z (u j)

def MvPolynomialCondition_24 : Prop := ∀ (ι : Type) (s : ℕ) (R R' : Type) [CommRing R] [CommRing R'] (σ : R →+* R')
    (w : ι → ℕ) (E : ℕ)
  (U : MvPolynomial ι R), MvPolynomial.map σ (mvPolynomialInProof_76 (s := s) w E U) =
      mvPolynomialInProof_76 (s := s) w E (MvPolynomial.map σ U)

def NumberFieldMvPolynomialCondition_70 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ supportSup_2 n k τ ρ i) ∧
    supportSup_2 n k τ ρ i ≤ (n + 1) * k ^ 3

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField
open Arithmetic.modularFormCard (varLocalHeight)
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof mvPolynomialSupport mvPolynomialSupport_3 zilberPinkHeightsIdentity traceEqMul mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPolynomial)

private theorem logNonneg_5 {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (hJImpl : 0 < J)
    (h : varLocalHeight x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ varLocalHeight x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 hJImpl
  linarith

theorem logNonneg_27 (hH : NumberFieldMaxCondition) (hW : MvPolynomialCondition_3) (hP : NumberFieldCondition_30) : CardMvPolynomialCondition_3 := by
  intro F _ _ ι _ n s k _ hn hnk hs J z u g τ γ M hJImpl hz hu hM hMJ
  have inlInProof_57 : ∀ l, 0 ≤ τ l := fun l => logNonneg_5 hJImpl (hz l).1
  exact ⟨inlInProof_57, (hW ι n s k τ u hn hnk fun l => ⟨inlInProof_57 l, (hz l).2⟩).2.1,
    hP hH F ι n s k hn hnk hs J z u g τ γ M hJImpl hz hu hM hMJ⟩

theorem arithmeticAllDegreesForm_28 (hS : NumberFieldMvPolynomialCondition_73) (hV : NumberFieldMvPolynomialCondition_50) : NumberFieldCardCondition_6 := by
  intro F _ _ ι κ _ _ n s k _ _ hn hnk _ AevalIdentitySubmoduleSystem Q' J z ρ u τ q c hJImpl hQ hτ hρ hq
  obtain ⟨hvan, hplImpl⟩ := hV F ι κ n s k J z ρ u τ q c hq fun i => (hρ i).2
  exact ⟨fun i => ⟨hS F ι κ n s k hn hnk AevalIdentitySubmoduleSystem Q' J ρ u τ hJImpl hQ hτ (fun i => (hρ i).1) i, hvan i⟩, hplImpl⟩

theorem supportSupFinCases (hM : MvPolynomialCondition_24) (hW : NumberFieldMvPolynomialCondition_70) : NumberFieldMvPolynomialCondition_33 := by
  intro F _ _ ι κ _ _ n s k τ ρ u R _ σ hτ hρ
  refine ⟨?_, hW F ι κ n k τ ρ R σ hτ hρ⟩
  rintro (i | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hM ι s (𝓞 F) R σ (zilberPinkHeightsIdentity n k τ) (supportSup_2 n k τ ρ i) (ρ i)
  · fin_cases a <;> simp [relativeLogHeightImpl]

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open NumberField

namespace OneLeHouseOfIsIntegralNormNormLeTheory

theorem valueNonneg_15 (a : ℤ) : 0 ≤ intLogHeight a := Real.log_nonneg (le_max_left _ _)

theorem arithmeticBound (a b : ℤ) : intLogHeight (a * b) ≤ intLogHeight a + intLogHeight b := by
  unfold intLogHeight
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  refine max_le (one_le_mul_of_one_le_of_one_le ha hb) ?_
  rw [Int.cast_mul, abs_mul]
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem normHouse {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have h := norm_norm_le_norm_mul_house_pow (x : F) σ
  have hcast : ((Algebra.norm ℤ x : ℤ) : ℝ) = ((Algebra.norm ℚ (x : F) : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]; push_cast; rfl
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  rw [hcast, ← Real.norm_eq_abs]
  calc ‖((Algebra.norm ℚ (x : F) : ℚ) : ℝ)‖ = ‖Algebra.norm ℚ (x : F)‖ := Rat.norm_cast_real _
    _ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) := h
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) := by
        exact mul_le_mul_of_nonneg_right (norm_embedding_le_house (x : F) σ)
          (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

end OneLeHouseOfIsIntegralNormNormLeTheory

open OneLeHouseOfIsIntegralNormNormLeTheory in
theorem finrankFinrankPos : NumberFieldMaxCondition := by
  intro F _ _ x y
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine ⟨fun hx => one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe x)
      (RingOfIntegers.coe_ne_zero_iff.mpr hx), fun w => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← w.norm_embedding_eq]
    exact norm_embedding_le_house _ _
  · obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun φ : F →+* ℂ => ‖φ (x : F)‖₊)
    refine ⟨InfinitePlace.mk φ, ?_⟩
    rw [InfinitePlace.apply, house_eq_sup', hφ, coe_nnnorm]
  · exact div_nonneg (valueNonneg_15 _) hd.le
  · unfold normFinrank Arithmetic.modularFormCard.varLocalHeight intLogHeight
    rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    refine max_le (one_le_pow₀ (le_max_left _ _)) ((normHouse x).trans ?_)
    exact pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _
  · unfold normFinrank
    rw [map_mul, ← add_div]
    exact div_le_div_of_nonneg_right (arithmeticBound _ _) hd.le

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (inrInProof mvPolynomialSupport mvPolynomialSupport_3 zilberPinkHeightsIdentity mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup supportSup)

namespace SupportXCeilLeTheory

theorem powIdentity_111 (n k : ℕ) : (mvPolynomialSupport n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [mvPolynomialSupport]

theorem powLePowRightLeTransLe {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    zilberPinkHeightsIdentity n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold zilberPinkHeightsIdentity
  rw [Nat.ceil_le, powIdentity_111]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem valuePos_74 (k : ℕ) (hk : 1 ≤ k) : 0 < mvPolynomialSupport_3 k ∧ mvPolynomialSupport_3 k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h6Impl : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold mvPolynomialSupport_3
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem valuePos_87 (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (mvPolynomialSupport n k : ℝ) ∧ 1 / (mvPolynomialSupport n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h8Impl : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [powIdentity_111]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) h8Impl⟩

theorem castMulCastOfNatLe (k : ℕ) (hk : 1 ≤ k) : (4 : ℝ) ≤ mvPolynomialSupport_2 k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [mvPolynomialSupport_2, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem valueNonneg_253 (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ a / mvPolynomialSupport_2 k ∧ a / mvPolynomialSupport_2 k ≤ 1 / 4 := by
  have h4 := castMulCastOfNatLe k hk
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem subgroupNonneg_2 (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ subgroupInProof_14 n k ∧ subgroupInProof_14 n k ≤ 1 / 4 := by
  have := valuePos_74 k hk
  have := valuePos_87 n k hk
  exact valueNonneg_253 k hk (by linarith) (by linarith)

theorem subgroupLeMul (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupInProof_14 n k ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have extInProof_14 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupInProof_14 n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold subgroupInProof_14 mvPolynomialSupport_3 mvPolynomialSupport_2
    rw [powIdentity_111]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e]
  have := valueNonneg_253 k hk (a := 1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) (by positivity)
      (by linarith)
  simpa [mvPolynomialSupport_2] using this.2

theorem subgroupNonneg {ι : Type} (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) (τ : ι → ℝ) (l : ι)
    (h : τ l ≤ 1 / 4) : 0 ≤ (zilberPinkHeightsIdentity n k τ l : ℝ) * subgroupInProof_14 n k ∧ (zilberPinkHeightsIdentity n k τ l : ℝ) * subgroupInProof_14 n k ≤
        1 / 4 := by
  have ht := subgroupNonneg_2 n k hk
  have hκ : (zilberPinkHeightsIdentity n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast powLePowRightLeTransLe n k τ l h
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩
  calc (zilberPinkHeightsIdentity n k τ l : ℝ) * subgroupInProof_14 n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupInProof_14 n k :=
        mul_le_mul_of_nonneg_right hκ ht.1
    _ ≤ 1 / 4 := subgroupLeMul n k hk hnk

theorem supportSupIdentity {ι : Type} (w : ι → ℕ) (i : ι) : supportSup w (X i : MvPolynomial ι ℤ) = w i := by
  simp [supportSup, support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

end SupportXCeilLeTheory

open SupportXCeilLeTheory in
theorem subgroupNonnegValuePos : MvPolynomialCondition_3 := by
  intro ι n s k τ u hn hnk hτ
  have hk : 1 ≤ k := by omega
  have ht := subgroupNonneg_2 n k hk
  have he := valuePos_74 k hk
  have hr := valuePos_87 n k hk
  refine ⟨fun l => ⟨Nat.le_ceil _, powLePowRightLeTransLe n k τ l (hτ l).2⟩, ?_, fun j => ?_⟩
  · intro l
    rcases l with l | (_ | ⟨⟨j, f⟩, a⟩)
    · exact subgroupNonneg n k hk hnk τ l (hτ l).2
    · exact ht
    · fin_cases a <;> simp only [mvPolynomialInProof_70, inlSubgroup, mvPolynomialInProof_138, supportSupIdentity] <;> simp
      · exact inv_le_one_of_one_le₀ (by linarith [castMulCastOfNatLe k hk])
      · simpa [one_div] using subgroupNonneg n k hk hnk τ (u j) (hτ (u j)).2
      · simpa [one_div] using valueNonneg_253 k hk (a := 1 / 4 + mvPolynomialSupport_3 k) (by linarith) (by linarith)
      · simpa [one_div] using valueNonneg_253 k hk (a := 1 / (mvPolynomialSupport n k : ℝ) + 2 * mvPolynomialSupport_3 k) (by linarith)
            (by linarith)
  · simp [mvPolynomialInProof_70, inlSubgroup, inrInProof, mvPolynomialInProof_138, supportSupIdentity]

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open NumberField
open Arithmetic.modularFormCard (varLocalHeight)
open Arithmetic.E.ConstantHAbcStatementCondition (traceEqMul mvPolynomialSupport_2 inrAevalIff_2)

namespace ProdUnivEqProdRangeProdRangeSuccTheory

variable {F : Type} [Field F] [NumberField F]

theorem normFinrankEqZero (hH : NumberFieldMaxCondition) : normFinrank (0 : 𝓞 F) = 0 := by
  obtain ⟨-, -, -, h0, h1, -⟩ := hH F 0 0
  have : varLocalHeight (0 : 𝓞 F) = 0 := by simp [Arithmetic.modularFormCard.varLocalHeight, NumberField.house]
  linarith

theorem normFinrankBound_3 (hH : NumberFieldMaxCondition) (M : 𝓞 F) (f : ℕ → 𝓞 F) (t : ℕ) :
    normFinrank (M * ∏ i ∈ Finset.range t, f i) ≤ normFinrank M + ∑ i ∈ Finset.range t, normFinrank (f i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    have := (hH F (M * ∏ i ∈ Finset.range t, f i) (f t)).2.2.2.2.2
    linarith

end ProdUnivEqProdRangeProdRangeSuccTheory

open ProdUnivEqProdRangeProdRangeSuccTheory in
theorem ltOfLtOfLeOneDivPos : NumberFieldCondition_30 := by
  intro hH F _ _ ι n s k hn hnk hsk J z u g τ γ M hJImpl hz hg hM hMJ
  have hk0Impl : 0 < k := lt_of_lt_of_le hn hnk
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk0Impl
  have hkInProof : (0 : ℝ) < k := by linarith
  have hKNeIdeal : (k : ℝ) ≠ 0 := ne_of_gt hkInProof
  have hinv : (0 : ℝ) < 1 / k := one_div_pos.mpr hkInProof
  have hL : ∀ j, 0 ≤ normFinrank (z (u j)) ∧ normFinrank (z (u j)) ≤ J / 4 := by
    intro j
    obtain ⟨-, -, -, h0, h1, -⟩ := hH F (z (u j)) 1
    obtain ⟨h2, h3⟩ := hz (u j)
    exact ⟨h0, by nlinarith⟩
  have hNeInProof : ∀ j < s, z (u j) ≠ 0 := by
    intro j hj h0
    obtain ⟨-, hγ, hγ'⟩ := hg j hj
    rw [h0, normFinrankEqZero hH, zero_div, mul_zero] at hγ'
    linarith
  have hB : arithmeticAllDegreesForm_3 s z u M ≠ 0 := by
    unfold arithmeticAllDegreesForm_3
    refine mul_ne_zero hM ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact hNeInProof j j.isLt
  have hscImpl : ((mvPolynomialSupport_2 k : ℕ) : ℝ) = 4 * k := by simp [mvPolynomialSupport_2]
  have hkH : ((traceEqMul k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [traceEqMul]
  refine ⟨fun j hj => ?_, hB, ?_⟩
  · obtain ⟨hgjImpl, hValueNonneg_24, hγ'⟩ := hg j hj
    have hMulIdentity_113 : (0 : ℝ) < 4 * k := by linarith
    have e1 : inrAevalIff_2 k γ j = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) := by simp [inrAevalIff_2, hscImpl]
    refine ⟨?_, hNeInProof j hj, ?_, ?_, ?_, ?_, ?_⟩
    · show g j ≤ 1000 * k ^ 8
      exact le_trans hgjImpl (le_trans (Nat.le_self_pow (by norm_num) k)
          (Nat.le_mul_of_pos_left _ (by norm_num)))
    · unfold arithmeticAllDegreesForm_3
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun i : Fin s => z (u i))
          (Finset.mem_univ ⟨j, hj⟩)) M
    · rw [hscImpl]
      nlinarith [(hL j).2]
    · rw [e1]
      have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := one_div_pos.mpr (by linarith)
      exact div_nonneg (by linarith) hMulIdentity_113.le
    · have e2 : (g j : ℝ) * (normFinrank (z (u j)) / ((mvPolynomialSupport_2 k : ℕ) * J)) =
          (g j * (normFinrank (z (u j)) / J)) / (4 * k) := by
        rw [hscImpl]; field_simp
      rw [e1, e2, hkH]
      have hmid : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (8 * (k : ℝ) ^ 2) =
          (γ j + 1 / k) / (4 * k) := by
        field_simp; ring
      have hk2Impl : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk (by norm_num)
      have finsuppSingle_53 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (8 * (k : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hdivImpl : (γ j + 1 / k) / (4 * k) ≤ (g j * (normFinrank (z (u j)) / J)) / (4 * k) := by gcongr
      linarith
    · have fieldRangeInProof_3 : normFinrank (z (u j)) / J ≤ 1 / 4 := by
        rw [div_le_iff₀ hJImpl]; linarith [(hL j).2]
      have hNormFinrankEqDivNonneg : 0 ≤ normFinrank (z (u j)) / J := div_nonneg (hL j).1 hJImpl.le
      have hgk : (g j : ℝ) ≤ k := by exact_mod_cast hgjImpl
      have := mul_le_mul hgk fieldRangeInProof_3 hNormFinrankEqDivNonneg (by linarith)
      nlinarith
  · have hAlgebraMapIdentity_8 : normFinrank (arithmeticAllDegreesForm_3 s z u M) ≤ (k : ℝ) * J + k * (J / 4) := by
      unfold arithmeticAllDegreesForm_3
      rw [Fin.prod_univ_eq_prod_range (fun j => z (u j)) s]
      refine (normFinrankBound_3 hH M _ s).trans ?_
      have hsum : ∑ i ∈ Finset.range s, normFinrank (z (u i)) ≤ ∑ _i ∈ Finset.range s, J / 4 :=
        Finset.sum_le_sum fun i _ => (hL i).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hs : (s : ℝ) ≤ k := by exact_mod_cast hsk
      have := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ J / 4)
      linarith
    rw [hkH, hscImpl]
    have hKBound_2 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk
    have := mul_le_mul_of_nonneg_right hKBound_2 (by positivity : (0 : ℝ) ≤ k * J)
    nlinarith

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open MvPolynomial

theorem tagInProof : MvPolynomialCondition_24 := by
  intro ι s R R' _ _ σ w E U
  unfold mvPolynomialInProof_76
  rw [map_sum]
  simp only [map_monomial, coeff_map]
  symm
  refine Finset.sum_subset (MvPolynomial.support_map_subset σ U) ?_
  intro a _ hna
  rw [mem_support_iff, coeff_map, not_not] at hna
  rw [hna, monomial_zero]

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end
