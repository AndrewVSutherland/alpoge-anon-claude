import P.NumberFieldAbc.DenominatorBounds.EffectiveFormExplicitInequalities

noncomputable section
namespace Arithmetic.FixedDegree
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps
  Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.DegreeOneTransfer (specialize XIdentityGetCondition LeadInlCarrier InrInlCarrier)
open Arithmetic.V.EffectiveForm (Bounded NumberFieldQuotOfSizeCondition)
open AbcStatement (ht)
open Fintype (card)

private theorem derivationEqAeval_3 {γ ι F : Type} [Field F] (c : γ → F) (t : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationInProof_2 c t P = aeval (Sum.elim c t) P := by
  simp [derivationInProof_2, aeval_def, algebraMap_int_eq]

private theorem derivationLeAdd_3 {γ ι : Type} [Fintype γ] [Fintype ι] {G : ℕ → ℕ}
    (quot : NumberFieldQuotOfSizeCondition G) {g : ℕ}
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F)
    (t : ι → F)
    (hJImpl : 1 ≤ J) (hc : ∀ a, ht (c a) ≤ J) (hct : ∀ l, ht (t l) ≤ g * J)
    {P D : MvPolynomial (γ ⊕ ι) ℤ}
    (hP : Bounded g P) (hDb : Bounded g D) (hD : derivationInProof_2 c t D ≠ 0) :
    ht (derivationInProof_2 c t P / derivationInProof_2 c t D) ≤ (G g * (g * g + g + 1) : ℕ) * J := by
  have hq : Arithmetic.V.EffectiveForm.QuotOfSize g (Sum.elim c t) (derivationInProof_2 c t P / derivationInProof_2 c t D) := by
    refine ⟨P, D, hP, hDb, ?_, ?_⟩
    · rwa [← derivationEqAeval_3]
    · rw [← derivationEqAeval_3, ← derivationEqAeval_3, mul_div_cancel₀ _ hD]
  have h := quot g F (γ ⊕ ι) (Sum.elim c t) _ hq
  have hJ0Impl : (0 : ℝ) ≤ J := zero_le_one.trans hJImpl
  have hsum : ∑ l, ht (Sum.elim c t l) ≤ (g : ℝ) * J + g * (g * J) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ a, ht (c a) ≤ (g : ℝ) * J := by
      calc ∑ a, ht (c a) ≤ ∑ _a : γ, J := Finset.sum_le_sum fun a _ => hc a
        _ = (card γ : ℝ) * J := by simp
        _ ≤ (g : ℝ) * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) hJ0Impl
    have h2 : ∑ l, ht (t l) ≤ (g : ℝ) * (g * J) := by
      calc ∑ l, ht (t l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hct l
        _ = (card ι : ℝ) * (g * J) := by simp
        _ ≤ (g : ℝ) * (g * J) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hι) (mul_nonneg (Nat.cast_nonneg _) hJ0Impl)
    linarith
  have hG : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (derivationInProof_2 c t P / derivationInProof_2 c t D) ≤ G g * (1 + ∑ l, ht (Sum.elim c t l)) := h
    _ ≤ G g * (((g : ℝ) * g + g + 1) * J) := by
      refine mul_le_mul_of_nonneg_left ?_ hG
      nlinarith
    _ = (G g * (g * g + g + 1) : ℕ) * J := by push_cast; ring
theorem derivationLeAdd {γ ι ζ φ μ κ : Type} [Fintype γ] [Fintype ι] (𝒜 : MvPolynomialLenData γ ι ζ φ μ κ)
    {G : ℕ → ℕ}
    (quot : NumberFieldQuotOfSizeCondition G) {g : ℕ} (hsize : 𝒜.CardNatAbsCondition g) (hγ : card γ ≤ g) (hι : card ι ≤ g) (F : Type)
        [Field F]
    [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F) (hJImpl : 1 ≤ J) (hc : ∀ a, ht (c a) ≤ J)
    (hct : ∀ l, ht (t l) ≤ g * J) (hD : derivationInProof_2 c t 𝒜.D ≠ 0) :
    (∀ j f i, ht (derivationInProof_2 c t (𝒜.z j f i) / derivationInProof_2 c t 𝒜.D) ≤ (G g * (g * g + g + 1) : ℕ) * J) ∧
      ∀ j f, ht (derivationInProof_2 c t (𝒜.β j f) / derivationInProof_2 c t 𝒜.D) ≤ (G g * (g * g + g + 1) : ℕ) * J := by
  obtain ⟨hDb, hz, hβ, -⟩ := hsize
  exact ⟨fun j f i => derivationLeAdd_3 quot hγ hι F J c t hJImpl hc hct (hz j f i) hDb hD,
    fun j f => derivationLeAdd_3 quot hγ hι F J c t hJImpl hc hct (hβ j f) hDb hD⟩

end Arithmetic.FixedDegree
