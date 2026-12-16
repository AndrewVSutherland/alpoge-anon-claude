module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LiftCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.LangErrCondition
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

variable {τ K F : Type} [Field K] [Field F] (z : PointImpl K F)

private theorem valuationEqExp_3 {c : K} (h : c ∈ z.A) : z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem oneIdentity_89 : z.val 1 = 1 := by rw [valuationEqExp_3 z (one_mem _)]; exact map_one z.φ

private theorem valueEqZero_201 : z.val 0 = 0 := by rw [valuationEqExp_3 z (zero_mem _)]; exact map_zero z.φ

theorem cMembership {e g : ℕ} {y : τ → K} (hz : AlgOfSizeCondition e y z) (hg : g ≤ e) {c : K} (hc : AlgOfSize g y c) :
    c ∈ z.A := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hvImpl⟩ := hc
  exact hz c ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hvImpl⟩

theorem addNePadicValRat {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [valuationEqExp_3 z ha, valuationEqExp_3 z hc, valuationEqExp_3 z (add_mem ha hc), ← map_add]; rfl

theorem algebraMapInProof_2 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [valuationEqExp_3 z ha, valuationEqExp_3 z hc, valuationEqExp_3 z (mul_mem ha hc), ← map_mul]; rfl

theorem valuationEqUnder {a : K} (ha : a ∈ z.A) (m : ℕ) : z.val (a ^ m) = z.val a ^ m := by
  rw [valuationEqExp_3 z ha, valuationEqExp_3 z (pow_mem ha m), ← map_pow]; rfl

theorem eqOrNeInvZeroEq {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← algebraMapInProof_2 z ha ha', mul_inv_cancel₀ h0, oneIdentity_89]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

theorem mvPolynomialIdentity_3 {σ : Type} {ξ : σ → K} (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (z.val ∘ ξ) p := by
  let subsetAdjoinMemRangeSelf_2 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval subsetAdjoinMemRangeSelf_2 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval subsetAdjoinMemRangeSelf_2 p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval subsetAdjoinMemRangeSelf_2 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ subsetAdjoinMemRangeSelf_2) = z.val ∘ ξ := funext fun i => (valuationEqExp_3 z (hξ i)).symm
  rw [valuationEqExp_3 z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

theorem specialisesInProof_7 {σ : Type} {ξ : σ → K} (hξ : ∀ i, ξ i ∈ z.A) : Specialises ξ (z.val ∘ ξ) := by
  intro f hf
  rw [← mvPolynomialIdentity_3 z hξ f, hf, valueEqZero_201]

end Arithmetic.CompleteVarieties.LangErrCondition
