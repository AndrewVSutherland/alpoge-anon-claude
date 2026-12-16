import P.NumberFieldAbc.DenominatorBounds.EffectiveFormLiftCondition
import P.NumberFieldAbc.DenominatorBounds.IterateIterateSuccApply
import P.NumberFieldAbc.DenominatorBounds.MvPolynomial
import P.NumberFieldAbc.DenominatorBounds.WittVector

section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof
  Arithmetic.V.DegreeOneTransfer
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)

namespace LiftCondition_15

theorem submoduleDepBound {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ}
    (h : k ≤ k') :
    submoduleDep p (fun _ : ν => n) K 1 (k : ℝ) ≤ submoduleDep p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  depIffSupport.2 fun b hb => (depIffSupport.1 hQ b hb).trans (Nat.cast_le.2 h)

theorem unfoldSubmoduleLe {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (h : k ≤ k') : submoduleInProof_15 p K n k r ≤ submoduleInProof_15 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (submoduleDepBound h))

theorem denNum_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : SubmoduleDenCondition p K n den num e u τ γ a a' κ E k)
    (hk : k ≤ k') :
    SubmoduleDenCondition p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, hH0, hLogHeightEqLogHeightNonneg, hH⟩ := h
  refine ⟨𝒳, h1.trans (submoduleDepBound hk), h2, fun Q hQ => ?_, H, hH0, hLogHeightEqLogHeightNonneg,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (unfoldSubmoduleLe _ hk) _) (submoduleDepBound hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, submoduleDepBound hk hB, SetLike.le_def.1
      (mul_le_mul' (unfoldSubmoduleLe _ hk) (submoduleDepBound hk)) hB'⟩

theorem boundedDegree {g g' : ℕ} {ν : Type} {P : MvPolynomial ν ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end LiftCondition_15

end Arithmetic.V.EffectiveForm.ModelProximityRelations

end

end

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof
  Arithmetic.V.DegreeOneTransfer Height
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)

namespace EffectiveFormLiftCondition

def hcoverInProof (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (g + 1) ^ 2 + g * (g + 1)) + G g * (g + 1) ^ 2

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem boundedDegree_12 {γ ι ζ φ : Type} {𝒜 : UniformlyEncardCondition γ ι ζ φ} {g g' : ℕ} (h : BoundedDegreeCondition_2 g 𝒜)
    (hg : g ≤ g') :
    BoundedDegreeCondition_2 g' 𝒜 :=
  ⟨boundedDegree h.1 hg, ⟨h.2.1.1.trans hg, fun k => boundedDegree (h.2.1.2 k) hg⟩,
    fun f i => ⟨(h.2.2.1 f i).1.trans hg, fun k => boundedDegree ((h.2.2.1 f i).2 k) hg⟩,
    fun f => ⟨(h.2.2.2 f).1.trans hg, fun k => boundedDegree ((h.2.2.2 f).2 k) hg⟩⟩

section Height
variable {F : Type} [Field F] [NumberField F]

theorem powLeMul_16 (x : F) (i : ℕ) : ht (x ^ i) ≤ i * ht x := by
  induction i with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, MvPowerSeriesCondition.singleIdentity_7, le_refl]
  | succ i ih =>
    rw [pow_succ]
    have := MvPowerSeriesCondition.mulLeAdd_2 (x ^ i) x
    push_cast
    linarith

theorem rangeBound_57 (y : ℕ → F) (m : ℕ) :
    ht (∑ i ∈ Finset.range m, y i) ≤ ∑ i ∈ Finset.range m, (Real.log 2 + ht (y i)) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, MvPowerSeriesCondition.valueEqZero_19, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := MvPowerSeriesCondition.addLeLog_2 (∑ i ∈ Finset.range m, y i) (y m)
    linarith

theorem derivationLeCard {G : ℕ → ℕ} (hQ : NumberFieldQuotOfSizeCondition G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded g P) (c : γ → F) (t : ι → F) {L : ℝ}
    (hc : ∀ i, ht (c i) ≤ L)
    (ht' : ∀ l, ht (t l) ≤ L) : ht (derivationInProof_2 c t P) ≤ G g * (1 + (card γ + card ι) * L) := by
  have hq : QuotOfSize g (Sum.elim c t) (derivationInProof_2 c t P) := by
    refine ⟨P, 1, hP, ⟨by simp, ?_⟩, by simp, ?_⟩
    · rw [support_one, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul]
      rfl
  have h := hQ g F (γ ⊕ ι) (Sum.elim c t) _ hq
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  have h1 : ∑ i, ht (c i) ≤ card γ * L := by
    calc ∑ i, ht (c i) ≤ ∑ _i : γ, L := Finset.sum_le_sum fun i _ => hc i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ l, ht (t l) ≤ card ι * L := by
    calc ∑ l, ht (t l) ≤ ∑ _l : ι, L := Finset.sum_le_sum fun l _ => ht' l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG0Impl : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (derivationInProof_2 c t P) ≤ G g * (1 + (∑ i, ht (c i) + ∑ l, ht (t l))) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hG0Impl

theorem cardBound_98 {G : ℕ → ℕ} (hQ : NumberFieldQuotOfSizeCondition G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : NatDegreeBoundedDegreeCondition g P) (c : γ → F) (t : ι → F)
    (ϑ : F) {L : ℝ}
    (hL : 0 ≤ L) (hc : ∀ i, ht (c i) ≤ L) (ht' : ∀ l, ht (t l) ≤ L) (hValuePos_4 : ht ϑ ≤ L) :
    ht (evalDerivation c t ϑ P) ≤ (g + 1) * (1 + G g * (1 + (card γ + card ι) * L) + g * L) := by
  have differentiableOnEqExp : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hG0Impl : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  set B : ℝ := 1 + G g * (1 + (card γ + card ι) * L) + g * L with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  unfold evalDerivation
  rw [Polynomial.eval₂_eq_sum_range]
  have htermImpl : ∀ i ∈ Finset.range (P.natDegree + 1),
      Real.log 2 + ht (derivationInProof_2 c t (P.coeff i) * ϑ ^ i) ≤ B := by
    intro i hi
    have hi' : (i : ℝ) ≤ g := by
      have := Finset.mem_range.mp hi
      exact_mod_cast (show i ≤ g by have := hP.1; omega)
    have h1 := MvPowerSeriesCondition.mulLeAdd_2 (derivationInProof_2 c t (P.coeff i)) (ϑ ^ i)
    have h2 := powLeMul_16 ϑ i
    have h3 := derivationLeCard hQ (hP.2 i) c t hc ht'
    have h4 : (i : ℝ) * ht ϑ ≤ g * L := by
      have h0 : (0 : ℝ) ≤ ht ϑ := by
        unfold AbcStatement.ht
        exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    rw [hB]
    linarith
  have hdegImpl : ((P.natDegree + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.add_le_add_right hP.1 1
  calc ht (∑ i ∈ Finset.range (P.natDegree + 1), derivationInProof_2 c t (P.coeff i) * ϑ ^ i)
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (derivationInProof_2 c t (P.coeff i) * ϑ ^ i)) :=
        rangeBound_57 _ _
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), B := Finset.sum_le_sum htermImpl
    _ = ((P.natDegree + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (g + 1) * B := mul_le_mul_of_nonneg_right hdegImpl hB0

theorem evalDerivationLeMul {G : ℕ → ℕ} (hQ : NumberFieldQuotOfSizeCondition G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} {D : MvPolynomial (γ ⊕ ι) ℤ} (hP : NatDegreeBoundedDegreeCondition g P)
    (hD : Bounded g D)
    (hm : card γ + card ι ≤ g) {J : ℝ} (hJImpl : 1 ≤ J) (c : γ → F) (t : ι → F) (ϑ : F)
    (hc : ∀ i, ht (c i) ≤ (g + 1) * J) (ht' : ∀ l, ht (t l) ≤ (g + 1) * J)
    (hValuePos_4 : ht ϑ ≤ (g + 1) * J) :
    ht (evalDerivation c t ϑ P / derivationInProof_2 c t D) ≤ hcoverInProof G g * J := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hG0Impl : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (g + 1) * J := by positivity
  have hm' : (card γ + card ι : ℝ) ≤ g := by exact_mod_cast hm
  have h1 := cardBound_98 hQ hP c t ϑ hL hc ht' hValuePos_4
  have h2 := derivationLeCard hQ hD c t hc ht'
  have h3 := MvPowerSeriesCondition.logBound_11 (evalDerivation c t ϑ P) (derivationInProof_2 c t D)
  have h4 : 1 + (card γ + card ι : ℝ) * ((g + 1) * J) ≤ (g + 1) ^ 2 * J := by
    have : (card γ + card ι : ℝ) * ((g + 1) * J) ≤ g * ((g + 1) * J) :=
        mul_le_mul_of_nonneg_right hm' hL
    nlinarith
  have h5 : (G g : ℝ) * (1 + (card γ + card ι) * ((g + 1) * J)) ≤ G g * (g + 1) ^ 2 * J := by
    have := mul_le_mul_of_nonneg_left h4 hG0Impl
    linarith
  have h6Impl : (1 : ℝ) + G g * (1 + (card γ + card ι) * ((g + 1) * J)) + g * ((g + 1) * J) ≤
      (1 + G g * (g + 1) ^ 2 + g * (g + 1)) * J := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6Impl (by positivity : (0 : ℝ) ≤ g + 1)
  unfold hcoverInProof
  push_cast
  nlinarith

end Height

end EffectiveFormLiftCondition

end Arithmetic.V.EffectiveForm.ModelProximityRelations

end
