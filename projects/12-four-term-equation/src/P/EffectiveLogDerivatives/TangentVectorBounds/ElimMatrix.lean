module
public import P.EffectiveLogDerivatives.TangentVectorBounds.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases
open MvPolynomial
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field
open Fintype (card)

namespace IdDefIterateSuccTheory

theorem algOfSize {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hNeInProof, ⟨hdegImpl, hsum⟩, logHeightLeFinrank⟩ := h
  exact ⟨H, hNeInProof, ⟨hdegImpl.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, logHeightLeFinrank⟩

theorem addBound_9 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b := by
  have h1 : b < (b + 2) ^ (b + 2) :=
    (Nat.lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by omega : 1 < b + 2)))
  exact (h1.trans_le (hG.2 b)).le

theorem powBoundInProof_1197 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : G (G b) ≤ G^[5] b := by
  have hm : Monotone G^[2] := hG.1.iterate 2
  have h3 : b ≤ G^[3] b := by
    have h := addBound_9 hG b
    have h' := addBound_9 hG (G b)
    have h'' := addBound_9 hG (G (G b))
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
    omega
  have h := hm h3
  rw [← Function.iterate_add_apply] at h
  simpa using h

def elimMatrix_6 {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K) (s : σ) : σ ⊕ ν → K :=
  Sum.elim (fun t => if s = t then 1 else 0)
    (-((Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)))⁻¹.mulVec fun i => aeval x (pderiv (.inl s) (ρ i))))

theorem tangentElimMatrix {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K) (h0 : ∀ i, aeval x (ρ i) = 0)
    (hdetImpl : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0) :
    TangentImpl ρ x (elimMatrix_6 ρ x) := by
  refine ⟨h0, hdetImpl, fun s t => rfl, fun s i => ?_⟩
  set M : Matrix ν ν K := Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) with hM
  set b : ν → K := fun i => aeval x (pderiv (.inl s) (ρ i)) with hb
  have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hdetImpl)
  have hZInProof : M.mulVec (-(M⁻¹.mulVec b)) = -b := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hi := congrFun hZInProof i
  simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, hM, Matrix.of_apply] at hi
  rw [Fintype.sum_sum_type]
  simp only [elimMatrix_6, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have : ∑ j, (-(M⁻¹.mulVec b)) j * aeval x (pderiv (.inr j) (ρ i)) = -b i := by
    rw [← hi]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [this, hb]; ring

end IdDefIterateSuccTheory

open IdDefIterateSuccTheory in
theorem hcardInl_2 : ValuationConditionMvPolynomial_5 := by
  intro G hG hL hT g σ ν _ _ _ _ ρ S X c' x' hcard hρ hS h0 hdetImpl
  let E : FieldCharZeroCharZeroQuotData := { K := X.K, τ := S.U ⊕ S.T, y := S.vEqAlgebraicIndependent c' (x' ∘ .inl), indep := hS.indep }
  have hvImpl := tangentElimMatrix ρ x' h0 hdetImpl
  obtain ⟨-, hq, hJImpl⟩ := hT g σ ν X.K ρ x' _ hcard hρ hvImpl
  have hx : ∀ l, AlgOfSize (G g) E.y (x' l) := hS.size.2.1
  have hR := fun z (h : QuotOfSize (G g) x' z) => (hL.2.1 E (G g) (σ ⊕ ν)).1 x' z hx h
  refine ⟨elimMatrix_6 ρ x', hvImpl, fun s l => ?_, fun I => ?_⟩
  · exact algOfSize (hR _ (hq s l)) (powBoundInProof_1197 hG g)
  · exact algOfSize (hR _ (hJImpl I)) (powBoundInProof_1197 hG g)

end Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases
