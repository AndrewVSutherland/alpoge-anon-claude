module
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.DataAt

public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.PrimeCharPCondition_33
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.DegreeOneTransfer

namespace PrimeCharPCondition_131

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def wittVector_19 (ι : Type) : WittVector p (MatrixCoeffCarrier K n ι) →+* MatrixCoeffCarrier K n ι :=
  (iterateFrobenius (MatrixCoeffCarrier K n ι) p (n - 1)).comp WittVector.constantCoeff

theorem wittVectorEqCoeff_2 {ι : Type} (x : WittVector p (MatrixCoeffCarrier K n ι)) :
    wittVector_19 p K n ι x = x.coeff 0 ^ p ^ (n - 1) := by
  simp [wittVector_19, iterateFrobenius_def, WittVector.constantCoeff_apply]

theorem grpOverEqDep {ι : Type} (l : ι) :
    grpOver p (fun _ : ι => n) K (X l) = wittVector_19 p K n ι (aevalIdentity p (fun _ : ι => n) K l) := by
  simp [grpOver, wittVectorEqCoeff_2]

theorem grpOverEqWittVector_3 {σ ι : Type} (v : σ → ι) (s : σ →₀ ℕ) :
    grpOver p (fun _ : ι => n) K (rename v (monomial s (1 : K))) =
      wittVector_19 p K n ι (eval₂ (WittVector.map C) (fun l => aevalIdentity p (fun _ : ι => n) K (v l)) (monomial s 1)) := by
  rw [eval₂_monomial, monomial_eq]
  simp [map_finsuppProd, grpOverEqDep]

omit [CharP K p] in
theorem wittVectorEqAevalIdentity_3 {σ ι : Type} (e : σ → ι) (s : σ) :
    WittVector.map (pull p K n e).toRingHom (aevalIdentity p (fun _ : σ => n) K s) = aevalIdentity p (fun _ : ι => n) K (e s) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · simp only [aevalIdentity, pull, ev, WittVector.coeff_mk, h, ↓reduceDIte]
    exact (aeval_X _ _).trans (by simp [h])
  · simp [aevalIdentity, h]

omit [CharP K p] in
theorem wittVectorEqEval_5 {σ ι α : Type} (e : σ → ι) (x : α → WittVector p (MatrixCoeffCarrier K n σ))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom (mvPolynomialWittVector p K x P) =
      eval₂ (WittVector.map C) (fun l => WittVector.map (pull p K n e).toRingHom (x l)) P := by
  rw [mvPolynomialWittVector, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  ext y j
  simp [WittVector.map_coeff, algebraMap_eq]

omit [Fact p.Prime] [CharP K p] in
theorem unfoldSubmoduleLe {ι κ : Type} {k₀ k : ℕ} (h : k₀ ≤ k) (r : Pt p κ (MatrixCoeffCarrier K n ι)) :
    submoduleInProof_15 p K n k₀ r ≤ submoduleInProof_15 p K n k r :=
  Submodule.map_mono (inf_le_inf_left _ (restrictSupport_mono K
    (Set.ofPred_subset_ofPred.2 fun _ ha => ha.trans (by exact_mod_cast h))))

end PrimeCharPCondition_131

open PrimeCharPCondition_131 in
theorem denNum_15 : ArithmeticVariantsCondition_61 := by
  intro hGGIndepHspanHsize monInProof_4 p _ K α β σ μ _ _ _ _ _ n d k a E den num e u mon hn hk i
  have hb := fun q => monInProof_4 p K n k (evalWittVector_6 p K n den num e u a E mon) q hn hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hb (.inr (.inl false), i)
    rw [← wittVectorEqCoeff_2] at h
    simp only [evalWittVector_6, mvPolynomialInProof_28, eval₂_sub, eval₂_mul, eval₂_X, eval₂_rename, map_sub, map_mul] at h
    simp only [grpOverInr, evalWittVector_5, grpOverEqDep, ← wittVectorEqCoeff_2]
    convert h using 3
    rfl
  · have h := hb (.inr (.inl true), i)
    rw [← wittVectorEqCoeff_2] at h
    simp only [evalWittVector_6, mvPolynomialInProof_28, eval₂_sub, eval₂_mul, eval₂_X, eval₂_pow, map_sub, map_mul, map_pow] at h
    simp only [grpOverInr, grpOverEqDep]
    exact h
  · intro b j
    have h := hb (.inr (.inr (b, j)), i)
    rw [← wittVectorEqCoeff_2] at h
    simp only [evalWittVector_6, mvPolynomialInProof_28, eval₂_sub, eval₂_mul, eval₂_add, eval₂_X, eval₂_rename, map_sub, map_mul,
      map_add] at h
    simp only [grpOverInr, grpOverRename, grpOverEqDep, grpOverEqWittVector_3]
    convert h using 4
    rfl
  · intro k₀ hk₀
    have hinj : Function.Injective fun l : α ⊕ β => ((.inl l : ArithmeticCarrier_2 α β μ), i) :=
      fun _ _ h => Sum.inl_injective (Prod.ext_iff.1 h).1
    have hinjImpl : Function.Injective fun l : β => ((.inl l : β ⊕ Bool ⊕ μ × μ), i) :=
      fun _ _ h => Sum.inl_injective (Prod.ext_iff.1 h).1
    refine le_trans (((hGGIndepHspanHsize p K n).2.2.2.1 _ hinj).2.2.2.2 _ (rel p K n (den i) (num i))
      (evalWittVector_6 p K n den num e u a E mon) k₀ hinjImpl fun l j _ => ?_) (unfoldSubmoduleLe p K n hk₀ _)
    congr 1
    simp only [rel, map_sub, map_mul, wittVectorEqEval_5, wittVectorEqAevalIdentity_3, evalWittVector_6, mvPolynomialInProof_28, eval₂_sub, eval₂_mul,
      eval₂_X, eval₂_rename]
    rfl

end Arithmetic.Variants.DegreeOneTransferLemmas.PrimeCharPCondition_33
