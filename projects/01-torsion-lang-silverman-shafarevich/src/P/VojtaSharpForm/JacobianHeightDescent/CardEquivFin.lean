module
public import P.VojtaSharpForm.JacobianHeightDescent.SizeDimCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Matrix Height
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)
open Fintype (card)

namespace OneMvPolynomialCondition

theorem supportCoeffIdentity_6 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    supportCoeff (rename E P) = supportCoeff P := by
  classical
  unfold supportCoeff
  rw [support_rename_of_injective E.injective, Finset.sum_image]
  · exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ E.injective]
  · intro a _ b _ h
    exact Finsupp.mapDomain_injective E.injective h

theorem renameEqTotalDegree_3 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    (rename E P).totalDegree = P.totalDegree := by
  rw [← renameEquiv_apply ℤ E, totalDegree_renameEquiv]

theorem renameInProof_6 {σ τ : Type} (E : σ ≃ τ) {X b : ℕ} {P : MvPolynomial σ ℤ}
    (h : MatrixDerivationCondition X b P) : MatrixDerivationCondition X b (rename E P) :=
  ⟨(renameEqTotalDegree_3 E P).le.trans h.1, (supportCoeffIdentity_6 E P).le.trans h.2⟩

theorem renameEqCoeff_2 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) (d : τ →₀ ℕ) :
    (rename E P).coeff d = P.coeff (Finsupp.mapDomain E.symm d) := by
  conv_lhs => rw [show d = Finsupp.mapDomain E (Finsupp.mapDomain E.symm d) by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]]
  exact coeff_rename_mapDomain _ E.injective _ _

theorem arithmeticSubmoduleMatrix_75 {σ τ : Type} (E : σ ≃ τ) {κ m : ℕ} {J : ℝ} {t : τ → ℚ}
    (h : Arithmetic.WittVectorMethod.Core.ValuationSubmonoidCondition κ m J t) : Arithmetic.WittVectorMethod.Core.ValuationSubmonoidCondition κ m J (t ∘ E) := by
  obtain ⟨H, hH, ⟨hd, hc⟩, ht⟩ := h
  refine ⟨rename E.symm H, fun h0 => hH (rename_injective _ E.symm.injective (by simpa using h0)),
    ⟨(renameEqTotalDegree_3 E.symm H).le.trans hd, fun a => ?_⟩, ?_⟩
  · rw [renameEqCoeff_2]
    exact hc _
  · have hc : (t ∘ E) ∘ E.symm = t := by
      funext i
      simp
    rw [aeval_rename, hc, ht]

theorem aevalIdentity_115 {ι ι' : Type} (E : ι ≃ ι') (x : ι → ℚ) (P : MvPolynomial ι ℤ) (l : ι) :
    aeval (x ∘ E.symm) (pderiv (E l) (rename E P)) = aeval x (pderiv l P) := by
  have hc : (x ∘ E.symm) ∘ E = x := by
    funext i
    simp
  rw [pderiv_rename E.injective, aeval_rename, hc]

theorem oneInProof_7 {ι ι' : Type} (E : ι ≃ ι') {q : ℕ} {x v : ι → ℚ}
    (h : One.IdealAbsNormCondition q (x ∘ E.symm) (v ∘ E.symm)) : One.IdealAbsNormCondition q x v := by
  obtain ⟨c, hc, hl⟩ := h
  exact ⟨c, hc, fun l => by simpa using hl (E l)⟩

theorem oneSubmatrix {σ σ' ι ι' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] (e : σ ≃ σ') (E : ι ≃ ι') {x : ι → ℚ} {V : Matrix σ ι ℚ} {G : ℝ}
    (h : One.FinitePlaceInfinitePlaceCondition x V G) : One.FinitePlaceInfinitePlaceCondition (x ∘ E.symm) (V.submatrix e.symm E.symm) G := by
  obtain ⟨S, o, o', hS, hG, hC⟩ := h
  refine ⟨S, o, o', hS, hG, fun C hC0Impl => ?_⟩
  have hdetImpl : (C.submatrix e e).det = C.det := det_submatrix_equiv_self e C
  have hmul : C * V.submatrix e.symm E.symm = (C.submatrix e e * V).submatrix e.symm E.symm := by
    rw [← submatrix_mul_equiv _ _ _ e.symm]
    congr 1
    ext a b
    simp
  obtain ⟨h1, h2⟩ := hC (C.submatrix e e) (by rwa [hdetImpl])
  refine ⟨fun q hq => hdetImpl ▸ h1 q fun a => oneInProof_7 E ?_, fun hb => hdetImpl ▸ h2 fun a l => ?_⟩
  · have := hq (e a)
    rw [hmul] at this
    convert this using 1
    funext l
    simp
  · have := hb (e a) (E l)
    rw [hmul] at this
    simpa using this

end OneMvPolynomialCondition

open OneMvPolynomialCondition in
theorem cardEquivFin_4 : OneMvPolynomialCondition := by
  intro K k g κ m T hT σ ν _ _ _ _ X ρ x V J hs hr hK hX hρ hjacImpl hx hV hTendstoIdentity hJImpl hh hL
  obtain ⟨e⟩ : Nonempty (σ ≃ Fin (card σ)) := ⟨Fintype.equivFin σ⟩
  obtain ⟨e'⟩ : Nonempty (ν ≃ Fin (card ν)) := ⟨Fintype.equivFin ν⟩
  let E : σ ⊕ ν ≃ Fin (card σ) ⊕ Fin (card ν) := Equiv.sumCongr e e'
  have hxE : (x ∘ E.symm) ∘ E = x := by
    funext l
    simp
  have key := hT (card σ) (card ν) X (fun i => rename E (ρ (e'.symm i))) (x ∘ E.symm)
    (V.submatrix e.symm E.symm) J hs hr hK hX
    (fun i => ⟨renameInProof_6 E (hρ _).1, by rw [aeval_rename, hxE]; exact (hρ _).2⟩) ?_
    (fun l => hx _) ⟨fun a b => ?_, fun a i => ?_⟩ hJImpl ?_ (oneSubmatrix e E hL)
  · convert arithmeticSubmoduleMatrix_75 e key using 2
    funext a
    simp [E]
  · unfold Arithmetic.V.GrowthSteps.matrixDependent at hjacImpl ⊢
    rw [AlgHom.map_det] at hjacImpl ⊢
    rw [← det_reindex_self e'] at hjacImpl
    convert hjacImpl using 2
    ext i j
    have hj : (Sum.inr j : Fin (card σ) ⊕ Fin (card ν)) = E (.inr (e'.symm j)) := by simp [E]
    simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, reindex_apply, submatrix_apply]
    rw [hj, aevalIdentity_115]
  · simp [E, hV, e.symm.injective.eq_iff]
  · rw [← hTendstoIdentity (e.symm a) (e'.symm i)]
    refine Fintype.sum_equiv E.symm _ _ fun l => ?_
    rw [submatrix_apply, ← aevalIdentity_115 E x _ (E.symm l), Equiv.apply_symm_apply]
  · exact (Fintype.sum_equiv E.symm _ _ fun l => rfl).trans_le hh

end Arithmetic.V.SharpForm
