module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgebraicIndependentIff

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm

namespace GCondition

private theorem aevalIdentity_775 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem aevalIdentity_589 {σ A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (w : σ → A)
    (q : MvPolynomial σ ℤ) : aeval (fun l => g (w l)) q = g (aeval w q) :=
  aevalIdentity_775 g.toIntAlgHom w q

theorem constEqAeval (S : UltrafilterTendstoTendstoCharZero) {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.Point Ω) (ξ : Fin (S.r + 1) → Ω) (hP : P.SrcCompatAevalIffTgtData ξ)
    (O : ValuationSubring Ω) (hE : ∀ c, algebraMap S.E Ω c ∈ O) (hξ : IntegralAtImpl S.ω.Λ O ξ) {N : ℕ}
    (s : Fin N → S.G.Point S.E) (finiteIndexInProof_14 : Fin (S.r + 1)) (q : MvPolynomial (Fin (S.r + 1)) ℤ)
    (hcov : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.Point M),
      ∃ j, ∀ τ, ∃ x, (X - S.const M (S.arithmeticActionImpl τ (s j))).SrcCompatAevalIffTgtData x ∧ x finiteIndexInProof_14 = 1 ∧ aeval x q ≠ 0) :
    ∃ j, ∀ τ, ∃ x, (P - S.const Ω (S.arithmeticActionImpl τ (s j))).SrcCompatAevalIffTgtData x ∧ x finiteIndexInProof_14 = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
      (aeval x q)⁻¹ ∈ O := by
  classical
  let f : S.E →+* O := (algebraMap S.E Ω).codRestrict O hE
  let π : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  letI : Algebra S.k O := (f.comp (algebraMap S.k S.E)).toAlgebra
  letI : Algebra S.E (IsLocalRing.ResidueField O) := (π.comp f).toAlgebra
  letI : Algebra S.k (IsLocalRing.ResidueField O) := ((π.comp f).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E (IsLocalRing.ResidueField O) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i : O →ₐ[S.k] Ω :=
    { O.subtype with commutes' := fun c => (IsScalarTower.algebraMap_apply S.k S.E Ω c).symm }
  let φ : O →ₐ[S.k] IsLocalRing.ResidueField O := { π with commutes' := fun _ => rfl }
  obtain ⟨o, hEmptyIdentity, applyNonneg_2, hValuationIdentity_10⟩ := hξ
  let a : Fin (S.r + 1) → O := fun l => ⟨ξ l / ξ o, hValuationIdentity_10 l⟩
  have hPa : P.SrcCompatAevalIffTgtData fun l => i (a l) := by
    have h := hP.smul (inv_ne_zero applyNonneg_2)
    have he : (fun l => i (a l)) = (ξ o)⁻¹ • ξ := funext fun l => by
      show ξ l / ξ o = (ξ o)⁻¹ * ξ l
      rw [div_eq_inv_mul]
    rw [he]
    exact h
  have hao : a o = 1 := Subtype.ext (div_self applyNonneg_2)
  obtain ⟨X, hX⟩ : ∃ X : S.G.Point (IsLocalRing.ResidueField O), X.SrcCompatAevalIffTgtData fun l => φ (a l) := by
    refine LogForms.Point.existsPoint S.homogeneous (fun t => ?_) ⟨o, hEmptyIdentity, by show φ (a o) ≠ 0; rw [hao, map_one]; exact one_ne_zero⟩
    have h0 := hPa.aevalIffEval S.homogeneous t
    rw [aevalIdentity_775 i a] at h0
    rw [aevalIdentity_775 φ a, (map_eq_zero_iff i Subtype.val_injective).1 h0, map_zero]
  obtain ⟨j, hj⟩ := hcov (IsLocalRing.ResidueField O) X
  refine ⟨j, fun τ => ?_⟩
  obtain ⟨x', hx', hHsucc, hToAlgHomIdentity⟩ := hj τ
  obtain ⟨o', y, -, hy⟩ := LogForms.Point.existsPointSmul S.homogeneous (S.arithmeticActionImpl τ (s j))
  have hIntermediateFieldEqBy : (S.const Ω (S.arithmeticActionImpl τ (s j))).SrcCompatAevalIffTgtData fun l => i (f (y l)) :=
    S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) hy
  have toExtInProof_19 : (S.const (IsLocalRing.ResidueField O) (S.arithmeticActionImpl τ (s j))).SrcCompatAevalIffTgtData fun l => φ (f (y l)) :=
    S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E (IsLocalRing.ResidueField O)) hy
  obtain ⟨z, hPullEqBy, hzMImpl⟩ := S.G.subGt_3 i Subtype.val_injective φ a (fun l => f (y l)) hPa hIntermediateFieldEqBy hX toExtInProof_19
  obtain ⟨u, hu, hzu⟩ := hx'.existsAlgebraMapRange hzMImpl
  have hzlImpl : ∀ l, π (z l) = u * x' l := fun l => congrFun hzu l
  have hzo : π (z finiteIndexInProof_14) = u := by rw [hzlImpl, hHsucc, mul_one]
  obtain ⟨b, hb⟩ : ∃ b : O, z finiteIndexInProof_14 * b = 1 :=
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [hzo]; exact hu)).exists_right_inv
  have hRightNeZeroOfMulEqOneDistinct : (b : Ω) ≠ 0 := right_ne_zero_of_mul_eq_one (congrArg Subtype.val hb)
  have hπ : ∀ l, π (z l * b) = x' l := fun l => by
    have h1 : u * π b = 1 := by rw [← hzo, ← map_mul, hb, map_one]
    rw [map_mul, hzlImpl]
    linear_combination x' l * h1
  obtain ⟨c, hc⟩ : ∃ c : O, aeval (fun l => z l * b) q * c = 1 := by
    refine ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 ?_).exists_right_inv
    rw [← aevalIdentity_589 π]
    simp only [hπ]
    exact hToAlgHomIdentity
  have hOneBound_27 : ((aeval (fun l => z l * b) q : O) : Ω) * (c : Ω) = 1 := congrArg Subtype.val hc
  have hx : aeval (fun l => i (z l * b)) q = ((aeval (fun l => z l * b) q : O) : Ω) :=
    aevalIdentity_589 (algebraMap O Ω) _ q
  refine ⟨fun l => i (z l * b), ?_, ?_, ?_, fun l => (z l * b).2, ?_⟩
  · have h := hPullEqBy.smul hRightNeZeroOfMulEqOneDistinct
    have he : (fun l => i (z l * b)) = (b : Ω) • fun l => i (z l) := funext fun l => by
      show (z l : Ω) * b = (b : Ω) * z l
      ring
    rw [he]
    exact h
  · show ((z finiteIndexInProof_14 * b : O) : Ω) = 1
    rw [hb]
    rfl
  · rw [hx]
    exact left_ne_zero_of_mul_eq_one hOneBound_27
  · rw [hx, inv_eq_of_mul_eq_one_right hOneBound_27]
    exact c.2

end GCondition

end Corollaries.LogCotangent
