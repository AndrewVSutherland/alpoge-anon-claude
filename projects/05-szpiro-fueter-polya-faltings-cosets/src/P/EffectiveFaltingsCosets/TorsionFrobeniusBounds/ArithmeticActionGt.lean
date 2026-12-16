module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PointConditionGCondition
open MvPolynomial Arithmetic.V.EffectiveForm

variable (S : UltrafilterTendstoTendstoCharZero)

private theorem oneIdentity_371 {e : ℕ} {Ω : Type} [Field Ω] [Algebra S.E Ω] {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} {w : Fin (S.r + 1) → S.E} (hξ : ξ o = 1)
    (hgen : CharZeroIntermediateFieldCondition e ξ T w) : w o = 1 := by
  have h := hgen.1 (X o - 1) (by simp [hξ])
  simpa [sub_eq_zero] using h

theorem xMemSupportMatrix {g e : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    {P : S.G.Point Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.AlgebraicIndependentAlgOfSize_2 g P o ξ T) {x : S.G.Point S.E}
    {w : Fin (S.r + 1) → S.E}
    (hx : x.SrcCompatAevalIffTgtData w) (hgen : CharZeroIntermediateFieldCondition e ξ T w) : x ∈ S.supportMatrix P := by
  have hξ : ξ o = 1 := hP.1.2.1
  have hw : w o = 1 := oneIdentity_371 S hξ hgen
  exact (LogForms.Point.aevalEqZero_5 hP.2.1 hx hξ hw).2 hgen.1

theorem arithmeticActionGt_6 {g e : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    {P : S.G.Point Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (hP : S.AlgebraicIndependentAlgOfSize_2 g P o ξ T) {τ : S.E ≃ₐ[S.k] S.E}
    (hloc : ∀ x, x ∈ S.supportMatrix P ↔ S.arithmeticActionImpl τ x ∈ S.supportMatrix P)
    {x : S.G.Point S.E} {w : Fin (S.r + 1) → S.E} (hx : x.SrcCompatAevalIffTgtData w) (hgen : CharZeroIntermediateFieldCondition e ξ T w) :
    (S.arithmeticActionImpl τ x).SrcCompatAevalIffTgtData (fun l => τ (w l)) ∧ CharZeroIntermediateFieldCondition e ξ T (fun l => τ (w l)) := by
  have hξ : ξ o = 1 := hP.1.2.1
  have hw : w o = 1 := oneIdentity_371 S hξ hgen
  have hInlEqBy : (S.arithmeticActionImpl τ x).SrcCompatAevalIffTgtData (fun l => τ (w l)) :=
    S.G.pointGtHIdentityGt S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx
  refine ⟨hInlEqBy, ?_, ?_⟩
  · have hmem := (hloc x).1 (xMemSupportMatrix S hP hx hgen)
    exact (LogForms.Point.aevalEqZero_5 hP.2.1 hInlEqBy hξ (by rw [hw, map_one])).1 hmem
  · rintro ⟨H, hH0, boundedDegree_138, hH⟩
    refine hgen.2 ⟨H, hH0, boundedDegree_138, ?_⟩
    have hmapImpl : aeval (fun t : T => τ (w t)) H = τ (aeval (fun t : T => w t) H) :=
      (AlgHom.congr_fun (comp_aeval (R := ℤ) (fun t : T => w t)
        (τ : S.E →+* S.E).toIntAlgHom) H).symm
    rw [hmapImpl, map_eq_zero_iff _ τ.injective] at hH
    exact hH

end Corollaries.LogCotangent.PointConditionGCondition
