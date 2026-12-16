module
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.Aeval

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace PointConditionCondition_4
variable (S : UltrafilterTendstoTendstoCharZero)

theorem existsAlgebraicIndependentElim {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.Point K₀} (hZImpl : S.supportMatrix Z = Set.univ) {ζ : Fin (S.r + 1) → K₀} (hζ : Z.SrcCompatAevalIffTgtData ζ)
    {T₀ : Finset (Fin (S.r + 1))} (hT : AlgebraicIndependent S.E fun t : T₀ => ζ t) :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra S.k K₂) (_ : Algebra S.E K₂) (_ : IsScalarTower S.k S.E K₂)
      (i i' : K₀ →ₐ[S.E] K₂) (s s' : K₂),
      AlgebraicIndependent S.E (Sum.elim (Sum.elim (fun t : T₀ => i (ζ t)) fun _ : Unit => s)
        (Sum.elim (fun t : T₀ => i' (ζ t)) fun _ : Unit => s')) ∧
      ∀ b b' : Fin (S.r + 1), ζ b ≠ 0 → ζ b' ≠ 0 →
        (∀ j, aeval (fun l => s * (i (ζ l) / i (ζ b))) (S.ρ j) = 0) ∧
        (∀ j, aeval (fun l => s' * (i' (ζ l) / i' (ζ b'))) (S.ρ j) = 0) ∧
        ∀ (p q : S.G.Point S.E) (x y : Fin (S.r + 1) → S.E), p.SrcCompatAevalIffTgtData x → q.SrcCompatAevalIffTgtData y → x b ≠ 0 → y b' ≠ 0 →
          MvPolynomialAevalCondition_3 S.E (Sum.elim (fun l => s * (i (ζ l) / i (ζ b))) fun l => s' * (i' (ζ l) / i' (ζ b')))
            (Sum.elim x y) := by
  classical
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  let EsImpl := FractionRing (MvPolynomial Unit S.E)
  let nonnegativeStarIdentity : EsImpl := algebraMap (MvPolynomial Unit S.E) EsImpl (X ())
  obtain ⟨L₁, _, _, _, _, i₀, j₀, h₀⟩ := CharZeroMvPolynomialCondition.existsInjectiveTensorProduct S.k S.E K₀ EsImpl
  obtain ⟨K₂, _, _, _, _, i₁, i₁', h₁⟩ := CharZeroMvPolynomialCondition.existsInjectiveTensorProduct S.k S.E L₁ L₁
  refine ⟨K₂, inferInstance, inferInstance, inferInstance, inferInstance, i₁.comp i₀, i₁'.comp i₀, i₁ (j₀ nonnegativeStarIdentity),
    i₁' (j₀ nonnegativeStarIdentity), ?_, fun b b' hb hb' => ?_⟩
  · have hs : AlgebraicIndependent S.E fun _ : Unit => nonnegativeStarIdentity :=
      (MvPolynomial.algebraicIndependent_X Unit S.E).map'
        (f := IsScalarTower.toAlgHom S.E (MvPolynomial Unit S.E) EsImpl) (IsFractionRing.injective _ _)
    have h1 := PointGeneratesCondition.algebraicIndependentGt_2 i₀ j₀ h₀ hT hs
    have h2 := PointGeneratesCondition.algebraicIndependentGt_2 i₁ i₁' h₁ h1 h1
    convert h2 using 1
    funext v
    rcases v with (t | u) | (t | u) <;> rfl
  have hSumMemSupport : nonnegativeStarIdentity ≠ 0 := fun h => X_ne_zero (R := S.E) () (IsFractionRing.injective _ EsImpl (h.trans (map_zero _).symm))
  have periodPair : ∀ (f : K₀ →ₐ[S.E] K₂) (c : K₂), c ≠ 0 → ∀ (o : Fin (S.r + 1)), ζ o ≠ 0 →
      ∀ j, aeval (fun l => c * (f (ζ l) / f (ζ o))) (S.ρ j) = 0 := by
    intro f c hc o ho j
    have hm := S.G.pointGtHIdentityGt S.homogeneous (f.restrictScalars S.k) hζ
    have hfo : f (ζ o) ≠ 0 := (map_ne_zero f).2 ho
    have h := hm.smul (div_ne_zero hc hfo)
    have e : (fun l => c * (f (ζ l) / f (ζ o))) = (c / f (ζ o)) • fun l => (f.restrictScalars S.k) (ζ l) := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, AlgHom.coe_restrictScalars']
      ring
    rw [e]
    exact LogForms.Point.SrcCompatAevalIffTgtData.aevalIffEval S.homogeneous h j
  refine ⟨periodPair _ _ ((map_ne_zero i₁).2 ((map_ne_zero j₀).2 hSumMemSupport)) b hb,
    periodPair _ _ ((map_ne_zero i₁').2 ((map_ne_zero j₀).2 hSumMemSupport)) b' hb', fun p q x y hp hq hx hy => ?_⟩
  have honeImpl : ∀ (p : S.G.Point S.E) (x : Fin (S.r + 1) → S.E) (o : Fin (S.r + 1)), p.SrcCompatAevalIffTgtData x → x o ≠ 0 → ζ o ≠ 0 →
      InjectiveCondition_9 S.E (fun l => i₀ ((ζ o)⁻¹ * ζ l) * j₀ nonnegativeStarIdentity) fun l => (x o)⁻¹ * x l * x o := by
    intro p x o hp hx ho
    have hZp : Z.Specialises S.E p := GConditionCondition.specialisesInProof_3 S hZImpl S.E p
    have hξ := hζ.smul (inv_ne_zero ho)
    have hx' := hp.smul (inv_ne_zero hx)
    have hs1 := (LogForms.Point.aevalEqZero_5 (b := o) hξ hx' (by simp [ho]) (by simp [hx])).1 hZp
    have J := (injectiveCondition_2 hs1).evalEqZero i₀ j₀ h₀ (injectiveConditionGtC (x o))
    have J' := J.aeval (fun l : Fin (S.r + 1) => X (Sum.inl l) * X (Sum.inr ()))
    simpa using J'
  have J := (honeImpl p x b hp hx hb).evalEqZero i₁ i₁' h₁ (honeImpl q y b' hq hy hb')
  have e1 : (Sum.elim (fun l => i₁ (j₀ nonnegativeStarIdentity) * ((i₁.comp i₀) (ζ l) / (i₁.comp i₀) (ζ b)))
      fun l => i₁' (j₀ nonnegativeStarIdentity) * ((i₁'.comp i₀) (ζ l) / (i₁'.comp i₀) (ζ b'))) =
      Sum.elim (fun l => i₁ (i₀ ((ζ b)⁻¹ * ζ l) * j₀ nonnegativeStarIdentity)) fun l => i₁' (i₀ ((ζ b')⁻¹ * ζ l) * j₀ nonnegativeStarIdentity) := by
    funext v
    rcases v with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr, AlgHom.comp_apply, map_mul, map_inv₀] <;> ring
  have e2 : Sum.elim x y = Sum.elim (fun l => (x b)⁻¹ * x l * x b) fun l => (y b')⁻¹ * y l * y b' := by
    funext v
    rcases v with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> field_simp
  rw [e1, e2]
  exact J.aevalIdentityMapZero_2

end PointConditionCondition_4
end Corollaries.LogCotangent
