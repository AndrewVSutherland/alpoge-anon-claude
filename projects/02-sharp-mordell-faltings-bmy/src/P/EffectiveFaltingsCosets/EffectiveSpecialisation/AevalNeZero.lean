module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Max
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded

@[expose] public section

namespace Corollaries.GeneratedCotangent.EffectiveFormImpl

open MvPolynomial Arithmetic.V.EffectiveForm

theorem aevalNeZero_12 {G : ℕ → ℕ} (hnorm : SizeCalculus.MvPolynomialAlgOfSizeCondition G) (hetale : SizeCalculus.CharZeroMvPolynomialCondition_2 G)
    (hgen : Field.MvPolynomialSpecialisesCondition) {ι F K : Type} [Fintype ι] [Field F] [Field K] [CharZero K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {x : ι → F} {m : ℕ}
    (hx : AevalPderivCondition T ρ x) (hρ : ∀ i ∉ T, Bounded m (ρ i)) (hcard : Fintype.card ι ≤ m)
    (w : ι → K) (hw : Specialises w x) (hAevalGt_3 : ∀ i ∉ T, aeval w (ρ i) = 0)
    (hind : AlgebraicIndependent ℚ fun t : T => w t)
    (hminImpl : ¬ Exceptional (G (max m (G m))) fun t : T => x t) (h : MvPolynomial ι ℤ)
    (hh : Bounded m h) (hNeInProof : aeval w h ≠ 0) : aeval x h ≠ 0 := by
  intro hzeroImpl
  apply hminImpl
  have hHnorm : AevalPderivCondition T ρ w := hgen ι K F T ρ w x hw hAevalGt_3 hx
  have halg : ∀ l, AlgOfSize (G m) (fun t : T => w t) (w l) :=
    hetale m ι K T ρ w hcard hρ hHnorm
  let E : FieldCharZeroCharZeroQuotData := { K := K, τ := {t // t ∈ T}, y := fun t => w t, indep := hind }
  obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := hnorm E (max m (G m)) ι w Subtype.val h rfl
    (fun l => AlgOfSize.mono (le_max_right _ _) (halg l)) (Bounded.mono (le_max_left _ _) hh) hNeInProof
  exact ⟨H, hH0, boundedDegree_138, hAevalIdentity_5 F x hw hzeroImpl⟩

end Corollaries.GeneratedCotangent.EffectiveFormImpl
