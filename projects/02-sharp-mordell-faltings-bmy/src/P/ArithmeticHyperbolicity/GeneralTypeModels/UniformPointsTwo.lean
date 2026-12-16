import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

theorem pIdentity_73 {L E : Type} [Field L] [Field E] [Algebra L E] {p p' : ℕ}
    (h : HasTrdeg L E p) (h' : HasTrdeg L E p') : p = p' := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨s', hs'⟩ := h'
  have := hs.cardinalMk_eq hs'
  simpa using this

theorem algebraicIndependent_59 {L K : Type} [Field L] [Field K] [Algebra L K]
    {E : IntermediateField L K} {p : ℕ} {τ : Fin p → E}
    (h : AlgebraicIndependent L fun a => (τ a : K)) : AlgebraicIndependent L τ :=
  (AlgHom.algebraicIndependent_iff E.val Subtype.val_injective).mp h

theorem iffHpPIdentity (hD : MvPolynomialPosHomogeneousTrueData) (hAlgebraMapMemO : CharZeroModelCondition_14) (twoInProof_9 : CharZeroModelCondition_2)
    (toSInProof : CharZeroIntermediateFieldCondition_23) (hTB : CharZeroModelCondition_15) (uniformPoints_4 : CharZeroModelCondition_10) (adicAbvInProof : CharZeroModelCondition_5)
    {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K) (Δ : ModelCountSizeEqnData X)
    (n : ℕ) (hΔ : HasTrdegWeightCondition Δ n) (E : IntermediateField L K) (p : ℕ) (hE : Nonempty (Model L E))
    (hp : HasTrdeg L E p) : ModelHasTrdegCondition_4 Δ E ↔ ∃ (m : ℕ) (τ : Fin p → E)
      (f : Fin (p + 1) → E), IndependentRatiosPrimeSpectrum Δ n m (fun i => (τ i : K)) fun i => (f i : K) := by
  constructor
  · rintro ⟨-, p', hHpDistinct, hp', hbig⟩
    obtain rfl := pIdentity_73 hp hp'
    obtain ⟨Y, hY, natCastNeTop⟩ := twoInProof_9 L K X E hΔ.2.1 hE
    obtain ⟨m, ω, hω, hplImpl⟩ := hbig Y hY
    obtain ⟨τ, hτ⟩ := hp
    have hpowImpl := ((hD L E p).2.1 τ hτ).2 m
    choose f hf using fun i => hpowImpl (ω i)
    have hMatrixIdentity_112 : (fun i => existsSubalgebraAlgebraicIndependent L m τ (f i)) = ω := funext fun i => (hf i).symm
    refine ⟨m, τ, f, hHpDistinct, (toSInProof L K E p m τ f hτ.1).1 (hMatrixIdentity_112 ▸ hω), fun i b q hq => ?_⟩
    obtain ⟨z, ι, hz⟩ := hΔ.2.2.2 b q hq
    have hi : ValuationConditionIsRegularOn Y (arithmeticInProof_52 X (valuationLevel Δ) E) (existsSubalgebraAlgebraicIndependent L m τ (f i)) := by
      rw [← hf i]; exact hplImpl i
    exact ⟨z, ι, hz, hTB L K X Δ n p m E Y τ (f i) b q z ι hΔ natCastNeTop hτ hi hq hz⟩
  · rintro ⟨m, τ, f, hf⟩
    have hSLeUniv := (adicAbvInProof L K X Δ n p m _ _ hΔ).1 hf
    have hind : AlgebraicIndependent L τ :=
      algebraicIndependent_59 (hAlgebraMapMemO L K X Δ p m _ _ hSLeUniv).1
    exact ⟨hE, p, hf.1, hp, fun Y _ => ⟨m, fun i => existsSubalgebraAlgebraicIndependent L m τ (f i),
      (toSInProof L K E p m τ f hind).2 hf.2.1, uniformPoints_4 L K X Δ p m E Y τ f hp hSLeUniv⟩⟩

theorem uniformPointsTwo : ArithmeticCondition_483 := by
  intro hD hAlgebraMapMemO twoInProof_9 toSInProof hTB uniformPoints_4 uniformPoints_277 adicAbvInProof L K _ _ _ _ X Δ n hΔ
  have two := iffHpPIdentity hD hAlgebraMapMemO twoInProof_9 toSInProof hTB uniformPoints_4 adicAbvInProof X Δ n hΔ
  refine ⟨⟨fun hs => ?_, fun hno => ?_⟩, two⟩
  · rintro ⟨p, m, τ, f, hf⟩
    have hSLeUniv := (adicAbvInProof L K X Δ n p m τ f hΔ).1 hf
    obtain ⟨E, τ₀, f₀, hE, hc, isSymmInProof_32, hτ, hf₀⟩ := uniformPoints_277 L K X Δ p m τ f hSLeUniv
    have e1 : (fun i => (τ₀ i : K)) = τ := funext hτ
    have e2 : (fun i => (f₀ i : K)) = f := funext hf₀
    refine hs E hc ((two E p hE ⟨τ₀, isSymmInProof_32⟩).2 ⟨m, τ₀, f₀, ?_⟩)
    rw [e1, e2]
    exact hf
  · intro E _ hE
    obtain ⟨hEImpl, p, -, hp, -⟩ := id hE
    obtain ⟨m, τ, f, h⟩ := (two E p hEImpl hp).1 hE
    exact hno ⟨p, m, _, _, h⟩

end Arithmetic.GeneralTypeModels
