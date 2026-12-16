import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

namespace uniformPoints_91

theorem emptyIffIsRegularOn {L K : Type} [Field L] [Field K] [Algebra L K] (X : Model L K)
    {p m : ℕ} (O : ValuationSubring K) (ω : PluriForm L K p m) :
    (ModelCountSizeEqnData.empty X).RelIndexCondition O ω ↔ IsRegularOn L p m (O : Set K) ω := by
  classical
  constructor
  · rintro ⟨t, c, z, lab, hlab, hc, rfl⟩
    have hnone : ∀ a e i, lab a e i = none := fun a e i => by
      rcases lab a e i with _ | j
      · rfl
      · exact j.elim0
    have hz : ∀ a e i, O.valuation (z a e i) = 1 := fun a e i => by
      have h := hlab a e i
      rw [hnone] at h
      exact h
    have hc' : ∀ a, O.valuation (c a) ≤ 1 := fun a => by
      have h := hc a
      simpa [hnone, ModelCountSizeEqnData.empty] using h
    refine ⟨t, fun a => c a / ∏ e, ∏ i, z a e i, z, fun a => ?_, fun a e i => ?_, rfl⟩
    · rw [SetLike.mem_coe, ← ValuationSubring.valuation_le_one_iff]
      simp [map_div₀, map_prod, hz, hc']
    · rw [SetLike.mem_coe, ← ValuationSubring.valuation_le_one_iff, hz]
  · rintro ⟨t, c, z, hc, hz, rfl⟩
    let z' : Fin t → Fin m → Fin p → K := fun a e i =>
      if O.valuation (z a e i) = 1 then z a e i else 1 + z a e i
    have hz' : ∀ a e i, O.valuation (z' a e i) = 1 := by
      intro a e i
      simp only [z']
      split_ifs with h
      · exact h
      · have hle : O.valuation (z a e i) ≤ 1 :=
          (ValuationSubring.valuation_le_one_iff _ _).2 (hz a e i)
        exact Valuation.map_one_add_of_lt _ (lt_of_le_of_ne hle h)
    have hD : ∀ a e, wedgeD L p (z' a e) = wedgeD L p (z a e) := by
      intro a e
      unfold wedgeD
      congr 1
      funext i
      simp only [z']
      split_ifs <;> simp
    have hNeInProof : ∀ a, (∏ e, ∏ i, z' a e i) ≠ 0 := by
      intro a
      refine Finset.prod_ne_zero_iff.2 fun e _ => Finset.prod_ne_zero_iff.2 fun i _ => ?_
      intro h0
      have h1 := hz' a e i
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have hc' : ∀ a, O.valuation (c a) ≤ 1 := fun a =>
      (ValuationSubring.valuation_le_one_iff _ _).2 (hc a)
    refine ⟨t, fun a => c a * ∏ e, ∏ i, z' a e i, z', fun _ _ _ => none, fun a e i => hz' a e i,
      fun a => ?_, ?_⟩
    · simp [ModelCountSizeEqnData.empty, map_mul, map_prod, hz', hc']
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_div_assoc, div_self (hNeInProof a), mul_one]
      simp only [hD]

theorem emptyEqOne_3 {L K : Type} [Field L] [Field K] [Algebra L K] (X : Model L K) :
    valuationLevel (ModelCountSizeEqnData.empty X) = 1 := by
  funext O
  simp [valuationLevel, ModelCountSizeEqnData.empty]

theorem emptyInProof_6 (hP : DepthSizeDepthCondition) {L K : Type} [Field L] [CharZero L] [Field K]
    [Algebra L K] (X : Model L K) (n : ℕ) (hn : HasTrdeg L K n) (hX : SmoothChartCondition X) :
    HasTrdegWeightCondition (ModelCountSizeEqnData.empty X) n := by
  refine ⟨hn, hX, fun j => j.elim0, fun b q hq => ?_⟩
  obtain ⟨z, hz⟩ := hP L K X n b q hn hX hq
  exact ⟨z, fun j => j.elim0, ⟨hz, fun j => j.elim0, fun j => j.elim0⟩⟩

theorem existsIndependentRatiosValuation (hSO : CharZeroModelCondition_12) (hP : DepthSizeDepthCondition) (hT : ModelHasTrdegCondition_2)
    (hbasisInProof : CharZeroModelCondition_23) (adicAbvInProof : CharZeroModelCondition_5) (hdInProof : CharZeroModelCondition_7) {L K : Type} [Field L]
    [CharZero L] [Field K] [Algebra L K] (X₀ : Model L K) (E : IntermediateField L K)
    (hE : ModelHasTrdegCondition_3 E) :
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      IndependentRatios L p m (fun i => existsSubalgebraAlgebraicIndependent L m τ (f i)) ∧ ∀ i (O : ValuationSubring K),
        (∀ a : L, algebraMap L K a ∈ O) → IsRegularOn L p m (O : Set K) (existsSubalgebraAlgebraicIndependent L m τ (f i)) := by
  obtain ⟨X, hX, -⟩ := hSO L K X₀
  obtain ⟨n, hn⟩ := hT L K ⟨X₀⟩
  have pairInProof_27 := emptyInProof_6 hP X n hn hX
  have hB := hbasisInProof L K X E hE
  obtain ⟨rEPred_3, p, -, hMaxEqBy, -⟩ := id hB
  obtain ⟨m, τ, f, eReal_10⟩ := ((hdInProof L K X (ModelCountSizeEqnData.empty X) n pairInProof_27).2 E p rEPred_3 hMaxEqBy).1 hB
  have hF := (adicAbvInProof L K X (ModelCountSizeEqnData.empty X) n p m _ _ pairInProof_27).1 eReal_10
  exact ⟨p, m, _, _, hF.1, hF.2.1, fun i O hO => (emptyIffIsRegularOn X O _).1 (hF.2.2 i O hO)⟩

theorem existsIntermediateField_4 (hR : CharZeroIntermediateFieldCondition_23) (hbasisInProof_2 : CharZeroModelCondition_10) (uniformPoints_4 : FractionRingSubalgebraOpensCarrier)
    {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K] (X₀ : Model L K) (p m : ℕ)
    (τ : Fin p → K) (f : Fin (p + 1) → K) (hp : 0 < p)
    (hind : IndependentRatios L p m (fun i => existsSubalgebraAlgebraicIndependent L m τ (f i)))
    (hreg : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
      IsRegularOn L p m (O : Set K) (existsSubalgebraAlgebraicIndependent L m τ (f i))) :
    ∃ E : IntermediateField L K, IsAlgebraicCondition_6 E ∧ ModelHasTrdegCondition_3 E := by
  have hSLeUniv : ∀ X : Model L K, (ModelCountSizeEqnData.empty X).IndependentRatiosValuationSubring m τ f := fun X =>
    ⟨hp, hind, fun i O hO => (emptyIffIsRegularOn X O _).2 (hreg i O hO)⟩
  obtain ⟨E, τ₀, f₀, rEPred_3, hconn, hbasis, hτ, hf⟩ := uniformPoints_4 L K X₀ (ModelCountSizeEqnData.empty X₀) p m τ f (hSLeUniv X₀)
  have e1 : (fun a => (τ₀ a : K)) = τ := funext hτ
  have e2 : (fun i => (f₀ i : K)) = f := funext hf
  refine ⟨E, hconn, rEPred_3, p, hp, ⟨τ₀, hbasis⟩, fun X' Y _ _ _ =>
    ⟨m, fun i => existsSubalgebraAlgebraicIndependent L m τ₀ (f₀ i), ?_, fun i => ?_⟩⟩
  · refine (hR L K E p m τ₀ f₀ hbasis.1).2 ?_
    have e3Impl : (fun i => existsSubalgebraAlgebraicIndependent L m (fun a => (τ₀ a : K)) (f₀ i : K)) =
        fun i => existsSubalgebraAlgebraicIndependent L m τ (f i) := by
      funext i
      rw [e1, hf]
    rw [e3Impl]
    exact hind
  · have hF : (ModelCountSizeEqnData.empty X').IndependentRatiosValuationSubring m (fun a => (τ₀ a : K)) (fun i => (f₀ i : K)) := by
      rw [e1, e2]
      exact hSLeUniv X'
    have h := hbasisInProof_2 L K X' (ModelCountSizeEqnData.empty X') p m E Y τ₀ f₀ ⟨τ₀, hbasis⟩ hF i
    rw [emptyEqOne_3] at h
    exact h

end uniformPoints_91

open uniformPoints_91 in
theorem uniformPoints_91 : ArithmeticCondition_375 := by
  intro hSO hP hT hR hbasisInProof_2 uniformPoints_4 hbasisInProof adicAbvInProof hdInProof L K _ _ _ _ hNeInProof
  obtain ⟨X₀⟩ := hNeInProof
  have hA := fun E hE => existsIndependentRatiosValuation hSO hP hT hbasisInProof adicAbvInProof hdInProof X₀ E hE
  have hB := fun p m τ f hp hind hreg => existsIntermediateField_4 hR hbasisInProof_2 uniformPoints_4 X₀ p m τ f hp hind hreg
  refine ⟨⟨fun hs hF => ?_, fun hAddBound_16 E _ hg => hAddBound_16 (hA E hg)⟩, ⟨fun hs E hg => ?_, fun h E _ => h E⟩⟩
  · obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hF
    obtain ⟨E, hc, hg⟩ := hB p m τ f hp hind hreg
    exact hs E hc hg
  · obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hA E hg
    obtain ⟨E', hc, hg'⟩ := hB p m τ f hp hind hreg
    exact hs E' hc hg'

end Arithmetic.GeneralTypeModels
