import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting NumberField
open scoped ENNReal

namespace Arithmetic.GeneralTypeModels

variable {L K : Type} [Field L] [Field K] [Algebra L K]

section Transport
variable {K' : Type} [Field K'] [Algebra L K'] (e : K' ≃ₐ[L] K)

theorem LocalRingCondition.comapSubmodule {X : Model L K} {Y : Model L K'} (h : ∀ b, ∃ c, ∀ a, a ∈ Y.chartImpl c ↔ e a ∈ X.chartImpl b)
    {O : ValuationSubring K} (hO : LocalRingCondition X O) : LocalRingCondition Y (O.comap (e : K' →+* K)) := by
  obtain ⟨hNeInProof, b, q, hq⟩ := hO
  obtain ⟨c, hc⟩ := h b
  let φ : Y.chartImpl c →+* X.chartImpl b :=
    ((e : K' →+* K).comp (Y.chartImpl c).val.toRingHom).codRestrict (X.chartImpl b) fun a => (hc a).1 a.2
  refine ⟨fun ht => hNeInProof (eq_top_iff.2 fun a _ => ?_), c, PrimeSpectrum.comap φ q, Set.ext fun w => ?_⟩
  · have : e.symm a ∈ O.comap (e : K' →+* K) := ht ▸ trivial
    simpa [ValuationSubring.mem_comap] using this
  · change e w ∈ (O : Set K) ↔ _
    rw [hq]
    constructor
    · rintro ⟨s, hs, hw⟩
      refine ⟨⟨e.symm s, (hc _).2 (by simp)⟩, fun hm => hs ?_, (hc _).2 (by simpa using hw)⟩
      have hφ : φ ⟨e.symm s, (hc _).2 (by simp)⟩ = s := Subtype.ext (e.apply_symm_apply s)
      exact hφ ▸ hm
    · rintro ⟨s, hs, hw⟩
      exact ⟨φ s, hs, by have := (hc _).1 hw; rwa [map_mul] at this⟩

def injectiveIdentity_2 (X : Model L K) : Model L K' where
  M := X.M
  x i := e.symm (X.x i)
  x_zero := by rw [X.x_zero, map_one]
  x_ne b := (map_ne_zero _).2 (X.x_ne b)
  adjoin_x := by
    have h := IntermediateField.adjoin_map L (Set.range X.x) (e.symm : K →ₐ[L] K')
    rw [X.adjoin_x, ← Set.range_comp] at h
    exact eq_top_iff.2 fun a _ => h ▸ ⟨e a, trivial, e.symm_apply_apply a⟩

theorem injectiveIdentityIffChart (X : Model L K) (b : Fin (X.M + 1)) (a : K') :
    a ∈ (injectiveIdentity_2 e X).chartImpl b ↔ e a ∈ X.chartImpl b := by
  have h : (injectiveIdentity_2 e X).chartImpl b = (X.chartImpl b).map (e.symm : K →ₐ[L] K') := by
    have h₁ : (fun i => e.symm (X.x i) / e.symm (X.x b)) = (e.symm : K →ₐ[L] K') ∘ fun i => X.x i / X.x b :=
      funext fun i => (map_div₀ e.symm _ _).symm
    change Algebra.adjoin L (Set.range fun i => e.symm (X.x i) / e.symm (X.x b)) = (Algebra.adjoin L _).map _
    rw [AlgHom.map_adjoin, h₁, Set.range_comp]
  rw [h, Subalgebra.mem_map]
  exact ⟨fun ⟨c, hc, hca⟩ => by simpa [← hca] using hc, fun ha => ⟨e a, ha, e.symm_apply_apply a⟩⟩

theorem LocalRingCondition.injectiveIdentity_2 {X : Model L K} {O : ValuationSubring K} (hO : LocalRingCondition X O) :
    LocalRingCondition (injectiveIdentity_2 e X) (O.comap (e : K' →+* K)) :=
  hO.comapSubmodule (Y := GeneralTypeModels.injectiveIdentity_2 e X) e fun b => ⟨b, injectiveIdentityIffChart e X b⟩

end Transport

section sumsTailGt
variable [CharZero L] {E : IntermediateField L K} (e : E ≃ₐ[L] K) (he : ∀ a, e a = a)
include he

theorem isRegularOn_4 (differentials : MvPolynomialPosHomogeneousTrueData) (chain : MvPolynomialReflMoveIntegerCases) {n m : ℕ} {τ : Fin n → E} {g : E}
    (hτ : IsTranscendenceBasis L τ) {W : ValuationSubring E} (h : IsRegularOn L n m
      (W.comap (e.symm : K →+* E) : Set K) (existsSubalgebraAlgebraicIndependent L m (fun i => (τ i : K)) (g : K))) :
    IsRegularOn L n m (W : Set E) (existsSubalgebraAlgebraicIndependent L m τ g) := by
  obtain ⟨hSpanGtWithLp, -, logHeightLeFinrank⟩ := differentials L K n
  obtain ⟨D, hD⟩ := hSpanGtWithLp (fun i => (τ i : K)) (hτ.1.map' (f := E.val) Subtype.val_injective)
  obtain ⟨ev, logHeightLeFinrank⟩ := logHeightLeFinrank m D
  have honeImpl : adjugateEqPerm D (fun i => (τ i : K)) = 1 := by
    rw [adjugateEqPerm, show (Matrix.of fun a i => D a (τ i)) = 1 from Matrix.ext fun a i => by simp [hD, Matrix.one_apply],
      Matrix.det_one]
  obtain ⟨t, c, y, hc, hy, hsum⟩ := h
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  choose j hj hj' using fun s r => chain L K E n τ (fun l => e.symm (y s r l)) hτ
  have hj₁ : ∀ s r, adjugateEqPerm D (y s r) = j s r := fun s r => by simpa only [hs, honeImpl, mul_one] using hj' s r D
  have hvalImpl := congrArg ev hsum
  simp only [existsSubalgebraAlgebraicIndependent, map_smul, map_sum, logHeightLeFinrank, honeImpl, hj₁, smul_eq_mul, Finset.prod_const_one, mul_one] at hvalImpl
  have hcoefImpl : g = ∑ s, e.symm (c s) * ∏ r, j s r := e.injective (by simpa [he, hs] using hvalImpl)
  refine ⟨t, fun s => e.symm (c s), fun s r l => e.symm (y s r l), hc, hy, ?_⟩
  simp only [existsSubalgebraAlgebraicIndependent, smul_smul, hj, MultilinearMap.map_smul_univ, hcoefImpl, Finset.sum_smul]

theorem injectiveIdentity_18 (differentials : MvPolynomialPosHomogeneousTrueData) (chain : MvPolynomialReflMoveIntegerCases) {X : Model L K}
    {μ : ValuationSubring K → ℝ≥0∞} {n m : ℕ} {τ : Fin n → E} {g : E} (hτ : IsTranscendenceBasis L τ)
    (h : ValuationConditionIsRegularOn X μ (existsSubalgebraAlgebraicIndependent L m (fun i => (τ i : K)) (g : K))) :
    ValuationConditionIsRegularOn (injectiveIdentity_2 e X) (arithmeticInProof_52 X μ E) (existsSubalgebraAlgebraicIndependent L m τ g) := by
  intro W hW
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  obtain ⟨u, a, hu, hle, hreg⟩ := h _ (hW.comapSubmodule e.symm fun b => ⟨b, fun a => by
    rw [injectiveIdentityIffChart e X b, e.apply_symm_apply]⟩)
  refine ⟨e.symm u, a, ⟨(map_ne_zero _).2 hu.1, fun w => ?_⟩, le_trans ?_ hle, ?_⟩
  · have := hu.2 (e w)
    rw [comapIffValuation_15, comapIffValuation_11] at this
    simpa using this
  · refine add_le_add le_rfl (ENNReal.div_le_div_left (le_iInf fun O => le_iInf fun r => le_iInf fun h => ?_) _)
    obtain rfl : W.comap (e.symm : K →+* E) = O := by
      ext w
      rw [← h.2.1]
      change (e.symm w : K) ∈ O ↔ _
      rw [hs]
    exact le_mul_of_one_le_left' (by exact_mod_cast h.2.aIdentity)
  · rw [existsSubalgebraAlgebraicIndependent, smul_smul] at hreg ⊢
    refine isRegularOn_4 e he differentials chain hτ ?_
    rwa [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hs]

omit [CharZero L] in
theorem injectiveIdentity_13 (X : Model L K) : ComapAlgebraMapCondition_3 X (injectiveIdentity_2 e X) := fun O hO => Or.inr <| by
  have h : algebraMap E K = (e : E →+* K) := RingHom.ext fun a => (he a).symm
  rw [h]
  exact hO.injectiveIdentity_2 e

omit [CharZero L] in
theorem ProjectivizationAevalCondition.subsetAlgebraMap {X : Model L K} {G : MvPolynomial (Fin (X.M + 1)) L} {F : Type} [Field F] [Algebra F L]
    {P : Set (Fin (X.M + 1) → F)} (h : ProjectivizationAevalCondition X (injectiveIdentity_2 e X) G P) : ProjectivizationAevalCondition_2 G P := by
  refine Set.Finite.subset h fun Q hQ => ?_
  obtain ⟨y, hy, c, hc⟩ := hQ.2
  refine ⟨hQ.1, y, hy, 1, fun i : Fin (X.M + 1) => C c * .X i, algebraMap L K c, fun i : Fin (X.M + 1) =>
    ⟨(isHomogeneous_X L i).C_mul c, ?_, ?_⟩⟩
  · rw [map_mul, aeval_C, aeval_X, ← he]
    exact congrArg _ (e.apply_symm_apply _).symm
  · rw [map_mul, aeval_C, aeval_X]
    exact (congrFun hc i).symm

end sumsTailGt

theorem intermediateFieldTopEquiv (differentials : MvPolynomialPosHomogeneousTrueData) (chain : MvPolynomialReflMoveIntegerCases) (baseFieldInProof_3 : CharZeroModelCondition_15)
    (integralExistsLift_2 : CharZeroModelCondition_5) (finite : CharZeroModelCondition_17) (rings : NumberFieldFinitePlaceCondition_23) : CharZeroModelCondition_20 := by
  intro L K _ _ _ _ X Δ n hn hΔ ⟨m, ω, hω, hreg⟩
  obtain ⟨E, e, he⟩ : ∃ (E : IntermediateField L K) (e : E ≃ₐ[L] K), ∀ a, e a = a :=
    ⟨⊤, IntermediateField.topEquiv, fun _ => rfl⟩
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  obtain ⟨τ, hτ⟩ := hΔ.1
  choose f hf using fun i => ((differentials L K n).2.1 τ hτ).2 m (ω i)
  have hτ' : IsTranscendenceBasis L fun i => e.symm (τ i) := e.symm.isTranscendenceBasis hτ
  have hTendstoEqBy : IndependentRatiosPrimeSpectrum Δ n m (fun i => (e.symm (τ i) : K)) fun i => (e.symm (f i) : K) :=
    ⟨hn, by simpa only [hs, ← hf] using hω, fun i b q hq => (hΔ.2.2.2 b q hq).imp fun z => Exists.imp fun ι hz =>
      ⟨hz, baseFieldInProof_3 L K X Δ n n m E _ _ _ b q z ι hΔ (injectiveIdentity_13 e he X) hτ'
        (injectiveIdentity_18 e he differentials chain hτ' (by simpa only [hs, ← hf] using hreg i)) hq hz⟩⟩
  obtain ⟨G, g, hG, evalAlgebraMapInProof_5, hfin⟩ := finite L K X Δ n m E (injectiveIdentity_2 e X) _ _ hΔ.2.1 ⟨_, hτ'⟩
    ((integralExistsLift_2 L K X Δ n n m _ _ hΔ).1 hTendstoEqBy)
  refine ⟨G, g, hG, fun h0 => evalAlgebraMapInProof_5 ?_, fun F _ _ _ S => ?_, fun F _ _ _ T hF => (hfin F T hF).subsetAlgebraMap e he⟩
  · exact (comp_aeval_apply X.x (e.symm : K →ₐ[L] E) G).symm.trans
      ((congrArg (e.symm : K →ₐ[L] E) h0).trans (map_zero _))
  · obtain ⟨T, -, hT⟩ := rings F S
    exact ((hfin F T (intermediateFieldInProof_74 F)).subsetAlgebraMap e he).subset fun Q hQ =>
      ⟨hQ.1, hQ.2.imp fun y hy => ⟨hT L K X Δ y hy.1, hy.2⟩⟩

end Arithmetic.GeneralTypeModels
