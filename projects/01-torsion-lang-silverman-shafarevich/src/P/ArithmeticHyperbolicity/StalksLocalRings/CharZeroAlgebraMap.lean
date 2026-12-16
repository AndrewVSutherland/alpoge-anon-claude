import P.ArithmeticHyperbolicity.StalksLocalRings.MvPolynomialEqAlgebraMap
import P.ArithmeticHyperbolicity.StalksLocalRings.FinitePlaceLeValue
import P.ArithmeticHyperbolicity.StalksLocalRings.PtsSpace
import P.ArithmeticHyperbolicity.StalksLocalRings.AddGtLinearMap
import P.ArithmeticHyperbolicity.StalksLocalRings.MvPolynomial2

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory

variable {k : Type} [Field k] [Algebra k ℂ] {N : ℕ}

omit [Algebra k ℂ] in
theorem sumIdentity_650 {K : Type} [Field K] [Algebra k K] {ι : Type} (t : Finset ι) (c : ι → K)
    (w : ι → DerivationCarrier k K) (y : K) :
    arithmeticHyperbolic_3 (∑ i ∈ t, c i • w i) y = ∑ i ∈ t, c i * arithmeticHyperbolic_3 (w i) y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [arithmeticHyperbolic_3]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [arithmeticHyperbolic_3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    ring

theorem mvPolynomialEqAeval_11 (y : Fin N → ℂ) (F : MvPolynomial (Fin N) k) :
    MvPolynomial.eval y (map (algebraMap k ℂ) F) = aeval y F := by
  rw [MvPolynomial.eval_map, aeval_def]

end Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory

namespace Arithmetic.Hyperbolic.Log

open XNePrimeSpectrumTheory

theorem charZeroAlgebraMap_4 : ArithmeticHyperbolicCondition_54 := by
  intro extInProof_5 _ hPointSubmoduleBound flatAlgebraMap k K _ _ _ _ Y₀ Y n s d g hK hg differentiableOnEqExp
  have : CharZero k := (algebraMap k ℂ).charZero
  choose hsmImpl b₀ hb₀ hloc using fun b => SmoothChartCondition_3.local differentiableOnEqExp b
  have hS : UltrafilterTendstoTendstoCharZero Y₀ Y g d n b₀ := ⟨hK, hg, hsmImpl, hb₀, hloc⟩
  obtain ⟨D⟩ := finitePlaceLeValue hS hPointSubmoduleBound flatAlgebraMap
  obtain ⟨C₀, G, hG, hEvalNeZero, hC₀⟩ := mvPolynomialEqAlgebraMap_15 Y hK hsmImpl
  have hpts : ∀ y ∈ C₀.pts, y ≠ 0 ∧ ∀ (F : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ),
      F.IsHomogeneous e → aeval Y.x F = 0 → aeval y F = 0 := fun y hy => (hC₀ y).1 hy
  have hMvPolynomialMemPts : ∀ i l, ∃ A : Fin D.S → MvPolynomial (Fin (Y.M + 1)) ℂ, ∀ y ∈ C₀.pts,
      MvPolynomial.eval y (∑ j, map (algebraMap k ℂ) (D.σ i j) *
        pderiv j (map (algebraMap k ℂ) (D.B l))) =
      MvPolynomial.eval y (∑ l', A l' * map (algebraMap k ℂ) (D.B l')) := by
    intro i l
    obtain ⟨A, hA, hAx⟩ := D.comapBound i l
    refine ⟨fun l' => map (algebraMap k ℂ) (A l'), fun y hy => ?_⟩
    have hH : (∑ j, D.σ i j * pderiv j (D.B l) - ∑ l', A l' * D.B l').IsHomogeneous
        (D.e + D.eB - 1) := by
      have h1 := D.oneBound_16
      have h2 := D.hOneLeEB
      refine IsHomogeneous.sub ?_ ?_
      · refine IsHomogeneous.sum _ _ _ fun j _ => ?_
        have := (D.isHomogeneousInProof_13 i j).mul ((D.isHomogeneousInProof_17 l).pderiv (i := j))
        convert this using 1
        omega
      · refine IsHomogeneous.sum _ _ _ fun l' _ => ?_
        have := (hA l').mul (D.isHomogeneousInProof_17 l')
        convert this using 1
        omega
    have := (hpts y hy).2 _ _ hH (by rw [map_sub, hAx, sub_self])
    rw [map_sub, sub_eq_zero] at this
    have e1 : (∑ j, map (algebraMap k ℂ) (D.σ i j) * pderiv j (map (algebraMap k ℂ) (D.B l))) =
        map (algebraMap k ℂ) (∑ j, D.σ i j * pderiv j (D.B l)) := by
      simp only [map_sum, map_mul, pderiv_map]
    have e2 : (∑ l', map (algebraMap k ℂ) (A l') * map (algebraMap k ℂ) (D.B l')) =
        map (algebraMap k ℂ) (∑ l', A l' * D.B l') := by
      simp only [map_sum, map_mul]
    rw [e1, e2, mvPolynomialEqAeval_11, mvPolynomialEqAeval_11]
    exact this
  let C : Pair (Y.M + 1) n :=
    { toCone := C₀, R := D.R, P := D.P, s := D.S, e := D.e, k := D.kf
      field := fun i l => map (algebraMap k ℂ) (D.σ i l)
      value := fun i a => map (algebraMap k ℂ) (D.θ i a)
      euler := fun a => map (algebraMap k ℂ) (D.u a)
      boundaryFrom := fun l => map (algebraMap k ℂ) (D.B l)
      degrees := ⟨fun i l => (D.isHomogeneousInProof_13 i l).map _, fun i a => (D.isHomogeneousInProof_23 i a).map _,
        fun a => (D.isHomogeneousInProof_19 a).map _⟩
      comapBound := hMvPolynomialMemPts
      fibre := ptsSpace extInProof_5 hS D C₀ G hG hEvalNeZero hC₀ }
  refine ⟨C, fun a => (D.ω a).comp (LinearMap.inl K _ _), fun a => D.ω a (0, 1),
    ⟨hC₀, D.σ, D.θ, D.u, fun i l => rfl, fun i a => rfl, fun a => ⟨rfl, (D.mulEqOne_37 a).symm⟩, ?_⟩,
    addGtLinearMap hS D, ?_⟩
  · intro E
    obtain ⟨c, hc⟩ := sumIdentity_348 hS D E
    refine ⟨c, fun l => ?_, fun a => ?_⟩
    · have := congrArg (fun w : DerivationCarrier k K => arithmeticHyperbolic_3 w (Y.x l)) hc
      simp only [sumIdentity_650] at this
      simp only [D.hAevalIdentity]
      rw [this]
      simp [arithmeticHyperbolic_3]
    · rw [show ((D.ω a).comp (LinearMap.inl K _ _)) E = D.ω a (E, 0) from rfl, ← hc, map_sum]
      simp only [D.hAevalIdentity_2, map_smul, smul_eq_mul]
      rfl
  · rintro y ⟨hy, hB⟩
    exact mvPolynomialNeAeval_4 hS D y (hpts y hy).2 (hpts y hy).1 hB

end Arithmetic.Hyperbolic.Log
