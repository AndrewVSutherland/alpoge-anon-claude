import P.ShafarevichVarieties.HypersurfaceFiniteness.ExplicitBounds
import P.ShafarevichVarieties.HypersurfaceFiniteness.AnalyticAtGtPolynomial
set_option autoImplicit false

namespace SmoothHypersurfaces
open MvPolynomial Arithmetic Arithmetic.Hyperbolic Filter Topology

theorem algebraMapCharZeroMap : PolynomialMvPolynomialCondition → SpaceIsOpenCondition → SubmonoidCondition_3 → MvPolynomialDerivationCondition → CharZeroIsAlgebraicCondition → SubalgebraIsFractionRingCondition_3 := by
  intro sh differentiableAtGtTop evalEqFderiv evalEqDivX uniformPointsSucc k E ι _ _ _ _ _ p A _ τ δ ξ u finsuppAntidiagIffDegree fg hMeasurableConditionIdentity_4 hδ ex hIsTranscendenceBasisEqBy_2
  have := (algebraMap k ℂ).charZero
  choose D' hD' using ex
  obtain ⟨D, hD⟩ := (uniformPointsSucc k E).2.1 p ξ hIsTranscendenceBasisEqBy_2.1
  have d' : ∀ a b, D' a (τ b) = if a = b then 1 else 0 := fun a b => by rw [← hD', hδ]; split_ifs <;> rfl
  have f1 : ∀ j x, D j x = ∑ i, D' i x * D j (τ i) := fun j => ((uniformPointsSucc k E).2.2 E).2 p _ D' hMeasurableConditionIdentity_4 d' (D j)
  have f2 : ∀ i x, D' i x = ∑ j, D j x * D' i (ξ j) := fun i => ((uniformPointsSucc k E).2.2 E).2 p ξ D hIsTranscendenceBasisEqBy_2 hD (D' i)
  obtain ⟨s, hs⟩ := (Subalgebra.fg_top A).2 fg
  obtain ⟨t, Δ, Z, hZImpl, hS⟩ := evalEqFderiv k E (ι ⊕ (s ⊕ Fin p × s) ⊕ Fin p × Fin p ⊕ Fin p × Fin p) p ξ
    (Sum.elim u (Sum.elim (Sum.elim (fun a => a.1.1) fun q => D q.1 q.2.1.1) (Sum.elim (fun q => D q.1 (τ q.2)) fun q => D' q.1 (ξ q.2)))) finsuppAntidiagIffDegree hIsTranscendenceBasisEqBy_2
  let v := Polynomial.aevalTower (aeval ξ : MvPolynomial (Fin p) k →ₐ[k] E) t
  let e := fun q : Space p × ℂ => Polynomial.aevalTower (aeval q.1 : MvPolynomial (Fin p) k →ₐ[k] ℂ) q.2
  have eeImpl : ∀ q S, e q S = derivationInProof_2 (polynomialMvPolynomial_8 S) q := fun q S => hMap_26.polynomialEqMvPolynomial S q.1 q.2
  have comapIffValuation_3 : v (Polynomial.C Δ) = aeval ξ Δ := Polynomial.aevalTower_C _ _ _
  have mvPolynomialInProof_20 : ∀ q, e q (Polynomial.C Δ) = eval q.1 Z.metricStrictBound := fun q => (Polynomial.aevalTower_C _ _ _).trans (by rw [hZImpl.1, eval_map, aeval_def])
  obtain ⟨R, hR, pt⟩ := hMap_26.detLog v (c := Polynomial.C Δ) (comapIffValuation_3 ▸ (map_ne_zero_iff _ hIsTranscendenceBasisEqBy_2.1).2 fun z => Z.powNeZero_2 (by rw [hZImpl.1, z, map_zero]))
  rw [comapIffValuation_3] at hR pt
  have pt' : ∀ q ∈ Z.pts, ∃ ev : R →ₐ[k] ℂ, ∀ (x : R) (n : ℕ) S, v S = aeval ξ Δ ^ n * x → ev x = e q S / e q (Polynomial.C Δ) ^ n := fun q hq => by
    obtain ⟨P, hP, -, natDegreeBound⟩ := hZImpl.2.1
    refine pt (e q) (fun S z => ?_) (mvPolynomialInProof_20 q ▸ hq.2)
    obtain ⟨T, rfl⟩ := (natDegreeBound S).1 z
    rw [map_mul, eeImpl, ← hP, hq.1, zero_mul]
  have : Nonempty (R →ₐ[k] ℂ) := (sh p 0 0 Z fun _ => 0).1.elim fun q hq => (pt' q hq).nonempty
  choose! ev logHeightLeFinrank using pt'
  have matrixInProof_60 := fun i => (hR _).2 ⟨1, (hS i).imp fun S h => h.trans (congrArg (· * _) (pow_one _).symm)⟩
  have h : A ≤ R := fun x hx => (Algebra.adjoin_le (S := R.comap A.val) fun a ha => matrixInProof_60 (.inr (.inl (.inl ⟨a, ha⟩)))) (hs.ge (Algebra.mem_top (x := ⟨x, hx⟩)))
  have one : ∀ q ∈ Z.pts, ∀ (x : R) S, subalgebraMetric ξ t S = aeval ξ Δ * x → ev q x = derivationInProof_2 (polynomialMvPolynomial_8 S) q / eval q.1 Z.metricStrictBound := fun q hq x S a => by
    rw [logHeightLeFinrank q hq x 1 S (by rw [pow_one]; exact a), pow_one, mvPolynomialInProof_20, eeImpl]
  have z0 : ∀ S, v S = aeval ξ Δ ^ 0 * subalgebraMetric ξ t S := fun S => by rw [pow_zero, one_mul]; rfl
  refine ⟨t, Δ, Z, R, h, ev, hZImpl, fun i => ⟨matrixInProof_60 (.inl i), hS (.inl i)⟩, fun S => ⟨(hR _).2 ⟨0, S, z0 S⟩, fun q hq => ?_⟩, fun U σ hU => ?_⟩
  · exact (logHeightLeFinrank q hq ⟨_, (hR _).2 ⟨0, S, z0 S⟩⟩ 0 S (z0 S)).trans (by rw [pow_zero, div_one, eeImpl])
  have analyticAtGtPolynomial : ∀ a, AnalyticOnNhd ℂ (fun y => ev (y, σ y) a) U := fun a y hy => by
    obtain ⟨n, S, b⟩ := (hR a).1 a.2
    have hAevalTowerC := ((differentiableAtGtTop p U hU.1).1 σ hU.2.1).1 y hy
    have ne : e (y, σ y) (Polynomial.C Δ) ^ n ≠ 0 := pow_ne_zero n ((mvPolynomialInProof_20 (y, σ y)).trans_ne (hU.2.2 y hy).2)
    exact ((hMap_26.analyticAtGtPolynomial S hAevalTowerC).div ((hMap_26.analyticAtGtPolynomial (Polynomial.C Δ) hAevalTowerC).pow n) ne).congr (mem_of_superset (hU.1.mem_nhds hy) fun z hz => (logHeightLeFinrank _ (hU.2.2 z hz) a n S b).symm)
  let V : Fin p → Fin p → R := fun j i => ⟨D j (τ i), matrixInProof_60 (.inr (.inr (.inl (j, i))))⟩
  let W : Fin p → Fin p → R := fun i j => ⟨D' i (ξ j), matrixInProof_60 (.inr (.inr (.inr (i, j))))⟩
  refine ⟨analyticAtGtPolynomial, fun y => .of fun j i => ev (y, σ y) (V j i), hMap_26.mvPolynomialEqSubtype fun j i => (analyticAtGtPolynomial (V j i)).continuousOn, fun y hy => ⟨?_, fun a j => ?_⟩⟩
  · exact hMap_26.matrixNeZero_6 _ V W fun i l => (f2 i (τ l)).symm.trans (d' i l)
  · refine hMap_26.aevalEqPolynomial (fun y => (ev (y, σ y)).comp (Subalgebra.inclusion h)) δ (fun i => ev (y, σ y) (V j i)) (tendstoGtAtTop_3 j) 
      (fun a => (analyticAtGtPolynomial (Subalgebra.inclusion h a) y hy).differentiableAt) hs (fun a ha => ?_) a
    obtain ⟨S, b⟩ := hS (.inr (.inl (.inl ⟨a, ha⟩)))
    obtain ⟨S', b'⟩ := hS (.inr (.inl (.inr (j, ⟨a, ha⟩))))
    have c : (fun y => ev (y, σ y) (Subalgebra.inclusion h a)) =ᶠ[𝓝 y] fun z => derivationInProof_2 (polynomialMvPolynomial_8 S) (z, σ z) / eval z Z.metricStrictBound :=
      mem_of_superset (hU.1.mem_nhds hy) fun z hz => one _ (hU.2.2 z hz) (Subalgebra.inclusion h a) S b
    have r : ((∑ i, V j i * Subalgebra.inclusion h (δ i a) : R) : E) = D j a :=
      (hMap_26.integralBound _ _).trans ((f1 j a).trans (Finset.sum_congr rfl fun i _ => congrArg (· * D j (τ i)) (hD' i a).symm)).symm
    refine (DFunLike.congr_fun (c.fderiv_eq (𝕜 := ℂ)) (tendstoGtAtTop_3 j)).trans ((evalEqDivX k E p ξ t Δ Z (D j) j a S S' hZImpl (fun i => (hD j i).trans (if_congr eq_comm rfl rfl)) b b' U σ hU y hy).trans
      ((one _ (hU.2.2 y hy) (∑ i, V j i * Subalgebra.inclusion h (δ i a)) S' (b'.trans (congrArg (aeval ξ Δ * ·) r.symm))).symm.trans ?_))
    simp only [map_sum, map_mul, AlgHom.comp_apply]
end SmoothHypersurfaces
