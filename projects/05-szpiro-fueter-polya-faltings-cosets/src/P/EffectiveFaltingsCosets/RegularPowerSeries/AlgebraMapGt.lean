module
public import P.EffectiveFaltingsCosets.RegularPowerSeries.PointSubmoduleEqSum
public import P.EffectiveFaltingsCosets.RegularPowerSeries.LiftKaehlerDifferentialEqPoint
public import P.EffectiveFaltingsCosets.RegularPowerSeries.FinrankEqD
public import P.EffectiveFaltingsCosets.RegularPowerSeries.FinrankEqD2
public import P.EffectiveFaltingsCosets.RegularPowerSeries.AlgebraMapIdentity2
public import P.EffectiveFaltingsCosets.RegularPowerSeries.AevalEqZero
public import P.EffectiveFaltingsCosets.RegularPowerSeries.EvalEqZero

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

theorem algebraMapGt_8 {k : Type} [Field k] {r : ℕ} {carrierInProof_17 : Type}
    {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} (ω : MvPolynomialHomogeneousIsData_2 ρ) {F : Type} [Field F] [CharZero F]
    [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1)) (hzo : z o = 1) {ι : Type} [Fintype ι]
    (T : Finset ι) (mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : Arithmetic.V.EffectiveForm.AevalPderivCondition T mvPolynomialInProof_19 x) (pointSubmodule : Fin (r + 1) → ι) (realInProof_69 : ι) (hxc : ∀ l, x (pointSubmodule l) = z l)
    (hcov : ∀ i, i = realInProof_69 ∨ ∃ l, i = pointSubmodule l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0) (hAlgebraMapIdentity_13 : w realInProof_69 = algebraMap F (MvPowerSeries T F) (x realInProof_69))
    (hwo : w (pointSubmodule o) = 1) (hAevalGt_3 : ∀ i, aeval (fun l => w (pointSubmodule l)) (ρ i) = 0) {c d : ℕ} (hd : 0 < d)
    (C : Fin c ⊕ Fin d ≃ T) (cUImpl : Fin d → T → MvPowerSeries T F)
    (hcU : ∀ j t, RegAt x w (cUImpl j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (mvPowerSeriesConstantCoeff_4 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (mvPowerSeriesPderiv_3 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, cUImpl j t * MvPowerSeries.pderiv t f))
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, RegAt x w (Q i))
    (mvPowerSeriesPderiv_2 : ∀ i j, ∑ t, cUImpl j t * MvPowerSeries.pderiv t (Q i) = 0)
    (mvPowerSeriesConstantCoeff_6 : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0)
    (P : Fin d → Fin ω.g)
    (hP : ∀ i j, ∑ t, cUImpl j t * mvPowerSeries_9 ω o w pointSubmodule (P i) t = if i = j then 1 else 0)
    (hκ : ∀ i j a,
      ∑ t, cUImpl i t * MvPowerSeries.pderiv t (∑ t', cUImpl j t' * mvPowerSeries_9 ω o w pointSubmodule a t') = 0) :
    ω.ArithmeticActionCondition fun l => algebraMap F (AlgebraicClosure F) (z l) := by
  classical
  obtain ⟨ψ, hψ⟩ := algebraMapIdentity_148 hw0 pointSubmodule realInProof_69 hcov hAlgebraMapIdentity_13 Φ mvPowerSeriesConstantCoeff_4
  obtain ⟨Θ, hΘ⟩ := derivationEqMvPowerSeries hx hw0 hwTImpl hw pointSubmodule cUImpl hcU Φ mvPowerSeriesPderiv_3 ψ hψ
  have hspanImpl := pointSubmoduleEqSum ω o hx hw0 hwTImpl hw pointSubmodule C cUImpl hcU Φ mvPowerSeriesConstantCoeff_4 mvPowerSeriesPderiv_3 ψ hψ
    Θ hΘ Q hQ mvPowerSeriesPderiv_2 mvPowerSeriesConstantCoeff_6 P hP
  have pairInProof_27 := liftKaehlerDifferentialEqPoint ω o hx hw0 hwTImpl hw pointSubmodule cUImpl hcU Φ ψ Θ hΘ
  let v : Fin ω.g → KaehlerDifferential (AlgebraicClosure F) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule) := fun a =>
    ∑ l, aeval (fun l => ψ ⟨w (pointSubmodule l), regAt (pointSubmodule l)⟩)
        (map (algebraMap k (AlgebraicClosure F)) (ω.c a o l)) •
      KaehlerDifferential.D (AlgebraicClosure F) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule)
        (ψ ⟨w (pointSubmodule l), regAt (pointSubmodule l)⟩)
  have hδ : ∀ i j, (Θ j).liftKaehlerDifferential (v (P i)) = if i = j then 1 else 0 := by
    intro i j
    rw [pairInProof_27]
    split_ifs with hij
    · rw [← map_one ψ]
      congr 1
      exact Subtype.ext ((hP i j).trans (by simp [hij]))
    · rw [← map_zero ψ]
      congr 1
      exact Subtype.ext ((hP i j).trans (by simp [hij]))
  have hinj := injectiveGtLiftKaehlerDifferential Θ hspanImpl
  have hfin := finrankEqD_3 Θ hspanImpl (fun i => v (P i)) hδ
  have hconst : ∀ a j, (LinearMap.pi fun j => (Θ j).liftKaehlerDifferential) (v a) j ∈
      Set.range (algebraMap (AlgebraicClosure F) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule)) := by
    intro a j
    rw [LinearMap.pi_apply, pairInProof_27, algebraMapIdentity_113 pointSubmodule cUImpl Φ mvPowerSeriesConstantCoeff_4 mvPowerSeriesPderiv_3 ψ hψ
      ⟨_, regAt_2 (hcU j) fun t => regAtPointSubmodule ω o hx hw0 hwTImpl hw pointSubmodule a t⟩
      fun i => hκ i j a]
    exact ⟨_, rfl⟩
  have hspImpl := finrankEqD_2 (E := AlgebraicClosure F) _ hinj v hconst P
    (fun i j => by rw [LinearMap.pi_apply]; exact hδ i j)
  refine ⟨o, intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule, inferInstance, inferInstance,
    fun l => ψ ⟨w (pointSubmodule l), regAt (pointSubmodule l)⟩, by simp [hzo],
    pointSubmoduleEqOne pointSubmodule o hwo Φ ψ, intermediateFieldEqTop_14 pointSubmodule Φ ψ hψ,
    aevalEqZero_41 pointSubmodule hAevalGt_3 Φ ψ, fun G hG => ?_,
    by rw [hfin]; exact hd, hspImpl.trans hfin.symm⟩
  exact evalEqZero_63 hw0 pointSubmodule z o hzo hxc Φ mvPowerSeriesConstantCoeff_4 ψ hψ G hG

end Corollaries.GeneratedCotangent
