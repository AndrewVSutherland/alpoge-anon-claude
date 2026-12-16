module
public import P.EffectiveFaltingsCosets.RegularPowerSeries.DerivationEqMvPowerSeries
public import P.EffectiveFaltingsCosets.RegularPowerSeries.AlgebraMapIdentity5

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem mvPowerSeriesEqZero_3 [CharZero F] (hx : Arithmetic.V.EffectiveForm.AevalPderivCondition T mvPolynomialInProof_19 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0) (pointSubmodule : Fin (r + 1) → ι)
    (cUImpl : Fin d → T → MvPowerSeries T F)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (mvPowerSeriesConstantCoeff_4 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (mvPowerSeriesPderiv_3 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, cUImpl j t * MvPowerSeries.pderiv t f))
    (ψ : subalgebraMvPowerSeries x w →ₐ[F] intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule)
    (hψ : ∀ f, (ψ f : FractionRingMvPowerSeriesCarrier F d) = algebraMap _ (FractionRingMvPowerSeriesCarrier F d) (Φ f)) {c : ℕ}
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, RegAt x w (Q i))
    (mvPowerSeriesPderiv_2 : ∀ i j, ∑ t, cUImpl j t * MvPowerSeries.pderiv t (Q i) = 0)
    (D : Derivation (AlgebraicClosure F) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule)) (i : Fin c) :
    ∑ t : T, D (ψ ⟨w t, regAt (t : ι)⟩) *
      ψ ⟨MvPowerSeries.pderiv t (Q i), (hQ i).evalGt_2 hx hw0 hwTImpl hw t⟩ = 0 := by
  have hsum := regAtIdentity hx hw0 hwTImpl hw ψ (D.restrictScalars F) ⟨Q i, hQ i⟩
  have hconst : ψ ⟨Q i, hQ i⟩ = algebraMap (AlgebraicClosure F) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule)
      (algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff (Q i))) :=
    algebraMapIdentity_113 pointSubmodule cUImpl Φ mvPowerSeriesConstantCoeff_4 mvPowerSeriesPderiv_3 ψ hψ ⟨Q i, hQ i⟩ fun j => mvPowerSeriesPderiv_2 i j
  simp only [Derivation.coe_restrictScalars] at hsum
  rw [hconst, Derivation.map_algebraMap] at hsum
  exact hsum.symm

theorem subtypeMvPowerSeriesEq (hx : Arithmetic.V.EffectiveForm.AevalPderivCondition T mvPolynomialInProof_19 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0) (pointSubmodule : Fin (r + 1) → ι)
    (cUImpl : Fin d → T → MvPowerSeries T F) (hcU : ∀ j t, RegAt x w (cUImpl j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : subalgebraMvPowerSeries x w →ₐ[F] intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule)
    (Θ : Fin d → Derivation (AlgebraicClosure F) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule))
    (hΘ : ∀ j f, Θ j (ψ f) = ψ ⟨∑ t, cUImpl j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
      regAt_2 (hcU j) fun t =>
        (regAtIff.mp f.2).evalGt_2 hx hw0 hwTImpl hw t⟩) (j : Fin d) (t : T) :
    Θ j (ψ ⟨w t, regAt (t : ι)⟩) = ψ ⟨cUImpl j t, hcU j t⟩ := by
  classical
  rw [hΘ j]
  congr 1
  apply Subtype.ext
  change ∑ s, cUImpl j s * MvPowerSeries.pderiv s (w t) = cUImpl j t
  have hMvPowerSeriesIdentity_3 : ∀ s : T, MvPowerSeries.pderiv s (w t) = if t = s then 1 else 0 := by
    intro s
    rw [hwTImpl t, map_add, Derivation.map_algebraMap, zero_add]
    split_ifs with h
    · subst h
      exact MvPowerSeries.pderiv_X_self
    · exact MvPowerSeries.pderiv_X_of_ne h
  simp only [hMvPowerSeriesIdentity_3, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem matrixNeZero_44 (hx : Arithmetic.V.EffectiveForm.AevalPderivCondition T mvPolynomialInProof_19 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0) (pointSubmodule : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : subalgebraMvPowerSeries x w →ₐ[F] intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule) {c : ℕ} (C : Fin c ⊕ Fin d ≃ T)
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, RegAt x w (Q i))
    (mvPowerSeriesConstantCoeff_6 : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0) :
    (Matrix.of fun i j =>
      ψ ⟨MvPowerSeries.pderiv (C (.inl j)) (Q i), (hQ i).evalGt_2 hx hw0 hwTImpl hw (C (.inl j))⟩).det
      ≠ 0 := by
  let M : Matrix (Fin c) (Fin c) (subalgebraMvPowerSeries x w) := Matrix.of fun i j =>
    ⟨MvPowerSeries.pderiv (C (.inl j)) (Q i), (hQ i).evalGt_2 hx hw0 hwTImpl hw (C (.inl j))⟩
  have hM : MvPowerSeries.constantCoeff (M.det : MvPowerSeries T F) ≠ 0 := by
    rw [show (M.det : MvPowerSeries T F) = (subalgebraMvPowerSeries x w).val.toRingHom M.det from rfl,
      RingHom.map_det]
    exact mvPowerSeriesConstantCoeff_6
  have hNeInProof : ψ M.det ≠ 0 := by
    intro h0
    have hinv : RegAt x w (M.det : MvPowerSeries T F)⁻¹ := RegAt.fderivIdentity hw0 M.det.2 hM
    have hunit : M.det * ⟨_, hinv⟩ = 1 := Subtype.ext (MvPowerSeries.mul_inv_cancel _ hM)
    have himage := congrArg ψ hunit
    rw [map_mul, h0, zero_mul, map_one] at himage
    exact zero_ne_one himage
  change ((ψ : subalgebraMvPowerSeries x w →+* intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule).mapMatrix M).det ≠ 0
  rwa [← RingHom.map_det]

end Corollaries.GeneratedCotangent
