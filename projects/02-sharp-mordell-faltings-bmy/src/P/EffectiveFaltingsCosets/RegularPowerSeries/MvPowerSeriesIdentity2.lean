module
public import P.EffectiveFaltingsCosets.RegularPowerSeries.MvPowerSeriesIdentity3
public import P.EffectiveFaltingsCosets.RegularPowerSeries.InjectiveNeZero
public import P.EffectiveFaltingsCosets.RegularPowerSeries.MvPowerSeriesIdentity

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

theorem mvPowerSeriesIdentity_13 {k : Type} [Field k] [NumberField k] {r : ℕ} {carrierInProof_17 : Type}
    {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} (ω : MvPolynomialHomogeneousIsData_2 ρ) (o : Fin (r + 1)) (Z : IsAlgClosedCharZeroCondition_2 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} [Fintype ι] (T : Finset ι)
    (mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : Arithmetic.V.EffectiveForm.AevalPderivCondition T mvPolynomialInProof_19 x)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0) (pointSubmodule : Fin (r + 1) → ι)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (hmaxIdx : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (I₀ : Fin Z.n → Fin ω.g)
    (hform : ∀ a s, e (Z.natDegreeIdentity ω a (Z.D s)) = algebraMap _ _ (mvPowerSeries_9 ω o w pointSubmodule a (ν s)))
    (infinitePlaceInProof_41 : ∀ I, e (Z.matrixIdentity_3 ω I₀ I) = algebraMap _ _ (mvPowerSeries_14 ω o w pointSubmodule ν I₀ I))
    (h₀ : MvPowerSeries.constantCoeff (mvPowerSeries_12 ω o w pointSubmodule ν I₀) ≠ 0) {c d : ℕ}
    (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n)
    (hkerImpl : ∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.matrixIdentity_3 ω I₀ (R i)) = 0) →
      ∀ I, δ (Z.matrixIdentity_3 ω I₀ I) = 0)
    (hμ : MvPowerSeries.constantCoeff (Matrix.of fun i j =>
      MvPowerSeries.pderiv (ν (C (.inl j))) (mvPowerSeries_14 ω o w pointSubmodule ν I₀ (R i))).det ≠ 0) :
    ∃ (P : Fin d → Fin ω.g) (V : Fin d → Derivation ℚ Z.K Z.K)
      (cUImpl : Fin d → T → MvPowerSeries T F),
      (∀ j t, RegAt x w (cUImpl j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V j y) = algebraMap _ _ (∑ t, cUImpl j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j I, V j (Z.matrixIdentity_3 ω I₀ I) = 0) ∧
      ∀ i j, Z.natDegreeIdentity ω (P i) (V j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨V', comapIffValuation, hcvImpl, hV', mvPowerSeries_52, matrixIdentity_1352, hδ⟩ := mvPowerSeriesIdentity_17 ω o Z T mvPolynomialInProof_19 x hx w hw0 hwTImpl hw
    pointSubmodule e ν hmaxIdx I₀ hform infinitePlaceInProof_41 h₀ R C hkerImpl hμ
  obtain ⟨P, hP⟩ := injectiveNeZero
    (fun a t => MvPowerSeries.constantCoeff (mvPowerSeries_9 ω o w pointSubmodule a t)) I₀ ν
    (by rw [mvPowerSeries_12, RingHom.map_det] at h₀; exact h₀) C
    (fun j t => MvPowerSeries.constantCoeff (comapIffValuation j t)) (fun j j' => by rw [hδ]; split_ifs <;> simp)
  refine ⟨P, mvPowerSeriesIdentity_15 ω o Z T mvPolynomialInProof_19 x hx w hw0 hwTImpl hw pointSubmodule e I₀ V' comapIffValuation hcvImpl hV' mvPowerSeries_52
    matrixIdentity_1352 P ?_⟩
  rw [RingHom.map_det]
  convert hP using 2
  ext i j
  simp [map_sum]

end Corollaries.GeneratedCotangent
