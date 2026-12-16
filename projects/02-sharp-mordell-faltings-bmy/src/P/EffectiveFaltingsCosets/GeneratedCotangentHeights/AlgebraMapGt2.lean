module
public import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.Derivation
public import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.DerivationEqZero
public import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.AlgebraMapGt3
public import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.AlgebraMapGt

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial GeneratedCotangent

theorem LogForms.algebraMapGt_6 (errInProof_15 : CharZeroDerivationCondition_9)
    {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {carrierInProof_17 : Type}
    {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} (ω : LogForms ρ) (hω : ω.Closed)
    (hD : GeneratedCotangent.IntermediateFieldAdjoinCondition_2 g θ _ ω.mvPolynomialInProof_64)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1))
    (hzo : z o = 1) (hΛ : ω.Λ o = ∅) {ι : Type} [Fintype ι] (T : Finset ι)
    (mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : Arithmetic.V.EffectiveForm.AevalPderivCondition T mvPolynomialInProof_19 x) (m : ℕ)
    (hm : ∀ i ∉ T, Arithmetic.V.EffectiveForm.Bounded m (mvPolynomialInProof_19 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (pointSubmodule : Fin (r + 1) → ι) (realInProof_69 : ι) (hxc : ∀ l, x (pointSubmodule l) = z l) (hAlgebraMapIdentity_14 : x realInProof_69 = algebraMap k F θ)
    (hcov : ∀ i, i = realInProof_69 ∨ ∃ l, i = pointSubmodule l)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0) (hAlgebraMapIdentity_13 : w realInProof_69 = algebraMap F (MvPowerSeries T F) (x realInProof_69))
    (Z : IsAlgClosedCharZeroCondition_2 k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (hOIdentity_2 : Z.o = o) (mvPowerSeries_47 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (pointSubmodule l)))
    (hmaxIdx : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (aevalInProof_85 : ∀ i, aeval Z.ξ (ρ i) = 0) (I₀ : Fin Z.n → Fin ω.g)
    (hI₀ : Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω.mvPolynomialInProof_64 a (Z.D i)) I₀ ≠ 0)
    (hnew : ∀ h : MvPolynomial ι ℤ, Arithmetic.V.EffectiveForm.Bounded (EffectiveFormImpl.effectiveForm m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    (hnot : ¬ (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω.mvPolynomialInProof_64 a (Z.D i)) I / Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω.mvPolynomialInProof_64 a (Z.D i)) I₀))
        (Z.ξ l))) :
    ω.ArithmeticActionCondition fun l => algebraMap F (AlgebraicClosure F) (z l) := by
  classical
  have hinj : Function.Injective
      (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) :=
    IsFractionRing.injective _ _
  have he : Function.Injective e := (e : Z.K →+* FractionRing (MvPowerSeries T F)).injective
  have hZImpl : ω.AevalCondition Z.o Z.ξ := ⟨by rw [hOIdentity_2]; exact hΛ, Z.one, aevalInProof_85⟩
  have hnot' : ¬ ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Z.matrixIdentity_3 ω.mvPolynomialInProof_64 I₀))) (Z.ξ l) :=
    hnot
  obtain ⟨c, d, R, C, hd, hμK, hkerImpl, mvPolynomialInProof_1021⟩ :=
    derivationEqZero_7 (ω := ω.mvPolynomialInProof_64) (Z := Z) errInProof_15 (ω.mvPolynomialIdentity_204 hω Z hZImpl) I₀ hI₀ hnot'
  have hform := algebraMapIdentity_145 ω.mvPolynomialInProof_64 o Z T w pointSubmodule e hOIdentity_2 mvPowerSeries_47 ν hmaxIdx
  have hf₀ : mvPowerSeries_12 ω.mvPolynomialInProof_64 o w pointSubmodule ν I₀ ≠ 0 := by
    intro h
    apply hI₀
    apply he
    rw [algebraMapIdentity_124 ω.mvPolynomialInProof_64 o Z T w pointSubmodule e hOIdentity_2 mvPowerSeries_47 ν hmaxIdx, h, map_zero, map_zero]
  have h₀ := mvPowerSeriesNeZero_2 ω.mvPolynomialInProof_64 hD o T mvPolynomialInProof_19 x hx m hm hcard hgm pointSubmodule realInProof_69 hAlgebraMapIdentity_14 w hw0
    hwTImpl hw hAlgebraMapIdentity_13 hnew ν I₀ hf₀
  have infinitePlaceInProof_41 := fun I => matrixIdentityEqAlgebraMap ω.mvPolynomialInProof_64 o Z T w pointSubmodule e hOIdentity_2 mvPowerSeries_47 ν hmaxIdx I₀ I h₀
  have hμ0 : (Matrix.of fun i j =>
      MvPowerSeries.pderiv (ν (C (.inl j))) (mvPowerSeries_14 ω.mvPolynomialInProof_64 o w pointSubmodule ν I₀ (R i))).det ≠ 0 := by
    intro h
    apply hμK
    apply he
    rw [map_zero, AlgHom.map_det]
    have hM : e.mapMatrix (Matrix.of fun i j => Z.D (C (.inl j)) (Z.matrixIdentity_3 ω.mvPolynomialInProof_64 I₀ (R i))) =
        (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))).mapMatrix
          (Matrix.of fun i j =>
            MvPowerSeries.pderiv (ν (C (.inl j))) (mvPowerSeries_14 ω.mvPolynomialInProof_64 o w pointSubmodule ν I₀ (R i))) := by
      ext i j
      exact hmaxIdx _ _ _ (infinitePlaceInProof_41 _)
    rw [hM, ← RingHom.map_det, h, map_zero]
  have hμ := mvPowerSeriesNeZero ω.mvPolynomialInProof_64 hD o T mvPolynomialInProof_19 x hx m hm hcard hgm pointSubmodule realInProof_69
    hAlgebraMapIdentity_14 w hw0 hwTImpl hw hAlgebraMapIdentity_13 hnew ν I₀ h₀ R (fun j => ν (C (.inl j))) hμ0
  obtain ⟨P, V, cUImpl, hcU, hV, hAevalIdentity_26, hAddBound_24⟩ :=
    mvPowerSeriesIdentity_13 ω.mvPolynomialInProof_64 o Z T mvPolynomialInProof_19 x hx w hw0 hwTImpl hw pointSubmodule e ν hmaxIdx I₀ hform infinitePlaceInProof_41 h₀ R C hkerImpl hμ
  obtain ⟨hcomm, hconst⟩ := mvPolynomialInProof_1021 P V hAevalIdentity_26 hAddBound_24
  have hcoefImpl := mvPowerSeriesIdentity_12 Z T w pointSubmodule e mvPowerSeries_47 realInProof_69 hcov x hwTImpl hAlgebraMapIdentity_13 V cUImpl hV hcomm
  let U : Fin d → Derivation F (MvPowerSeries T F) (MvPowerSeries T F) :=
    fun j => ∑ t, cUImpl j t • MvPowerSeries.pderiv t
  have hU (j : Fin d) (f : MvPowerSeries T F) : U j f = ∑ t, cUImpl j t * MvPowerSeries.pderiv t f := by
    simp [U]
  have hUc : ∀ i j f, U i (U j f) = U j (U i f) := pderivInProof_3 cUImpl hcoefImpl
  let ε : MvPowerSeries T F →ₐ[F] AlgebraicClosure F :=
    { (algebraMap F (AlgebraicClosure F)).comp MvPowerSeries.constantCoeff with
      commutes' := fun a => by simp [MvPowerSeries.algebraMap_apply] }
  obtain ⟨Φ, mvPowerSeriesConstantCoeff_4, mvPowerSeriesPderiv_3⟩ := mvPowerSeriesIdentity_8 U hUc ε
  have mvPowerSeriesPderiv_2 : ∀ i j, ∑ t, cUImpl j t * MvPowerSeries.pderiv t (mvPowerSeries_14 ω.mvPolynomialInProof_64 o w pointSubmodule ν I₀ (R i)) = 0 := by
    intro i j
    apply hinj
    rw [← hV j _ _ (infinitePlaceInProof_41 _), hAevalIdentity_26, map_zero, map_zero]
  have hP : ∀ i j, ∑ t, cUImpl j t * mvPowerSeries_9 ω.mvPolynomialInProof_64 o w pointSubmodule (P i) t = if i = j then 1 else 0 := by
    intro i j
    apply hinj
    rw [← algebraMapIdentity_133 ω.mvPolynomialInProof_64 o Z T w pointSubmodule e hOIdentity_2 mvPowerSeries_47 (V j) (cUImpl j) (hV j), hAddBound_24]
    split_ifs <;> simp
  have hκ : ∀ i j a,
      ∑ t, cUImpl i t * MvPowerSeries.pderiv t (∑ t', cUImpl j t' * mvPowerSeries_9 ω.mvPolynomialInProof_64 o w pointSubmodule a t') = 0 := by
    intro i j a
    apply hinj
    rw [← hV i _ _ (algebraMapIdentity_133 ω.mvPolynomialInProof_64 o Z T w pointSubmodule e hOIdentity_2 mvPowerSeries_47 (V j) (cUImpl j) (hV j) a), hconst,
      map_zero, map_zero]
  have hAevalGt_3 : ∀ i, aeval (fun l => w (pointSubmodule l)) (ρ i) = 0 := by
    intro i
    apply hinj
    have h1 := MvPolynomial.comp_aeval_apply (fun l => w (pointSubmodule l))
      (IsScalarTower.toAlgHom k (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) (ρ i)
    have h2 := MvPolynomial.comp_aeval_apply Z.ξ e (ρ i)
    rw [IsScalarTower.coe_toAlgHom'] at h1
    rw [map_zero, h1, ← map_zero e, ← aevalInProof_85 i, h2]
    simp only [mvPowerSeries_47]
  have hwo : w (pointSubmodule o) = 1 := by
    apply hinj
    rw [map_one, ← mvPowerSeries_47, ← hOIdentity_2, Z.one, map_one]
  exact ω.algebraMapGt_8 z o hzo hΛ T mvPolynomialInProof_19 x hx pointSubmodule realInProof_69 hxc hcov w hw0 hwTImpl hw hAlgebraMapIdentity_13 hwo hAevalGt_3 hd (C.trans ν)
    cUImpl hcU Φ (fun f => mvPowerSeriesConstantCoeff_4 f) (fun j f => by rw [mvPowerSeriesPderiv_3, hU])
    (fun i => mvPowerSeries_14 ω.mvPolynomialInProof_64 o w pointSubmodule ν I₀ (R i))
    (fun i => regAtPointSubmodule_2 ω.mvPolynomialInProof_64 o hx hw0 hwTImpl hw pointSubmodule ν I₀ (R i) h₀) mvPowerSeriesPderiv_2 hμ P hP hκ

end Corollaries.LogCotangent
