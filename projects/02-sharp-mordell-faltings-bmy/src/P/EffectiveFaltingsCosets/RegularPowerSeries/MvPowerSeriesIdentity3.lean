module
public import P.EffectiveFaltingsCosets.RegularPowerSeries.RegAtPointSubmodule
public import P.EffectiveFaltingsCosets.RegularPowerSeries.AlgebraMapIdentity
public import P.EffectiveFaltingsCosets.RegularPowerSeries.MvPowerSeriesInverse
public import P.EffectiveFaltingsCosets.RegularPowerSeries.AlgebraMapIdentity3


@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

theorem mvPowerSeriesIdentity_17 {k : Type} [Field k] [NumberField k] {r : ℕ} {carrierInProof_17 : Type}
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
    ∃ (V' : Fin d → Derivation ℚ Z.K Z.K) (comapIffValuation : Fin d → T → MvPowerSeries T F),
      (∀ j t, RegAt x w (comapIffValuation j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V' j y) = algebraMap _ _ (∑ t, comapIffValuation j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j a, e (Z.natDegreeIdentity ω a (V' j)) =
        algebraMap _ _ (∑ t, comapIffValuation j t * mvPowerSeries_9 ω o w pointSubmodule a t)) ∧
      (∀ j I, V' j (Z.matrixIdentity_3 ω I₀ I) = 0) ∧
      ∀ j j', comapIffValuation j (ν (C (.inr j'))) = if j = j' then 1 else 0 := by
  classical
  let A : Matrix (Fin c) (Fin c ⊕ Fin d) Z.K := Matrix.of fun i b => Z.D (C b) (Z.matrixIdentity_3 ω I₀ (R i))
  let M : Matrix (Fin c) (Fin c ⊕ Fin d) (MvPowerSeries T F) :=
    Matrix.of fun i b => MvPowerSeries.pderiv (ν (C b)) (mvPowerSeries_14 ω o w pointSubmodule ν I₀ (R i))
  have phiInProof_4 : ∀ i b, e (A i b) = algebraMap _ _ (M i b) := fun i b => hmaxIdx _ _ _ (infinitePlaceInProof_41 _)
  have hDimIdentity_2 : ∀ i b, RegAt x w (M i b) := fun i b =>
    RegAt.evalGt_2 hx hw0 hwTImpl hw (regAtPointSubmodule_2 ω o hx hw0 hwTImpl hw pointSubmodule ν I₀ (R i) h₀) _
  let SubmoduleCompletionIterateCondition : Matrix (Fin c) (Fin c) Z.K := Matrix.of fun i j => A i (.inl j)
  let ExpSpanBoundCondition : Matrix (Fin c) (Fin c) (MvPowerSeries T F) := Matrix.of fun i j => M i (.inl j)
  have hMvPowerSeries_5 : ∀ i j,
      (e : Z.K →+* FractionRing (MvPowerSeries T F)) (SubmoduleCompletionIterateCondition i j) = algebraMap _ _ (ExpSpanBoundCondition i j) :=
    fun i j => phiInProof_4 i (.inl j)
  have hMvPowerSeriesDistinct : MvPowerSeries.constantCoeff ExpSpanBoundCondition.det ≠ 0 := hμ
  have hIsUnitIdentity_24 : IsUnit ExpSpanBoundCondition.det := isUnitDet_9 hMvPowerSeriesDistinct
  have hDetDistinct_16 : SubmoduleCompletionIterateCondition.det ≠ 0 := detNeZero_14 _ hMvPowerSeries_5 hIsUnitIdentity_24
  have hinv : ∀ i j, e (SubmoduleCompletionIterateCondition⁻¹ i j) = algebraMap _ _ (ExpSpanBoundCondition⁻¹ i j) :=
    algebraMapIdentity_127 _ hMvPowerSeries_5 hIsUnitIdentity_24
  have hRegAtIdentity_4 : ∀ i j, RegAt x w (ExpSpanBoundCondition⁻¹ i j) :=
    RegAt.regAt_3 hw0 (fun i j => hDimIdentity_2 i (.inl j)) hMvPowerSeriesDistinct
  let v : Fin d → Fin c ⊕ Fin d → Z.K := fun j =>
    Sum.elim (-(SubmoduleCompletionIterateCondition⁻¹.mulVec fun i => A i (.inr j))) (Pi.single j 1)
  let U : Fin d → Fin c ⊕ Fin d → MvPowerSeries T F := fun j =>
    Sum.elim (-(ExpSpanBoundCondition⁻¹.mulVec fun i => M i (.inr j))) (Pi.single j 1)
  have hvU : ∀ j b, e (v j b) = algebraMap _ _ (U j b) := by
    intro j b
    rcases b with i | j'
    · simp only [v, U, Sum.elim_inl, Pi.neg_apply, Matrix.mulVec, dotProduct, map_neg, map_sum,
        map_mul, hinv, phiInProof_4]
    · simp only [v, U, Sum.elim_inr, Pi.single_apply]
      split_ifs <;> simp
  have hAevalIdentity_34 : ∀ (p : Prop) [Decidable p],
      RegAt x w (if p then 1 else 0 : MvPowerSeries T F) := fun p _ => by
    simpa [apply_ite] using regAtAlgebraMap (x := x) (w := w) (if p then 1 else 0)
  have hRegAtEqBy : ∀ j b, RegAt x w (U j b) := by
    intro j b
    rcases b with i | j'
    · simp only [U, Sum.elim_inl, Pi.neg_apply, Matrix.mulVec, dotProduct]
      exact (RegAt.mprInProof _ fun l _ => (hRegAtIdentity_4 i l).mul (hDimIdentity_2 l (.inr j))).existsCharZeroIsAlgClosed
    · simpa only [U, Sum.elim_inr, Pi.single_apply] using hAevalIdentity_34 _
  let V' : Fin d → Derivation ℚ Z.K Z.K := fun j => ∑ b, v j b • Z.D (C b)
  let comapIffValuation : Fin d → T → MvPowerSeries T F := fun j t => ∑ b, U j b * (if t = ν (C b) then 1 else 0)
  refine ⟨V', comapIffValuation, ?_, ?_, ?_, ?_, ?_⟩
  · intro j t
    exact RegAt.mprInProof _ fun b _ => (hRegAtEqBy j b).mul (hAevalIdentity_34 _)
  · intro j y Y hy
    exact sumEqAlgebraMap_3 Z (fun b y Y hy => algebraMapIdentity_185 Z hmaxIdx (C b) hy) (hvU j) hy
  · intro j a
    exact sumEqAlgebraMap_5 Z ω (fun b a => algebraMapIdentity_240 Z ω hform a (C b)) (hvU j) a
  · intro j
    refine hkerImpl (V' j) fun i => ?_
    have h := congrFun (mulVecEqZero A hDetDistinct_16 j) i
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at h
    rw [← h]
    simp only [V']
    rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, mul_comm]
    rfl
  · intro j j'
    simp only [comapIffValuation, ν.apply_eq_iff_eq, C.apply_eq_iff_eq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, U, Sum.elim_inr, Pi.single_apply]
    exact if_congr eq_comm rfl rfl

end Corollaries.GeneratedCotangent
