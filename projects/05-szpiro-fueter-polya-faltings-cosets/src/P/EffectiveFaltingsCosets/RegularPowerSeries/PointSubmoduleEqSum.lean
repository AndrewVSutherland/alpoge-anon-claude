module
public import P.EffectiveFaltingsCosets.RegularPowerSeries.RegAtPointSubmodule
public import P.EffectiveFaltingsCosets.RegularPowerSeries.MatrixNeZero
public import P.EffectiveFaltingsCosets.RegularPowerSeries.YEqSum

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ} {x : ι → F}
  {w : ι → MvPowerSeries T F} {r d : ℕ}
variable {k : Type} [Field k] [Algebra k F] {carrierInProof_17 : Type} {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k}

private theorem topIdentity_78 {E L : Type} [Field E] [Field L] [Algebra E L]
    (S : Set L) :
    IntermediateField.adjoin E (((↑) : IntermediateField.adjoin E S → L) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, Set.image_preimage_eq_of_subset]
  exact fun s hs => ⟨⟨s, IntermediateField.subset_adjoin E S hs⟩, rfl⟩

theorem pointSubmoduleEqSum [CharZero F] (ω : MvPolynomialHomogeneousIsData_2 ρ) (o : Fin (r + 1))
    (hx : Arithmetic.V.EffectiveForm.AevalPderivCondition T mvPolynomialInProof_19 x) (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0) (pointSubmodule : Fin (r + 1) → ι) {c : ℕ} (C : Fin c ⊕ Fin d ≃ T)
    (cUImpl : Fin d → T → MvPowerSeries T F) (hcU : ∀ j t, RegAt x w (cUImpl j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (mvPowerSeriesConstantCoeff_4 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (mvPowerSeriesPderiv_3 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, cUImpl j t * MvPowerSeries.pderiv t f))
    (ψ : subalgebraMvPowerSeries x w →ₐ[F] intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule)
    (hψ : ∀ f, (ψ f : FractionRingMvPowerSeriesCarrier F d) = algebraMap _ (FractionRingMvPowerSeriesCarrier F d) (Φ f))
    (Θ : Fin d → Derivation (AlgebraicClosure F) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule))
    (hΘ : ∀ j f, Θ j (ψ f) = ψ ⟨∑ t, cUImpl j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
      regAt_2 (hcU j) fun t =>
        (regAtIff.mp f.2).evalGt_2 hx hw0 hwTImpl hw t⟩)
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, RegAt x w (Q i))
    (mvPowerSeriesPderiv_2 : ∀ i j, ∑ t, cUImpl j t * MvPowerSeries.pderiv t (Q i) = 0)
    (mvPowerSeriesConstantCoeff_6 : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0)
    (P : Fin d → Fin ω.g)
    (hP : ∀ i j, ∑ t, cUImpl j t * mvPowerSeries_9 ω o w pointSubmodule (P i) t = if i = j then 1 else 0)
    (D : Derivation (AlgebraicClosure F) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule)) :
    ∃ a : Fin d → intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule, ∀ m, D m = ∑ j, a j * Θ j m := by
  classical
  let A : Matrix (Fin c) T (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule) := Matrix.of fun i t =>
    ψ ⟨MvPowerSeries.pderiv t (Q i), (hQ i).evalGt_2 hx hw0 hwTImpl hw t⟩
  let u : Fin d → T → intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule := fun j t => ψ ⟨cUImpl j t, hcU j t⟩
  let B : Matrix (Fin d) T (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule) := Matrix.of fun i t =>
    ψ ⟨mvPowerSeries_9 ω o w pointSubmodule (P i) t, regAtPointSubmodule ω o hx hw0 hwTImpl hw pointSubmodule (P i) t⟩
  let y : T → intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule := fun t => D (ψ ⟨w t, regAt (t : ι)⟩)
  have hPointSubmoduleIdentity_3 := subtypeMvPowerSeriesEq hx hw0 hwTImpl hw pointSubmodule cUImpl hcU Φ ψ Θ hΘ
  have hA : (Matrix.of fun i j => A i (C (.inl j))).det ≠ 0 :=
    matrixNeZero_44 hx hw0 hwTImpl hw pointSubmodule Φ ψ C Q hQ mvPowerSeriesConstantCoeff_6
  have hu : ∀ j, A.mulVec (u j) = 0 := by
    intro j
    funext i
    have h := mvPowerSeriesEqZero_3 hx hw0 hwTImpl hw pointSubmodule cUImpl Φ mvPowerSeriesConstantCoeff_4 mvPowerSeriesPderiv_3 ψ hψ Q hQ mvPowerSeriesPderiv_2 (Θ j) i
    simp only [hPointSubmoduleIdentity_3] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, A, u, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hB : ∀ i j, (B.mulVec (u j)) i = if i = j then 1 else 0 := by
    intro i j
    have e : (∑ t, (⟨mvPowerSeries_9 ω o w pointSubmodule (P i) t,
        regAtPointSubmodule ω o hx hw0 hwTImpl hw pointSubmodule (P i) t⟩ : subalgebraMvPowerSeries x w) *
        ⟨cUImpl j t, hcU j t⟩) = if i = j then 1 else 0 := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul]
      rw [Finset.sum_congr rfl fun t _ => mul_comm _ _, hP i j]
      split_ifs <;> simp
    have e' := congrArg ψ e
    simp only [map_sum, map_mul] at e'
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, B, u]
    rw [e']
    split_ifs <;> simp
  have hy : A.mulVec y = 0 := by
    funext i
    have h := mvPowerSeriesEqZero_3 hx hw0 hwTImpl hw pointSubmodule cUImpl Φ mvPowerSeriesConstantCoeff_4 mvPowerSeriesPderiv_3 ψ hψ Q hQ mvPowerSeriesPderiv_2 D i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, A, y, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hyeq := yEqSum C A hA u hu B hB hy
  refine ⟨B.mulVec y, ?_⟩
  set a := B.mulVec y
  let D' : Derivation (AlgebraicClosure F) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule) (intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule) :=
    Derivation.mk'
      { toFun := fun m => ∑ j, a j * Θ j m
        map_add' := fun m m' => by
          simp only [map_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun e m => by
          rw [RingHom.id_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [(Θ j).map_smul, mul_smul_comm] }
      fun p q => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hD' : ∀ m, D' m = ∑ j, a j * Θ j m := fun m => rfl
  have hcoord : ∀ t : T,
      D (ψ ⟨w t, regAt (t : ι)⟩) = D' (ψ ⟨w t, regAt (t : ι)⟩) := by
    intro t
    rw [hD']
    have h := congrFun hyeq t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp only [hPointSubmoduleIdentity_3]
    exact h
  have hreg : ∀ f, D (ψ f) = D' (ψ f) := by
    intro f
    have h1 : D (ψ f) = ∑ t : T, D (ψ ⟨w t, regAt (t : ι)⟩) *
        ψ ⟨MvPowerSeries.pderiv t (f : MvPowerSeries T F),
          (regAtIff.mp f.2).evalGt_2 hx hw0 hwTImpl hw t⟩ :=
      regAtIdentity hx hw0 hwTImpl hw ψ (D.restrictScalars F) f
    have h2 : D' (ψ f) = ∑ t : T, D' (ψ ⟨w t, regAt (t : ι)⟩) *
        ψ ⟨MvPowerSeries.pderiv t (f : MvPowerSeries T F),
          (regAtIff.mp f.2).evalGt_2 hx hw0 hwTImpl hw t⟩ :=
      regAtIdentity hx hw0 hwTImpl hw ψ (D'.restrictScalars F) f
    rw [h1, h2]
    simp only [hcoord]
  have hDD : D = D' := by
    refine dIdentity_13 (topIdentity_78 _) ?_
    rintro s ⟨l, hl⟩
    have hs : s = ψ ⟨w (pointSubmodule l), regAt (pointSubmodule l)⟩ := Subtype.ext (by rw [hψ]; exact hl.symm)
    rw [hs]
    exact hreg _
  intro m
  rw [← hD', ← hDD]

end Corollaries.GeneratedCotangent
