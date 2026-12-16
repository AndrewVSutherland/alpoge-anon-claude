module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MvPowerSeriesConstantCoeff
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MatrixAeval
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Specialise
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.Chart
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LeSelfPowPowPos
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AevalIdentity
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogNonneg

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

private theorem aevalIdentity_656 {k : Type} [Field k] {r : ℕ} (θ : k) {ι : Type}
    (pointSubmodule : Fin (r + 1) → ι) (realInProof_69 : ι) {L : Type} [CommRing L] [Algebra k L] (y : ι → L)
    (hy : y realInProof_69 = algebraMap k L θ) (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval y (rename (fun o : Option (Fin (r + 1)) => o.elim realInProof_69 pointSubmodule) q) =
      aeval (y ∘ pointSubmodule) (specialise θ q) := by
  rw [aeval_rename,
    aevalIdentity_48 θ q (y ∘ fun o : Option (Fin (r + 1)) => o.elim realInProof_69 pointSubmodule) hy]
  rfl

private theorem powLeEffectiveForm_5 {m n : ℕ} (hn : n ≤ m) :
    n * (3 * m + 4 * (m + 1) ^ 2 + n) ≤ EffectiveFormImpl.effectiveForm m := by
  calc n * (3 * m + 4 * (m + 1) ^ 2 + n) ≤ m * (3 * m + 4 * (m + 1) ^ 2 + m) := by gcongr
    _ ≤ (m + 2) ^ 4 := by nlinarith [Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
    _ ≤ EffectiveFormImpl.effectiveForm m := by
      unfold EffectiveFormImpl.effectiveForm
      apply Nat.pow_le_pow_right (by omega)
      calc 4 = 2 ^ 2 := rfl
        _ ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem mvPolynomialEqAeval_14 {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ}
    {carrierInProof_17 : Type} [Fintype carrierInProof_17] {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} (ω : MvPolynomialHomogeneousIsData_2 ρ)
    (hD : IntermediateFieldAdjoinCondition_2 g θ ρ ω) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F)
    (o : Fin (r + 1)) {ι : Type} [Fintype ι] (T : Finset ι) (x : ι → F) (m : ℕ)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (pointSubmodule : Fin (r + 1) → ι) (realInProof_69 : ι)
    (hxc : ∀ l, x (pointSubmodule l) = z l) (hAlgebraMapIdentity_14 : x realInProof_69 = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hAlgebraMapIdentity_13 : w realInProof_69 = algebraMap F (MvPowerSeries T F) (x realInProof_69))
    (Z : IsAlgClosedCharZeroCondition_2 k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (hOIdentity_2 : Z.o = o) (mvPowerSeries_47 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (pointSubmodule l)))
    (hmaxIdx : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (endInProof_3 : MvPolynomial ι ℤ) (N : T → ι → MvPolynomial ι ℤ)
    (hN : ∀ t j, Bounded (4 * (m + 1) ^ 2) (N t j))
    (hDN : ∀ t j, aeval w endInProof_3 * MvPowerSeries.pderiv t (w j) = aeval w (N t j)) :
    ∃ P : (Fin Z.n → Fin ω.g) → MvPolynomial ι ℤ, (∀ I, Bounded (EffectiveFormImpl.effectiveForm m) (P I)) ∧
      (∀ I, e (Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω a (Z.D i)) I) *
          algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w endInProof_3) ^ Z.n =
        algebraMap _ _ (aeval w (P I))) ∧
      ∀ I, aeval x (P I) = aeval x endInProof_3 ^ Z.n * matrixAeval_2 ω z o (mvPowerSeriesConstantCoeff w) pointSubmodule ν I := by
  classical
  have hrgImpl := hD.addLeG
  choose q hqb hq using hD.arithmeticIdentity
  have hAlgebraMapIdentity_200 : w realInProof_69 = algebraMap k (MvPowerSeries T F) θ := by
    rw [hAlgebraMapIdentity_13, hAlgebraMapIdentity_14, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    rfl
  have algebraMapInProof_149 : ∀ a l, aeval w (rename (fun o' : Option (Fin (r + 1)) => o'.elim realInProof_69 pointSubmodule) (q a o l)) =
      aeval (fun l' => w (pointSubmodule l')) (ω.c a o l) := fun a l => by
    have h := aevalIdentity_656 θ pointSubmodule realInProof_69 w hAlgebraMapIdentity_200 (q a o l)
    rw [hq] at h
    convert h using 3 <;> first | exact Subsingleton.elim _ _ | rfl
  have hcx : ∀ a l, aeval x (rename (fun o' : Option (Fin (r + 1)) => o'.elim realInProof_69 pointSubmodule) (q a o l)) =
      aeval z (ω.c a o l) := fun a l => by
    rw [aevalIdentity_656 θ pointSubmodule realInProof_69 x hAlgebraMapIdentity_14, hq, show x ∘ pointSubmodule = z from funext hxc]
  let Q : (Fin Z.n → Fin ω.g) → Matrix (Fin Z.n) (Fin Z.n) (MvPolynomial ι ℤ) := fun I =>
    Matrix.of fun i s => ∑ l,
      rename (fun o' : Option (Fin (r + 1)) => o'.elim realInProof_69 pointSubmodule) (q (I i) o l) * N (ν s) (pointSubmodule l)
  refine ⟨fun I => (Q I).det, fun I => ?_, fun I => ?_, fun I => ?_⟩
  · have hn : Z.n ≤ m := by
      have h := Fintype.card_congr ν
      simp only [Fintype.card_fin, Fintype.card_coe] at h
      exact h ▸ (Finset.card_le_univ T).trans hcard
    have hentry : ∀ i s, Bounded (3 * m + 4 * (m + 1) ^ 2) (Q I i s) := by
      intro i s
      have hsum := Bounded.mprInProof Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
        Bounded.mul (Bounded.mono hgm
          (Bounded.rename (fun o' : Option (Fin (r + 1)) => o'.elim realInProof_69 pointSubmodule) (hqb (I i) o l)))
          (hN (ν s) (pointSubmodule l))
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      exact Bounded.mono (by omega) hsum
    have hdetImpl := Bounded.det (Q I) hentry
    rw [Fintype.card_fin] at hdetImpl
    exact Bounded.mono (powLeEffectiveForm_5 hn) hdetImpl
  · set A := algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    have hE : ∀ i s, A (aeval w endInProof_3) * e (Z.natDegreeIdentity ω (I i) (Z.D s)) = A (aeval w (Q I i s)) := by
      intro i s
      rw [algebraMapIdentity_188 Z ω e (fun l => w (pointSubmodule l)) mvPowerSeries_47 ν hmaxIdx, hOIdentity_2, ← map_mul]
      congr 1
      simp only [Q, Matrix.of_apply, map_sum, map_mul, Finset.mul_sum, algebraMapInProof_149]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hDN]
      ring
    have hs := Matrix.det_smul (e.mapMatrix (Matrix.of fun i s => Z.natDegreeIdentity ω (I i) (Z.D s)))
      (A (aeval w endInProof_3))
    rw [Fintype.card_fin] at hs
    rw [show Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω a (Z.D i)) I =
        (Matrix.of fun i s => Z.natDegreeIdentity ω (I i) (Z.D s)).det from rfl,
      AlgHom.map_det, mul_comm, ← hs,
      show A (aeval w (Q I).det) = ((A.comp (aeval w).toRingHom).mapMatrix (Q I)).det by
        rw [← RingHom.map_det]; rfl]
    congr 1
    ext i s
    exact hE i s
  · have hs := Matrix.det_smul
      (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * mvPowerSeriesConstantCoeff w (ν s) (pointSubmodule l)) (aeval x endInProof_3)
    rw [Fintype.card_fin] at hs
    rw [matrixAeval_2, ← hs, AlgHom.map_det]
    congr 1
    ext i s
    simp only [Q, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply,
      map_sum, map_mul, smul_eq_mul, Finset.mul_sum, hcx]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← aevalIdentity_246 x w hw0 endInProof_3 _ (ν s) (pointSubmodule l) (hDN _ _)]
    ring

end Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
