module

public import P.ResidueConePoints.TransvectionCones.SubmoduleZMod
public import P.ResidueConePoints.TransvectionCones.TransvectionCone
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.TransvectionCones.Reindex
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog
public import P.ResidueConePoints.TransvectionCones.AppIncGt
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.BijectiveChooseEqZeroOfLtTheory.MatrixInProof

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aevalIdentityEqZ_2 {R : Type*} [CommRing R] {r : ℕ} (s : R) (y : Fin (r + 1) → R) :
    ProjectiveLineCones.aevalIdentity_6 (-s) (ProjectiveLineCones.aevalIdentity_6 s y) = y := by
  unfold ProjectiveLineCones.aevalIdentity_6
  rw [Matrix.mulVec_mulVec, ProjectiveLineCones.matrixIdentity_46, neg_add_cancel, ProjectiveLineCones.matrixEqOne_7, Matrix.one_mulVec]

def toFunAevalIdentity {R : Type*} [CommRing R] {κ Λ : Type*} {r : ℕ} (s : R) :
    ((κ × Fin (r + 1)) × Λ → R) ≃ ((κ × Fin (r + 1)) × Λ → R) where
  toFun z x := ProjectiveLineCones.aevalIdentity_6 s (fun l => z ((x.1.1, l), x.2)) x.1.2
  invFun z x := ProjectiveLineCones.aevalIdentity_6 (-s) (fun l => z ((x.1.1, l), x.2)) x.1.2
  left_inv z := funext fun x => congrFun (aevalIdentityEqZ_2 s fun l => z ((x.1.1, l), x.2)) x.1.2
  right_inv z := funext fun x => by
    have h := congrFun (aevalIdentityEqZ_2 (-s) fun l => z ((x.1.1, l), x.2)) x.1.2
    rw [neg_neg] at h
    exact h

theorem primesZModLeCard (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (n : ℕ) {q : ℕ}
    (Z : MixedSampleSpace → expIdentity w.D q) (F₀ : MixedSampleSpace → w.D → ZMod ((P : ℕ) ^ n)) (Q : MixedSampleSpace → w.D → Fin (q / (P : ℕ) ^ n))
    (hX : ∀ j, eventProbability (fun o => (((Z o j).val : ℕ) : ℤ) ≠
      (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q)
    (τ' : L ≃ₐ[ℚ] L) :
    eventProbability (fun o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (fun τ : L ≃ₐ[ℚ] L =>
             (w.primesZMod P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) (F₀ o) τ' ≠
             w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 Z o)) ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q := by
  classical
  have hrd : ∀ a, w.fractionRingAlgebraMap P n a = w.primesZMod P hP n a := fun a => by rw [PairMemDomUpperData.fractionRingAlgebraMap, dif_pos hP]; rfl
  have hsub : ∀ o, euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (fun τ : L ≃ₐ[ℚ] L =>
        (w.primesZMod P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) (F₀ o) τ' ≠
        w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 Z o) →
      ∃ j : w.D, (((Z o j).val : ℕ) : ℤ) ≠ (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ) := by
    intro o ho
    by_contra hc
    push_neg at hc
    apply ho
    have hYSubsetMulAction : F₀ o = fun j => ((((Z o j).val : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
      funext j
      have h := congrArg (fun z : ℤ => (z : ZMod ((P : ℕ) ^ n))) (hc j)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val] at h
      rw [Int.cast_natCast]
      exact h.symm
    rw [hYSubsetMulAction, hrd]
    simp only [euclideanSpaceSpace, PairMemDomUpperData.submoduleInProof_5, ZeroFreeHalfPlane.Field.lieLeNorm, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
      Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm τ' (((Z o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
  calc _ ≤ eventProbability (fun o => ∃ j : w.D, (((Z o j).val : ℕ) : ℤ) ≠
          (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) :=
        MeasureTheory.measureReal_mono (fun o ho => hsub o ho)
    _ ≤ ∑ j : w.D, eventProbability (fun o => (((Z o j).val : ℕ) : ℤ) ≠
          (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) := ToRingHomApplyMeasureRealBiUnionTheory.sumBound_4 _
    _ ≤ ∑ _j : w.D, (((P : ℕ) ^ n : ℕ) : ℝ) / q := Finset.sum_le_sum fun j _ => hX j
    _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

theorem distLePow_33 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ]
    (hcard : (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q₂ : ℕ} [NeZero q₂]
    (hbig : ContainsSpecialLinearImpl ω S n q₂) {P : Nat.Primes} (hP : P ∈ ω.S) (hnPImpl : (n : ℝ) * Real.log P ≤ S)
    (Z : κ × Fin (r + 1) → MixedSampleSpace → expIdentity w.D q₂)
    (F₀ : κ × Fin (r + 1) → MixedSampleSpace → w.D → ZMod ((P : ℕ) ^ n))
    (Q : κ × Fin (r + 1) → MixedSampleSpace → w.D → Fin (q₂ / (P : ℕ) ^ n))
    {m : ℕ} [NeZero m] (U : κ × Fin (r + 1) → MixedSampleSpace → expIdentity w.D m)
    (hAevalEqDerivation : IsUniformLocal (pairVariables (pairVariables (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o))
    (hX : ∀ x j, eventProbability (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂)
    (v : ℤ) (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ ν : κ × Fin (r + 1) × w.D, ZeroFreeHalfPlane.MeasurableCondition n (A ν.1 ν.2.1)) (ϱ : ℝ≥0)
    (realInProof_91 : (ϱ : ℝ) ≤ S) (hLamBound_3 : ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ)
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
    (hE : w.ScCondition P n (rankLeMinpoly S) E fun ν => w.submoduleInProof_5 1 (Z ν)) :
    dist (w.derivationInProof.lNeCard P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          ProjectiveLineCones.aevalIdentity_6 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1))
      (resInProof_7 w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ S ^ (-5 : ℝ) := by
  classical
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hPs : P ∈ w.submoduleAddSubmonoid := hreg.2.1 hP
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · unfold resInProof_7 ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl
    simp only [dif_neg h7]
    rw [LevelLift.spanEqZero_4 (fun _ _ => rfl), LevelLift.spanEqZero_4 (fun _ _ => rfl), dist_self]
    exact Real.rpow_nonneg hS0.le _
  haveI := (w.core P).dense
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hOrderOfEqCard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis (w.linearIndependentMemSubmodule 1), NumberField.RingOfIntegers.rank, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  let eq : (L ≃ₐ[ℚ] L) ≃ w.D := Fintype.equivOfCardEq hOrderOfEqCard
  let mvPolynomialInProof_19 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) := fun τ' =>
    (w.primesZMod P hPs n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19) := w.bijectiveGtMulSemiringAction hPs n
  let realInProof_84 : expIdentity w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) := Equiv.ofBijective _ hb
  let T2Impl : (κ × Fin (r + 1) → expIdentity w.D ((P : ℕ) ^ n)) ≃ ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    ((Equiv.piCongrRight fun _ => realInProof_84).trans (Equiv.curry _ _ _).symm).trans (toFunAevalIdentity (v : ZMod ((P : ℕ) ^ n)))
  let T1 : (κ × Fin (r + 1) → expIdentity w.D ((P : ℕ) ^ n)) ≃ ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    ((Equiv.piCongrRight fun _ => eq.symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _).symm).trans
      (toFunAevalIdentity (v : ZMod ((P : ℕ) ^ n)))
  have hF0 : IsUniformLocal fun o x => F₀ x o := hAevalEqDerivation.computableGt.computableGt
  have hG : IsUniformLocal fun o => T2Impl (fun y => F₀ y o) := hF0.comp (uniqueApplySymmApply T2Impl)
  have hF1Impl : IsUniformLocal fun o => T1 (fun y => F₀ y o) := hF0.comp (uniqueApplySymmApply T1)
  have hE1 : IsUniformLocal fun o (y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) => E y o := by convert hE.1
  have hX2 : IsUniformLocal fun o => toFunAevalIdentity (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) :=
    hE1.comp (uniqueApplySymmApply (toFunAevalIdentity (v : ZMod ((P : ℕ) ^ n))))
  have hA' : ∀ x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), ZeroFreeHalfPlane.MeasurableCondition n (A x.1.1 x.1.2) :=
    fun x => hA (x.1.1, x.1.2, eq x.2)
  have hValueNonneg_57 : ∀ x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ), A x.1.1 x.1.2 0 μ ≤ ϱ :=
    fun x μ _ => hLamBound_3 (x.1.1, x.1.2, eq x.2) μ
  let e1 : κ × Fin (r + 1) × w.D ≃ (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) :=
    (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (Equiv.refl _) eq.symm)
  have hreImpl := ZeroFreeHalfPlane.PairMemDomUpperData.coneIdentity_12 w.derivationInProof P n e1 hA' (E := fun x o => T1 (fun y => F₀ y o) x) hF1Impl
  have hLHS : w.derivationInProof.lNeCard P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1)
      (fun (ν : κ × Fin (r + 1) × w.D) o => ProjectiveLineCones.aevalIdentity_6 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1) =
      w.derivationInProof.lNeCard P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
        (fun x o => T1 (fun y => F₀ y o) x) := by
    refine Eq.trans ?_ hreImpl
    congr 1
    funext ν o
    obtain ⟨k, i, j⟩ := ν
    show _ = ProjectiveLineCones.aevalIdentity_6 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (k, l) o (eq (eq.symm j))) i
    rw [Equiv.apply_symm_apply]
  have hRHSImpl : resInProof_7 w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E =
      w.derivationInProof.lNeCard P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
        (fun x o => toFunAevalIdentity (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) x) := rfl
  have mkRep : ∀ F : MixedSampleSpace → (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n),
      w.derivationInProof.lNeCard P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2) (fun x o => F o x) =
        (w.derivationInProof.core P).evalEqZero_2 (ZeroFreeHalfPlane.Cone.lNeCard (w.derivationInProof.sys P h7) n (fun x => A x.1.1 x.1.2) F) := by
    intro F
    simp only [ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard, ZeroFreeHalfPlane.Cone.lNeCard, ZeroFreeHalfPlane.spanIdentity_10]
    congr 1
    funext i
    simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_pos h7]
  have e1' := mkRep fun o => T1 (fun y => F₀ y o)
  have e2' := mkRep fun o => toFunAevalIdentity (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o)
  beta_reduce at e1' e2'
  rw [hLHS, hRHSImpl, e1', e2', (w.derivationInProof.core P).isometryInProof.dist_eq]
  let g : Matrix (L ≃ₐ[ℚ] L) (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ n)) := fun τ' τ'' => mvPolynomialInProof_19 τ' (w.linearIndependentMemSubmodule 1 (eq τ''))
  have hgvImpl : ∀ y : expIdentity w.D ((P : ℕ) ^ n), Matrix.mulVec g (fun τ'' => y (eq τ'')) = realInProof_84 y := by
    intro y
    funext τ'
    simp only [Matrix.mulVec, dotProduct, g, realInProof_84, Equiv.ofBijective_apply, euclideanSpaceSpace]
    exact (Finset.sum_congr rfl fun x _ => mul_comm _ _).trans
      (Equiv.sum_comp eq (fun j => y j * mvPolynomialInProof_19 τ' (w.linearIndependentMemSubmodule 1 j)))
  have hgu : IsUnit g := Matrix.mulVec_surjective_iff_isUnit.1 fun t =>
    ⟨fun τ'' => realInProof_84.symm t (eq τ''), by rw [hgvImpl (realInProof_84.symm t), Equiv.apply_symm_apply]⟩
  have hgl := ArtinLSeries.GaloisConjugateShifts.coneIdentity_30 (w.derivationInProof.sys P h7) (b := fun k : κ × Fin (r + 1) => A k.1 k.2)
    (fun k => hA (k.1, k.2, eq 1)) hgu.unit hF1Impl
  have hDerivativeIdentity_2 : ∀ o (x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)),
      ∑ d, g x.2 d * T1 (fun y => F₀ y o) (x.1, d) = T2Impl (fun y => F₀ y o) x := by
    rintro o ⟨⟨k, i⟩, τ'⟩
    show ∑ d, g τ' d * ProjectiveLineCones.aevalIdentity_6 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (k, l) o (eq d)) i =
      ProjectiveLineCones.aevalIdentity_6 (v : ZMod ((P : ℕ) ^ n)) (fun l => realInProof_84 (F₀ (k, l) o) τ') i
    simp only [ProjectiveLineCones.aevalIdentity_6, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hgvImpl (F₀ (k, l) o)]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hGeq : ZeroFreeHalfPlane.Cone.lNeCard (w.derivationInProof.sys P h7) n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
      (fun o => T1 (fun y => F₀ y o)) =
      ZeroFreeHalfPlane.Cone.lNeCard (w.derivationInProof.sys P h7) n (fun x => A x.1.1 x.1.2) (fun o => T2Impl (fun y => F₀ y o)) := by
    rw [← hgl, IsUnit.unit_spec]
    congr 1
    funext o x
    exact hDerivativeIdentity_2 o x
  rw [hGeq]
  refine (ZeroFreeHalfPlane.Cone.distLeMul_19 (w.derivationInProof.sys P h7) hA' hValueNonneg_57 hG hX2).trans ?_
  set u : ℝ := S⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hS0
  have hu1 : u ≤ 1 / 100 := by rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hS)
  have factInProof_2 : S * u = 1 := mul_inv_cancel₀ hS0.ne'
  have hUnfoldIdentity : rankLeMinpoly S = u ^ 20 := by simp only [ZeroFreeHalfPlane.rankLeMinpoly, hu]
  have hd : (Fintype.card w.D : ℝ) ≤ S := PairMemDomUpperData.UltrafilterFilterAtTopUniformOnData.finrankLeNcard w hreg
  have hq2Impl : (0 : ℝ) < q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₂)
  have hmqImpl : (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ u ^ 80 := by
    rw [div_le_iff₀ hq2Impl]
    calc (((P : ℕ) ^ n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ n * (S * u) ^ 80 := by
          rw [factInProof_2, one_pow, mul_one, Nat.cast_pow]
      _ = u ^ 80 * (((P : ℕ) : ℝ) ^ n * S ^ 80) := by ring
      _ ≤ u ^ 80 * q₂ := mul_le_mul_of_nonneg_left (hbig P hP) (by positivity)
  have hc0 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ + rankLeMinpoly S ≤ 2 * u ^ 20 := by
    have h1 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ S * u ^ 80 := by
      rw [mul_div_assoc]; exact mul_le_mul hd hmqImpl (by positivity) hS0.le
    have h2 : S * u ^ 80 ≤ u ^ 20 := by
      calc S * u ^ 80 = (S * u) * u ^ 79 := by ring
        _ = u ^ 79 := by rw [factInProof_2, one_mul]
        _ ≤ u ^ 20 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have mulLeAdd : ∀ y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L),
      eventProbability (fun o => realInProof_84 (F₀ y.1 o) y.2 ≠ E y o) ≤
        (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ + rankLeMinpoly S := by
    intro y
    have h1 := primesZModLeCard w hPs n (Z y.1) (F₀ y.1) (Q y.1) (hX y.1) y.2
    have h2 := hE.2 y.1 y.2
    calc eventProbability (fun o => realInProof_84 (F₀ y.1 o) y.2 ≠ E y o)
        ≤ eventProbability (fun o => realInProof_84 (F₀ y.1 o) y.2 ≠ w.fractionRingAlgebraMap P n (y.2 • w.submoduleInProof_5 1 (Z y.1) o)) +
          eventProbability (fun o => E (y.1, y.2) o ≠ w.fractionRingAlgebraMap P n (y.2 • w.submoduleInProof_5 1 (Z y.1) o)) := by
          refine (MeasureTheory.measureReal_mono ?_).trans (MeasureTheory.measureReal_union_le _ _)
          intro o ho
          by_contra hc
          simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
          exact ho (hc.1.trans hc.2.symm)
      _ ≤ _ := add_le_add h1 h2
  have hp : eventProbability (fun o => T2Impl (fun y => F₀ y o) - toFunAevalIdentity (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) ≤
      2 * u ^ 19 := by
    have hsub : eventProbability (fun o => T2Impl (fun y => F₀ y o) - toFunAevalIdentity (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) ≤
        eventProbability (fun o => ∃ y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), realInProof_84 (F₀ y.1 o) y.2 ≠ E y o) := by
      refine MeasureTheory.measureReal_mono ?_
      intro o ho
      by_contra hc
      simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
      apply ho
      rw [sub_eq_zero]
      exact congrArg (toFunAevalIdentity (v : ZMod ((P : ℕ) ^ n))) (funext hc)
    refine (hsub.trans (ToRingHomApplyMeasureRealBiUnionTheory.sumBound_4 _)).trans ((Finset.sum_le_sum fun y _ => mulLeAdd y).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc _ ≤ S * (2 * u ^ 20) := mul_le_mul hcard hc0 (by rw [hUnfoldIdentity]; positivity) hS0.le
      _ = 2 * u ^ 19 * (S * u) := by ring
      _ = 2 * u ^ 19 := by rw [factInProof_2, mul_one]
  have hD : Loc fun o => T2Impl (fun y => F₀ y o) - toFunAevalIdentity (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) :=
    (Loc.evalEqZero hG.1 hX2.1).comp fun z => z.1 - z.2
  have differentiableOnEqExp : Real.log (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) : ℝ) ≤ S * S := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow]
    have h0 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    exact mul_le_mul hcard hnPImpl h0 hS0.le
  have hp0 : 0 ≤ eventProbability (fun o => T2Impl (fun y => F₀ y o) - toFunAevalIdentity (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) := by
    unfold eventProbability; exact measureReal_nonneg
  have hPowIdentity_249 : 2 * u ^ 19 ≤ u ^ 18 := by
    have e : 2 * u ^ 19 = (2 * u) * u ^ 18 := by ring
    rw [e]; exact mul_le_of_le_one_left (by positivity) (by linarith)
  have submoduleDep_17 : Real.binEntropy (eventProbability fun o => T2Impl (fun y => F₀ y o) - toFunAevalIdentity (v : ZMod ((P : ℕ) ^ n))
      (fun y => E y o) ≠ 0) ≤ 3 * u ^ 13 := by
    refine (binEntropyLePow hp0
      (hp.trans (hPowIdentity_249.trans (pow_le_one₀ hu0.le (by linarith))))).trans ?_
    have h1 := Real.rpow_le_rpow hp0 (hp.trans hPowIdentity_249) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have h2 : (u ^ 18) ^ ((3 : ℝ) / 4) ≤ u ^ 13 := by
      rw [← Real.rpow_natCast u 18, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast u 13]
      exact Real.rpow_le_rpow_of_exponent_ge hu0 (by linarith) (by norm_num)
    linarith
  have boundedDegree_138 : H (fun o => T2Impl (fun y => F₀ y o) - toFunAevalIdentity (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o)) ≤
      (u ^ 6 / 4) ^ 2 := by
    have hH := binEntropyBound_2 hD 0
    have hplImpl := mul_le_mul hp differentiableOnEqExp (Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)) (by positivity)
    have hCardEqAddMem : 2 * u ^ 19 * (S * S) = 2 * u ^ 17 := by
      calc 2 * u ^ 19 * (S * S) = 2 * u ^ 17 * ((S * u) * (S * u)) := by ring
        _ = 2 * u ^ 17 := by rw [factInProof_2]; ring
    have depInProof_132 : u ^ 17 ≤ u ^ 13 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hfin : 5 * u ^ 13 ≤ (u ^ 6 / 4) ^ 2 := by
      have e1 : (u ^ 6 / 4) ^ 2 = u ^ 12 / 16 := by ring
      have e2 : 5 * u ^ 13 = (5 * u) * u ^ 12 := by ring
      rw [e1, e2]
      have hPowIdentity_55 : 0 ≤ u ^ 12 := by positivity
      nlinarith
    linarith
  have hsq : √(H (fun o => T2Impl (fun y => F₀ y o) - toFunAevalIdentity (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o))) ≤
      u ^ 6 / 4 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ u ^ 6 / 4)]
    exact Real.sqrt_le_sqrt boundedDegree_138
  have e5 : S ^ (-5 : ℝ) = u ^ 5 := by
    rw [Real.rpow_neg hS0.le, hu, inv_pow]; norm_cast
  rw [e5]
  calc 4 * (ϱ : ℝ) * √(H fun o => T2Impl (fun y => F₀ y o) - toFunAevalIdentity (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o))
      ≤ 4 * S * (u ^ 6 / 4) := mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by linarith)
    _ = (S * u) * u ^ 5 := by ring
    _ = u ^ 5 := by rw [factInProof_2, one_mul]

end ArtinLSeries.GaloisConjugateShifts.BijectiveChooseEqZeroOfLtTheory.MatrixInProof
