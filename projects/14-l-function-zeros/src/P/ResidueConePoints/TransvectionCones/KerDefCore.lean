module

public import P.ResidueConePoints.TransvectionCones.SubmoduleZMod
public import P.ResidueConePoints.TransvectionCones.DistLePow
public import P.ResidueConePoints.TransvectionCones.UnfoldFinRangeEq
public import P.ResidueConePoints.TransvectionCones.Reindex
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.BijectiveChooseEqZeroOfLtTheory.FinRangeSuccFinOneEqZeroTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bijectiveAevalIdentity_2 {R : Type*} [CommRing R] [Finite R] (r : ℕ) (s : R) :
    Function.Bijective (ProjectiveLineCones.aevalIdentity_6 (r := r) s) := by
  have hu : IsUnit (ProjectiveLineCones.matrixInProof_53 r s) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · simp [ProjectiveLineCones.matrixInProof_53]
    · intro i l hli
      simp [ProjectiveLineCones.matrixInProof_53, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]
  have hs : Function.Surjective (ProjectiveLineCones.matrixInProof_53 r s).mulVec := Matrix.mulVec_surjective_iff_isUnit.2 hu
  exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩

theorem artinLSeriesIdentity_11 {K : Type} [Field K] (W : GaussianGeometry K) (B : Fin (0 + 1) → FamElimInrDepNilData) (ϱ : ℝ≥0)
    (y : W.M.F) : ArtinLSeries.GaloisConjugateShifts.finRangeReverse W B ϱ y = ArtinLSeries.GaloisConjugateShifts.toExtLeMatrix W (B 0) ϱ y := by
  first | rfl | simp [ArtinLSeries.GaloisConjugateShifts.finRangeReverse, List.finRange_succ] | simp [ArtinLSeries.GaloisConjugateShifts.finRangeReverse]

def zMod_8 (κ : Type) (r : ℕ) (D γ : Type) : (κ × Fin (r + 1) → D → γ) ≃ (Fin 1 × κ → Fin (r + 1) × D → γ) where
  toFun f x valuationEqMatrix := f (x.2, valuationEqMatrix.1) valuationEqMatrix.2
  invFun g ν j := g (0, ν.1) (ν.2, j)
  left_inv f := rfl
  right_inv g := by
    funext x valuationEqMatrix
    rcases x with ⟨a, k⟩
    rw [Fin.fin_one_eq_zero a]

theorem distLePow_55 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (hValueNonneg_42 : q₃ = q₂ * m)
    (hcard : (Fintype.card (κ × Fin (r + 1) × w.D) : ℝ) ≤ S) (hbig : ContainsSpecialLinearImpl ω S n q₂)
    (finiteIndexInProof_34 : MatrixPosCardBitsData ω S n fun _ : κ × Fin (r + 1) × w.D => q₃) (v : ℤ)
    (Z : κ × Fin (r + 1) → MixedSampleSpace → expIdentity w.D q₂) (U : κ × Fin (r + 1) → MixedSampleSpace → expIdentity w.D m)
    (hZU : IsUniformLocal (pairVariables (fun o ν => Z ν o) fun o ν => U ν o)) (evalFinrankIdentity : FamElimInrDepNilData) (topInProof_63 : evalFinrankIdentity.Is fun o ν => U ν o)
    (hoff : evalFinrankIdentity.LocSetoidCondition fun o ν => Z ν o) {P : Nat.Primes} (hP : P ∈ ω.S)
    (F₀ : κ × Fin (r + 1) → MixedSampleSpace → w.D → ZMod ((P : ℕ) ^ n))
    (Q : κ × Fin (r + 1) → MixedSampleSpace → w.D → Fin (q₂ / (P : ℕ) ^ n))
    (hAevalEqDerivation : IsUniformLocal (pairVariables (pairVariables (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o))
    (hX : ∀ x j, eventProbability (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂)
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ ν : κ × Fin (r + 1) × w.D, ZeroFreeHalfPlane.MeasurableCondition n (A ν.1 ν.2.1)) (ϱ : ℝ≥0)
    (realInProof_91 : (ϱ : ℝ) ≤ S) (hLamBound_3 : ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ)
    (ψ : κ × Fin (r + 1) × w.D → (κ × Fin (r + 1) → expIdentity w.D m) → ZMod ((P : ℕ) ^ n)) :
    dist (toExtLeMatrix (w.A.res P) evalFinrankIdentity ϱ (w.derivationInProof.lNeCard P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1)
        (fun (ν : κ × Fin (r + 1) × w.D) o =>
          ProjectiveLineCones.aevalIdentity_6 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)))
      (w.derivationInProof.lNeCard P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          ProjectiveLineCones.aevalIdentity_6 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1)) ≤
      6 * S ^ (-13 : ℝ) := by
  classical
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have h7 : 7 ≤ (P : ℕ) := ω.naturalInProof P hP
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.pos.ne'⟩
  haveI := (w.core P).dense
  let finrankEqLinearMap : (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.ofBijective _ (bijectiveAevalIdentity_2 r (v : ZMod ((P : ℕ) ^ n)))
  let SubmoduleMatrixCondition : (Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f valuationEqMatrix => finrankEqLinearMap (fun l => f (l, valuationEqMatrix.2)) valuationEqMatrix.1
      invFun := fun f valuationEqMatrix => finrankEqLinearMap.symm (fun l => f (l, valuationEqMatrix.2)) valuationEqMatrix.1
      left_inv := fun f => by funext valuationEqMatrix; simp
      right_inv := fun f => by funext valuationEqMatrix; simp }
  let etaleCoordinates_4 : (κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) ≃ (κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f ν => finrankEqLinearMap (fun l => f (ν.1, l) ν.2.2) ν.2.1
      invFun := fun g ν j => finrankEqLinearMap.symm (fun i => g (ν.1, i, j)) ν.2
      left_inv := fun f => by funext ν j; simp
      right_inv := fun g => by funext ν; simp }
  let Ψ : (κ × Fin (r + 1) → expIdentity w.D m) → κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) := fun t ν => ψ ν t
  let e : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) ≃ κ × Fin (r + 1) × w.D :=
    { toFun := fun i => (i.1.2, i.2.1, i.2.2)
      invFun := fun ν => ((0, ν.1), (ν.2.1, ν.2.2))
      left_inv := by
        rintro ⟨⟨a, k⟩, l, j⟩
        rw [Fin.fin_one_eq_zero a]
      right_inv := fun _ => rfl }
  let X : Fin (0 + 1) × κ → MixedSampleSpace → Fin (r + 1) × w.D → ZMod q₂ := fun x o valuationEqMatrix => Z (x.2, valuationEqMatrix.1) o valuationEqMatrix.2
  let T : MixedSampleSpace → (κ × Fin (r + 1) → expIdentity w.D m) := fun o ν => U ν o
  let submoduleZMod_133 : Fin (0 + 1) × κ → MixedSampleSpace → Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) :=
    fun x o valuationEqMatrix => F₀ (x.2, valuationEqMatrix.1) o valuationEqMatrix.2
  let Q' : Fin (0 + 1) × κ → MixedSampleSpace → Fin (r + 1) × w.D → Fin (q₂ / (P : ℕ) ^ n) :=
    fun x o valuationEqMatrix => Q (x.2, valuationEqMatrix.1) o valuationEqMatrix.2
  let A' : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ℕ → ℝ → ℝ≥0 := fun i => A i.1.2 i.2.1
  let φ' : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → (κ × Fin (r + 1) → expIdentity w.D m) →
      ((Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ZMod ((P : ℕ) ^ n)) →
      (Fin (0 + 1) × κ → Fin (r + 1) × w.D → Fin (q₂ / (P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n) :=
    fun i t _ _ => ψ (e i) t
  have hLogBound_47 : Loc T := hZU.1.comp Prod.snd
  have hU' : IsUniformLocal (pairVariables (fun o x => X x o) T) := by
    have h := ExportDependsOnTheory.submoduleIndep hZU ((zMod_8 κ r w.D (ZMod q₂)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  have hIndepIffIdentity_2 : IsUniformLocal (pairVariables (pairVariables (fun o x => submoduleZMod_133 x o) fun o x => Q' x o) T) := by
    have h := ExportDependsOnTheory.submoduleIndep hAevalEqDerivation
      (((zMod_8 κ r w.D _).prodCongr (zMod_8 κ r w.D _)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  have hcardImpl : (Fintype.card ((Fin (0 + 1) × κ) × (Fin (r + 1) × w.D)) : ℝ) ≤ S := by
    rw [Fintype.card_congr e]
    exact hcard
  have hHImpl : H (pairVariables (fun o x => X x o) T) ≤ S ^ 2 := by
    refine (ZeroFreeHalfPlane.logBound_3 hU'.1).trans ?_
    have cardInProof_126 : Fintype.card ((Fin (0 + 1) × κ → Fin (r + 1) × w.D → ZMod q₂) × (κ × Fin (r + 1) → expIdentity w.D m)) =
        q₃ ^ Fintype.card (κ × Fin (r + 1) × w.D) := by
      rw [hValueNonneg_42]
      simp only [expIdentity, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      ring
    rw [cardInProof_126, Nat.cast_pow, Real.log_pow]
    have hAlgebraMapNeZero : 0 ≤ Real.log (q₃ : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    by_cases hNeInProof : Nonempty (κ × Fin (r + 1) × w.D)
    · have hl : Real.log (q₃ : ℝ) ≤ S := (finiteIndexInProof_34 hNeInProof.some).1
      calc (Fintype.card (κ × Fin (r + 1) × w.D) : ℝ) * Real.log q₃ ≤ S * S :=
            mul_le_mul hcard hl hAlgebraMapNeZero (by linarith)
        _ = S ^ 2 := by ring
    · rw [Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hNeInProof)]
      simp only [Nat.cast_zero, zero_mul]
      positivity
  have hB' : ∀ l : Fin (0 + 1), evalFinrankIdentity.Is (pairVariables T fun o (x : {x : Fin (0 + 1) × κ // x.1 < l}) => X x o) := by
    intro l
    unfold FamElimInrDepNilData.Is at topInProof_63 ⊢
    rw [← topInProof_63]
    refine Setoid.ext fun a b => ?_
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      exact congrArg Prod.fst h
    · intro h
      refine Prod.ext h (funext fun x => absurd x.2 ?_)
      have h1 : x.1.1 = l := Fin.ext (by have := x.1.1.isLt; have := l.isLt; omega)
      rw [h1]
      exact lt_irrefl _
  have hoff' : ∀ l : Fin (0 + 1), evalFinrankIdentity.LocSetoidCondition fun o (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) => X x o := by
    intro l
    refine ⟨hoff.1.comp (fun z (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) (valuationEqMatrix : Fin (r + 1) × w.D) =>
      z (x.1.2, valuationEqMatrix.1) valuationEqMatrix.2), fun a b hab => ?_⟩
    have h := hoff.2 hab
    rw [Setoid.ker_def] at h ⊢
    exact congrArg (fun z (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) (valuationEqMatrix : Fin (r + 1) × w.D) =>
      z (x.1.2, valuationEqMatrix.1) valuationEqMatrix.2) h
  have polynomialPadicAlgCl_2 := distLePow_25 (w.derivationInProof.sys P h7) hS (hbig P hP) hcardImpl X hU' hHImpl (fun _ => evalFinrankIdentity) hB' hoff'
    submoduleZMod_133 Q' hIndepIffIdentity_2 (fun x j => hX (x.2, j.1) j.2) SubmoduleMatrixCondition A' (fun i => hA (e i)) ϱ realInProof_91 (fun i μ _ => hLamBound_3 (e i) μ)
    (fun _ => 1) φ' (fun _ _ _ _ _ _ _ _ => rfl)
  rw [artinLSeriesIdentity_11] at polynomialPadicAlgCl_2
  simp only [Units.val_one, one_mul] at polynomialPadicAlgCl_2
  have mkRep : ∀ E : MixedSampleSpace → (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ZMod ((P : ℕ) ^ n),
      w.derivationInProof.lNeCard P n A' (fun i o => E o i) = (w.derivationInProof.core P).evalEqZero_2 (ZeroFreeHalfPlane.Cone.lNeCard (w.derivationInProof.sys P h7) n A' E) := by
    intro E
    simp only [ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard, ZeroFreeHalfPlane.Cone.lNeCard, ZeroFreeHalfPlane.spanIdentity_10]
    congr 1
    funext i
    simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_pos h7]
  have hAddGt_5 : IsUniformLocal fun o (ν : κ × Fin (r + 1) × w.D) =>
      ProjectiveLineCones.aevalIdentity_6 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 :=
    ExportDependsOnTheory.submoduleIndep hAevalEqDerivation.computableGt.computableGt etaleCoordinates_4
  have hAddGt_6 : IsUniformLocal fun o (ν : κ × Fin (r + 1) × w.D) =>
      ProjectiveLineCones.aevalIdentity_6 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o := by
    let Φ : ((κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
        (κ × Fin (r + 1) → expIdentity w.D m) ≃
        ((κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
        (κ × Fin (r + 1) → expIdentity w.D m) :=
      { toFun := fun z => ((etaleCoordinates_4 z.1.1 + Ψ z.2, z.1.2), z.2)
        invFun := fun z => ((etaleCoordinates_4.symm (z.1.1 - Ψ z.2), z.1.2), z.2)
        left_inv := fun z => by simp
        right_inv := fun z => by simp }
    have h := ExportDependsOnTheory.submoduleIndep hAevalEqDerivation Φ
    have h2 : IsUniformLocal (pairVariables (pairVariables (fun o (ν : κ × Fin (r + 1) × w.D) =>
        ProjectiveLineCones.aevalIdentity_6 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)
        fun o x => Q x o) T) := by
      convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
    exact h2.computableGt.computableGt
  have L1 : w.derivationInProof.lNeCard P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
        ProjectiveLineCones.aevalIdentity_6 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o) =
      (w.derivationInProof.core P).evalEqZero_2 (ZeroFreeHalfPlane.Cone.lNeCard (w.derivationInProof.sys P h7) n A' fun o i =>
        SubmoduleMatrixCondition (submoduleZMod_133 i.1 o) i.2 + φ' i (T o) (fun j => SubmoduleMatrixCondition (submoduleZMod_133 j.1 o) j.2) fun x => Q' x o) := by
    rw [← ZeroFreeHalfPlane.PairMemDomUpperData.coneIdentity_12 w.derivationInProof P n e hA hAddGt_6]
    exact mkRep (fun o i =>
        SubmoduleMatrixCondition (submoduleZMod_133 i.1 o) i.2 + φ' i (T o) (fun j => SubmoduleMatrixCondition (submoduleZMod_133 j.1 o) j.2) fun x => Q' x o)
  have L2 : w.derivationInProof.lNeCard P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
        ProjectiveLineCones.aevalIdentity_6 (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1) =
      (w.derivationInProof.core P).evalEqZero_2 (ZeroFreeHalfPlane.Cone.lNeCard (w.derivationInProof.sys P h7) n A' fun o i => SubmoduleMatrixCondition (submoduleZMod_133 i.1 o) i.2) := by
    rw [← ZeroFreeHalfPlane.PairMemDomUpperData.coneIdentity_12 w.derivationInProof P n e hA hAddGt_5]
    exact mkRep (fun o i => SubmoduleMatrixCondition (submoduleZMod_133 i.1 o) i.2)
  rw [L1, L2]
  show dist (toExtLeMatrix (w.derivationInProof.A.res P) evalFinrankIdentity ϱ _) _ ≤ _
  rw [← FoldlFinRangeTheory.submoduleIdentityTopEq (w.derivationInProof.core P) topInProof_63 hLogBound_47 ϱ, (w.derivationInProof.core P).isometryInProof.dist_eq]
  exact polynomialPadicAlgCl_2.trans_eq (by norm_num)

end ArtinLSeries.GaloisConjugateShifts.BijectiveChooseEqZeroOfLtTheory.FinRangeSuccFinOneEqZeroTheory
