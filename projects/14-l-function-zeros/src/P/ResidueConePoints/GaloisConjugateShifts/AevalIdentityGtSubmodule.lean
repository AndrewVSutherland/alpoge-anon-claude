module
public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.IsGaloisNatCastZmodValTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem aevalIdentityEqZ_3 {R : Type} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    ProjectiveLineCones.aevalIdentity_6 s (ProjectiveLineCones.aevalIdentity_6 (-s) Z) = Z := by
  unfold ProjectiveLineCones.aevalIdentity_6
  rw [Matrix.mulVec_mulVec, ProjectiveLineCones.matrixIdentity_46, add_neg_cancel, ProjectiveLineCones.matrixEqOne_7, Matrix.one_mulVec]

private theorem aevalIdentityEqZ_2 {R : Type} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    ProjectiveLineCones.aevalIdentity_6 (-s) (ProjectiveLineCones.aevalIdentity_6 s Z) = Z := by
  unfold ProjectiveLineCones.aevalIdentity_6
  rw [Matrix.mulVec_mulVec, ProjectiveLineCones.matrixIdentity_46, neg_add_cancel, ProjectiveLineCones.matrixEqOne_7, Matrix.one_mulVec]

private def zMod_40 {ν Λ R : Type} [CommRing R] {r : ℕ} (s : Λ → R) (h : (Fin (r + 1) × ν) × Λ → R) :
    ((Fin (r + 1) × ν) × Λ → R) ≃ ((ν × Fin (r + 1)) × Λ → R) where
  toFun f y := ProjectiveLineCones.aevalIdentity_6 (-s y.2) (fun i => f ((i, y.1.1), y.2) + h ((i, y.1.1), y.2)) y.1.2
  invFun g x := ProjectiveLineCones.aevalIdentity_6 (s x.2) (fun k => g ((x.1.2, k), x.2)) x.1.1 - h x
  left_inv f := by
    funext x
    obtain ⟨⟨i, j⟩, τ⟩ := x
    show ProjectiveLineCones.aevalIdentity_6 (s τ) (ProjectiveLineCones.aevalIdentity_6 (-s τ) (fun i => f ((i, j), τ) + h ((i, j), τ))) i - h ((i, j), τ) =
      f ((i, j), τ)
    rw [aevalIdentityEqZ_3]
    ring
  right_inv g := by
    funext y
    obtain ⟨⟨j, k⟩, τ⟩ := y
    show ProjectiveLineCones.aevalIdentity_6 (-s τ) (fun i => (ProjectiveLineCones.aevalIdentity_6 (s τ) (fun k => g ((j, k), τ)) i - h ((i, j), τ)) + h ((i, j), τ)) k =
      g ((j, k), τ)
    simp only [sub_add_cancel]
    rw [aevalIdentityEqZ_2]

private theorem unfoldMeasureRealMonoLe_2 {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : eventProbability A ≤ eventProbability B :=
  measureReal_mono fun o ho => h o ho

private theorem addBound_71 (A B : MixedSampleSpace → Prop) : eventProbability (fun o => A o ∨ B o) ≤ eventProbability A + eventProbability B :=
  measureReal_union_le _ _

private theorem sumBound_32 {ι : Type} [Fintype ι] (A : ι → MixedSampleSpace → Prop) :
    eventProbability (fun o => ∃ i, A i o) ≤ ∑ i, eventProbability (A i) := by
  unfold eventProbability
  have hU : {o | ∃ i, A i o} = ⋃ i, {o | A i o} := by
    ext o
    simp
  rw [hU]
  exact measureReal_iUnion_fintype_le _


open Classical in
theorem aevalIdentityGtSubmodule (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {ν : Type} [Fintype ν]
    [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m] (ϖ : 𝓞 L) (X : Fin (r + 1) × ν → MixedSampleSpace → expIdentity w.D q₁)
    (T : MixedSampleSpace → Fin (r + 1) × ν → expIdentity w.D m) (Z : ν × Fin (r + 1) → MixedSampleSpace → expIdentity w.D (q₁ * m))
    (c : (Fin (r + 1) × ν → expIdentity w.D m) → Fin (r + 1) × ν → 𝓞 L) {ε₁ ε₂ : ℝ}
    (hZImpl : eventProbability (fun o => ∃ x : Fin (r + 1) × ν,
               ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * w.submoduleInProof_5 1 (Z (x.2, l)) o ≠
                 w.submoduleInProof_5 1 (X x) o + (q₁ : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x) ≤ ε₂)
    (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
    (hF : w.ScCondition P n ε₁ F fun x => w.submoduleInProof_5 1 (X x)) (onePointZMod_41 : IsUniformLocal (pairVariables (fun o i => F i o) T)) :
    w.ScCondition P n (ε₂ + (r + 1) * ε₁)
      (fun y o => ProjectiveLineCones.aevalIdentity_6 (-w.fractionRingAlgebraMap P n (y.2 • ϖ)) (fun i => F ((i, y.1.1), y.2) o +
        w.fractionRingAlgebraMap P n (y.2 • ((q₁ : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2)
      fun y => w.submoduleInProof_5 1 (Z y) := by
  let ρ : ((ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.arrowCongr (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)) (Equiv.refl _)
  refine ⟨?_, ?_⟩
  · have hsh := IsUniformLocal.mvPolynomialDvdAeval onePointZMod_41 fun t => (zMod_40 (fun τ => w.fractionRingAlgebraMap P n (τ • ϖ))
      (fun x => w.fractionRingAlgebraMap P n (x.2 • ((q₁ : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (t x.1) -
        ((q₁ * m : ℕ) : 𝓞 L) * c t x.1)))).trans ρ
    have h1 := ExportDependsOnTheory.submoduleIndep (IsUniformLocal.computableGt hsh) ρ.symm
    convert h1 using 1
    · funext o
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    all_goals first | rfl | (classical exact inferInstance)
  · rintro ⟨j, k⟩ τ'
    have hnatImpl : ∀ a : ℕ, τ' • (a : 𝓞 L) = a := fun a => by
      first
        | simp
        | (rw [← nsmul_one, smul_comm, smul_one])
        | exact map_natCast (MulSemiringAction.toRingHom _ (𝓞 L) τ') a
    have hpowImpl : ∀ (a : 𝓞 L) (e : ℕ), w.fractionRingAlgebraMap P n (a ^ e) = w.fractionRingAlgebraMap P n a ^ e := fun a e => by
      rw [w.spanIdentity_12 hP, w.spanIdentity_12 hP, map_pow]
    have hε₁ : 0 ≤ ε₁ := le_trans measureReal_nonneg (hF.2 (0, j) τ')
    refine (unfoldMeasureRealMonoLe_2 (B := fun o => (∃ x : Fin (r + 1) × ν,
          ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) *
              w.submoduleInProof_5 1 (Z (x.2, l)) o ≠
            w.submoduleInProof_5 1 (X x) o + (q₁ : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x) ∨
        ∃ i : Fin (r + 1), F ((i, j), τ') o ≠ w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 (X (i, j)) o)) ?_).trans ?_
    · intro o hNeInProof
      by_contra hc
      push_neg at hc
      obtain ⟨hfr, hFi⟩ := hc
      apply hNeInProof
      have key : ProjectiveLineCones.aevalIdentity_6 (w.fractionRingAlgebraMap P n (τ' • ϖ)) (fun l => w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 (Z (j, l)) o)) =
          fun i => F ((i, j), τ') o + w.fractionRingAlgebraMap P n (τ' • ((q₁ : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (T o (i, j)) -
            ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, j))) := by
        funext i
        rw [ProjectiveLineCones.aevalIdentityEqUniv]
        beta_reduce
        rw [hFi i, ← map_add, ← smul_add, ← add_sub_assoc, ← hfr (i, j)]
        dsimp only
        rw [Finset.smul_sum, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [smul_mul', smul_mul', w.mulIdentity_25 hP, w.mulIdentity_25 hP, smul_pow', hnatImpl, w.zModIdentity_24 hP, hpowImpl]
      show ProjectiveLineCones.aevalIdentity_6 (-w.fractionRingAlgebraMap P n (τ' • ϖ)) (fun i => F ((i, j), τ') o + w.fractionRingAlgebraMap P n (τ' • ((q₁ : 𝓞 L) *
          lieLeNorm (w.linearIndependentMemSubmodule 1) (T o (i, j)) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, j)))) k =
        w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 (Z (j, k)) o)
      rw [← key, aevalIdentityEqZ_2]
    · refine (addBound_71 _ _).trans (add_le_add hZImpl ?_)
      refine (sumBound_32 _).trans ?_
      calc ∑ i : Fin (r + 1), eventProbability (fun o => F ((i, j), τ') o ≠ w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 (X (i, j)) o))
          ≤ ∑ _i : Fin (r + 1), ε₁ := Finset.sum_le_sum fun i _ => hF.2 (i, j) τ'
        _ = (r + 1) * ε₁ := by simp [Finset.sum_const, nsmul_eq_mul]

end ArtinLSeries.GaloisConjugateShifts.IsGaloisNatCastZmodValTheory
