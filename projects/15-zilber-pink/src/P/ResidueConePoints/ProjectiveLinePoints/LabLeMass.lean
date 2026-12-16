module
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLabSubmoduleSomeData
public import P.ResidueConePoints.ProjectiveLinePoints.AttachOnePoint
public import P.ResidueConePoints.ProjectiveLinePoints.Matrix2
public import P.ResidueConePoints.ProjectiveLinePoints.ImageUniv2
import P.ResidueConePoints.CoordinateUpdates.OnePointCard
import P.ResidueConePoints.ProjectiveLinePoints.Isomorphic
import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
import P.ResidueConePoints.ProjectiveLinePoints.OnePoint
import P.ResidueConePoints.PrimewiseSpans.InlIdentity
import P.ResidueConePoints.ProjectiveLinePoints.MatrixCast
import P.GaloisPrimeEstimates.ScaleParameters.LtOfLtOfLePowPosLe

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.LogZeroIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {n : ℕ} {T matrixInProof_20 isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {lab : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : BinaryForms.Data w.W.M k}

open Classical in
theorem labLeMass (hI : MatrixLabSubmoduleSomeData w ω n T matrixInProof_20 isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B j lab b k V cN D) (h3 : 3 * τ ≤ matrixInProof_981)
    {P : Nat.Primes} (errInProof_14 : P ∈ ω.S) (optionInProof_2 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
    (idealSpan_49 : w.ScCondition P n τ optionInProof_2 V) (hinj : Function.Injective fun v => (cN v : ZMod (P : ℕ)))
    (distPolynomialIdentity : ∀ v, dist (w.polynomialIdentity P (D.z v)) (w.derivationInProof.lNeCard P n b
      (submoduleZMod_3 optionInProof_2 (none, lab) (some (.inr j), lab) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {t : ℝ} (ht1Impl : 1 ≤ t) (ht : t ≤ matrixInProof_20) {Θ : Type} [Fintype Θ] (Z : MixedSampleSpace → Θ) (hZImpl : IsUniformLocal Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : eventProbability (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ matrixInProof_981 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hMvPolynomialLeMax : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, IsDeterminedBy (V (some γ)) Z)
    (E₁ : w.SupportMonomialDataMatrixExtData (k + 1)) (hCastSuccEqMatrix : ∀ v : Fin k, E₁.existsIsUnitFactorial v.castSucc = matrixInProof_31 ((cN v : ℤ) : 𝓞 L))
    (lastInProof_10 : E₁.existsIsUnitFactorial (Fin.last k) = matrixInProof_359) (hCastSuccIdentity_3 : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.polynomialIdentity P (E₁.z (Fin.last k))) (t.toNNReal • entropyFiltration (w.A.res P) Z) ≤ 3)
    (hlowImpl : ∀ hP : P ∈ w.submoduleAddSubmonoid, ∀ nd : Fin (k + 1) → OnePoint (AlgebraicClosureZMod P), Function.Injective nd →
      (∀ v, quantitativeInProof_3 (w.ι P hP) (E₁.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) → ∀ (z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.polynomialIdentity P (E₁.z v)) → ∀ (s : OnePoint (AlgebraicClosureZMod P)) (p : L × L), p ≠ 0 →
        radius (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ radius ((E₁.h w.W.mass).fiber p) ^ 2 + 1) :
    2 * k * rangeIoiInr n b j lab A₀ t - matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      radius ((E₁.h w.W.mass).fiber (0, 1)) ^ 2 - radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 := by
  have hk := hI.hk
  have hT := hI.hT
  have hPrimesEqMemCoe : P ∈ w.submoduleAddSubmonoid := hI.hω (Finset.mem_coe.2 errInProof_14)
  have naturalInProof_35 : 7 ≤ (P : ℕ) := ω.naturalInProof P errInProof_14
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hCardIdentity_27 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    have h1 : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [h1, Module.finrank_eq_card_basis w.b]
  have hCIdentity_3 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod]
    push_cast
    rw [hCardIdentity_27, mul_comm]
    exact hI.hcard
  have he₀ : 0 ≤ e₁ := le_trans dist_nonneg (distPolynomialIdentity ⟨0, by omega⟩)
  have inlInProof_57 := hI.hτ
  have hValueNonneg_104 : 0 ≤ matrixInProof_981 := inlInProof_57.trans hI.hLe_10
  have hInrEqLog_2 : τ ≤ matrixInProof_981 / 3 := by linarith only [h3]
  set N' : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hAddIdentity_18
  have hinjImpl : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hCardIdentity_28 : N'.card = k := by
    rw [hAddIdentity_18, Finset.card_image_of_injective _ hinjImpl]
    simp
  have hOnePointNotMemN : (OnePoint.infty : OnePoint (ZMod (P : ℕ))) ∉ N' := by simp [hAddIdentity_18]
  have hPosLog : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.realInProof_4 P errInProof_14)⟩
  have squarefreeInProof_10 : IsUniformLocal fun o (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => optionInProof_2 α o := by convert idealSpan_49.1
  obtain ⟨hcong, hnorm, -, -⟩ := zMODCard (w.sys P naturalInProof_35) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), lab))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab)) w.fueterPolyaConjectureStatement (by linarith only [hT]) (hI.hn P errInProof_14)
    (by simp) hCIdentity_3 hI.hb hI.hMatrixBound_2 hPosLog hI.hint hOnePointNotMemN (by rw [hCardIdentity_28]; exact hk)
    (by rw [hCardIdentity_28]; exact hI.hMatrixBound) (by linarith only [hI.hMatrixBound_4]) optionInProof_2 squarefreeInProof_10
  set x := coneSubmoduleZMod (w.sys P naturalInProof_35) n b optionInProof_2 ((none : Option (σ₀ ⊕ σ₁)), lab)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab) with hxdef
  let f : σ₀ ⊕ σ₁ → Θ → 𝓞 L := fun γ θ => if h : ∃ o, Z o = θ then V (some γ) h.choose else 0
  have hf : ∀ γ ∈ A₀, ∀ o, V (some γ) o = f γ (Z o) := by
    intro γ hγ o
    have h : ∃ o', Z o' = Z o := ⟨o, rfl⟩
    simp only [f]
    rw [dif_pos h]
    exact hA γ hγ o h.choose h.choose_spec.symm
  let zMod_274 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n) := fun α θ =>
    if α.1 = some (.inr j) then w.fractionRingAlgebraMap P n (α.2 • κ θ) else α.1.elim 0 fun γ => w.fractionRingAlgebraMap P n (α.2 • f γ θ)
  let infinitePlaceInProof : Θ → ZMod ((P : ℕ) ^ n) := fun θ => w.fractionRingAlgebraMap P n (lab • κ θ)
  have hInrEqBy_5 : ∀ τ'', eventProbability (fun o => optionInProof_2 (some (.inr j), τ'') o ≠ w.fractionRingAlgebraMap P n (τ'' • κ (Z o))) ≤ matrixInProof_981 := by
    intro τ''
    refine (inrIdentity_77.addBound_184 (B := fun o => optionInProof_2 (some (.inr j), τ'') o ≠ w.fractionRingAlgebraMap P n (τ'' • V (some (.inr j)) o))
      (C := fun o => κ (Z o) ≠ V (some (.inr j)) o) ?_ (idealSpan_49.2 _ _) hκ).trans (by linarith only [hInrEqLog_2, hValueNonneg_104])
    intro o h
    by_contra hc
    push_neg at hc
    exact h (by rw [hc.1, hc.2])
  have hL : eventProbability (fun o => submoduleZMod_31 optionInProof_2 ((none : Option (σ₀ ⊕ σ₁)), lab) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab)
      none o ≠ infinitePlaceInProof (Z o)) ≤ matrixInProof_981 := hInrEqBy_5 lab
  have hIABound := inrIdentity_77.labNotMem A₀ j lab
  have hInrIdentity_13 := inrIdentity_77.inrNotMemLab hMvPolynomialLeMax lab
  have hSubmoduleDepEqBy : ∀ α ∈ imageUniv A₀ j lab, eventProbability (fun o => optionInProof_2 α o ≠ zMod_274 α (Z o)) ≤ matrixInProof_981 := by
    rintro ⟨a, τ''⟩ hα
    rcases inrIdentity_77.inrIdentity_10 hα with ⟨γ, hγ, ha⟩ | ⟨ha, hl⟩
    · simp only at ha
      subst ha
      have hNeInProof : (some γ : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := fun he => hMvPolynomialLeMax (Option.some_injective _ he ▸ hγ)
      have hExpIdentity_8 : ∀ o, zMod_274 (some γ, τ'') (Z o) = w.fractionRingAlgebraMap P n (τ'' • V (some γ) o) := fun o => by
        simp only [zMod_274, if_neg hNeInProof, Option.elim_some]
        rw [hf γ hγ o]
      refine le_trans (ZeroFreeHalfPlane.unfoldMeasureRealMonoLe fun o h => ?_) ((idealSpan_49.2 (some γ) τ'').trans (by linarith only [hInrEqLog_2, hValueNonneg_104]))
      rwa [hExpIdentity_8 o] at h
    · simp only at ha
      subst ha
      set τ₂ := τ''
      have hExpIdentity_8 : ∀ o, zMod_274 (some (.inr j), τ₂) (Z o) = w.fractionRingAlgebraMap P n (τ₂ • κ (Z o)) := fun o => by
        simp only [zMod_274, if_pos rfl]
      refine le_trans (ZeroFreeHalfPlane.unfoldMeasureRealMonoLe fun o h => ?_) (hInrEqBy_5 τ₂)
      rwa [hExpIdentity_8 o] at h
  have ht0Impl : (0 : ℝ) ≤ t := by linarith only [ht1Impl]
  have evalInProof_32 := onePointCard (w.sys P naturalInProof_35) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), lab))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab)) w.fueterPolyaConjectureStatement (by linarith only [hT]) (hI.hn P errInProof_14) (by simp) hCIdentity_3
    hI.hb hI.hMatrixBound_2 hPosLog hI.hint hOnePointNotMemN (by rw [hCardIdentity_28]; exact hk) (by rw [hCardIdentity_28]; exact hI.hMatrixBound) hValueNonneg_104 hI.hCardBound_5
    optionInProof_2 squarefreeInProof_10 none (by simpa [onePointZMod_18] using hOnePointNotMemN) Z hZImpl hΘ (imageUniv A₀ j lab) hIABound hInrIdentity_13 infinitePlaceInProof zMod_274 hL hSubmoduleDepEqBy t.toNNReal
    (by rw [Real.coe_toNNReal _ ht0Impl]; exact ht)
  have wi' := evalInProof_32 OnePoint.infty
  have hgm := coneRangeEqLab_2 w.fueterPolyaConjectureStatement (p := (P : ℕ)) (n := n) b j lab hI.hb hPosLog (fun m μ => (hI.hint m μ).1) A₀ hMvPolynomialLeMax
    ht0Impl
  have hgp : onePointZMod_18 (P : ℕ) none = OnePoint.infty := rfl
  have hAddEqLeTrans_2 : coneRange (P : ℕ) n b ((none : Option (σ₀ ⊕ σ₁)), lab) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab)
      (imageUniv A₀ j lab) t.toNNReal = rangeIoiInr n b j lab A₀ t := by
    exact hgm
  rw [hAddEqLeTrans_2, hCardIdentity_28, hgp] at wi'
  have hCoreEqDerivation : ∀ v, (w.core P).evalEqZero_2 (x (cN v)) = w.derivationInProof.lNeCard P n b (submoduleZMod_3 optionInProof_2 ((none : Option (σ₀ ⊕ σ₁)), lab)
      ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    rw [ZeroFreeHalfPlane.PairMemDomUpperData.coreIdentity w.derivationInProof P naturalInProof_35]
    rfl
  have hZModIdentity_45 : ∀ v, x (((cN v : ZMod P)).val : ℤ) = x (cN v) := fun v =>
    hcong _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp))
  have hMatrixNonneg_2 : 0 ≤ matrixInProof_20 := by linarith only [hI.hMatrixBound_4]
  have hT0Impl : 0 ≤ T := by linarith only [hT]
  have hx0 : radius (x 0) ≤ matrixInProof_20 * T := by
    have hF : (fun o α => submoduleZMod_3 optionInProof_2 ((none : Option (σ₀ ⊕ σ₁)), lab)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => optionInProof_2 α o := by
      funext o α
      simp [submoduleZMod_3]
    have h1 := Cone.sqrtBound_2 (w.sys P naturalInProof_35) hI.hb (ϱ := matrixInProof_20.toNNReal) (F := fun o α => optionInProof_2 α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le hMatrixNonneg_2).2 (hI.hMatrixBound_2 α 0 μ)) (by convert idealSpan_49.1)
    have hValueNonneg_37 : x 0 = Cone.lNeCard (w.sys P naturalInProof_35) n b fun o α => optionInProof_2 α o := by
      rw [hxdef, coneSubmoduleZMod, hF]
    rw [hValueNonneg_37]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ hMatrixNonneg_2]
    refine mul_le_mul_of_nonneg_left ?_ hMatrixNonneg_2
    have hLogLeS : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul hCIdentity_3 (hI.hn P errInProof_14) hLogLeS hT0Impl
      _ = T := Real.sqrt_mul_self hT0Impl
  have hxs : ∀ s, radius (x s) ≤ matrixInProof_20 * T := by
    intro s
    have e : radius (x s) = radius (x 0) :=
      (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 (by rw [hnorm s, hnorm 0])
    rw [e]
    exact hx0
  have hOnePointIdentity_2 : ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) (K := AlgebraicClosureZMod P) (OnePoint.infty : OnePoint (ZMod P)) = OnePoint.infty := by
    simp [ArithmeticProofFramework.ResidueGeometry.onePointEmbedding]
  have hOnePointEqZMod : ∀ v, ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN v =
      ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) ((cN v : ZMod P) : OnePoint (ZMod P)) := fun v =>
    (ZeroFreeHalfPlane.WiExistsFinSuccTheory.zModOnePoint P (cN v)).symm
  have hInjectiveIdentity_7 : Function.Injective (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN) := fun a a' h => by
    rw [hOnePointEqZMod, hOnePointEqZMod] at h
    exact hinjImpl ((ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)).injective h)
  have hInvFunIdentity : ∀ v, Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) (K := AlgebraicClosureZMod P)) (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN v) =
      ((cN v : ZMod P) : OnePoint (ZMod P)) := fun v => by
    rw [hOnePointEqZMod]; exact Function.leftInverse_invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)).injective _
  have hInvFunEqOnePoint : Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) (K := AlgebraicClosureZMod P)) OnePoint.infty = OnePoint.infty := by
    rw [← hOnePointIdentity_2]; exact Function.leftInverse_invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)).injective _
  have hUnivIdentity_7 : N'.map (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) = Finset.univ.image (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN) := by
    rw [hAddIdentity_18, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (hOnePointEqZMod v).symm
  have hInsertEqUniv : (insert OnePoint.infty N').map (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) =
      Finset.univ.image (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16 P cN) := by
    rw [Finset.map_insert, hUnivIdentity_7]
    ext s
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ',
      ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16, Fin.lastCases_castSucc, Fin.lastCases_last, hOnePointIdentity_2]
    tauto
  set z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F :=
    Function.extend (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN) (fun v => w.polynomialIdentity P (D.z v)) 0 with ratFunc_83
  have hz : ∀ v, z (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN v) = w.polynomialIdentity P (D.z v) := fun v => hInjectiveIdentity_7.extend_apply _ _ v
  set zeroMembership_2 := Function.update z OnePoint.infty (w.polynomialIdentity P (E₁.z (Fin.last k))) with zeroMembershipUpdate
  have hOnePointDistinct_4 : ∀ v, ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN v ≠ OnePoint.infty := fun v => OnePoint.coe_ne_infty _
  have hzI : ∀ v, zeroMembership_2 (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16 P cN v) = w.polynomialIdentity P (E₁.z v) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [zeroMembershipUpdate, ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16]
    | cast u => simp [zeroMembershipUpdate, ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16, Function.update_of_ne (hOnePointDistinct_4 u), hz, hCastSuccIdentity_3]
  set F₁ := t.toNNReal • entropyFiltration (w.core P).W' Z with intermediateFieldAdjoin_61
  set submoduleInProof_37 : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := fun s =>
    (w.core P).evalEqZero_2 (onePoint_5 x (Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) s)) with hfw
  set onePointRes_2 : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := fun s =>
    (w.core P).evalEqZero_2 (Function.update (onePoint_5 x) OnePoint.infty F₁ (Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) s))
    with wiInProof
  have hSubmoduleEqInr : ∀ v, submoduleInProof_37 (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN v) = w.derivationInProof.lNeCard P n b (submoduleZMod_3 optionInProof_2
      ((none : Option (σ₀ ⊕ σ₁)), lab) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    simp only [hfw, hInvFunIdentity]
    rw [← hCoreEqDerivation, ← hZModIdentity_45]
    rfl
  have hCastSuccEqSubmodule : ∀ v, onePointRes_2 (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16 P cN v.castSucc) = submoduleInProof_37 (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN v) := by
    intro v
    simp only [wiInProof, hfw, ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16, Fin.lastCases_castSucc, hInvFunIdentity]
    rw [Function.update_of_ne (OnePoint.coe_ne_infty _)]
  have hLocIdentity_32 : Loc Z := hZImpl.1
  have hInjectiveEqBy_5 : Function.Injective (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16 P cN) := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp [ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16] at h; exact absurd h.symm (hOnePointDistinct_4 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp [ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16] at h; exact absurd h (hOnePointDistinct_4 u)
      | cast u' => simp only [ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16, Fin.lastCases_castSucc] at h; rw [hInjectiveIdentity_7 h]
  have hdB : dist (frobeniusLimit (P : ℕ) (Finset.univ.image (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN)) z OnePoint.infty)
      (frobeniusLimit (P : ℕ) (Finset.univ.image (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN)) submoduleInProof_37 OnePoint.infty) ≤ k * e₁ := by
    refine (distBound_8 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hInjectiveIdentity_7 h]
    calc ∑ v, dist (z (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN v)) (submoduleInProof_37 (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hz, hSubmoduleEqInr]; exact distPolynomialIdentity v
      _ = k * e₁ := by simp
  have hF₁ : (w.core P).evalEqZero_2 F₁ = t.toNNReal • entropyFiltration (w.A.res P) Z := by
    rw [intermediateFieldAdjoin_61, Core.isometryDistEqEq, Core.rangeStepEq _ hLocIdentity_32]
  have hdA : dist (frobeniusLimit (P : ℕ) (Finset.univ.image (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16 P cN)) zeroMembership_2 OnePoint.infty)
      (frobeniusLimit (P : ℕ) (Finset.univ.image (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16 P cN)) onePointRes_2 OnePoint.infty) ≤ k * e₁ + 3 := by
    refine (distBound_8 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hInjectiveEqBy_5 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (zeroMembership_2 (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16 P cN v.castSucc))
            (onePointRes_2 (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16 P cN v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hzI, hCastSuccEqSubmodule, hCastSuccIdentity_3, hSubmoduleEqInr]; exact distPolynomialIdentity v
        _ = k * e₁ := by simp
    · rw [hzI]
      simp only [wiInProof, ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16, Fin.lastCases_last, hInvFunEqOnePoint, Function.update_self]
      rw [hF₁]; exact hy
  have hOnePointEqBy : ∀ u, radius (onePoint_5 x u) ≤ matrixInProof_20 * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [onePoint_5, OnePoint.elim_infty]; rw [radius, dist_self]; positivity
    | coe a => exact hxs _
  have hHZ : ArithmeticProofFramework.ResidueGeometry.H Z ≤ 2 * T := by
    refine (logBound_3 hLocIdentity_32).trans ?_
    rcases eq_or_ne (Fintype.card Θ : ℝ) 0 with h0 | h0
    · rw [h0, Real.log_zero]; linarith only [hT]
    · exact (Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm) hΘ).trans (by rw [Real.log_exp])
  have hMulEqBy_3 : radius F₁ ≤ t * √(2 * T) := by
    rw [intermediateFieldAdjoin_61, valuationIdentity_3, Real.coe_toNNReal _ ht0Impl]
    refine mul_le_mul_of_nonneg_left ?_ ht0Impl
    calc radius (entropyFiltration (w.core P).W' Z) = √(radius (entropyFiltration (w.core P).W' Z) ^ 2) := (Real.sqrt_sq (valueNonneg _)).symm
      _ = √(ArithmeticProofFramework.ResidueGeometry.H Z) := by rw [radius_sq_entropyFiltration_eq_entropy hLocIdentity_32]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt hHZ
  have hLeTransIdentity_30 : radius (fibZMod (P : ℕ) N' (onePoint_5 x) OnePoint.infty) ≤ k * (matrixInProof_20 * T) := by
    refine (ZeroFreeHalfPlane.WiExistsFinSuccTheory.sumBound_15 _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => hOnePointEqBy u).trans ?_
    rw [hCardIdentity_28, nsmul_eq_mul]
  have hInsertOnePoint_2 : radius (fibZMod (P : ℕ) (insert OnePoint.infty N') (Function.update (onePoint_5 x) OnePoint.infty F₁)
      OnePoint.infty) ≤ k * (matrixInProof_20 * T) + t * √(2 * T) := by
    refine (ZeroFreeHalfPlane.WiExistsFinSuccTheory.sumBound_15 _ _ _).trans ?_
    rw [Finset.sum_insert hOnePointNotMemN, Function.update_self, add_comm]
    refine add_le_add ?_ hMulEqBy_3
    refine (Finset.sum_le_card_nsmul N' _ (matrixInProof_20 * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact hOnePointNotMemN hu)]; exact hOnePointEqBy u
    · rw [hCardIdentity_28, nsmul_eq_mul]
  have hMatrixIdentity_7 : radius (fibZMod (P : ℕ) N' (onePoint_5 x) OnePoint.infty) =
      radius (frobeniusLimit (P : ℕ) (Finset.univ.image (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN)) submoduleInProof_37 OnePoint.infty) := by
    rw [inrIdentity_77.coreIdentity_5 w P, hUnivIdentity_7, hOnePointIdentity_2]
  have hInsertOnePoint : radius (fibZMod (P : ℕ) (insert OnePoint.infty N') (Function.update (onePoint_5 x) OnePoint.infty F₁)
      OnePoint.infty) = radius (frobeniusLimit (P : ℕ) (Finset.univ.image (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16 P cN)) onePointRes_2 OnePoint.infty) := by
    rw [inrIdentity_77.coreIdentity_5 w P, hInsertEqUniv, hOnePointIdentity_2]
  rw [hMatrixIdentity_7, hInsertOnePoint] at wi'
  rw [hMatrixIdentity_7] at hLeTransIdentity_30
  rw [hInsertOnePoint] at hInsertOnePoint_2
  set E := inrIdentity_77.matrixCast w cN D hI.hg hI.hfin (by omega) with hBallIdentity_2
  have mulLeAdd : ∀ v, quantitativeInProof_3 (w.ι P hPrimesEqMemCoe) (E.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN v)) = 0 := by
    intro v
    simp [hBallIdentity_2, inrIdentity_77.matrixCast, ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8, quantitativeInProof_3, BinaryForms.homogeneousCoords, matrixInProof_31]
  have hSupportMonomialIdentity_11 : ∀ v, quantitativeInProof_3 (w.ι P hPrimesEqMemCoe) (E₁.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16 P cN v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => rw [lastInProof_10]; simp [ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16, quantitativeInProof_3, BinaryForms.homogeneousCoords, matrixInProof_359]
    | cast u => rw [hCastSuccEqMatrix]; simp [ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16, ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8, quantitativeInProof_3, BinaryForms.homogeneousCoords, matrixInProof_31]
  have hUnivIdentity_6 : radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 ≤
      radius (frobeniusLimit (P : ℕ) (Finset.univ.image (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN)) z OnePoint.infty) ^ 2 :=
    (primesOnePoint w ω hI.hω E).1 P hPrimesEqMemCoe (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN) hInjectiveIdentity_7 mulLeAdd z hz OnePoint.infty (0, 1)
      (by simp)
  have hOnePointIdentity := hlowImpl hPrimesEqMemCoe (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16 P cN) hInjectiveEqBy_5 hSupportMonomialIdentity_11 zeroMembership_2 hzI OnePoint.infty (0, 1) (by simp)
  set hAuxBnd := radius (frobeniusLimit (P : ℕ) (Finset.univ.image (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16 P cN)) zeroMembership_2 OnePoint.infty)
  set hMatrixConditionIdentity_2 := radius (frobeniusLimit (P : ℕ) (Finset.univ.image (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16 P cN)) onePointRes_2 OnePoint.infty)
  set powBoundInProof_14 := radius (frobeniusLimit (P : ℕ) (Finset.univ.image (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN)) z OnePoint.infty)
  set hNBound_12 := radius (frobeniusLimit (P : ℕ) (Finset.univ.image (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN)) submoduleInProof_37 OnePoint.infty)
  have hIntegrableGtMul_2 : hMatrixConditionIdentity_2 - (k * e₁ + 3) ≤ hAuxBnd := by
    have := dist_triangle (frobeniusLimit (P : ℕ) (Finset.univ.image (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16 P cN)) onePointRes_2 OnePoint.infty)
      (frobeniusLimit (P : ℕ) (Finset.univ.image (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_16 P cN)) zeroMembership_2 OnePoint.infty) 0
    rw [dist_comm] at hdA
    simp only [hAuxBnd, hMatrixConditionIdentity_2, radius] at this ⊢
    linarith
  have htargetInProof : powBoundInProof_14 ≤ hNBound_12 + k * e₁ := by
    have := dist_triangle (frobeniusLimit (P : ℕ) (Finset.univ.image (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN)) z OnePoint.infty)
      (frobeniusLimit (P : ℕ) (Finset.univ.image (ZeroFreeHalfPlane.WiExistsFinSuccTheory.onePoint_8 P cN)) submoduleInProof_37 OnePoint.infty) 0
    simp only [powBoundInProof_14, hNBound_12, radius] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hQ : 0 ≤ matrixInProof_20 * T := by positivity
  have hsTImpl : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left hT0Impl]; nlinarith only [hT]
  have hCoeffEqMulPos : (k : ℝ) * (matrixInProof_20 * T) + t * √(2 * T) ≤ 2 * k * (matrixInProof_20 * T) := by
    have : t * √(2 * T) ≤ matrixInProof_20 * T := mul_le_mul ht hsTImpl (Real.sqrt_nonneg _) hMatrixNonneg_2
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have hValueNonnegIdentity_3 := ZeroFreeHalfPlane.WiExistsFinSuccTheory.powBoundInProof_107 (valueNonneg _) (valueNonneg _) (by positivity) hIntegrableGtMul_2 hInsertOnePoint_2
  have hValueNonnegIdentity_2 := ZeroFreeHalfPlane.WiExistsFinSuccTheory.powBoundInProof_34 (valueNonneg _) htargetInProof hLeTransIdentity_30 (by positivity)
  have h1 : 2 * ((k : ℝ) * (matrixInProof_20 * T) + t * √(2 * T)) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (matrixInProof_20 * T) := by
    have := mul_le_mul hCoeffEqMulPos hδ (by positivity) (by positivity)
    nlinarith only [this]
  have h2' : ((k : ℝ) * e₁) ^ 2 ≤ k ^ 2 * (e₁ + 3) * (matrixInProof_20 * T) := by
    have hMulLeT_2 : matrixInProof_20 ≤ matrixInProof_20 * T := by nlinarith only [hT, hI.hMatrixBound_4]
    have : e₁ * e₁ ≤ (e₁ + 3) * (matrixInProof_20 * T) := mul_le_mul (by linarith) (hI.he₁.trans hMulLeT_2) he₀ (by linarith)
    have hk2Impl : (0 : ℝ) ≤ k ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this hk2Impl]
  have h3Impl : 2 * ((k : ℝ) * (matrixInProof_20 * T)) * (k * e₁) ≤ 2 * k ^ 2 * (e₁ + 3) * (matrixInProof_20 * T) := by
    have : (k : ℝ) ^ 2 * e₁ * (matrixInProof_20 * T) ≤ k ^ 2 * (e₁ + 3) * (matrixInProof_20 * T) := by
      have := mul_le_mul_of_nonneg_left (by linarith : e₁ ≤ e₁ + 3) (by positivity : (0 : ℝ) ≤ k ^ 2 * (matrixInProof_20 * T))
      linarith only [this]
    linarith only [this]
  have hMatrixIdentity_16 : 0 ≤ 10 * matrixInProof_20 ^ 2 * T := by positivity
  have hMulLeMulOfNonnegLeftIdentity : 0 ≤ (k : ℝ) ^ 2 * (e₁ + 3) * (matrixInProof_20 * T) := by positivity
  unfold matrixCard_2
  linarith only [hOnePointIdentity, hUnivIdentity_6, hValueNonnegIdentity_3, hValueNonnegIdentity_2, wi', h1, h2', h3Impl, hMatrixIdentity_16, hMulLeMulOfNonnegLeftIdentity]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.LogZeroIsGaloisTheory
