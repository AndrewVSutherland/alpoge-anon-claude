module
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLabSubmoduleSomeData
public import P.ResidueConePoints.ProjectiveLinePoints.AttachOnePoint
import P.ResidueConePoints.ProjectiveLinePoints.HiiUpdateOfNe
import P.ResidueConePoints.ProjectiveLinePoints.ImageUniv
import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
import P.ResidueConePoints.CoordinateUpdates.OnePointCard
import P.ResidueConePoints.ProjectiveLinePoints.Isomorphic
import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
import P.ResidueConePoints.ProjectiveLinePoints.OnePoint
import P.ResidueConePoints.PrimewiseSpans.InlIdentity
import P.ResidueConePoints.ProjectiveLinePoints.MatrixCast2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.IsGaloisHouseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {n : ℕ} {T matrixInProof_20 isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {lab : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : BinaryForms.Data w.W.M k}

open Classical in
theorem inrBound_3 (hI : MatrixLabSubmoduleSomeData w ω n T matrixInProof_20 isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B j lab b k V cN D) (h3 : 3 * τ ≤ matrixInProof_981)
    {P : Nat.Primes} (errInProof_14 : P ∈ ω.S) (optionInProof_2 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
    (idealSpan_49 : w.ScCondition P n τ optionInProof_2 V) (hinj : Function.Injective fun v => (cN v : ZMod (P : ℕ)))
    (distPolynomialIdentity : ∀ v, dist (w.polynomialIdentity P (D.z v)) (w.derivationInProof.lNeCard P n b
      (submoduleZMod_3 optionInProof_2 (none, lab) (some (.inr j), lab) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (u : 𝓞 L) (hu : ∀ v, w.fractionRingAlgebraMap P 1 (lab • u - ((cN v : ℤ) : 𝓞 L)) ≠ 0)
    {t : ℝ} (ht1Impl : 1 ≤ t) (ht : t ≤ matrixInProof_20) {Θ : Type} [Fintype Θ] (Z : MixedSampleSpace → Θ) (hZImpl : IsUniformLocal Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : eventProbability (fun o => κ (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ matrixInProof_981 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hMvPolynomialLeMax : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, IsDeterminedBy (V (some γ)) Z)
    (E₁ : w.SupportMonomialDataMatrixExtData (k + 1)) (hCastSuccEqMatrix : ∀ v : Fin k, E₁.existsIsUnitFactorial v.castSucc = matrixInProof_31 ((cN v : ℤ) : 𝓞 L))
    (lastInProof_10 : E₁.existsIsUnitFactorial (Fin.last k) = matrixInProof_31 (lab • u)) (hCastSuccIdentity_3 : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.polynomialIdentity P (E₁.z (Fin.last k))) (t.toNNReal • entropyFiltration (w.A.res P) Z) ≤ 3)
    (hlowImpl : ∀ hP : P ∈ w.submoduleAddSubmonoid, ∀ nd : Fin (k + 1) → OnePoint (AlgebraicClosureZMod P), Function.Injective nd →
      (∀ v, quantitativeInProof_3 (w.ι P hP) (E₁.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) → ∀ (z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.polynomialIdentity P (E₁.z v)) → ∀ (s : OnePoint (AlgebraicClosureZMod P)) (p : L × L), p ≠ 0 →
        radius (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ radius ((E₁.h w.W.mass).fiber p) ^ 2 + 1) :
    2 * k * rangeIoiInr n b j lab A₀ t - matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      radius ((E₁.h w.W.mass).fiber (0, 1)) ^ 2 - radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := ω.naturalInProof P errInProof_14
  have hP : P ∈ w.submoduleAddSubmonoid := hI.hω (Finset.mem_coe.2 errInProof_14)
  have hk := hI.hk
  have hT := hI.hT
  have hk0Impl : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have inlInProof_57 := hI.hτ
  have hLe_10 := hI.hLe_10
  have hMatrixNonneg_2 : 0 ≤ matrixInProof_20 := by linarith only [hI.hMatrixBound_4]
  have hT0Impl : 0 ≤ T := by linarith only [hT]
  have hOneBound_27 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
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
  have hPosLog : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.realInProof_4 P errInProof_14)⟩
  have he₀ : 0 ≤ e₁ := le_trans dist_nonneg (distPolynomialIdentity ⟨0, by omega⟩)
  obtain ⟨κ', hκ'⟩ : ∃ κ' : σ₀ ⊕ σ₁ → Θ → 𝓞 L, ∀ γ ∈ A₀, ∀ o, V (some γ) o = κ' γ (Z o) :=
    ⟨fun γ θ => if h : ∃ o, Z o = θ then V (some γ) h.choose else 0, fun γ hγ o => by
      have h : ∃ o', Z o' = Z o := ⟨o, rfl⟩
      simp only [dif_pos h]
      exact hA γ hγ _ _ h.choose_spec.symm⟩
  obtain ⟨s, hs, E', hHOther_2, -, -, hHOther, isWeightedHomogeneous_33, hOther, hA0Impl⟩ :=
    derivationIdentity_28 w hP h7 n j lab b hI.heq hI.hb V optionInProof_2 idealSpan_49 u Z κ (τ' := matrixInProof_981 / 3) hκ A₀ κ' hκ'
  obtain ⟨spanToList, hSqrtEqSqrtLeSqrt, hZModLab⟩ : ∃ spanToList : ℤ, ((spanToList : ℤ) : ZMod ((P : ℕ) ^ 1)) = w.fractionRingAlgebraMap P 1 (lab • u) ∧
      eventProbability (fun o => submoduleZMod_31 E' ((none : Option (σ₀ ⊕ σ₁)), lab) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab)
        (some spanToList) o ≠ w.fractionRingAlgebraMap P n (lab • κ (Z o))) ≤ 2 * τ + matrixInProof_981 / 3 := by
    rcases Nat.eq_zero_or_pos n with hn0Impl | hn1
    · subst hn0Impl
      refine ⟨((w.fractionRingAlgebraMap P 1 (lab • u)).val : ℤ), ?_, ?_⟩
      · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      · have hsub : Subsingleton (ZMod ((P : ℕ) ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero _)
        have hz : ∀ o, ¬ (submoduleZMod_31 E' ((none : Option (σ₀ ⊕ σ₁)), lab) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab)
            (some (((w.fractionRingAlgebraMap P 1 (lab • u)).val : ℕ) : ℤ)) o ≠ w.fractionRingAlgebraMap P 0 (lab • κ (Z o))) :=
          fun o h => h (Subsingleton.elim _ _)
        have h0 : eventProbability (fun o => submoduleZMod_31 E' ((none : Option (σ₀ ⊕ σ₁)), lab)
            ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab) (some (((w.fractionRingAlgebraMap P 1 (lab • u)).val : ℕ) : ℤ)) o ≠
              w.fractionRingAlgebraMap P 0 (lab • κ (Z o))) = 0 := by
          unfold eventProbability
          simp only [hz, Set.setOf_false, MeasureTheory.measureReal_empty]
        rw [h0]
        linarith only [inlInProof_57, hLe_10]
    · refine ⟨s, ?_, isWeightedHomogeneous_33⟩
      rw [← w.zModIdentity_19 hP (j := 1) (n := n) hn1 (lab • u), ← hs, map_intCast]
  have hsvImpl : ∀ v, ((spanToList : ℤ) : ZMod (P : ℕ)) ≠ ((cN v : ℤ) : ZMod (P : ℕ)) := by
    intro v h
    apply hu v
    rw [map_sub, ← hSqrtEqSqrtLeSqrt, w.zModIdentity_29 hP 1 (cN v), ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (spanToList - cN v) (P : ℕ)).1 (by push_cast; rw [h, sub_self])
  set argInProof_2 : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hNdImpl
  have hinjImpl : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hNcard : argInProof_2.card = k := by
    rw [hNdImpl, Finset.card_image_of_injective _ hinjImpl]
    simp
  have hOnePointNotMemN : (OnePoint.infty : OnePoint (ZMod (P : ℕ))) ∉ argInProof_2 := by simp [hNdImpl]
  have hZModIdentity_29 : onePointZMod_18 (P : ℕ) (some spanToList) = ((spanToList : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := rfl
  have hZModDistinct_5 : ∀ v, ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ≠ onePointZMod_18 (P : ℕ) (some spanToList) := by
    intro v h
    rw [hZModIdentity_29] at h
    exact hsvImpl v (OnePoint.coe_injective h).symm
  have hArgEqBy : onePointZMod_18 (P : ℕ) (some spanToList) ∉ argInProof_2 := by
    rw [hNdImpl, Finset.mem_image]
    rintro ⟨v, -, h⟩
    exact hZModDistinct_5 v h
  have hIABound : ((none : Option (σ₀ ⊕ σ₁)), lab) ∉ imageUniv_2 A₀ lab := by simp [imageUniv_2]
  have hInrIdentity_13 : ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab) ∉ imageUniv_2 A₀ lab := by simp [imageUniv_2, hMvPolynomialLeMax]
  have fderivInProof_24 : 2 * τ + matrixInProof_981 / 3 ≤ matrixInProof_981 := by linarith only [h3]
  have hSubmoduleDepEqBy : ∀ α ∈ imageUniv_2 A₀ lab, eventProbability (fun o => E' α o ≠ (fun (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) θ =>
      α.1.elim (w.fractionRingAlgebraMap P n (α.2 • κ θ)) fun γ => w.fractionRingAlgebraMap P n (α.2 • κ' γ θ)) α (Z o)) ≤ matrixInProof_981 := by
    rintro ⟨hOneBound_38, hOutIdentity_2⟩ hα
    simp only [imageUniv_2, Finset.mem_union, Finset.mem_product, Finset.mem_image, Finset.mem_univ, and_true,
      Finset.mem_filter, true_and, Prod.mk.injEq] at hα
    rcases hα with ⟨γ, hγ, rfl⟩ | ⟨τ'', isSymmInProof_33, rfl, rfl⟩
    · exact (hA0Impl γ hγ hOutIdentity_2).trans hLe_10
    · exact (hOther τ'' isSymmInProof_33).trans fderivInProof_24
  obtain ⟨hcong, hnorm, -, -⟩ := zMODCard (w.sys P h7) b argInProof_2 (i := ((none : Option (σ₀ ⊕ σ₁)), lab))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab)) w.fueterPolyaConjectureStatement (by linarith only [hT]) (hI.hn P errInProof_14)
    (by simp) hCIdentity_3 hI.hb hI.hMatrixBound_2 hPosLog hI.hint hOnePointNotMemN (by rw [hNcard]; exact hk)
    (by rw [hNcard]; exact hI.hMatrixBound) (by linarith only [hI.hMatrixBound_4]) E' hHOther_2
  set x := coneSubmoduleZMod (w.sys P h7) n b E' ((none : Option (σ₀ ⊕ σ₁)), lab)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab) with hxdef
  have evalInProof_32 := onePointCard (w.sys P h7) b argInProof_2 (i := ((none : Option (σ₀ ⊕ σ₁)), lab))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab)) w.fueterPolyaConjectureStatement (by linarith only [hT]) (hI.hn P errInProof_14) (by simp) hCIdentity_3
    hI.hb hI.hMatrixBound_2 hPosLog hI.hint hOnePointNotMemN (by rw [hNcard]; exact hk) (by rw [hNcard]; exact hI.hMatrixBound)
    (le_trans inlInProof_57 hLe_10) hI.hCardBound_5 E' hHOther_2 (some spanToList) hArgEqBy Z hZImpl hΘ (imageUniv_2 A₀ lab) hIABound hInrIdentity_13
    (fun θ => w.fractionRingAlgebraMap P n (lab • κ θ)) (fun α θ => α.1.elim (w.fractionRingAlgebraMap P n (α.2 • κ θ)) fun γ => w.fractionRingAlgebraMap P n (α.2 • κ' γ θ))
    (hZModLab.trans fderivInProof_24) hSubmoduleDepEqBy t.toNNReal (by rw [Real.coe_toNNReal _ (by linarith only [ht1Impl])]; exact ht)
  have matrixInProof_104 := evalInProof_32 OnePoint.infty
  rw [hNcard, coneRangeEqLab w.fueterPolyaConjectureStatement b j lab hI.hb hPosLog hI.heq (fun m μ => (hI.hint m μ).1) A₀
    (by linarith only [ht1Impl] : (0 : ℝ) ≤ t)] at matrixInProof_104
  have hx0 : radius (x 0) ≤ matrixInProof_20 * T := by
    have hF : (fun o α => submoduleZMod_3 E' ((none : Option (σ₀ ⊕ σ₁)), lab)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => E' α o := by
      funext o α
      simp [submoduleZMod_3]
    have h1 := Cone.sqrtBound_2 (w.sys P h7) hI.hb (ϱ := matrixInProof_20.toNNReal) (F := fun o α => E' α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le hMatrixNonneg_2).2 (hI.hMatrixBound_2 α 0 μ)) hHOther_2
    have hValueNonneg_37 : x 0 = Cone.lNeCard (w.sys P h7) n b fun o α => E' α o := by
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
  have hOnePointEqBy : ∀ u, radius (onePoint_5 x u) ≤ matrixInProof_20 * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [onePoint_5, OnePoint.elim_infty]; rw [radius, dist_self]; positivity
    | coe a => exact hxs _
  let ρ : OnePoint (ZMod (P : ℕ)) ↪ OnePoint (AlgebraicClosureZMod P) := ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)
  let nd : Fin k → OnePoint (AlgebraicClosureZMod P) := fun v => ρ ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  let onePointLastCases : Fin (k + 1) → OnePoint (AlgebraicClosureZMod P) := fun v => Fin.lastCases (ρ (onePointZMod_18 (P : ℕ) (some spanToList))) nd v
  have hnd : Function.Injective nd := ρ.injective.comp hinjImpl
  have hInjectiveDistinct_2 : ∀ v, nd v ≠ ρ (onePointZMod_18 (P : ℕ) (some spanToList)) := fun v h => hZModDistinct_5 v (ρ.injective h)
  have hInjectiveEqBy_12 : Function.Injective onePointLastCases := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp only [onePointLastCases, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (hInjectiveDistinct_2 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp only [onePointLastCases, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (hInjectiveDistinct_2 u)
      | cast u' => simp only [onePointLastCases, Fin.lastCases_castSucc] at h; rw [hnd h]
  have hN : Finset.univ.image nd = argInProof_2.map ρ := by
    rw [hNdImpl, Finset.map_eq_image, Finset.image_image]
    rfl
  have intermediateFieldInProof_132 : Finset.univ.image onePointLastCases = (insert (onePointZMod_18 (P : ℕ) (some spanToList)) argInProof_2).map ρ := by
    rw [Finset.map_insert, ← hN]
    ext r
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', onePointLastCases,
      Fin.lastCases_castSucc, Fin.lastCases_last]
    tauto
  have hMatrix_11 : ∀ c : ℤ, quantitativeInProof_3 (w.ι P hP) (matrixInProof_31 ((c : ℤ) : 𝓞 L))
      (BinaryForms.homogeneousCoords (ρ ((c : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) = 0 := by
    intro c
    simp [ρ, ArithmeticProofFramework.ResidueGeometry.onePointEmbedding, quantitativeInProof_3, BinaryForms.homogeneousCoords, matrixInProof_31]
  have hPK : ((P : ℕ) : AlgebraicClosureZMod P) = 0 := by
    rw [← map_natCast (algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P)), ZMod.natCast_self, map_zero]
  have hι : w.ι P hP (lab • u) = ((spanToList : ℤ) : AlgebraicClosureZMod P) := by
    rw [w.hPrimesZModIdentity P hP, ← w.spanIdentity_12 hP 1 (lab • u), ← hSqrtEqSqrtLeSqrt, ← Int.cast_natCast, ZMod.val_intCast, Int.emod_def]
    push_cast
    simp [hPK]
  have hMatrixIdentity_84 : quantitativeInProof_3 (w.ι P hP) (matrixInProof_31 (lab • u)) (BinaryForms.homogeneousCoords (ρ (onePointZMod_18 (P : ℕ) (some spanToList)))) = 0 := by
    simp [ρ, ArithmeticProofFramework.ResidueGeometry.onePointEmbedding, quantitativeInProof_3, BinaryForms.homogeneousCoords, matrixInProof_31, onePointZMod_18, hι]
  set wittVector_116 := HouseIntCastToFTheory.matrixCast w cN D hI.hg hI.hfin (by omega) with matrixCast_20
  have hSupportMonomialIdentity_10 : ∀ v, quantitativeInProof_3 (w.ι P hP) (wittVector_116.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0 := fun v => hMatrix_11 (cN v)
  have hAlgebraMapEqBy_21 : ∀ v, quantitativeInProof_3 (w.ι P hP) (E₁.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (onePointLastCases v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => rw [lastInProof_10]; simp only [onePointLastCases, Fin.lastCases_last]; exact hMatrixIdentity_84
    | cast v => rw [hCastSuccEqMatrix v]; simp only [onePointLastCases, Fin.lastCases_castSucc]; exact hMatrix_11 (cN v)
  let fderivEqZero_2 : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := Function.extend nd (fun v => w.polynomialIdentity P (D.z v)) 0
  have hzDImpl : ∀ v, fderivEqZero_2 (nd v) = w.polynomialIdentity P (wittVector_116.z v) := fun v => hnd.extend_apply _ _ _
  let hEMembership_4 : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := Function.extend onePointLastCases (fun v => w.polynomialIdentity P (E₁.z v)) 0
  have hEIdentity_2 : ∀ v, hEMembership_4 (onePointLastCases v) = w.polynomialIdentity P (E₁.z v) := fun v => hInjectiveEqBy_12.extend_apply _ _ _
  have hUnivIdentity_6 : radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 ≤ radius (frobeniusLimit (P : ℕ) (Finset.univ.image nd) fderivEqZero_2 (ρ OnePoint.infty)) ^ 2 :=
    (primesOnePoint w ω hI.hω wittVector_116).1 P hP nd hnd hSupportMonomialIdentity_10 fderivEqZero_2 hzDImpl (ρ OnePoint.infty) (0, 1) (by simp)
  have hOnePointIdentity := hlowImpl hP onePointLastCases hInjectiveEqBy_12 hAlgebraMapEqBy_21 hEMembership_4 hEIdentity_2 (ρ OnePoint.infty) (0, 1) (by simp)
  set F₁ := t.toNNReal • entropyFiltration (w.core P).W' Z with intermediateFieldAdjoin_61
  let submoduleInProof_37 : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := fun r => (w.core P).evalEqZero_2 (onePoint_5 x (Function.invFun ρ r))
  let onePointRes : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := fun r =>
    (w.core P).evalEqZero_2 (Function.update (onePoint_5 x) (onePointZMod_18 (P : ℕ) (some spanToList)) F₁ (Function.invFun ρ r))
  have hSubmoduleEqCore : ∀ v, submoduleInProof_37 (nd v) = (w.core P).evalEqZero_2 (x (cN v)) := by
    intro v
    simp only [submoduleInProof_37, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).evalEqZero_2 (x (((cN v : ZMod (P : ℕ)).val : ℕ) : ℤ)) = _
    rw [hcong _ (cN v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have hlabel : ∀ v, dist (w.polynomialIdentity P (D.z v)) (submoduleInProof_37 (nd v)) ≤ e₁ := by
    intro v
    have e : (w.core P).evalEqZero_2 (x (cN v)) = w.derivationInProof.lNeCard P n b (submoduleZMod_3 E' ((none : Option (σ₀ ⊕ σ₁)), lab)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab) (cN v : ZMod ((P : ℕ) ^ n))) := by
      rw [ZeroFreeHalfPlane.PairMemDomUpperData.coreIdentity w.derivationInProof P h7]
      rfl
    rw [hSubmoduleEqCore, e, hHOther]
    exact distPolynomialIdentity v
  have hCastSuccEqSubmodule_2 : ∀ v, onePointRes (onePointLastCases v.castSucc) = submoduleInProof_37 (nd v) := by
    intro v
    simp only [onePointRes, submoduleInProof_37, onePointLastCases, Fin.lastCases_castSucc, nd]
    rw [Function.leftInverse_invFun ρ.injective, Function.update_of_ne (hZModDistinct_5 v)]
  have hF₁ : (w.core P).evalEqZero_2 F₁ = t.toNNReal • entropyFiltration (w.A.res P) Z := by
    rw [intermediateFieldAdjoin_61, Core.isometryDistEqEq, Core.rangeStepEq _ hZImpl.1]
  have hdB : dist (frobeniusLimit (P : ℕ) (Finset.univ.image nd) fderivEqZero_2 (ρ OnePoint.infty))
      (frobeniusLimit (P : ℕ) (Finset.univ.image nd) submoduleInProof_37 (ρ OnePoint.infty)) ≤ k * e₁ := by
    refine (distBound_8 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hnd h]
    calc ∑ v, dist (fderivEqZero_2 (nd v)) (submoduleInProof_37 (nd v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hzDImpl]; exact hlabel v
      _ = k * e₁ := by simp
  have hdA : dist (frobeniusLimit (P : ℕ) (Finset.univ.image onePointLastCases) hEMembership_4 (ρ OnePoint.infty))
      (frobeniusLimit (P : ℕ) (Finset.univ.image onePointLastCases) onePointRes (ρ OnePoint.infty)) ≤ k * e₁ + 3 := by
    refine (distBound_8 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hInjectiveEqBy_12 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (hEMembership_4 (onePointLastCases v.castSucc)) (onePointRes (onePointLastCases v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hEIdentity_2, hCastSuccEqSubmodule_2, hCastSuccIdentity_3]; exact hlabel v
        _ = k * e₁ := by simp
    · rw [hEIdentity_2]
      simp only [onePointRes, onePointLastCases, Fin.lastCases_last]
      rw [Function.leftInverse_invFun ρ.injective, Function.update_self, hF₁]
      exact hy
  have hMatrixIdentity_7 : radius (fibZMod (P : ℕ) argInProof_2 (onePoint_5 x) OnePoint.infty) =
      radius (frobeniusLimit (P : ℕ) (Finset.univ.image nd) submoduleInProof_37 (ρ OnePoint.infty)) := by
    rw [hN]
    have hhom : frobeniusLimit (P : ℕ) (argInProof_2.map ρ) submoduleInProof_37 (ρ OnePoint.infty) = (w.core P).evalEqZero_2
        (frobeniusLimit (P : ℕ) (argInProof_2.map ρ) (fun r => onePoint_5 x (Function.invFun ρ r)) (ρ OnePoint.infty)) :=
      appRangeCondition (P : ℕ) (argInProof_2.map ρ) _ (ρ OnePoint.infty) (w.core P).φ ((w.core P).logLeNatAbs Unit)
    rw [hhom, ((w.core P).isometryDistEqEq_2 _ 0).2]
    rfl
  have hInsertOnePoint : radius (fibZMod (P : ℕ) (insert (onePointZMod_18 (P : ℕ) (some spanToList)) argInProof_2)
      (Function.update (onePoint_5 x) (onePointZMod_18 (P : ℕ) (some spanToList)) F₁) OnePoint.infty) =
      radius (frobeniusLimit (P : ℕ) (Finset.univ.image onePointLastCases) onePointRes (ρ OnePoint.infty)) := by
    rw [intermediateFieldInProof_132]
    have hhom : frobeniusLimit (P : ℕ) ((insert (onePointZMod_18 (P : ℕ) (some spanToList)) argInProof_2).map ρ) onePointRes (ρ OnePoint.infty) =
        (w.core P).evalEqZero_2 (frobeniusLimit (P : ℕ) ((insert (onePointZMod_18 (P : ℕ) (some spanToList)) argInProof_2).map ρ)
          (fun r => Function.update (onePoint_5 x) (onePointZMod_18 (P : ℕ) (some spanToList)) F₁ (Function.invFun ρ r))
          (ρ OnePoint.infty)) :=
      appRangeCondition (P : ℕ) _ _ (ρ OnePoint.infty) (w.core P).φ ((w.core P).logLeNatAbs Unit)
    rw [hhom, ((w.core P).isometryDistEqEq_2 _ 0).2]
    rfl
  have hHZ : ArithmeticProofFramework.ResidueGeometry.H Z ≤ 2 * T := by
    refine (logBound_3 hZImpl.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hT]
    · exact (Real.log_le_log (by exact_mod_cast h0) hΘ).trans (by rw [Real.log_exp])
  have hsTImpl : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left (by linarith only [hT])]; nlinarith only [hT]
  have hMulEqBy_3 : radius F₁ ≤ t * T := by
    rw [intermediateFieldAdjoin_61, valuationIdentity_3, Real.coe_toNNReal _ (by linarith only [ht1Impl])]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [ht1Impl])
    calc radius (entropyFiltration (w.core P).W' Z) = √(radius (entropyFiltration (w.core P).W' Z) ^ 2) := (Real.sqrt_sq (valueNonneg _)).symm
      _ = √(ArithmeticProofFramework.ResidueGeometry.H Z) := by rw [radius_sq_entropyFiltration_eq_entropy hZImpl.1]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt hHZ
      _ ≤ T := hsTImpl
  have hLeTransIdentity_30 : radius (fibZMod (P : ℕ) argInProof_2 (onePoint_5 x) OnePoint.infty) ≤ k * (matrixInProof_20 * T) := by
    refine (WiExistsFinSuccTheory.sumBound_15 _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => hOnePointEqBy u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have hInsertOnePoint_2 : radius (fibZMod (P : ℕ) (insert (onePointZMod_18 (P : ℕ) (some spanToList)) argInProof_2)
      (Function.update (onePoint_5 x) (onePointZMod_18 (P : ℕ) (some spanToList)) F₁) OnePoint.infty) ≤ k * (matrixInProof_20 * T) + t * T := by
    refine (WiExistsFinSuccTheory.sumBound_15 _ _ _).trans ?_
    rw [Finset.sum_insert hArgEqBy, Function.update_self, add_comm]
    refine add_le_add ?_ hMulEqBy_3
    refine (Finset.sum_le_card_nsmul argInProof_2 _ (matrixInProof_20 * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact hArgEqBy hu)]; exact hOnePointEqBy u
    · rw [hNcard, nsmul_eq_mul]
  rw [hMatrixIdentity_7, hInsertOnePoint] at matrixInProof_104
  rw [hMatrixIdentity_7] at hLeTransIdentity_30
  rw [hInsertOnePoint] at hInsertOnePoint_2
  set A := radius (frobeniusLimit (P : ℕ) (Finset.univ.image onePointLastCases) hEMembership_4 (ρ OnePoint.infty)) with hA
  set A' := radius (frobeniusLimit (P : ℕ) (Finset.univ.image onePointLastCases) onePointRes (ρ OnePoint.infty)) with hA'
  set B₀ := radius (frobeniusLimit (P : ℕ) (Finset.univ.image nd) fderivEqZero_2 (ρ OnePoint.infty)) with hB₀
  set B' := radius (frobeniusLimit (P : ℕ) (Finset.univ.image nd) submoduleInProof_37 (ρ OnePoint.infty)) with hB'
  have hIntegrableGtMul_2 : A' - (k * e₁ + 3) ≤ A := by
    have := dist_triangle (frobeniusLimit (P : ℕ) (Finset.univ.image onePointLastCases) onePointRes (ρ OnePoint.infty))
      (frobeniusLimit (P : ℕ) (Finset.univ.image onePointLastCases) hEMembership_4 (ρ OnePoint.infty)) 0
    rw [dist_comm] at hdA
    simp only [hA, hA', radius] at this ⊢
    linarith
  have htargetInProof : B₀ ≤ B' + k * e₁ := by
    have := dist_triangle (frobeniusLimit (P : ℕ) (Finset.univ.image nd) fderivEqZero_2 (ρ OnePoint.infty))
      (frobeniusLimit (P : ℕ) (Finset.univ.image nd) submoduleInProof_37 (ρ OnePoint.infty)) 0
    simp only [hB₀, hB', radius] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by linarith only [hk0Impl]
  have hQ : 0 ≤ matrixInProof_20 * T := by positivity
  have hCoeffEqMulPos : (k : ℝ) * (matrixInProof_20 * T) + t * T ≤ 2 * k * (matrixInProof_20 * T) := by
    have : t * T ≤ matrixInProof_20 * T := mul_le_mul_of_nonneg_right ht hT0Impl
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have hValueNonnegIdentity_3 := WiExistsFinSuccTheory.powBoundInProof_107 (valueNonneg _) (valueNonneg _) (by positivity) hIntegrableGtMul_2 hInsertOnePoint_2
  have hValueNonnegIdentity_2 := WiExistsFinSuccTheory.powBoundInProof_34 (valueNonneg _) htargetInProof hLeTransIdentity_30 (by positivity)
  have h1 : 2 * ((k : ℝ) * (matrixInProof_20 * T) + t * T) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (matrixInProof_20 * T) := by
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
  linarith only [hOnePointIdentity, hUnivIdentity_6, hValueNonnegIdentity_3, hValueNonnegIdentity_2, matrixInProof_104, h1, h2', h3Impl, hMatrixIdentity_16, hMulLeMulOfNonnegLeftIdentity]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.IsGaloisHouseTheory
