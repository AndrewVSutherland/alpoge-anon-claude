module
public import P.BoxTileEstimates.ShearedBoxEstimates.RangeIoiLeMatrix
public import P.BoxTileEstimates.ShearedBoxEstimates.UnivLeMatrix
public import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZMod
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.ResidueConePoints.ProjectiveLinePoints.OnePoint
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.OnePointCoreTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxShearEstimates ZeroFreeHalfPlane.WiExistsFinSuccTheory

variable {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ]

open Classical in
theorem resLeMatrix (w : ZeroFreeHalfPlane.PairMemDomUpperData) (e : InjectiveElimCondition Pl rInProof_4 σ) (st : σ → ℕ → ℝ → ℝ≥0) (n : ℕ)
    (hst : ∀ α, MeasurableCondition n (st α)) (onePoint_33 : ArtinLSeriesCondition_5 e st) (hle : ∀ α j μ, st α j μ ≤ 1)
    {lo hi Lp : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < Lp)
    (P : Nat.Primes) [Fact (P : ℕ).Prime] (naturalInProof_35 : 7 ≤ (P : ℕ)) (hLp : Lp ≤ P)
    (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsUniformLocal fun o α => E α o)
    {k : ℕ} (ν : Fin k → ℤ) (hinj : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)))
    (σ' : ℝ≥0) (realInProof_65 : (σ' : ℝ) ≤ lo)
    (ofRealMulVec : Fin k → (w.A.res P).M.F) {t δ₁ rangeIoiDivisorsImage_2 : ℝ} (ht : 0 ≤ t)
    (hxr : ∀ v, ∃ euImpl : (w.core P).W'.M.F, SubmoduleMatrixSubmoduleSize euImpl ∧
      dist (ofRealMulVec v) ((w.core P).evalEqZero_2 (boxSum Finset.univ (Sum.elim
        (fun π => labSpanRange (w.sys P naturalInProof_35) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => spanRange (w.sys P naturalInProof_35) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ euImpl)) ≤ t)
    (hnx : ∀ v, radius (ofRealMulVec v) ≤ rangeIoiDivisorsImage_2) (s : ℤ) (yr : (w.A.res P).M.F)
    (hyr : dist yr ((w.core P).evalEqZero_2 (boxSum Finset.univ (Sum.elim
        (fun π => labSpanRange (w.sys P naturalInProof_35) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => spanRange (w.sys P naturalInProof_35) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ t)
    (cardIdentity_2 : Fin k → (w.A.res P).M.F) (hzr : ∀ v, dist (cardIdentity_2 v) (σ' • ofRealMulVec v) ≤ δ₁)
    (hp : 16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (hsize : 8 * √(n : ℝ) * (k * (σ' * (rangeIoiDivisorsImage_2 + t))) ≤ (P : ℕ)) :
    ∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F, (∀ v, z (onePoint_8 P ν v) = cardIdentity_2 v) →
      k * σ' * rangeIoi_4 n st - rangeIoi_10 e n st - 2 * Fintype.card Pl -
          (k * (δ₁ + σ' * t) * radius yr + t * (k * (σ' * (rangeIoiDivisorsImage_2 + t)))) ≤
        conePairing (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_8 P ν)) z ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) yr := by
  intro z hz
  choose euImpl heuImpl hd using hxr
  set BtImpl : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun x => boxSum Finset.univ (Sum.elim
    (fun π => labSpanRange (w.sys P naturalInProof_35) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) x)
    (fun i => spanRange (w.sys P naturalInProof_35) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) with hBt
  set C : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hC
  let zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun x =>
    if h : ∃ v, (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = x then σ' • (BtImpl x ⊞₂ euImpl h.choose) else 0
  have hzcImpl : ∀ v, zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) =
      σ' • (BtImpl (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ euImpl v) := by
    intro v
    have h : ∃ v', (((ν v' : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) =
        (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := ⟨v, rfl⟩
    have hvImpl : h.choose = v := hinj (OnePoint.coe_injective h.choose_spec)
    simp only [zc, dif_pos h, hvImpl]
  have hXIdentity_5 : ∀ α, IsUniformLocal (E α) := fun α =>
    hE.comp (cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) α) fun x => ⟨fun _ => x, rfl⟩)
  have hNeInProof : ∀ π, e.up π ≠ e.lo π := by
    intro π h
    have := e.injective h
    simp at this
  have hMulEqAdd_5 : ∀ π, IsUniformLocal (pairVariables (E (e.up π)) (E (e.lo π))) := by
    intro π
    refine hE.comp (cardEqFintypeCardCardSubtype ((Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.up π)).prod
      (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.lo π))) fun x => ?_)
    refine ⟨fun α => if α = e.up π then x.1 else x.2, ?_⟩
    simp [(hNeInProof π).symm]
  have hZModEqSpan : ∀ v, zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = boxSum Finset.univ (Sum.elim
        (fun π => labSpanRange (w.sys P naturalInProof_35) n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => spanRange (w.sys P naturalInProof_35) n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ σ' • euImpl v := by
    intro v
    rw [hzcImpl v, RadialMetricAction.boxIdentity, hBt, ArithmeticProofFramework.ResidueGeometry.spanIdentity_3]
    congr 2
    funext j
    rcases j with π | i
    · exact (ZeroFreeHalfPlane.Cone.MvPolynomialPolynomialConstBallData.labComputableGtEq (w.sys P naturalInProof_35) (hst _) (hst _) σ' (hMulEqAdd_5 π) _).symm
    · exact (matrixMatrixMembershipMem (w.sys P naturalInProof_35) (hst _) σ' (hXIdentity_5 _)).symm
  have hIP : ∀ v, SubmoduleMatrixSubmoduleSize (σ' • euImpl v) := by
    intro v
    obtain ⟨I, hI⟩ := heuImpl v
    exact ⟨I, ShareDistSmulTheory.submoduleMatrix_7 hI σ'⟩
  have elimNode : ∀ v, radius (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ σ' * (rangeIoiDivisorsImage_2 + t) := by
    intro v
    rw [hzcImpl v, RadialMetricAction.valuationIdentity_3]
    have h1 := MvPolynomialReflMoveIntegerCases.distBound_15 ((w.core P).evalEqZero_2
      (BtImpl (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ euImpl v)) (ofRealMulVec v)
    rw [((w.core P).isometryDistEqEq_2 (BtImpl (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ euImpl v)
      (BtImpl (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ euImpl v)).2, dist_comm] at h1
    have h2 : radius (BtImpl (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ euImpl v) ≤ rangeIoiDivisorsImage_2 + t := by
      have := hd v
      linarith [hnx v]
    exact mul_le_mul_of_nonneg_left h2 σ'.2
  have hsum : ∑ x ∈ C, radius (zc x) ≤ k * (σ' * (rangeIoiDivisorsImage_2 + t)) := by
    rw [hC, Finset.sum_image (fun a _ b _ h => hinj (OnePoint.coe_injective h))]
    calc ∑ v, radius (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        ≤ ∑ _v : Fin k, (σ' : ℝ) * (rangeIoiDivisorsImage_2 + t) := Finset.sum_le_sum fun v _ => elimNode v
      _ = k * (σ' * (rangeIoiDivisorsImage_2 + t)) := by simp
  have hhs : 8 * √(n : ℝ) * radius (fibZMod (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ (P : ℕ) := by
    refine le_trans ?_ hsize
    exact mul_le_mul_of_nonneg_left ((sumBound_15 C zc _).trans hsum) (by positivity)
  have key := rangeIoiLeMatrix_4 w e st n hst onePoint_33 hle hsupp hlo hlh hhi hs1 P naturalInProof_35 hLp E hE ν hinj σ' realInProof_65 zc
    (fun v => ⟨σ' • euImpl v, hIP v, hZModEqSpan v⟩) s hp hhs
  set δ : ℝ := max (δ₁ + σ' * t) 0 with hAddIdentity_8
  have hValueNonneg : 0 ≤ δ := le_max_right _ _
  have distMvPolynomial : ∀ v, dist (z (onePoint_8 P ν v)) ((w.core P).evalEqZero_2 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ δ := by
    intro v
    rw [hz v, hzcImpl v, Core.isometryDistEqEq]
    refine le_trans ?_ (le_max_left _ _)
    calc dist (cardIdentity_2 v) (σ' • (w.core P).evalEqZero_2 (BtImpl (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ euImpl v))
        ≤ dist (cardIdentity_2 v) (σ' • ofRealMulVec v) + dist (σ' • ofRealMulVec v)
            (σ' • (w.core P).evalEqZero_2 (BtImpl (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ euImpl v)) :=
          dist_triangle _ _ _
      _ ≤ δ₁ + σ' * t := by
          rw [RadialMetricAction.distIdentity]
          exact add_le_add (hzr v) (mul_le_mul_of_nonneg_left (hd v) σ'.2)
  have hmainImpl := univLeMatrix w P ν s zc _ key z hValueNonneg distMvPolynomial yr hyr
  have hUnivIdentity_4 : (k : ℝ) * δ * radius yr ≤ k * (δ₁ + σ' * t) * radius yr := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have h0 : 0 ≤ δ₁ := dist_nonneg.trans (hzr ⟨0, hk⟩)
      rw [hAddIdentity_8, max_eq_left (by positivity)]
  have ht' : t * ∑ x ∈ C, radius (zc x) ≤ t * (k * (σ' * (rangeIoiDivisorsImage_2 + t))) := mul_le_mul_of_nonneg_left hsum ht
  linarith

end ArtinLSeries.OnePointCoreTheory
