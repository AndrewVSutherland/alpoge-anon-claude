module

public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.TiledBoxFamilies.BoxZMod
public import P.BoxTileEstimates.TiledBoxFamilies.ZModIdentity
public import P.BoxTileEstimates.TiledBoxFamilies.InjectiveBoxLe
public import P.BoxTileEstimates.TiledBoxFamilies.PowBound2
public import P.BoxTileEstimates.TiledBoxFamilies.SumBound
public import P.BoxTileEstimates.TiledBoxFamilies.LogBound
public import P.BoxTileEstimates.TiledBoxFamilies.MulLeLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory.ProdShearSubRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory.BoxValLtTheory

theorem boxLeCard_2 (w : ZeroFreeHalfPlane.PairMemDomUpperData) {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ]
    [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (u : ℤ)
    {CoprimeSupportSupMatrixToEData T : ℝ} (hJImpl : 2 ≤ CoprimeSupportSupMatrixToEData) (hT : 100 ≤ T) (hMatrixBound : ArtinLSeriesCondition_2 e N (|u| * CoprimeSupportSupMatrixToEData) 1)
    (hQ : ∀ α, (N α : ℝ) * T ^ 8 ≤ Q α) (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N) (h : IsUniformLocal (pairVariables B' Z)) :
    ∃ B : MixedSampleSpace → Box Q, IsUniformLocal (pairVariables B fun o => e.mvPolynomialDvdAeval u (Z o)) ∧
      (∀ o, e.mvPolynomialDvdAeval u (zMod_2 (B' o) (Z o)) = zMod_2 (B o) (e.mvPolynomialDvdAeval u (Z o))) ∧
      dist (entropyFiltration w.A.toGaussianGeometry B') (entropyFiltration w.A.toGaussianGeometry B) ≤
        √(Fintype.card σ) * (4 * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + 4 / T) := by
  classical
  have hu : ∀ π, |u| * (N (e.lo π) : ℤ) ≤ N (e.up π) := by
    intro π
    have h1 := hMatrixBound π
    have inlInr : (0 : ℝ) ≤ N (e.lo π) := Nat.cast_nonneg _
    have ha : (0 : ℝ) ≤ |(u : ℝ)| := abs_nonneg _
    have hk : |(u : ℝ)| * N (e.lo π) * 1 ≤ |(u : ℝ)| * N (e.lo π) * CoprimeSupportSupMatrixToEData :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ha inlInr)
    have h2 : |(u : ℝ)| * (N (e.lo π) : ℝ) ≤ N (e.up π) := by
      push_cast at h1
      nlinarith
    have h3 : ((|u| * (N (e.lo π) : ℤ) : ℤ) : ℝ) ≤ ((N (e.up π) : ℤ) : ℝ) := by
      push_cast; exact h2
    exact_mod_cast h3
  have idealAbsNorm_17 : ∀ α, N α ≤ Q α := by
    intro α
    have h1 := hQ α
    have hderivPowAt : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
    have inlInr : (0 : ℝ) ≤ N α := Nat.cast_nonneg _
    have : (N α : ℝ) ≤ Q α := by nlinarith
    exact_mod_cast this
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := h.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  have hnuImpl : ∀ π, ¬ e.LimitsPullbackCondition (e.lo π) := by
    rintro π ⟨π', h'⟩
    simp [InjectiveElimCondition.up, InjectiveElimCondition.lo] at h'
  have hinv : ∀ (b b' : Box Q) (z z' : Box N), boxInProof_14 e u b z = boxInProof_14 e u b' z' →
      (∀ π, artinLSeries_24 e u z π = artinLSeries_24 e u z' π) → (∀ π, artinLSeries_32 e b z π = artinLSeries_32 e b' z' π) → b = b' := by
    intro b b' z z' hm hw hc
    have hlo : ∀ π, b (e.lo π) = b' (e.lo π) := by
      intro π
      have := congrFun hm (e.lo π)
      rwa [unfoldZModEq e u b z _ (hnuImpl π), unfoldZModEq e u b' z' _ (hnuImpl π)] at this
    funext α
    by_cases hα : e.LimitsPullbackCondition α
    · obtain ⟨π, rfl⟩ := hα
      have := congrFun hm (e.up π)
      rw [zModIdentity_103 e u b z π (hu π) (idealAbsNorm_17 _), zModIdentity_103 e u b' z' π (hu π) (idealAbsNorm_17 _), hw π, hc π, hlo π] at this
      linear_combination this
    · have := congrFun hm α
      rwa [unfoldZModEq e u b z _ hα, unfoldZModEq e u b' z' _ hα] at this
  have hfwdImpl : ∀ (b : Box Q) (z z' : Box N), (∀ π, artinLSeries_24 e u z π = artinLSeries_24 e u z' π) →
      (∀ π, artinLSeries_32 e b z π = artinLSeries_32 e b z' π) → boxInProof_14 e u b z = boxInProof_14 e u b z' := by
    intro b z z' hw hc
    funext α
    by_cases hα : e.LimitsPullbackCondition α
    · obtain ⟨π, rfl⟩ := hα
      rw [zModIdentity_103 e u b z π (hu π) (idealAbsNorm_17 _), zModIdentity_103 e u b z' π (hu π) (idealAbsNorm_17 _), hw π, hc π]
    · rw [unfoldZModEq e u b z _ hα, unfoldZModEq e u b z' _ hα]
  let f : Box N → Box Q ≃ Box Q := fun z =>
    ((Equiv.addRight (fun α => (((z α).val : ℕ) : ZMod (Q α)))).trans (e.mvPolynomialDvdAeval u)).trans
      (Equiv.subRight (fun α => (((e.mvPolynomialDvdAeval u z α).val : ℕ) : ZMod (Q α))))
  have hf : ∀ b z, f z b = boxInProof_14 e u b z := fun b z => rfl
  let Φ : Box Q × Box N ≃ Box Q × Box N :=
    (Equiv.prodComm _ _).trans ((Equiv.prodShear (e.mvPolynomialDvdAeval u) f).trans (Equiv.prodComm _ _))
  refine ⟨fun o => boxInProof_14 e u (B' o) (Z o), ?_, ?_, ?_⟩
  · have := h.comp (uniqueApplySymmApply Φ)
    convert this using 1
    funext o
    simp [Φ, hf]
  · intro o
    funext α
    simp only [zMod_2, boxInProof_14, sub_add_cancel]
  have hLocIdentity_47 : Loc B' := hloc Prod.fst
  have hMvPolynomialIdentity_65 : Loc (fun o => boxInProof_14 e u (B' o) (Z o)) := hloc fun p => boxInProof_14 e u p.1 p.2
  have hLocIdentity_19 : Loc (fun o (π : Pl) => (artinLSeries_24 e u (Z o) π, artinLSeries_32 e (B' o) (Z o) π)) :=
    hloc fun p π => (artinLSeries_24 e u p.2 π, artinLSeries_32 e p.1 p.2 π)
  have h1 : H (pairVariables B' fun o => boxInProof_14 e u (B' o) (Z o)) - H (fun o => boxInProof_14 e u (B' o) (Z o)) ≤
      H (fun o (π : Pl) => (artinLSeries_24 e u (Z o) π, artinLSeries_32 e (B' o) (Z o) π)) := by
    have hm := logIdentityCardBoundLe (hloc fun p => (boxInProof_14 e u p.1 p.2, fun π => (artinLSeries_24 e u p.2 π, artinLSeries_32 e p.1 p.2 π)))
      (Z' := pairVariables B' fun o => boxInProof_14 e u (B' o) (Z o)) (by
        intro x y hxy
        simp only [pairVariables, Prod.mk.injEq] at hxy ⊢
        obtain ⟨hb, hl⟩ := hxy
        refine ⟨hinv _ _ _ _ hb (fun π => congrArg Prod.fst (congrFun hl π))
          (fun π => congrArg Prod.snd (congrFun hl π)), hb⟩)
    have hp := addBound_24 hMvPolynomialIdentity_65 hLocIdentity_19
    simp only [pairVariables] at hm hp ⊢
    linarith
  have h2 : H (pairVariables B' fun o => boxInProof_14 e u (B' o) (Z o)) - H B' ≤
      H (fun o (π : Pl) => (artinLSeries_24 e u (Z o) π, artinLSeries_32 e (B' o) (Z o) π)) := by
    have hm := logIdentityCardBoundLe (hloc fun p => (p.1, fun π => (artinLSeries_24 e u p.2 π, artinLSeries_32 e p.1 p.2 π)))
      (Z' := pairVariables B' fun o => boxInProof_14 e u (B' o) (Z o)) (by
        intro x y hxy
        simp only [pairVariables, Prod.mk.injEq] at hxy ⊢
        obtain ⟨hb, hl⟩ := hxy
        refine ⟨hb, ?_⟩
        have hw : ∀ π, artinLSeries_24 e u (Z x) π = artinLSeries_24 e u (Z y) π := fun π => congrArg Prod.fst (congrFun hl π)
        have hc : ∀ π, artinLSeries_32 e (B' y) (Z x) π = artinLSeries_32 e (B' y) (Z y) π := fun π => by
          have := congrArg Prod.snd (congrFun hl π)
          simp only at this
          rw [hb] at this
          exact this
        rw [hb]
        exact hfwdImpl _ _ _ hw hc)
    have hp := addBound_24 hLocIdentity_47 hLocIdentity_19
    simp only [pairVariables] at hm hp ⊢
    linarith
  have hJ0Impl : (0 : ℝ) < CoprimeSupportSupMatrixToEData := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hPolynomialMemJ : 1 / CoprimeSupportSupMatrixToEData ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hJImpl
  have hpT : (T ^ 8)⁻¹ ≤ 1 / 2 := by
    have h8Impl : (2 : ℝ) ≤ T ^ 8 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ T) (by norm_num))
    rw [one_div]
    exact inv_anti₀ (by norm_num) h8Impl
  have onePoint_33 : ∀ π : Pl, H (fun o => (artinLSeries_24 e u (Z o) π, artinLSeries_32 e (B' o) (Z o) π)) ≤
      (1 / CoprimeSupportSupMatrixToEData) * Real.log (1 / (1 / CoprimeSupportSupMatrixToEData)) + 2 * (1 / CoprimeSupportSupMatrixToEData) +
        ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹) := by
    intro π
    have hw := logBound_236 (hloc fun p => artinLSeries_24 e u p.2 π) (injectiveBoxLe e u h.snd hJ0Impl hMatrixBound π) hPolynomialMemJ
    have hc := logBound_236 (hloc fun p => artinLSeries_32 e p.1 p.2 π) (powBoundInProof_512 e h hT0Impl hQ π) hpT
    have hp := addBound_24 (hloc fun p => artinLSeries_24 e u p.2 π) (hloc fun p => artinLSeries_32 e p.1 p.2 π)
    simp only [pairVariables] at hp
    linarith
  have hΛ := sumBound_82 (fun (π : Pl) o => (artinLSeries_24 e u (Z o) π, artinLSeries_32 e (B' o) (Z o) π))
    (fun π => hloc fun p => (artinLSeries_24 e u p.2 π, artinLSeries_32 e p.1 p.2 π))
  have hsum := Finset.sum_le_sum fun (π : Pl) (_ : π ∈ Finset.univ) => onePoint_33 π
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hPowBound_76 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective (fun π => e.up π) fun a b hab => by
      simpa [InjectiveElimCondition.up] using hab
  have hnum := mulLeLog_8 hJImpl hT (Nat.cast_nonneg _) hPowBound_76 (hΛ.trans hsum)
  have hd := dist_entropyFiltration_le_sqrt_condEntropy_add (W := w.A.toGaussianGeometry) hLocIdentity_47 hMvPolynomialIdentity_65
  have hs1 := Real.sqrt_le_sqrt h1
  have hs2Impl := Real.sqrt_le_sqrt h2
  linarith

end ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory.ProdShearSubRightTheory
