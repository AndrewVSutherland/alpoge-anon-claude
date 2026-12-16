module
public import P.BoxTileEstimates.TiledBoxFamilies.ZModIdentity
public import P.BoxTileEstimates.TiledBoxFamilies.LogBound
public import P.BoxTileEstimates.TiledBoxFamilies.PowBound2
public import P.BoxTileEstimates.TiledBoxFamilies.SumBound
public import P.BoxTileEstimates.TiledBoxFamilies.MulLeLog
public import P.BoxTileEstimates.TiledBoxFamilies.InjectiveBoxLe
public import P.BoxTileEstimates.TiledBoxFamilies.BoxZMod
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxCardLeOfInjectiveTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory.BoxValLtTheory

theorem distLeCard_33 {K : Type} [Field K] (W : GaussianGeometry K) {Pl rInProof_4 σ : Type} [Fintype Pl]
    [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)]
    [∀ α, NeZero (Q α)] (u : ℤ) {CoprimeSupportSupMatrixToEData T : ℝ} (hJImpl : 2 ≤ CoprimeSupportSupMatrixToEData) (hT : 100 ≤ T) (hMatrixBound : ArtinLSeriesCondition_2 e N (|u| * CoprimeSupportSupMatrixToEData) 1)
    (hQ : ∀ α, (N α : ℝ) * T ^ 8 ≤ Q α) (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N) (h : IsUniformLocal (pairVariables B' Z)) :
    dist (entropyFiltration W (pairVariables (submoduleZMod_36 e u Z) (submoduleZMod_36 e u B')))
      (entropyFiltration W (pairVariables (submoduleZMod_36 e u fun o => zMod_2 (B' o) (Z o)) (submoduleZMod_36 e u Z))) ≤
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
      linarith
    have h3 : ((|u| * (N (e.lo π) : ℤ) : ℤ) : ℝ) ≤ ((N (e.up π) : ℤ) : ℝ) := by
      push_cast; exact h2
    exact_mod_cast h3
  have idealAbsNorm_17 : ∀ α, N α ≤ Q α := by
    intro α
    have h1 := hQ α
    have hderivPowAt : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
    have inlInr : (0 : ℝ) ≤ N α := Nat.cast_nonneg _
    have h2 : (N α : ℝ) * 1 ≤ N α * T ^ 8 := mul_le_mul_of_nonneg_left hderivPowAt inlInr
    have : (N α : ℝ) ≤ Q α := by linarith
    exact_mod_cast this
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := h.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  have key : ∀ (b : Box Q) (z : Box N) (π : Pl), e.mvPolynomialDvdAeval u (zMod_2 b z) (e.up π) =
      e.mvPolynomialDvdAeval u b (e.up π) +
        (((if artinLSeries_24 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) -
        (((if artinLSeries_32 e b z π then u * (Q (e.lo π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) +
        (((e.mvPolynomialDvdAeval u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
    intro b z π
    have h1 : e.mvPolynomialDvdAeval u (zMod_2 b z) (e.up π) = boxInProof_14 e u b z (e.up π) +
        (((e.mvPolynomialDvdAeval u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
      simp only [boxInProof_14, sub_add_cancel]
    rw [h1, zModIdentity_103 e u b z π (hu π) (idealAbsNorm_17 _), e.zModIdentity_23 u b π]
  have keyImpl : ∀ (b : Box Q) (z : Box N) (π : Pl), e.mvPolynomialDvdAeval u b (e.up π) =
      e.mvPolynomialDvdAeval u (zMod_2 b z) (e.up π) -
        (((if artinLSeries_24 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) +
        (((if artinLSeries_32 e b z π then u * (Q (e.lo π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) -
        (((e.mvPolynomialDvdAeval u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
    intro b z π
    rw [key b z π]
    ring
  have hLocIdentity_42 : Loc (pairVariables (submoduleZMod_36 e u Z) (submoduleZMod_36 e u B')) :=
    hloc fun p => ((fun π => e.mvPolynomialDvdAeval u p.2 (e.up π)), fun π => e.mvPolynomialDvdAeval u p.1 (e.up π))
  have hLocIdentity_69 : Loc (pairVariables (submoduleZMod_36 e u fun o => zMod_2 (B' o) (Z o)) (submoduleZMod_36 e u Z)) :=
    hloc fun p => ((fun π => e.mvPolynomialDvdAeval u (zMod_2 p.1 p.2) (e.up π)), fun π => e.mvPolynomialDvdAeval u p.2 (e.up π))
  have hLocIdentity_19 : Loc (fun o (π : Pl) => (artinLSeries_24 e u (Z o) π, artinLSeries_32 e (B' o) (Z o) π)) :=
    hloc fun p π => (artinLSeries_24 e u p.2 π, artinLSeries_32 e p.1 p.2 π)
  have h1 : H (pairVariables (pairVariables (submoduleZMod_36 e u Z) (submoduleZMod_36 e u B')) (pairVariables (submoduleZMod_36 e u fun o => zMod_2 (B' o) (Z o))
      (submoduleZMod_36 e u Z))) - H (pairVariables (submoduleZMod_36 e u Z) (submoduleZMod_36 e u B')) ≤
      H (fun o (π : Pl) => (artinLSeries_24 e u (Z o) π, artinLSeries_32 e (B' o) (Z o) π)) := by
    have hm := logIdentityCardBoundLe (hloc fun p => (((fun π => e.mvPolynomialDvdAeval u p.2 (e.up π)), fun π => e.mvPolynomialDvdAeval u p.1 (e.up π)),
        fun π => (artinLSeries_24 e u p.2 π, artinLSeries_32 e p.1 p.2 π)))
      (Z' := pairVariables (pairVariables (submoduleZMod_36 e u Z) (submoduleZMod_36 e u B')) (pairVariables (submoduleZMod_36 e u fun o => zMod_2 (B' o) (Z o))
        (submoduleZMod_36 e u Z))) (by
        intro x y hxy
        simp only [pairVariables, Prod.mk.injEq] at hxy ⊢
        obtain ⟨⟨hs, ht⟩, hl⟩ := hxy
        refine ⟨⟨hs, ht⟩, ?_, hs⟩
        funext π
        have hw : artinLSeries_24 e u (Z x) π = artinLSeries_24 e u (Z y) π := congrArg Prod.fst (congrFun hl π)
        have hc : artinLSeries_32 e (B' x) (Z x) π = artinLSeries_32 e (B' y) (Z y) π := congrArg Prod.snd (congrFun hl π)
        have hs' : e.mvPolynomialDvdAeval u (Z x) (e.up π) = e.mvPolynomialDvdAeval u (Z y) (e.up π) := congrFun hs π
        have ht' : e.mvPolynomialDvdAeval u (B' x) (e.up π) = e.mvPolynomialDvdAeval u (B' y) (e.up π) := congrFun ht π
        simp only [submoduleZMod_36]
        rw [key, key, hw, hc, hs', ht'])
    have hp := addBound_24 hLocIdentity_42 hLocIdentity_19
    have hm' : H (pairVariables (pairVariables (submoduleZMod_36 e u Z) (submoduleZMod_36 e u B')) (pairVariables (submoduleZMod_36 e u fun o => zMod_2 (B' o) (Z o)) (submoduleZMod_36 e u Z))) ≤
        H (pairVariables (pairVariables (submoduleZMod_36 e u Z) (submoduleZMod_36 e u B')) (fun o (π : Pl) => (artinLSeries_24 e u (Z o) π, artinLSeries_32 e (B' o) (Z o) π))) := hm
    linarith
  have h2 : H (pairVariables (pairVariables (submoduleZMod_36 e u Z) (submoduleZMod_36 e u B')) (pairVariables (submoduleZMod_36 e u fun o => zMod_2 (B' o) (Z o))
      (submoduleZMod_36 e u Z))) - H (pairVariables (submoduleZMod_36 e u fun o => zMod_2 (B' o) (Z o)) (submoduleZMod_36 e u Z)) ≤
      H (fun o (π : Pl) => (artinLSeries_24 e u (Z o) π, artinLSeries_32 e (B' o) (Z o) π)) := by
    have hm := logIdentityCardBoundLe (hloc fun p => (((fun π => e.mvPolynomialDvdAeval u (zMod_2 p.1 p.2) (e.up π)),
        fun π => e.mvPolynomialDvdAeval u p.2 (e.up π)), fun π => (artinLSeries_24 e u p.2 π, artinLSeries_32 e p.1 p.2 π)))
      (Z' := pairVariables (pairVariables (submoduleZMod_36 e u Z) (submoduleZMod_36 e u B')) (pairVariables (submoduleZMod_36 e u fun o => zMod_2 (B' o) (Z o))
        (submoduleZMod_36 e u Z))) (by
        intro x y hxy
        simp only [pairVariables, Prod.mk.injEq] at hxy ⊢
        obtain ⟨⟨ha, hs⟩, hl⟩ := hxy
        refine ⟨⟨hs, ?_⟩, ha, hs⟩
        funext π
        have hw : artinLSeries_24 e u (Z x) π = artinLSeries_24 e u (Z y) π := congrArg Prod.fst (congrFun hl π)
        have hc : artinLSeries_32 e (B' x) (Z x) π = artinLSeries_32 e (B' y) (Z y) π := congrArg Prod.snd (congrFun hl π)
        have hs' : e.mvPolynomialDvdAeval u (Z x) (e.up π) = e.mvPolynomialDvdAeval u (Z y) (e.up π) := congrFun hs π
        have ha' : e.mvPolynomialDvdAeval u (zMod_2 (B' x) (Z x)) (e.up π) = e.mvPolynomialDvdAeval u (zMod_2 (B' y) (Z y)) (e.up π) :=
          congrFun ha π
        simp only [submoduleZMod_36]
        rw [keyImpl (B' x) (Z x), keyImpl (B' y) (Z y), hw, hc, hs', ha'])
    have hp := addBound_24 hLocIdentity_69 hLocIdentity_19
    have hm' : H (pairVariables (pairVariables (submoduleZMod_36 e u Z) (submoduleZMod_36 e u B')) (pairVariables (submoduleZMod_36 e u fun o => zMod_2 (B' o) (Z o)) (submoduleZMod_36 e u Z))) ≤
        H (pairVariables (pairVariables (submoduleZMod_36 e u fun o => zMod_2 (B' o) (Z o)) (submoduleZMod_36 e u Z)) (fun o (π : Pl) => (artinLSeries_24 e u (Z o) π, artinLSeries_32 e (B' o) (Z o) π))) := hm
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
  have hd := dist_entropyFiltration_le_sqrt_condEntropy_add (W := W) hLocIdentity_42 hLocIdentity_69
  have hs1 := Real.sqrt_le_sqrt h1
  have hs2Impl := Real.sqrt_le_sqrt h2
  linarith

end ArtinLSeries.BoxTileEstimates.BoxCardLeOfInjectiveTheory
