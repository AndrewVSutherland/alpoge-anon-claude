module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataLabAlgebraMapData
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistIdentity
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.NEqAdmTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.ResidueInvariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distLeSqrt_8 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r : ℕ) (F : ℕ → LocalResolutionData.MvPolynomialSubringCondition L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.SubmoduleLenCondition m r F → ∀ (cF : ℕ) (K : LocalResolutionDataLabAlgebraMapData E m r F cF),
      dist (E.S.polynomialIdentity (spanRange_14 E.ℛ K.G K.C.coneAckMembershipNe))
          (E.S.polynomialIdentity (E.spanUniv (fun i : {k : Fin K.G.n // 1 ≤ k.1} => K.C.coneAckMembershipNe (K.G.n - i.1.1))
            (fun i => K.G.submoduleInProof_18 i.1.1) fun i => K.G.X i.1.1)) ≤
        Real.sqrt (rangeIoi_5 m (E.idealInclusion (F r)) (E.idealInclusion (F r))) + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨2 * k + 2, ?_⟩
  intro E hE m r F hm1 realInProof_34 hmn hr1 realInProof_42 hch cF K
  classical
  set G := K.G with hGdef
  set n := G.n with natDegreeInProof_33
  have hn : n = r := K.n_eq
  have hnpos : 0 < n := by omega
  set computableGtMatrix : ℕ → E.w.W.M.F := fun j => E.ℛ.fractionRingAlgebraMap (K.C.coneAckMembershipNe (n - j)) (G.submoduleInProof_18 j) (G.X j) with minpolyInProof_4
  have hEqInProof_37 : ∀ j, lamInProof E.w E.sc E.matrixInProof_11 E.B m (K.C.coneAckMembershipNe (n - j)) := fun j => K.powDvdIdeal _ (Nat.sub_le _ _)
  have hEvalAddMonoidHomIdentity : IsUniformLocal fun o (j : Fin n) => G.X j o := by
    have h0 := G.valuationIdentity_2.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.fst _ _) Prod.fst_surjective)
    exact h0
  obtain ⟨hu, hI⟩ := (iffCardSubmoduleIndep (E := fun j : Fin n => G.X j)).1 hEvalAddMonoidHomIdentity
  have gam_3 : ∀ j : Fin n, IntegralIdentityLogCondition E.w E.sc m (G.submoduleInProof_18 j) := fun j => (K.adm j j.2).1
  haveI := E.w.toExt.isDense
  obtain ⟨𝒦, hK, hIsIntegralIdentity, -⟩ := matrixConditionMembership (W := E.w.W) hI (x := fun j : Fin n => computableGtMatrix j)
    (fun j => ⟨E.ℛ.topInProof_2 _ (hEqInProof_37 j) (gam_3 j) (hu j), E.ℛ.fix _ (hEqInProof_37 j) (gam_3 j) (hu j)⟩)
  have hHnpos_4 : ∀ j < n, computableGtMatrix j ∈ 𝒦 := fun j hj => hIsIntegralIdentity ⟨j, hj⟩
  let emb : {j : Fin n // 1 ≤ j.1} ↪ ℕ := ⟨fun i => i.1.1, fun i i' h => Subtype.ext (Fin.ext h)⟩
  set s : Finset ℕ := (Finset.univ : Finset {j : Fin n // 1 ≤ j.1}).map emb with hs
  have h0s : (0 : ℕ) ∉ s := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
    have : 1 ≤ i.1.1 := i.2
    have hi' : i.1.1 = 0 := hi
    omega
  have hrange : Finset.range n = insert 0 s := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert]
    constructor
    · intro hj
      by_cases h0 : j = 0
      · exact Or.inl h0
      · refine Or.inr (Finset.mem_map.2 ⟨⟨⟨j, hj⟩, Nat.one_le_iff_ne_zero.2 h0⟩, Finset.mem_univ _, rfl⟩)
    · rintro (h0 | h)
      · omega
      · obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
        rw [← hi]
        exact i.1.2
  have hsplit : spanRange_14 E.ℛ G K.C.coneAckMembershipNe = computableGtMatrix 0 ⊞₂ boxSum s computableGtMatrix := by
    show boxSum (Finset.range n) computableGtMatrix = _
    rw [hrange]
    exact ArithmeticProofFramework.ResidueGeometry.spanIdentity_4 hK h0s fun j hj => hHnpos_4 j (by
      rw [← hrange] at hj
      exact Finset.mem_range.1 hj)
  have hrestImpl : E.spanUniv (fun i : {j : Fin n // 1 ≤ j.1} => K.C.coneAckMembershipNe (n - i.1.1)) (fun i => G.submoduleInProof_18 i.1.1)
      (fun i => G.X i.1.1) = boxSum s computableGtMatrix := by
    rw [hs, ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.spanIdentity_7 hK emb (fun i _ => hHnpos_4 _ i.1.2)]
    rfl
  rw [hrestImpl, hsplit]
  refine (ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.distBound_9 E.S.res _ _).trans ?_
  have prodMulDistribHprod : dist (computableGtMatrix 0 ⊞₂ boxSum s computableGtMatrix) (boxSum s computableGtMatrix) ≤ radius (computableGtMatrix 0) := by
    have h := distBound (computableGtMatrix 0) (boxSum s computableGtMatrix) 0 (boxSum s computableGtMatrix)
    rw [xIdentity, dist_self, add_zero] at h
    exact h
  refine prodMulDistribHprod.trans ?_
  have hc2Impl : 2 ≤ E.matrixInProof_11 := le_trans (by omega) hE.1
  have hP : K.C.coneAckMembershipNe (n - 0) = E.idealInclusion (F r) := by
    rw [Nat.sub_zero, K.hIdealInclusionIdentity n le_rfl, hn]
  have h1 := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixLePow E.ℛ (by omega) hc2Impl (hEqInProof_37 0) (hEqInProof_37 0) (gam_3 ⟨0, hnpos⟩)
    (hu ⟨0, hnpos⟩)
  rw [RadialMetricAction.matrixEqPow] at h1
  have h1Impl := (abs_le.mp h1).2
  change radius (computableGtMatrix 0) ≤ _
  have h2 : radius (computableGtMatrix 0) ^ 2 - rangeIoi_5 m (E.idealInclusion (F r)) (E.idealInclusion (F r)) ≤ E.sc.e * E.sc.T ^ 2 := by
    have h3 : radius (computableGtMatrix 0) ^ 2 - rangeIoi_5 m (K.C.coneAckMembershipNe (n - 0)) (K.C.coneAckMembershipNe (n - 0)) ≤ E.sc.e * E.sc.T ^ 2 := h1Impl
    rwa [hP] at h3
  have hZImpl : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hZT : E.Z ≤ E.sc.T := by
    have h2 : E.Z ^ (2 * k + 2) ≤ E.sc.T := hE.2.1
    have h3 : E.Z ≤ E.Z ^ (2 * k + 2) := le_self_pow₀ hZImpl (by omega)
    linarith
  have hLtOfLtOfLeIdentity : 0 < E.sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hPowEqPowAdd : 0 < E.Z ^ k := pow_pos (lt_of_lt_of_le one_pos hZImpl) k
  have hEBound : E.sc.e * E.sc.T ^ 2 ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
    have isPreconnectedInProof_12 : 0 < E.sc.T ^ E.matrixInProof_11 := pow_pos hLtOfLtOfLeIdentity _
    have hPowEqPowPos_26 : 0 < (E.Z ^ k) ^ 2 := pow_pos hPowEqPowAdd 2
    have hle : E.sc.T ^ 2 * (E.Z ^ k) ^ 2 ≤ E.sc.T ^ E.matrixInProof_11 := by
      have a1 : (E.Z ^ k) ^ 2 ≤ (E.sc.T ^ k) ^ 2 :=
        pow_le_pow_left₀ hPowEqPowAdd.le (pow_le_pow_left₀ (by linarith) hZT k) 2
      have a2 : E.sc.T ^ 2 * (E.sc.T ^ k) ^ 2 = E.sc.T ^ (2 * k + 2) := by ring
      have a3 : E.sc.T ^ (2 * k + 2) ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof hE.1
      nlinarith [pow_pos hLtOfLtOfLeIdentity 2]
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (sq_nonneg _)
      _ = E.sc.T ^ 2 / E.sc.T ^ E.matrixInProof_11 := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ ((E.Z ^ k) ^ 2)⁻¹ := by
          rw [div_le_iff₀ isPreconnectedInProof_12, inv_mul_eq_div, le_div_iff₀ hPowEqPowPos_26]
          exact hle
      _ = ((E.Z ^ k)⁻¹) ^ 2 := (inv_pow _ _).symm
  set g := rangeIoi_5 m (E.idealInclusion (F r)) (E.idealInclusion (F r))
  set ε := (E.Z ^ k)⁻¹
  have hε : 0 ≤ ε := inv_nonneg.2 hPowEqPowAdd.le
  have hsq : radius (computableGtMatrix 0) ^ 2 ≤ (Real.sqrt g + ε) ^ 2 := by
    have hg : g ≤ Real.sqrt g ^ 2 := by
      rcases le_or_gt 0 g with h | h
      · rw [Real.sq_sqrt h]
      · nlinarith [sq_nonneg (Real.sqrt g)]
    nlinarith [Real.sqrt_nonneg g, h2, hEBound]
  exact (pow_le_pow_iff_left₀ (RadialMetricAction.valueNonneg _) (add_nonneg (Real.sqrt_nonneg g) hε) two_ne_zero).1 hsq

end ArtinLSeries.NEqAdmTheory

end
