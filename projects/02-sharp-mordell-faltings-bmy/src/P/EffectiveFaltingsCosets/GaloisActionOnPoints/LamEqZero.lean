module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_3
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem corollariesLogCotangent_6 {S : UltrafilterTendstoTendstoCharZero} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    {A B : Set (S.G.Point S.E)} (hAB : A ⊆ B) {δ : S.G.Point K} (h : S.MvPolynomialIsHomogeneousCondition_8 A δ) :
    S.MvPolynomialIsHomogeneousCondition_8 B δ :=
  fun q e hq h0 => h q e hq fun p hp => h0 p (hAB hp)

theorem lamEqZero_4 (tInProof_3 : PointGeneratesCondition) {G : ℕ → ℕ} (hG : ValuationCondition G) (hLogBound_47 : PointCondition_3 G)
    (submoduleFrame_2 : PointCardCondition G) (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k) (hS : S.GenCardCondition g θ) {Ω : Type} [Field Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.Point Ω}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} (Ψ : S.MvPolynomialIsHomogeneousCondition_6 g P o ξ T)
    {Ω₁ : Type} [Field Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁]
    {ι : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι) (Xb : ι → S.E) (m : ℕ)
    (hind : AlgebraicIndependent S.E fun t : T' => W t) (hsize : ∀ i, AlgOfSize m (fun t : T' => W t) (W i))
    (hspec : MvPolynomialAevalCondition_3 S.E W Xb)
    (hAevalNeZero_3 : ∀ h : MvPolynomial ι ℤ, Bounded (G^[50] m) h → aeval W h ≠ 0 → aeval Xb h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) {N : ℕ} (hN : N ≤ m) (Pt : Fin (N + 1) → S.G.Point Ω₁)
    (pt : Fin (N + 1) → S.G.Point S.E) (evalEqUniv : Fin (N + 1) → Fin (S.r + 1) → ι)
    (hEvalGtElim : ∀ i, (Pt i).SrcCompatAevalIffTgtData fun l => W (evalEqUniv i l)) (hptImpl : ∀ i, (pt i).SrcCompatAevalIffTgtData fun l => Xb (evalEqUniv i l))
    (c : Fin (N + 1) → ℤ) (hc : ∀ i, (c i).natAbs ≤ m) (hcpt : ∑ i, c i • pt i ∈ Ψ.H)
    (D : Derivation S.E Ω₁ Ω₁) (b : Fin Ψ.p) :
    ∑ i, (c i : Ω₁) * ∑ a, Ψ.lam b a • S.homogeneousRestrictScalars D (Pt i) a = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := CharZeroMvPolynomialCondition.aevalXIdentity (E := S.E) W Xb hspec
  obtain ⟨J, hJImpl, -⟩ := S.realEqCell (K := Ω₁) (L := S.E)
    (aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).range.val Subtype.val_injective φ
  have hAevalIdentity_17 : ∀ q : MvPolynomial ι S.E, φ ((aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).rangeRestrict q) = aeval Xb q := by
    intro q
    have h : φ.comp (aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).rangeRestrict = aeval Xb := by
      refine MvPolynomial.algHom_ext fun l => ?_
      rw [AlgHom.comp_apply, aeval_X, ← hφ l]
      congr 1
      exact Subtype.ext (by simp)
    exact AlgHom.congr_fun h q
  have hmem : ∀ i, (Pt i, pt i) ∈ J := by
    intro i
    refine (hJImpl _ _).2 ⟨fun l => ⟨W (evalEqUniv i l), X (evalEqUniv i l), aeval_X W _⟩, hEvalGtElim i, ?_⟩
    convert hptImpl i using 2 with l
    exact hφ _
  set δ := ∑ i, c i • Pt i with hδ
  set y := ∑ i, c i • pt i with hy
  have hMinpoly : (δ, y) ∈ J := by
    have e : (δ, y) = ∑ i, c i • (Pt i, pt i) := Prod.ext (by simp [δ, Prod.fst_sum]) (by simp [y, Prod.snd_sum])
    rw [e]
    exact J.sum_mem fun i _ => J.zsmul_mem (hmem i) _
  obtain ⟨z, hMinLeRightIdentity_3, hzy⟩ := (hJImpl δ y).1 hMinpoly
  choose q hq using fun l => (AlgHom.mem_range _).1 (z l).2
  have hMulBound_36 : δ.SrcCompatAevalIffTgtData fun l => aeval W (q l) := by
    convert hMinLeRightIdentity_3 using 2 with l
    exact hq l
  have distInProof_15 : y.SrcCompatAevalIffTgtData fun l => aeval Xb (q l) := by
    convert hzy using 2 with l
    rw [← hAevalIdentity_17]
    congr 1
    exact Subtype.ext (by simp [hq])
  have hm2Impl : m ≤ 2 * m := by omega
  have isPreconnectedInProof_12 : Fintype.card T' + N ≤ 2 * m := by
    have : Fintype.card T' ≤ Fintype.card ι := by rw [Fintype.card_coe]; exact Finset.card_le_univ T'
    omega
  obtain ⟨-, b₁, -, hLeTransIdentity_47, hb₁⟩ := submoduleFrame_2 S (2 * m) θ (hS.mono (by omega)) Ω₁ T' (fun t : T' => W t) N Pt
    (fun i l => W (evalEqUniv i l)) c isPreconnectedInProof_12 hind fun i =>
      ⟨hEvalGtElim i, (hc i).trans hm2Impl, fun l => (hsize (evalEqUniv i l)).mono hm2Impl⟩
  have hMulLtN : 2 * m ≤ G^[1] m := hG.add_memInProof (i := 0) (le_refl m) (le_refl m) |>.trans_eq' (by ring)
  have hg₁ : G (2 * m) ≤ G^[2] m := hG.powBoundInProof_4 hMulLtN
  have hgg : G (G (2 * m)) ≤ G^[50] m := hG.up (hG.powBoundInProof_4 hg₁) (by norm_num)
  have hmgImpl : 2 * m ≤ G (2 * m) := (hG.valuationStrictBound_2 _).le
  obtain ⟨o', b', T'', heightLeFinrank⟩ := Ψ.sizeIdentity_3
  have hr : S.r + 1 ≤ G (2 * m) := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1.trans (by omega)
  have hgen : CharZeroIntermediateFieldCondition (G (G (2 * m))) W T' Xb :=
    renameSubtype hspec hind fun h hb h0 =>
      hAevalNeZero_3 h ⟨hb.1.trans hgg, hb.2.trans (Nat.pow_le_pow_right two_pos hgg)⟩ h0
  have hSupportMatrixEqBy_2 : y ∈ S.supportMatrix (P - Ψ.Q) := by
    rw [Ψ.hSupportMatrixEqH]
    exact hcpt
  have hSpecialisesIdentity_7 : (P - Ψ.Q).Specialises S.E δ :=
    hLogBound_47 S (G (2 * m)) Ω Ω₁ (P - Ψ.Q) o' b' T'' hr (heightLeFinrank.mono (by omega)) ι W T' Xb (hcard.trans (by omega)) hind
      hgen δ y q b₁ hMulBound_36 distInProof_15 hLeTransIdentity_47 hb₁ hSupportMatrixEqBy_2
  have hclImpl : S.MvPolynomialIsHomogeneousCondition_8 (S.addSubgroupPoint P : Set (S.G.Point S.E)) δ := by
    have h := (S.supportMatrixIffSpecialises _ _).2 hSpecialisesIdentity_7
    rw [Ψ.hSupportMatrixEqH] at h
    exact corollariesLogCotangent_6 (fun x hx => Ψ.le hx) h
  obtain ⟨K₀, P₀, intermediateFieldAdjoin_55, hP₀⟩ := S.generatesEqP P
  have hloc : S.supportMatrix P = S.supportMatrix P₀ := by rw [← hP₀, S.supportMatrixIdentity]
  have hstab : S.addSubgroupPoint P = S.addSubgroupPoint P₀ := by
    unfold UltrafilterTendstoTendstoCharZero.addSubgroupPoint
    rw [hloc]
  have halImpl : S.StepSubmoduleSystemCondition P₀ δ := tInProof_3 S K₀ Ω₁ P₀ δ intermediateFieldAdjoin_55 (hstab ▸ hclImpl)
  have hsum := halImpl (Ψ.lam b) (fun v hvImpl => by
    have h1 := (S.derivationIff K₀.val P₀ v).2 hvImpl
    rw [hP₀] at h1
    exact (Ψ.frame v).2 h1 b) D
  have hvImpl : ∀ a, S.homogeneousRestrictScalars D δ a = ∑ i, (c i : Ω₁) * S.homogeneousRestrictScalars D (Pt i) a := by
    intro a
    simp only [δ, UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, map_sum, map_zsmul, zsmul_eq_mul]
  rw [← hsum]
  simp only [hvImpl, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Algebra.smul_def]
  ring

end Corollaries.LogCotangent.GPointConditionCondition_3
