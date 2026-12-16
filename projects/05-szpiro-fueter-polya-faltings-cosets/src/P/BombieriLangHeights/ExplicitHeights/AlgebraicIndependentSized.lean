module
public import P.BombieriLangHeights.ExplicitHeights.Regular
public import P.BombieriLangHeights.ExplicitHeights.Sized2
public import P.BombieriLangHeights.ExplicitHeights.MatrixDetDistinct
public import P.BombieriLangHeights.ExplicitHeights.MatrixDetDistinct3

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights
open AbcStatement NumberField MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.UltrafilterLogDerivatives
  LiftHeightTransferCondition

private theorem boundedDegree {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded g p)
    (hg : g ≤ g') : Bounded g' p :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, boundedDegree hb hg, he⟩

private theorem aevalEqC {K F : Type} [Field K] [Field F] (z : PointImpl K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [PointImpl.val, h]

private theorem mvPolynomialIdentity_3 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {σ : Type} (ξ : σ → K)
    (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let subsetAdjoinMemRangeSelf_2 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval subsetAdjoinMemRangeSelf_2 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval subsetAdjoinMemRangeSelf_2 p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval subsetAdjoinMemRangeSelf_2 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ subsetAdjoinMemRangeSelf_2) = fun i => z.val (ξ i) := funext fun i => (aevalEqC z (hξ i)).symm
  rw [aevalEqC z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

private theorem valueNeZero_190 {P : Pair} {t : ℕ} {u : Fin t → P.K}
    {I : Fin P.n → Fin t} (h : P.matrixDet (u ∘ I) ≠ 0) (l : Fin P.n) : u (I l) ≠ 0 := by
  intro h0
  apply h
  unfold Pair.matrixDet
  refine Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_
  simp [h0]

private theorem leAntisymmCiSupLeEq {ι : Type} [Finite ι] [Nonempty ι] (v : ι → ℝ) (b : ι)
    (hb : ∀ b', v b' ≤ v b) : ⨆ b', v b' = v b :=
  le_antisymm (ciSup_le hb) (le_ciSup (Finite.bddAbove_range v) b)

theorem algebraicIndependentSized : LiftHeightTransferCondition := by
  classical
  intro G G' hL hS hC hNormLeT_2 g P T m k N f hf hD distCone hLinearIndependentGt
  obtain ⟨t, ht, u, hu, hF⟩ := hLinearIndependentGt
  have hG := hL.1
  have hP := distCone.1
  have hind : AlgebraicIndependent ℚ (P.x ∘ T) := hP.2.1
  have heightLeFinrank : SizedImpl P T (G^[8] g) m k u f := sizedInProof_19 hG hS hD distCone ht hu
  obtain ⟨j₀, hMulLeAdd⟩ := P.proper
  have hn : P.n ≤ g := by
    have h1 := Fintype.card_le_of_injective T fun a b h => hind.injective (congrArg P.x h)
    simp only [Fintype.card_fin] at h1
    have h2 := hP.1
    have h3 := j₀.pos
    omega
  let e := (Fintype.equivFin {I : Fin P.n → Fin t // P.matrixDet (u ∘ I) ≠ 0}).symm
  have hcard : Fintype.card {I : Fin P.n → Fin t // P.matrixDet (u ∘ I) ≠ 0} ≤ t ^ P.n := by
    refine (Fintype.card_subtype_le _).trans ?_
    simp
  obtain ⟨hnR, liftInProof_38, hFInProof, hHmonoIdentity, -⟩ := factorialLePow_12 hL hn ht hcard
  have hτ : Fintype.card (indepInProof_9 P T hind).τ ≤ G (G^[8] g) := by
    change Fintype.card (Fin P.n) ≤ _
    have := heightLeFinrank.card
    rw [Fintype.card_fin]
    omega
  obtain ⟨hfin, hNcardEqBy⟩ := hC (indepInProof_9 P T hind) (G (G^[8] g)) hτ
  change {c : P.K | AlgOfSize (G (G^[8] g)) (P.x ∘ T) c}.Finite at hfin
  change {c : P.K | AlgOfSize (G (G^[8] g)) (P.x ∘ T) c}.ncard ≤ G (G (G^[8] g)) at hNcardEqBy
  refine ⟨_, (G (G^[8] g)).factorial, fun a => u ∘ (e a).1, hfin.toFinset, hnR, ⟨?_, ?_⟩,
    fun i => hfin.mem_toFinset.2 (algOfSize (heightLeFinrank.sec i).1 hHmonoIdentity), Nat.factorial_pos _,
    fun a i => hu _, fun a => (e a).2, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hNcardEqBy.trans liftInProof_38
  · intro c hc
    exact algOfSize (hfin.mem_toFinset.1 hc) hFInProof
  intro F _ _ z h𝒢
  have hz : AlgOfSizeCondition (G (G^[8] g)) (P.x ∘ T) z := fun c hc => h𝒢 c (hfin.mem_toFinset.2 hc)
  have hxA : ∀ b, P.x b ∈ z.A := fun b => cMembership z hG hz (heightLeFinrank.coord b).1
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
    exact ⟨i, hi⟩
  have hv0Impl := (cMembershipNe z hG hz (heightLeFinrank.sec i₀).1 (heightLeFinrank.sec i₀).2 hi₀).2
  have hS : (G (G^[8] g)) ≤ (G (G^[8] g)).factorial := Nat.self_le_factorial _
  have hinf : ∀ w : InfinitePlace F, ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t),
      P.matrixDet (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      ∀ i, w (z.val (f i)) ≤ ((G (G^[8] g)).factorial : ℝ) *
        (w (z.val (P.x b)) ^ k * w (z.val (P.matrixDet (u ∘ I))) ^ m) := by
    intro w
    obtain ⟨b, I, hI, hb, hbdImpl⟩ := matrixDetDistinct_3 hG hNormLeT_2 hind hF heightLeFinrank z hz w.1
    refine ⟨b, I, hI, hb, fun i => ?_⟩
    obtain ⟨N', hValueNonneg_61, -, hN'⟩ := hbdImpl i
    exact aLeMul_6 w hS hValueNonneg_61
      (mul_nonneg (pow_nonneg (w.1.nonneg _) _) (pow_nonneg (w.1.nonneg _) _)) hN'
  have hfp : ∀ w : FinitePlace F, ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t),
      P.matrixDet (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      (∀ i, w (((G (G^[8] g)).factorial : ℕ) : F) * w (z.val (f i)) ≤
        w (z.val (P.x b)) ^ k * w (z.val (P.matrixDet (u ∘ I))) ^ m) ∧
      (w (((G (G^[8] g)).factorial : ℕ) : F) = 1 → ¬ PairForm.AevalDegCondition P (fun b => z.val (P.x b)) w →
        ∀ l, w (z.val (u (I l))) = 1) := by
    intro w
    by_cases h :
      w (((G (G^[8] g)).factorial : ℕ) : F) = 1 ∧ ¬ PairForm.AevalDegCondition P (fun b => z.val (P.x b)) w
    · obtain ⟨b, I, hI, hb, hU, hbdImpl⟩ := matrixDetDistinct_5 hG hNormLeT_2 hind hF heightLeFinrank z hz w
        (fun N' h0 h1 => oneIdentity_172 w h.1 h0 h1) h.2
      exact ⟨b, I, hI, hb, fun i => by rw [h.1, one_mul]; exact hbdImpl i, fun _ _ => hU⟩
    · obtain ⟨b, I, hI, hb, hbdImpl⟩ := matrixDetDistinct_3 hG hNormLeT_2 hind hF heightLeFinrank z hz w.1
      refine ⟨b, I, hI, hb, fun i => ?_, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
      obtain ⟨N', hValueNonneg_61, hLeTransIdentity_28, hN'⟩ := hbdImpl i
      exact factorialLeX w hValueNonneg_61 hLeTransIdentity_28 (w.1.nonneg _) hN'
  choose idealValuationSubring_2 II hJI hbIImpl hI using hinf
  choose bindEqAlgebraMap subalgebraInProof_50 withTopInProof_7 hbF modelInProof_49 independentInProof_3 using hfp
  refine ⟨fun h => hv0Impl (by simpa using congrFun h i₀),
    fun a => (cMembershipNe z hG hz (heightLeFinrank.jac (e a).1 (e a).1).1 (heightLeFinrank.jac (e a).1 (e a).1).2.1
      (e a).2).2,
    fun a i => (cMembershipNe z hG hz (heightLeFinrank.unit _).1 (heightLeFinrank.unit _).2
      (valueNeZero_190 (e a).2 i)).2, ⟨j₀, ?_⟩,
    fun _ w => e.symm ⟨II w, hJI w⟩, fun _ w => e.symm ⟨subalgebraInProof_50 w, withTopInProof_7 w⟩, ⟨?_, ?_, ?_⟩⟩
  · have hform := heightLeFinrank.form j₀ 0
    have h0 : aeval (fun i => P.x i / P.x 0) (P.g j₀) = aeval P.x (P.g j₀) := by simp [P.x_zero]
    rw [h0] at hform
    rw [← mvPolynomialIdentity_3 z P.x hxA (P.g j₀)]
    exact (cMembershipNe z hG hz hform.1 hform.2 hMulLeAdd).2
  · intro w i
    have hsup : (⨆ b, w (z.val (P.x b))) = w (z.val (P.x (idealValuationSubring_2 w))) := leAntisymmCiSupLeEq _ _ (hbIImpl w)
    simp only [Equiv.apply_symm_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsup, mul_assoc]
    exact hI w i
  · intro w i
    have hsup : (⨆ b, w (z.val (P.x b))) = w (z.val (P.x (bindEqAlgebraMap w))) := leAntisymmCiSupLeEq _ _ (hbF w)
    simp only [Equiv.apply_symm_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsup]
    exact modelInProof_49 w i
  · intro w hR hM l i
    simp only [Equiv.apply_symm_apply, Function.comp_apply]
    exact independentInProof_3 w hR hM i

end Arithmetic.ExplicitHeights
