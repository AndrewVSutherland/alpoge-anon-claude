import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting in
theorem vIdentity_73 (dualInProof_4 : DerivationValuationCondition) {K : Type} [Field K] [Algebra ℂ K]
    {X : Model ℂ K} {P : Fin (X.M + 1) → ℂ} (hP : AdditiveToMulCondition X P) {r : K} {v v' : ℂ}
    (h : FramesCondition X r P v) (h' : FramesCondition X r P v') : v = v' := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, logHeightLeFinrank⟩ := dualInProof_4 ℂ K X P b hP hb
  obtain ⟨m, rfl⟩ := (logHeightLeFinrank r v).1 h
  obtain ⟨m', rfl⟩ := (logHeightLeFinrank r v').1 h'
  rfl

open Arithmetic.V.SchemeSetting in
theorem neIffDual (dualInProof_4 : DerivationValuationCondition) {K : Type} [Field K] [Algebra ℂ K]
    {X : Model ℂ K} {P : Fin (X.M + 1) → ℂ} (hP : AdditiveToMulCondition X P) {r : K} {v : ℂ} (hr : r ≠ 0)
    (h0 : FramesCondition X r P 0) (h1 : FramesCondition X r⁻¹ P v) : False := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, logHeightLeFinrank⟩ := dualInProof_4 ℂ K X P b hP hb
  obtain ⟨m, hm⟩ := (logHeightLeFinrank r 0).1 h0
  obtain ⟨m', hm'⟩ := (logHeightLeFinrank _ v).1 h1
  have e : (⟨r, m⟩ : detLog q) * ⟨r⁻¹, m'⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hr)
  have := congrArg ev e
  rw [map_mul, map_one, hm, hm', zero_mul] at this
  exact zero_ne_one this

open Arithmetic.V.SchemeSetting in
theorem scaleSmulInvSmul (scale : UltrafilterTendstoAtTopRepData) {K : Type} [Field K] [Algebra ℂ K] {X : Model ℂ K}
    {r : K} {P : Fin (X.M + 1) → ℂ} {a v : ℂ} (ha : a ≠ 0) (hvImpl : FramesCondition X r (a⁻¹ • P) v) :
    FramesCondition X r P v := by
  have := (scale ℂ K X _ a ha).2 r v hvImpl
  rwa [smul_inv_smul₀ ha] at this

open Arithmetic.V.SchemeSetting in
theorem singleIdentity_157 {n : ℕ} (f : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (v : Fin n → ℂ)
    (l : Fin n) : f v l = ∑ a, v a * f (Pi.single a 1) l := by
  have e : v = ∑ a, v a • (Pi.single a 1 : Fin n → ℂ) := by
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  simp [map_sum, Finset.sum_apply]

open Arithmetic.V.SchemeSetting in
theorem isClosedInsert {K : Type} [Field K] [Algebra ℂ K] (X : Model ℂ K) :
    IsClosed (insert 0 {P | AdditiveToMulCondition X P}) := by
  have e : insert 0 {P | AdditiveToMulCondition X P} = ⋂ (G : MvPolynomial (Fin (X.M + 1)) ℂ) (e : ℕ)
      (_ : G.IsHomogeneous e) (_ : MvPolynomial.aeval X.x G = 0),
        {P | MvPolynomial.eval P G = 0} := by
    ext P
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro (rfl | hP) G e hG hx
      · rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
        by_contra h0
        have he : e = 0 := by simpa [eq_comm] using hG h0
        subst he
        have hC : G = MvPolynomial.C (G.coeff 0) := by
          by_cases hG0Impl : G = 0
          · subst hG0Impl
            simp
          · exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (hG.totalDegree hG0Impl)
        rw [hC, MvPolynomial.aeval_C] at hx
        exact h0 ((algebraMap ℂ K).injective (by simpa using hx))
      · simpa [MvPolynomial.coe_aeval_eq_eval] using hP.2 G e hG hx
    · intro h
      by_cases h0 : P = 0
      · exact Or.inl h0
      · exact Or.inr ⟨h0, fun G e hG hx => by
          simpa [MvPolynomial.coe_aeval_eq_eval] using h G e hG hx⟩
  rw [e]
  exact isClosed_iInter fun G => isClosed_iInter fun e => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq (MvPolynomial.continuous_eval G) continuous_const

open Arithmetic.V.SchemeSetting in
theorem univDistinct (dualInProof_4 : DerivationValuationCondition) (scale : UltrafilterTendstoAtTopRepData) (dualInProof_10 : ArithmeticConditionCondition_2)
    {K : Type} [Field K] [Algebra ℂ K] {X : Model ℂ K} {p t : ℕ} {c : Fin t → K}
    {y : Fin t → Fin p → K} (htrImpl : HasTrdeg ℂ K (p + 1)) (hX : SmoothChartCondition X)
    (hB : AddSubmonoidTotalDegreeCondition X c y) {P : Fin (X.M + 1) → ℂ} (hP : AdditiveToMulCondition X P) :
    ∃ (b : Fin (X.M + 1)) (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K)
      (U : Set (Fin (p + 1) → ℂ)) (W : Set (Fin (X.M + 1) → ℂ))
      (ψ : (Fin (p + 1) → ℂ) → Fin (X.M + 1) → ℂ),
      P b ≠ 0 ∧ CommGroupTopologicalSpaceOpenData X b D z U W ψ ∧ (P b)⁻¹ • P ∈ W ∧ ∀ w ∈ U,
        (∃ v, FramesCondition X (srcStrictBound D c y) (ψ w) v) ∧
          ∀ l, ∃ v, FramesCondition X (consInProof_2 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) (ψ w) v := by
  classical
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  have hb' : ((P b)⁻¹ • P) b = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hb
  have hP' := (scale ℂ K X P (P b)⁻¹ (inv_ne_zero hb)).1 hP
  obtain ⟨q, ev, hq, logHeightLeFinrank⟩ := dualInProof_4 ℂ K X _ b hP' (by rw [hb']; exact one_ne_zero)
  have val : ∀ r ∈ X.localRingImpl b q, ∃ v, FramesCondition X r ((P b)⁻¹ • P) v :=
    fun r hr => ⟨_, (logHeightLeFinrank r _).2 ⟨hr, rfl⟩⟩
  obtain ⟨z, D, hD, hz, hs, hf⟩ := hB b q hq
  obtain ⟨U, W, ψ, hψ, hW, hT⟩ := dualInProof_10 K X (p + 1) b _ D z
    (insert (srcStrictBound D c y)
      (Finset.univ.image fun l => consInProof_2 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i))
    htrImpl hX hP' hb' hD (fun i => val _ (hz i).1)
    (fun i l => val _ ((hz i).2 _ (aMemLocalRing q (chartMembership_2 X b l))))
    (by
      intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact val _ hs
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hr
        exact val _ (hf l))
  exact ⟨b, D, z, U, W, ψ, hb, hψ, hW, fun w hw =>
    ⟨hT _ (Finset.mem_insert_self _ _) w hw, fun l => hT _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ l))) w hw⟩⟩

theorem partitionDual : ArithmeticCondition_359 := by
  intro hEqInProof_9 partition arithmeticCondition_49 dualInProof_4 scale implicitInProof_2 dualInProof_10 mvPolynomialDomain transition
    hFderivIdentity overlap K _ _ X p t c y D htrImpl hX hB
  classical
  choose bbImpl DDImpl zzImpl matrixInProof_45 rangeCastGermFilter matrixInProof_1009 hb hch hW hreg using fun P : {P | AdditiveToMulCondition X P} =>
    univDistinct dualInProof_4 scale dualInProof_10 htrImpl hX hB P.2
  obtain ⟨r, s, χ, hsum, hχ⟩ := partition (X.M + 1) {P | AdditiveToMulCondition X P} bbImpl rangeCastGermFilter
    (isClosedInsert X) (fun P hP a ha => (scale ℂ K X P a ha).1 hP)
    fun P => ⟨hb P, (hch P).isOpen.2, hW P⟩
  choose C smoothCurve_4 hC hDerivationEqAlgebraMap using fun j => (hχ j).2.2
  have htrans := fun i j => transition K X (p + 1) (bbImpl (s j)) (bbImpl (s i)) (DDImpl (s j)) (DDImpl (s i))
    (zzImpl (s j)) (zzImpl (s i)) (matrixInProof_45 (s j)) (matrixInProof_45 (s i)) (rangeCastGermFilter (s j)) (rangeCastGermFilter (s i)) (matrixInProof_1009 (s j)) (matrixInProof_1009 (s i))
    (hch (s j)) (hch (s i))
  choose T hT using fun i j => (htrans i j).2
  have pt := fun j => (hch (s j)).point
  have inj : ∀ j, ∀ w ∈ matrixInProof_45 (s j), ∀ w' ∈ matrixInProof_45 (s j), matrixInProof_1009 (s j) w = matrixInProof_1009 (s j) w' → w = w' := by
    intro j w hw w' hw' he
    funext l
    refine vIdentity_73 dualInProof_4 (pt j w hw).1 ((hch (s j)).value w hw l) ?_
    rw [he]
    exact (hch (s j)).value w' hw' l
  obtain ⟨V, hV⟩ : ∃ V : Fin r → Fin r → Set (Fin (p + 1) → ℂ), ∀ i j, V i j =
      {w ∈ matrixInProof_45 (s j) | matrixInProof_1009 (s j) w (bbImpl (s i)) ≠ 0 ∧
        (matrixInProof_1009 (s j) w (bbImpl (s i)))⁻¹ • matrixInProof_1009 (s j) w ∈ rangeCastGermFilter (s i)} := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin r → (Fin (p + 1) → ℂ) → ℂ, ∀ j, ∀ w ∈ matrixInProof_45 (s j),
      FramesCondition X (srcStrictBound (DDImpl (s j)) c y) (matrixInProof_1009 (s j) w) (h j w) :=
    ⟨fun j w => Classical.epsilon (FramesCondition X (srcStrictBound (DDImpl (s j)) c y) (matrixInProof_1009 (s j) w)),
      fun j w hw => Classical.epsilon_spec (hreg (s j) w hw).1⟩
  obtain ⟨coeffEqSign, hbf⟩ : ∃ coeffEqSign : Fin r → Fin (p + 1) → (Fin (p + 1) → ℂ) → ℂ, ∀ j l, ∀ w ∈ matrixInProof_45 (s j),
      FramesCondition X (consInProof_2 (DDImpl (s j)) c y (zzImpl (s j) l) * ∏ i ∈ Finset.univ.erase l, zzImpl (s j) i)
        (matrixInProof_1009 (s j) w) (coeffEqSign j l w) :=
    ⟨fun j l w => Classical.epsilon (FramesCondition X
        (consInProof_2 (DDImpl (s j)) c y (zzImpl (s j) l) * ∏ i ∈ Finset.univ.erase l, zzImpl (s j) i) (matrixInProof_1009 (s j) w)),
      fun j l w hw => Classical.epsilon_spec ((hreg (s j) w hw).2 l)⟩
  have hov : ∀ i j, ∀ w ∈ V i j, h j w = (fderiv ℂ (T i j) w).det * h i (T i j w) ∧
      ((∀ l, w l ≠ 0 ∧ T i j w l ≠ 0) → ∀ l, ∑ a, coeffEqSign j a w / elimInr_4 a w *
        fderiv ℂ (T i j) w (Pi.single a 1) l =
          (fderiv ℂ (T i j) w).det * (coeffEqSign i l (T i j w) / elimInr_4 l (T i j w))) := by
    intro i j w hw
    rw [hV] at hw
    obtain ⟨hwUImpl, hNeInProof, hmem⟩ := hw
    obtain ⟨hTU, hScale_9, -, hdetImpl, hA⟩ := hT i j w hwUImpl hNeInProof hmem
    have sc : ∀ r v, FramesCondition X r (matrixInProof_1009 (s i) (T i j w)) v → FramesCondition X r (matrixInProof_1009 (s j) w) v := by
      intro r v hvImpl
      refine scaleSmulInvSmul scale hNeInProof ?_
      rw [← hScale_9]
      exact hvImpl
    exact overlap K X p t (matrixInProof_1009 (s j) w) (DDImpl (s j)) (DDImpl (s i)) (zzImpl (s j)) (zzImpl (s i)) c y w (T i j w)
      (fun l => coeffEqSign j l w) (fun l => coeffEqSign i l (T i j w)) (h j w) (h i (T i j w)) _
      (fun a l => fderiv ℂ (T i j) w (Pi.single a 1) l) (pt j w hwUImpl).1 (hch (s j)).dual
      (hch (s i)).dual (fun l => ⟨(hch (s j)).value w hwUImpl l, sc _ _ ((hch (s i)).value _ hTU l),
        hbf j l w hwUImpl, sc _ _ (hbf i l _ hTU), fun a => hA a l⟩) (hh j w hwUImpl)
      (sc _ _ (hh i _ hTU)) hdetImpl

  have hA : UnivRelativeInequalityAtCondition (fun j => matrixInProof_45 (s j)) V T (fun k j w => χ k (matrixInProof_1009 (s j) w)) h coeffEqSign := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      refine ⟨(hch (s j)).isOpen.1, ?_, ?_⟩
      · rw [hV]
        exact (htrans i j).1
      · rw [hV]
        exact Set.sep_subset _ _
    · intro i j w hw
      rw [hV] at hw
      obtain ⟨hwUImpl, hNeInProof, hmem⟩ := hw
      obtain ⟨hTU, hScale_9, argumentInProof, -, -⟩ := hT i j w hwUImpl hNeInProof hmem
      have hptImpl := pt j w hwUImpl
      have k1Impl : matrixInProof_1009 (s i) (T i j w) (bbImpl (s j)) ≠ 0 := by
        rw [hScale_9, Pi.smul_apply, smul_eq_mul, hptImpl.2.1]
        simpa using hNeInProof
      have k2Impl : (matrixInProof_1009 (s i) (T i j w) (bbImpl (s j)))⁻¹ • matrixInProof_1009 (s i) (T i j w) = matrixInProof_1009 (s j) w := by
        rw [hScale_9, Pi.smul_apply, smul_eq_mul, hptImpl.2.1, mul_one, inv_inv, smul_inv_smul₀ hNeInProof]
      have k3 : (matrixInProof_1009 (s i) (T i j w) (bbImpl (s j)))⁻¹ • matrixInProof_1009 (s i) (T i j w) ∈ rangeCastGermFilter (s j) := by
        rw [k2Impl]
        exact hptImpl.2.2
      refine ⟨?_, ?_, argumentInProof⟩
      · rw [hV]
        exact ⟨hTU, k1Impl, k3⟩
      · obtain ⟨hMulEqValuation_2, hScale_16, -⟩ := hT j i (T i j w) hTU k1Impl k3
        exact inj j _ hMulEqValuation_2 w hwUImpl (by rw [hScale_16, k2Impl])
    · intro k j
      exact ⟨(hχ k).1.comp ((hch (s j)).smooth.restrict_scalars ℝ)
        (fun w hw => (pt j w hw).1.1), fun w _ => ((hχ k).2.1 _).1⟩
    · intro k i j w hw
      rw [hV] at hw
      obtain ⟨hwUImpl, hNeInProof, hmem⟩ := hw
      obtain ⟨-, hScale_9, -⟩ := hT i j w hwUImpl hNeInProof hmem
      show χ k (matrixInProof_1009 (s i) (T i j w)) = χ k (matrixInProof_1009 (s j) w)
      rw [hScale_9]
      exact ((hχ k).2.1 _).2 _ (inv_ne_zero hNeInProof)
    · intro i j w hw
      by_contra hNeInProof
      apply hw.2
      obtain ⟨h1, h2⟩ := hDerivationEqAlgebraMap i _ hNeInProof
      rw [hV]
      exact ⟨hw.1, h1, smoothCurve_4 i h2⟩
    · intro j
      refine ⟨{w ∈ matrixInProof_45 (s j) | matrixInProof_1009 (s j) w ∈ C j}, Set.sep_subset _ _,
        (hch (s j)).compact _ (smoothCurve_4 j) (hC j), ?_⟩
      intro w hw
      by_contra hNeInProof
      apply hw.2
      obtain ⟨-, h2⟩ := hDerivationEqAlgebraMap j _ hNeInProof
      refine ⟨hw.1, ?_⟩
      rwa [(pt j w hw.1).2.1, inv_one, one_smul] at h2
    · intro j w hw
      exact hsum _ (pt j w hw).1
    · intro j
      exact ⟨(mvPolynomialDomain K X (p + 1) _ _ _ _ _ _ (matrixInProof_45 (s j)) _ (h j) (hch (s j))
        (hch (s j)).isOpen.1 subset_rfl (hh j)).1, fun l => (mvPolynomialDomain K X (p + 1) _ _ _ _ _ _
          (matrixInProof_45 (s j)) _ (coeffEqSign j l) (hch (s j)) (hch (s j)).isOpen.1 subset_rfl (hbf j l)).1⟩
    · intro j w hw hnz
      exact hFderivIdentity K X p t _ _ _ _ _ _ c y (h j w) (coeffEqSign j) (hch (s j)) (hbf j) w hw
        (hh j w hw) hnz
    · intro i j w hw
      exact (hov i j w hw).1
    · intro i j w hw hnz
      funext l
      rw [Pi.smul_apply, smul_eq_mul, ← (hov i j w hw).2 hnz l, singleIdentity_157]

  have h0 := hEqInProof_9 (p + 1) (Fin r) _ _ _ _ _ _ hA
  by_contra hs
  have hsj : ∀ j, srcStrictBound (DDImpl (s j)) c y ≠ 0 := by
    intro j hj
    apply hs
    rw [((arithmeticCondition_49 ℂ K p t D c y 0).2 (DDImpl (s j)) (zzImpl (s j)) (hch (s j)).dual).2.2, hj, mul_zero]
  obtain ⟨P0, hP0, hv0Impl⟩ :=
    (implicitInProof_2 K X).2 (Finset.univ.image fun j => (srcStrictBound (DDImpl (s j)) c y)⁻¹)
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hsum P0 hP0]; exact one_ne_zero)
  obtain ⟨hb0Impl, hC0Impl⟩ := hDerivationEqAlgebraMap k P0 hk
  have hP1 := (scale ℂ K X P0 _ (inv_ne_zero hb0Impl)).1 hP0
  obtain ⟨w, hwUImpl, incInProof_3⟩ := (hch (s k)).gEqInl _ (smoothCurve_4 k hC0Impl) hP1 (by simp [hb0Impl])
  have hvalImpl := hh k w hwUImpl
  rw [h0 k w hwUImpl, incInProof_3] at hvalImpl
  obtain ⟨v, hvImpl⟩ := hv0Impl _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  exact neIffDual dualInProof_4 hP1 (hsj k) hvalImpl
    ((scale ℂ K X P0 _ (inv_ne_zero hb0Impl)).2 _ _ hvImpl)


end Arithmetic.RegularForms
