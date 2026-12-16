import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas
import P.EffectiveAbelianVarieties.EtaleCoordinates.AlgSmulPointsData
import P.EffectiveAbelianVarieties.EtaleCoordinates.ProductMapOfId
import P.EffectiveAbelianVarieties.EtaleCoordinates.RangeIdentity
import P.EffectiveAbelianVarieties.EtaleCoordinates.MvPolynomialEqAeval
import P.EffectiveAbelianVarieties.EtaleCoordinates.OpensDimCondition
import P.EffectiveAbelianVarieties.EtaleCoordinates.AllData
import P.EffectiveAbelianVarieties.EtaleCoordinates.PullbackAssoc
import P.EffectiveAbelianVarieties.EtaleCoordinates.LEqZero
import P.EffectiveAbelianVarieties.AnalyticCones.FinInf
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AddMonoidHomMk
import P.EffectiveAbelianVarieties.ComplexTori.AddSubgroupIntermediateField
import P.EffectiveAbelianVarieties.ComplexTori.ExistsIsAlgebraic
import P.EffectiveAbelianVarieties.EtaleCoordinates.ExistsMatrix2

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ThetaConstants.repEqZero

variable {K F M M' : snocLast} {A : OverSpecGrpGaloisData K} {B : OverSpecGrpGaloisData F} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ EncArrTopEncData A e}
  {j' : V (Fin g') →+ EncArrTopEncData B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} {π' : ZmultiplesCarrier (Fin g') →+ AllData.MatrixMvPolynomialMatrixZeroLocus B}

theorem qIdentity_6 {σ : RingAut ℂ} (k : ∀ z, σ (e z) = e z) {Q : EncArrTopEncData A e} (h : IsOfFinAddOrder Q) :
    cjImpl A (fun z _ => k z) Q = Q := by
  obtain ⟨m, m₀, q⟩ := h.exists_nsmul_eq_zero
  obtain ⟨P, rfl⟩ := pIdentity_3 (isAlgebraicAlgebraicNumbers ChartsAndUniformization.finInf) rfl m₀.ne' q
  exact subgroupRingAut.hIdentity_2 (RingHom.ext k) _ _ rfl P

theorem subringInProof_7.tor (h : subringInProof_7 A Ω j) {a} {n : ℕ} (n0 : n ≠ 0) (k : n • a ∈ addSubgroupInProof g) : IsOfFinAddOrder (j a) := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m * n, by positivity, by
    rw [← map_nsmul, mul_smul, hm _ k]⟩

theorem subringInProof_7.idealInlIdentity (h : subringInProof_7 A Ω j) {c : ℂ} {θ : ZmultiplesCarrier (Fin g) → AlgebraicNumbers} (m : AlgebraicNumbersMatrixIntermediate e Ω c ε θ) {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) {a a'} (p : cjImpl A (fun z _ => k z) (j a) = j a') :
    submoduleInProof_12.SubmoduleCondition_40 (σ ∘ periodPair 4 Ω (mapsToIdentity Ω a)) (periodPair 4 Ω (mapsToIdentity Ω a')) := by
  have s := h.sg
  obtain ⟨Λ, -, idealInProof_2⟩ := addSubgroupIff_3 s
  obtain ⟨P, hP⟩ := s.algebraMapEqAeval
  obtain ⟨q, hq⟩ := h.FinrankIdentityCondition_2 (fun z _ => k z) (P a')
  have n0 : ∀ b, (fun i => σ (inlIdentity 4 Ω b i)) ≠ 0 := (lawMvPolynomialGt (inlIdentity_11 s) σ).ne
  have key : ∀ i l, q (P a') i * periodPair 4 Ω (P a') l = q (P a') l * periodPair 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (idealInProof_2.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (denseIsRat a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨r, _, w⟩ => ?_)
    obtain ⟨b, rfl⟩ := PadicAlgClRingAutTheory.xIdentity_7 r
    obtain ⟨n, n1, n2Impl⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap b
    obtain ⟨d, hd⟩ := w _ _ (qIdentity_6 k (h.tor n1 (addSubgroupIffSubmodule_2.2 n2Impl))) (by rw [hP])
    have d0 : d ≠ 0 := fun z => n0 _ (by rw [hd, z, zero_smul])
    have v : ∀ i, inlIdentity 4 Ω (existsEncArr b) i = c * e (subIffIdeal 4 ε θ b i) := fun i => by
      rw [← RingAutSumUpdateOfMemTheory.intermediateFieldEqInlIdentity, ChartsAndUniformization.subIffIdeal, ChartsAndUniformization.subIffIdeal, map_mul, m.ex, m.polynomialMvPolynomial, mul_left_comm]
    have v' := s.inlIdentityEqPow 4 (existsEncArr b)
    generalize hx : ex _ = x at v'
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun v' i
    simp only [v, map_mul, k, Pi.smul_apply, smul_eq_mul, ← hP] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero d0 (hx ▸ SpanBoundArithmeticActionCondition.valueNeZero _ : x ≠ 0)) ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [mul_mul_mul_comm, mul_mul_mul_comm d x, ← e1, ← e1, ← e2, ← e2]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (idealInProof_2.ne (P a'))
  replace hl : periodPair 4 Ω (P a') l ≠ 0 := hl
  have v' := s.inlIdentityEqPow 4 a
  generalize hx : ex _ = x at v'
  have x0 : σ x ≠ 0 := (map_ne_zero σ).2 (hx ▸ SpanBoundArithmeticActionCondition.valueNeZero _)
  have E : σ ∘ periodPair 4 Ω (mapsToIdentity Ω a) =
      (d * q (P a') l / (σ x * periodPair 4 Ω (P a') l)) • periodPair 4 Ω (mapsToIdentity Ω a') := funext fun i => by
    have := congrFun hd i
    simp only [v', Pi.smul_apply, smul_eq_mul, map_mul, Function.comp, ← hP] at this ⊢
    field_simp
    linear_combination periodPair 4 Ω (P a') l * this + d * key i l
  exact ⟨_, fun z => idealInProof_2.ne (mapsToIdentity Ω a) (funext fun i => by simpa [z] using congrFun E i), E⟩

theorem subringInProof_7.comapAlgebraMap_2 (h : subringInProof_7 A Ω j) (h' : subringInProof_7 B Ω' j') {c : ℂ} {θ : ZmultiplesCarrier (Fin g') → AlgebraicNumbers} (m : AlgebraicNumbersMatrixIntermediate e Ω' c ε θ)
    {f : EncArrTopEncData A e →+ EncArrTopEncData B e} {N : Matrix (Fin g') (Fin g) ℂ}
    (l : ∀ a a', mapsToIdentity Ω' a' = N *ᵥ mapsToIdentity Ω a → f (j a) = j' a') {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) (Q) : f (cjImpl A (fun z _ => k z) Q) = cjImpl B (fun z _ => k z) (f Q) := by
  obtain rfl := h.dim
  obtain ⟨U, t, u, L, hu, hLNonneg, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.algebraMapEqAeval
  obtain ⟨P', hP'⟩ := h'.sg.algebraMapEqAeval
  obtain ⟨Λ, l1, idealInProof_2⟩ := addSubgroupIff_3 h'.sg
  let p := QuotientAddGroup.mk' Λ
  have em : TotalDegreeMatrixCondition.DiffNegOneZsmulTheory.RankMatrixCondition p (periodPair 4 Ω') := ⟨QuotientAddGroup.mk'_surjective Λ, idealInProof_2.diff, idealInProof_2.ne,
    fun z w => (Iff.trans ⟨fun ⟨c, _, e⟩ => ⟨c, e⟩, fun ⟨c, e⟩ => ⟨c, cNeZero_6 idealInProof_2 e, e⟩⟩
      (idealInProof_2.inj z w)).trans QuotientAddGroup.eq_iff_sub_mem.symm, idealInProof_2.imm,
    idealInProof_2.existsValuationSubringAlgebraMap.imp fun C a => ⟨a.1, fun z => (a.2 z).imp fun w b =>
      ⟨b.1, QuotientAddGroup.eq_iff_sub_mem.2 b.2⟩⟩⟩
  have primrecGtEncode : ∀ a, p (P' a) = 0 ↔ a ∈ addSubgroupInProof g' := fun a =>
    (QuotientAddGroup.eq_zero_iff _).trans (hP' ▸ l1 a)
  obtain ⟨κ, hκ⟩ : ∃ κ : EncArrTopEncData B e →+ _, ∀ a, κ (j' a) = p (P' a) :=
    ⟨_, j'.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h'.gEqInl)
      ⟨p.comp P'.toLinearEquiv.toAddMonoidHom, fun a ha => (primrecGtEncode a).2 (h'.ker.1 ha)⟩⟩
  obtain ⟨n, n0, hn⟩ := h'.ker.2
  have mulLeCast : ∀ R, κ R = 0 → n • R = 0 := fun R z => by
    obtain ⟨a, rfl⟩ := h'.gEqInl R
    rw [← map_nsmul, hn a ((primrecGtEncode a).1 ((hκ a).symm.trans z))]
  have valueEqZero_48 : Function.Surjective κ := fun y => by
    obtain ⟨z, rfl⟩ := em.gEqInl y
    exact ⟨j' (P'.symm z), by rw [hκ, P'.apply_symm_apply]⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : _ →+ _, ∀ R, μ (κ R) = κ (cjImpl B (fun z _ => k z) R) :=
    ⟨_, κ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv valueEqZero_48)
      ⟨κ.comp (cjImpl B fun z _ => k z), fun R z => (congrArg κ (qIdentity_6 k
        (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0.bot_lt, mulLeCast R z⟩))).trans z⟩⟩
  have sp := (allData _ _ _ _ _ _ hu).2
  have kf : ∀ x, κ.comp f (u x) = p ((N * L⁻¹) *ᵥ x) := fun x => by
    have := l (P.symm (L⁻¹ *ᵥ x)) (P'.symm ((N * L⁻¹) *ᵥ x)) (by
      rw [← hP, ← hP', P.apply_symm_apply, P'.apply_symm_apply, mulVec_mulVec])
    rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ hLNonneg.isUnit, one_mulVec] at this
    rw [AddMonoidHom.comp_apply, this, hκ, P'.apply_symm_apply]
  obtain ⟨N', hN⟩ := subgroupRingAut.existsMatrix_13 hu sp em em kf (algebraMapIdentity_24 fun z _ => k z) (m := μ) fun z z' w => by
    obtain ⟨a, rfl⟩ := P'.surjective z
    obtain ⟨a', q⟩ := h'.gEqInl (cjImpl B (fun z _ => k z) (j' a))
    rw [← hκ, hμ, ← q, hκ] at w
    obtain ⟨x, x0, e1⟩ := h'.idealInlIdentity m k q.symm
    obtain ⟨y, y0Impl, e2⟩ := (em.inj _ _).2 w
    rw [← hP'] at e1
    exact ⟨x * y, mul_ne_zero x0 y0Impl, by rw [e1, e2, smul_smul]⟩
  have z := subgroupRingAut.lEqZero sp em.finSuccEquivGtScalarColumnImage (L := N'.mulVecLin - (N * L⁻¹).mulVecLin) fun x w => by
    rw [LinearMap.sub_apply, map_sub, mulVecLin_apply, mulVecLin_apply, ← hN _ x (qIdentity_6 k w),
      ← kf, AddMonoidHom.comp_apply, hμ, qIdentity_6 k (f.isOfFinAddOrder w), sub_self]
  obtain ⟨a, rfl⟩ := h.gEqInl Q
  obtain ⟨x, hx⟩ := hu.surj (cjImpl A (fun z _ => k z) (j ((n : ℝ)⁻¹ • a)))
  have := hN _ x hx.symm
  rw [show N' *ᵥ x = (N * L⁻¹) *ᵥ x from sub_eq_zero.1 (LinearMap.congr_fun z x), ← kf, hx,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hμ, ← sub_eq_zero, ← map_sub] at this
  have := mulLeCast _ this
  simp only [smul_sub, ← map_nsmul, J.xIdentity_66 n0] at this
  exact (sub_eq_zero.1 this).symm

end ThetaConstants.repEqZero

end
