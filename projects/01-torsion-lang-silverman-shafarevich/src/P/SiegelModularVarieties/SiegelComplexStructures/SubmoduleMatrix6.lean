import Mathlib
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace QuotientGroupMkOutEqMulTheory

private theorem arithmeticActionIdentity_43 (hL2 : TendstoFilterCondition) (γ δ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl (γ * δ).1 τ = arithmeticActionImpl γ.1 (arithmeticActionImpl δ.1 τ) ∧ arithmeticActionImpl δ.1 τ ∈ pNeEval g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hmul : derivationInProof (γ * δ).1 = derivationInProof γ.1 * derivationInProof δ.1 := by
    ext i j
    simp [derivationInProof, Matrix.mul_apply]
  obtain ⟨hTotalDegreeLeS, hcomp⟩ := (h4 _ (h2 δ).1).2 τ hτ
  refine ⟨?_, by rw [h1]; exact hTotalDegreeLeS⟩
  rw [h1, h1, h1, hmul, hcomp.2 _ (h2 γ).1]

private theorem arithmeticActionIdentity_40 (hL2 : TendstoFilterCondition) (τ : Pt g) : arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 τ = τ := by
  have honeImpl : derivationInProof (1 : submoduleAddSubmonoid g).1 = 1 := by
    ext i j
    simp [derivationInProof, Matrix.one_apply]
  rw [(hL2 g).1, honeImpl, ((hL2 g).2.2.1 τ).1]

private theorem invMemInvMulCancelEq (hL2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl γ⁻¹.1 (arithmeticActionImpl γ.1 τ) = τ := by
  rw [← (arithmeticActionIdentity_43 hL2 _ _ hτ).1, inv_mul_cancel, arithmeticActionIdentity_40 hL2]

private theorem arithmeticActionIdentity_105 (hL2 : TendstoFilterCondition) {M : ℕ} {V : Set (Pt g)} (hV : ClosedImpl (univSubgroup M) V)
    (hinv : fixedFieldMemIcc (adjoinLeSubmodule g M) V = V) (γ h : submoduleAddSubmonoid g) (hh : h ∈ adjoinLeSubmodule g M) :
    arithmeticActionImpl (γ * h).1 '' V = arithmeticActionImpl γ.1 '' V := by
  have hVs : V ⊆ pNeEval g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have hmem : ∀ k ∈ adjoinLeSubmodule g M, ∀ τ ∈ V, arithmeticActionImpl k.1 τ ∈ V := fun k hk τ hτ => by
    rw [← hinv]
    exact ⟨k, hk, τ, hτ, rfl⟩
  ext y
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨arithmeticActionImpl h.1 τ, hmem h hh τ hτ, ((arithmeticActionIdentity_43 hL2 γ h (hVs hτ)).1).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨arithmeticActionImpl h⁻¹.1 τ, hmem _ (inv_mem hh) τ hτ, ?_⟩
    rw [← (arithmeticActionIdentity_43 hL2 _ _ (hVs hτ)).1, mul_inv_cancel_right]

private theorem arithmeticActionIdentity_122 (hL2 : TendstoFilterCondition) (frameInProof_20 : SymplecticGroupSubDepCondition) (γ : submoduleAddSubmonoid g) {p : Pt g} (hp : p ∈ pNeEval g)
    {𝔥 : Lie g} {N : ℕ} (hA : IntegralIdentityLogCondition 𝔥 p) (hmdImpl : minpolyIdentity 𝔥 p = sd p) (hD : MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N) :
    ∃ lieInProof_140 : Lie g, IntegralIdentityLogCondition lieInProof_140 (arithmeticActionImpl γ.1 p) ∧ minpolyIdentity lieInProof_140 (arithmeticActionImpl γ.1 p) = sd (arithmeticActionImpl γ.1 p) ∧ MatrixSubmoduleCondition (lieInProof_140 : Set (matrixSymplecticGroup g ℚ)) N := by
  have hα := ((hL2 g).2.1 γ).1
  obtain ⟨hcj, hptImpl, hrestImpl⟩ := frameInProof_20 g _ hα
  obtain ⟨lieInProof_140, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := hrestImpl 𝔥 lieInProof_140 h'
  obtain ⟨-, -, hadm, -, hFinrankEqBy_4⟩ := hτ p hp
  rw [(hL2 g).1]
  exact ⟨lieInProof_140, hadm hA, by rw [hFinrankEqBy_4, hmdImpl, (hptImpl p hp).2.1], hden γ rfl N hD⟩

private theorem arithmeticActionIdentity_38 (hL2 : TendstoFilterCondition) (frameInProof_20 : SymplecticGroupSubDepCondition) (γ : submoduleAddSubmonoid g) {p : Pt g} (hp : p ∈ pNeEval g) :
    sd (arithmeticActionImpl γ.1 p) = sd p := by
  rw [(hL2 g).1]
  exact ((frameInProof_20 g _ ((hL2 g).2.1 γ).1).2.1 p hp).2.1

private theorem minpolyIdentityIdentity_8 (frameInProof_13 : LieSubmoduleSubmoduleCondition) (frameInProof_16 : LieSubmoduleSubmoduleCondition_3) (clsInProof_11 : LieCastCondition_2) {𝔥 : Lie g} {N : ℕ} {v : DerivationConstLinOrdCases g ℤ}
    {p q : Pt g} (hA : IntegralIdentityLogCondition 𝔥 p) (hmdImpl : minpolyIdentity 𝔥 p = sd p) (hvImpl : AddSubmonoidFormIsHomogeneousData 𝔥 N v) (hq : q ∈ pNeEval g)
    (hk : DifferentiableOnIccCondition (v.map (Int.cast : ℤ → ℂ)) q) (hs : sd q = sd p) : IntegralIdentityLogCondition 𝔥 q ∧ minpolyIdentity 𝔥 q = sd q := by
  obtain ⟨hNormalIdentity, hdom, hdn, hda, -⟩ := (frameInProof_16 g p).2.1 𝔥 hA
  have hnq : SubSubmoduleCondition 𝔥 q := (clsInProof_11 g 𝔥 N v p hNormalIdentity hvImpl q hq).1 hk
  have hDLtQ : q ∈ existsSurjectiveMapRingHom 𝔥 := (hdn q).2 hnq
  refine ⟨(hda q).1 hDLtQ, ?_⟩
  rw [((frameInProof_13 g 𝔥 p hNormalIdentity).2.1 q (hdom ▸ hDLtQ)).2.2, hmdImpl, hs]

private theorem tEqPolynomial (frameInProof_16 : LieSubmoduleSubmoduleCondition_3) (clsInProof_11 : LieCastCondition_2) {c C K : ℝ} (hC : ∀ (𝔩 : Lie g) τ N, MatrixIsSymmHermiteHermiteData c τ → SubSubmoduleCondition 𝔩 τ →
      MatrixSubmoduleCondition (𝔩 : Set (matrixSymplecticGroup g ℚ)) N → ∃ v : DerivationConstLinOrdCases g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
        ∀ A : matrixSymplecticGroup g ℤ, derivationInProof (eNNRealIdentity v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • derivationInProof A - derivationInProof (eNNRealIdentity v A)) * Y).trace = 0)
    (hK : C ≤ K) (hK0 : 0 ≤ K) {T : ℕ} {τ : Pt g} (hτ : MatrixIsSymmHermiteHermiteData c τ) {𝔥 : Lie g} {N : ℕ} (cardInProof_125 : N ≤ T)
    (hA : IntegralIdentityLogCondition 𝔥 τ) (hD : MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N) :
    ∃ v : DerivationConstLinOrdCases g ℤ, AddSubmonoidFormIsHomogeneousData 𝔥 N v ∧ DifferentiableOnIccCondition (v.map (Int.cast : ℤ → ℂ)) τ ∧
      ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
  have hNormalIdentity : SubSubmoduleCondition 𝔥 τ := ((frameInProof_16 g τ).2.1 𝔥 hA).1
  obtain ⟨v, hb, hvImpl⟩ := hC 𝔥 τ N hτ hNormalIdentity hD
  have hp : AddSubmonoidFormIsHomogeneousData 𝔥 N v := ⟨hD.1, hvImpl⟩
  refine ⟨v, hp, (clsInProof_11 g 𝔥 N v τ hNormalIdentity hp τ hA.1).2 hNormalIdentity, fun a b => (hb a b).trans ?_⟩
  have hN : (N : ℝ) ≤ T := by exact_mod_cast cardInProof_125
  have inlInr : (0 : ℝ) ≤ N := N.cast_nonneg
  have h2 : (N : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by gcongr
  calc C * (N : ℝ) ^ 2 ≤ K * (N : ℝ) ^ 2 := by gcongr
    _ ≤ K * (T : ℝ) ^ 2 := by gcongr

end QuotientGroupMkOutEqMulTheory

end SiegelModularVarieties

theorem SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.submoduleMatrix_73 : SiegelModularVarieties.TendstoFilterCondition → SiegelModularVarieties.LieSubmoduleSubmoduleCondition → SiegelModularVarieties.LieSubmoduleSubmoduleCondition_3 → SiegelModularVarieties.SymplecticGroupSubDepCondition → SiegelModularVarieties.LieCastCondition_2 → SiegelModularVarieties.LieDerivationCondition → SiegelModularVarieties.submoduleMatrix_4 → SiegelModularVarieties.LieArithmeticActionCondition → SiegelModularVarieties.T2Impl → SiegelModularVarieties.SpanBoundArithmeticActionCondition → SiegelModularVarieties.ArithmeticActionSpanBoundCondition := by
  intro hL2 frameInProof_13 frameInProof_16 frameInProof_20 clsInProof_11 frameInProof_52 hA2 hCls hT2Impl coefficientNormMvPolynomial g M 𝒯 c hl hASImpl hc hred hcountImpl V hV ε hε
  classical
  obtain ⟨hstab, -, hfin, -, hclosed, hColMembership, -, -⟩ := hA2 g M 𝒯 hl
  have hVs : V ⊆ pNeEval g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have := hfin
  let Q := submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M
  let _ : Fintype Q := Fintype.ofFinite Q
  have hε2 : 0 < ε / 2 := half_pos hε
  choose EncArrTopEncData hValueNonneg_34 using fun x : Q => hcountImpl (arithmeticActionImpl (Quotient.out x).1 '' V) (ε / 2) (hclosed _ V hV) hε2
  obtain ⟨sublatticeSub, hCS⟩ := frameInProof_52 g c hc
  set K : ℝ := max sublatticeSub 1 with hLogIdentity_4
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  set B : ℝ := ∑ x, max (EncArrTopEncData x) 0 with hBdefImpl
  refine ⟨(Fintype.card Q : ℝ) * B * K ^ (ε / 2), ?_⟩
  intro r T S hT hS hparImpl hcard
  have hγ : ∀ τ, ∃ γ : submoduleAddSubmonoid g, τ ∈ pNeEval g → MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ) := by
    intro τ
    by_cases h : τ ∈ pNeEval g
    · obtain ⟨γ, hγ⟩ := hred τ h
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose clsInProof_16 hPowEqAdd using hγ
  let cls : Pt g → Q := fun p => (clsInProof_16 p : Q)
  have hout : ∀ p, arithmeticActionImpl (Quotient.out (cls p)).1 '' V = arithmeticActionImpl (clsInProof_16 p).1 '' V := by
    intro p
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (adjoinLeSubmodule g M) (clsInProof_16 p)
    change arithmeticActionImpl (Quotient.out (QuotientGroup.mk (clsInProof_16 p) : Q)).1 '' V = _
    rw [hh]
    exact QuotientGroupMkOutEqMulTheory.arithmeticActionIdentity_105 hL2 hV (hColMembership V hV) _ _ h.2
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hpowImpl : ((T : ℝ) ^ ε) = ((T : ℝ) ^ 2) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring_nf
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S)
    (t := Finset.univ) (f := cls) (b := B * K ^ (ε / 2) * (T : ℝ) ^ ε) (fun _ _ => Finset.mem_univ _) (by
      rw [nsmul_eq_mul, Finset.card_univ]
      calc _ = (Fintype.card Q : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε := by ring
        _ < _ := hcard)
  set toRingHomInProof := S.filter fun p => cls p = x with hSLeStep
  have hClsEqMemFilter : ∀ p ∈ toRingHomInProof, p ∈ S ∧ cls p = x := fun p hp => Finset.mem_filter.1 hp
  have hCoeffInProof_9 : ∀ p ∈ S, sd p = r ∧ ∃ 𝔥 : Lie g, ∃ N ≤ T, IntegralIdentityLogCondition 𝔥 (arithmeticActionImpl (clsInProof_16 p).1 p) ∧
      minpolyIdentity 𝔥 (arithmeticActionImpl (clsInProof_16 p).1 p) = sd (arithmeticActionImpl (clsInProof_16 p).1 p) ∧ MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N := by
    intro p hp
    obtain ⟨hpV, hr, N, cardInProof_125, hN⟩ := hS p hp
    have hps := hVs hpV
    have h0 := (hCls g M 𝒯 hl).2.2 p hps
    refine ⟨h0.2.1.symm.trans hr, ?_⟩
    obtain ⟨𝔥, hA, hmdImpl, hD⟩ := (h0.2.2 N).1 hN
    obtain ⟨lieInProof_140, h'⟩ := QuotientGroupMkOutEqMulTheory.arithmeticActionIdentity_122 hL2 frameInProof_20 (clsInProof_16 p) hps hA hmdImpl hD
    exact ⟨lieInProof_140, N, cardInProof_125, h'⟩
  have hvImpl : ∀ τ : Pt g, ∃ v : DerivationConstLinOrdCases g ℤ, (∃ p ∈ S, τ = arithmeticActionImpl (clsInProof_16 p).1 p) → ∃ 𝔥 : Lie g, ∃ N,
      IntegralIdentityLogCondition 𝔥 τ ∧ minpolyIdentity 𝔥 τ = sd τ ∧ AddSubmonoidFormIsHomogeneousData 𝔥 N v ∧ DifferentiableOnIccCondition (v.map (Int.cast : ℤ → ℂ)) τ ∧
        ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
    intro τ
    by_cases h : ∃ p ∈ S, τ = arithmeticActionImpl (clsInProof_16 p).1 p
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨-, 𝔥, N, cardInProof_125, hA, hmdImpl, hD⟩ := hCoeffInProof_9 p hp
      obtain ⟨v, hv1, hv2Impl, hOneIdentity_14⟩ := QuotientGroupMkOutEqMulTheory.tEqPolynomial frameInProof_16 clsInProof_11 hCS (le_max_left _ _) hK0
        (hPowEqAdd p (hVs (hS p hp).1)) cardInProof_125 hA hD
      exact ⟨v, fun _ => ⟨𝔥, N, hA, hmdImpl, hv1, hv2Impl, hOneIdentity_14⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose mvPolynomialEqEval_2 hvf using hvImpl
  set S' := toRingHomInProof.image fun p => arithmeticActionImpl (clsInProof_16 p).1 p with hS'
  have hinj : Set.InjOn (fun p => arithmeticActionImpl (clsInProof_16 p).1 p) toRingHomInProof := by
    intro p hp q hq hpq
    obtain ⟨hpS, hpx⟩ := hClsEqMemFilter p hp
    obtain ⟨hqS, evalDerivative_2⟩ := hClsEqMemFilter q hq
    have hps := hVs (hS p hpS).1
    have hqs := hVs (hS q hqS).1
    have hclImpl : ((clsInProof_16 p)⁻¹ * clsInProof_16 q) ∈ adjoinLeSubmodule g M := QuotientGroup.eq.1 (hpx.trans evalDerivative_2.symm)
    have hpq' : p = arithmeticActionImpl ((clsInProof_16 p)⁻¹ * clsInProof_16 q).1 q := by
      rw [(QuotientGroupMkOutEqMulTheory.arithmeticActionIdentity_43 hL2 _ _ hqs).1, ← show arithmeticActionImpl (clsInProof_16 p).1 p = arithmeticActionImpl (clsInProof_16 q).1 q from hpq,
        QuotientGroupMkOutEqMulTheory.invMemInvMulCancelEq hL2 _ hps]
    have := (hstab _).1 hclImpl q hqs
    rw [← hpq'] at this
    exact (hparImpl q hqS p hpS this).symm
  have hCardIdentity_42 : S'.card = toRingHomInProof.card := Finset.card_image_of_injOn hinj
  obtain ⟨p₁, hp₁, p₂, hp₂, τ, w, subgroupSubgroupEquiv_5, reflInProof_11, inlInProof_57, hw0, hrk, hCls_4⟩ := hValueNonneg_34 x (K * (T : ℝ) ^ 2) S' mvPolynomialEqEval_2
    (by nlinarith) (by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨hpS, hpx⟩ := hClsEqMemFilter p hp
      obtain ⟨𝔥, N, -, -, -, hk, hb⟩ := hvf _ ⟨p, hpS, rfl⟩
      refine ⟨?_, hPowEqAdd p (hVs (hS p hpS).1), hk, hb⟩
      rw [← hpx, hout p]
      exact ⟨p, (hS p hpS).1, rfl⟩) (by
      rw [hCardIdentity_42]
      refine lt_of_le_of_lt ?_ hx
      rw [Real.mul_rpow hK0 (by positivity), ← hpowImpl]
      have h1 : EncArrTopEncData x ≤ B := (le_max_left _ _).trans
        (Finset.single_le_sum (f := fun y => max (EncArrTopEncData y) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ x))
      have h2 : 0 ≤ K ^ (ε / 2) * (T : ℝ) ^ ε := by positivity
      nlinarith)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp₁
  obtain ⟨hqS, evalDerivative_2⟩ := hClsEqMemFilter q hq
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp₂
  obtain ⟨hHq_6, -⟩ := hClsEqMemFilter q' hq'
  have hqs := hVs (hS q hqS).1
  obtain ⟨𝔥, N, hA, hmdImpl, hproj, -, -⟩ := hvf _ ⟨q', hHq_6, rfl⟩
  have hk0Impl : DifferentiableOnIccCondition ((mvPolynomialEqEval_2 (arithmeticActionImpl (clsInProof_16 q').1 q')).map (Int.cast : ℤ → ℂ)) (arithmeticActionImpl (clsInProof_16 q).1 q) := by
    have := (hCls_4 0 (Metric.mem_ball_self one_pos)).2
    rwa [inlInProof_57, hw0] at this
  have hsdImpl : sd (arithmeticActionImpl (clsInProof_16 q).1 q) = sd (arithmeticActionImpl (clsInProof_16 q').1 q') := by
    rw [QuotientGroupMkOutEqMulTheory.arithmeticActionIdentity_38 hL2 frameInProof_20 _ hqs, QuotientGroupMkOutEqMulTheory.arithmeticActionIdentity_38 hL2 frameInProof_20 _ (hVs (hS q' hHq_6).1), (hCoeffInProof_9 q hqS).1,
      (hCoeffInProof_9 q' hHq_6).1]
  obtain ⟨hA₁, hFrameHproj⟩ := QuotientGroupMkOutEqMulTheory.minpolyIdentityIdentity_8 frameInProof_13 frameInProof_16 clsInProof_11 hA hmdImpl hproj
    (QuotientGroupMkOutEqMulTheory.arithmeticActionIdentity_43 hL2 1 (clsInProof_16 q) hqs).2 hk0Impl hsdImpl
  have hA₀ : IntegralIdentityLogCondition 𝔥 (τ 0) := by rw [inlInProof_57]; exact hA₁
  have hMinpolyIdentityIdentity : minpolyIdentity 𝔥 (τ 0) = sd (τ 0) := by rw [inlInProof_57]; exact hFrameHproj
  have hJImpl := hT2Impl g M 𝒯 hl hASImpl (arithmeticActionImpl (Quotient.out x).1 '' V) 𝔥 N (mvPolynomialEqEval_2 (arithmeticActionImpl (clsInProof_16 q').1 q')) τ w
    (hclosed _ V hV) subgroupSubgroupEquiv_5 reflInProof_11 hrk hw0 hproj hA₀ hMinpolyIdentityIdentity hCls_4
  have hVx : arithmeticActionImpl (Quotient.out x).1 '' V = arithmeticActionImpl (clsInProof_16 q).1 '' V := by rw [← evalDerivative_2]; exact hout q
  rw [inlInProof_57, hVx] at hJImpl
  exact ⟨q, hqS, coefficientNormMvPolynomial g M 𝒯 hl (clsInProof_16 q) V q hVs hqs hJImpl⟩
