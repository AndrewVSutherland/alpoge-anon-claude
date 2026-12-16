import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace regularCondition_3

variable {L : Type} [Field L]

theorem submoduleSpanInProof_30 {S : FintFieldAlgRedData L} (hC : CardInjectiveSupportMonomialPrimes) (E : ∀ i, EqnLocallyOpensToBaseData L (S.K i))
    (A : Set (∀ i, S.K i)) (hA : ∀ q ∈ A, ∀ i, q i ∈ pImpl L (E i)) :
    Module.Finite L (Submodule.span L A) := by
  have : ∀ i, FiniteDimensional L (pImpl L (E i)) := fun i => hC.ratFunc_5 L (S.K i) (E i)
  let f : (∀ i, pImpl L (E i)) →ₗ[L] (∀ i, S.K i) :=
    LinearMap.pi fun i => (pImpl L (E i)).subtype ∘ₗ LinearMap.proj i
  have hle : Submodule.span L A ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    intro q hq
    exact ⟨fun i => ⟨q i, hA q hq i⟩, by ext i; rfl⟩
  exact Submodule.finiteDimensional_of_le hle

end regularCondition_3

theorem regularCondition_3 : RegularCondition_2 := by
  intro k hRingsIdentity hOne lKCondition hMul L Ω F _ _ _ _ _ _ t ht X b S M hM G T hG hAddLeL
  obtain ⟨-, hO2, ofFunInProof_14, hRed_3, -, -⟩ := hOne L Ω F t ht X b S M hM G hG
  have hK : M.toValuationRedRedData.SchemeBranchSmoothCurveIntegralData b.1 := k.scaleInProof ht hM
  have hC := k.aevalEqAlgebraMap
  have hMod : IdealMvPolynomialCutMoveData X b.1 M := k.submoduleMembership_2 ht X hM
  have hV := hM.toValuationAlgebraMapInjRedData
  have heightLeFinrank : ∀ i, ∃ c : Ω, b.1 c = arithmeticInProof_21 M G i := by
    intro i
    have := hC.ratFunc_8 L (S.K i)
    obtain ⟨P⟩ := Infinite.nonempty (PlaceImpl L (S.K i))
    obtain ⟨c, hc⟩ := hMod.group i (G ⟨i, P⟩)
    exact ⟨c, by rw [← hc]; exact ((hO2 ⟨i, P⟩).2.2.1).symm⟩
  choose s hs using heightLeFinrank
  have hs0 : ∀ i, s i ≠ 0 := fun i h0 => ofFunInProof_14 i (by rw [← hs i, h0, map_zero])
  obtain ⟨sF, hsF⟩ : ∃ sF : S.ι → F, ∀ i, sF i = algebraMap Ω F (s i) := ⟨_, fun _ => rfl⟩
  have hsF0 : ∀ i, sF i ≠ 0 := fun i => by rw [hsF]; exact (map_ne_zero _).mpr (hs0 i)
  have hvs : ∀ i, M.v i (sF i) = arithmeticInProof_21 M G i := fun i => by rw [hsF, hV.ext, hs]
  have hMulEqArithmetic_2 : ∀ i (f : F), M.v i (f * (sF i)⁻¹) = M.v i f / arithmeticInProof_21 M G i := fun i f => by
    rw [map_mul, map_inv₀, hvs, div_eq_mul_inv]
  have hsmImpl : ∀ i (f : F), (s i)⁻¹ • f = f * (sF i)⁻¹ := fun i f => by
    rw [Algebra.smul_def, map_inv₀, ← hsF, mul_comm]
  have hFInProof_4 : ∀ β γ : S.endInProof, (γ = β ∨ γ = S.topInProof β) → M.v β.1 (G γ) = arithmeticInProof_21 M G β.1 := by
    rintro β γ (rfl | rfl)
    · exact ((hO2 _).2.2.1).symm
    · have h := (hO2 (S.topInProof β)).2.2.2
      rw [S.hTopIdentity] at h
      exact h.symm
  have hRangeNotMem : ∀ β γ : S.endInProof, (γ = β ∨ γ = S.topInProof β) → wittVectorIdeal M G β.1 β.2 = -M.idealInProof Ω β (G γ) := by
    rintro β γ (rfl | rfl)
    · exact (hO2 _).1
    · have h := (hO2 (S.topInProof β)).2.1
      rw [S.hTopIdentity] at h
      exact h
  have hu : ∀ β γ : S.endInProof, (γ = β ∨ γ = S.topInProof β) → M.v β.1 (G γ * (sF β.1)⁻¹) = 1 := by
    intro β γ hγ
    rw [map_mul, map_inv₀, hFInProof_4 β γ hγ, hvs, mul_inv_cancel₀ (ofFunInProof_14 _)]
  have hRedIffValuation : ∀ i (f : F), M.v i f = 1 → M.red i f ≠ 0 := fun i f hf h0 => by
    have := (hV.polynomialIdentityEqZero i f hf.le).mp h0
    rw [hf] at this
    exact lt_irrefl _ this
  have hordImpl : ∀ β γ : S.endInProof, (γ = β ∨ γ = S.topInProof β) →
      β.2.valuationIdentity (M.red β.1 (G γ * (sF β.1)⁻¹)) = -wittVectorIdeal M G β.1 β.2 := by
    intro β γ hγ
    have h1 : M.v β.1 ((s β.1)⁻¹ • G γ) = 1 := by rw [hsmImpl]; exact hu β γ hγ
    rw [hRangeNotMem β γ hγ, neg_neg, hK.qEqIdeal β (G γ) _ h1, hsmImpl]
  have hlength : ∀ i (f : F), (∀ P, M.v i (f / G ⟨i, P⟩) ≤ 1 ∧ P.oneLeFinrank 0 (M.red i (f / G ⟨i, P⟩))) →
      M.v i (f * (sF i)⁻¹) ≤ 1 ∧ M.red i (f * (sF i)⁻¹) ∈ pImpl L (wittVectorIdeal M G i) := by
    intro i f hf
    have e : ∀ P, f * (sF i)⁻¹ = f / G ⟨i, P⟩ * (G ⟨i, P⟩ * (sF i)⁻¹) := fun P => by
      simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ (hG.ne _)]
    have := hC.ratFunc_8 L (S.K i)
    obtain ⟨P0⟩ := Infinite.nonempty (PlaceImpl L (S.K i))
    refine ⟨?_, (hC.placeCondition L (S.K i) _ _).mpr fun P => ?_⟩
    · rw [e P0, map_mul, hu ⟨i, P0⟩ _ (Or.inl rfl), mul_one]
      exact (hf P0).1
    · rw [e P, hV.polynomialIdentityIdentity i _ _ (hf P).1 (hu ⟨i, P⟩ _ (Or.inl rfl)).le]
      have h2 : P.oneLeFinrank (-wittVectorIdeal M G i P) (M.red i (G ⟨i, P⟩ * (sF i)⁻¹)) :=
        Or.inr (hordImpl ⟨i, P⟩ _ (Or.inl rfl)).ge
      have := P.algebraMapInProof_3 hC.unfoldVAdd (hf P).2 h2
      rwa [zero_add] at this
  have hArithmeticEqBy_6 : ∀ q ∈ pImpl Ω (hdivImpl M G), (∀ i, M.v i (q * (sF i)⁻¹) ≤ 1) → q ∈ arithmeticInProof_51 M G := by
    intro q hq hvImpl
    refine (hRed_3 q).mpr ⟨hq, ?_⟩
    unfold univSup_3
    refine Finset.sup_le fun i _ => ?_
    rw [← hMulEqArithmetic_2]
    exact hvImpl i
  let : LinearOrder S.endInProof := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨σ, hσ, hOrderEqAdd⟩ : ∃ σ : S.endInProof → S.endInProof, (∀ β, σ β = β ∨ σ β = S.topInProof β) ∧
      ∀ β, σ (S.topInProof β) = σ β :=
    ⟨fun β => min β (S.topInProof β), fun β => min_choice _ _, fun β => by
      show min (S.topInProof β) (S.topInProof (S.topInProof β)) = min β (S.topInProof β)
      rw [S.hTopIdentity, min_comm]⟩
  obtain ⟨γ', hγ'⟩ : ∃ γ' : ∀ β : S.endInProof, S.K β.1, ∀ β, γ' β = M.red β.1 (sF β.1 / G (σ β)) :=
    ⟨_, fun _ => rfl⟩
  have hv1 : ∀ β : S.endInProof, M.v β.1 (sF β.1 / G (σ β)) = 1 := fun β => by
    rw [map_div₀, hvs, hFInProof_4 β _ (hσ β), div_self (ofFunInProof_14 _)]
  have hkeyImpl : ∀ β : S.endInProof, ∀ f : F, M.v β.1 (f * (sF β.1)⁻¹) ≤ 1 →
      M.red β.1 (f * (sF β.1)⁻¹) * γ' β = M.red β.1 (f / G (σ β)) := by
    intro β f hf
    rw [hγ', ← hV.polynomialIdentityIdentity β.1 _ _ hf (hv1 β).le]
    congr 1
    simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ (hsF0 _)]
  have hValueNonneg_24 : ∀ β, γ' β ≠ 0 ∧ β.2.valuationIdentity (γ' β) = wittVectorIdeal M G β.1 β.2 := by
    intro β
    have e : sF β.1 / G (σ β) = (G (σ β) * (sF β.1)⁻¹)⁻¹ := by
      rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    have h1 := hu β (σ β) (hσ β)
    have hn := hRedIffValuation _ _ h1
    rw [hγ', e, hK.inv β.1 _ h1]
    exact ⟨inv_ne_zero hn, by rw [β.2.orderIdentity hC.unfoldVAdd hn, hordImpl β _ (hσ β), neg_neg]⟩
  have hgl : ∀ f : S.ι → F, (∀ i, M.v i (f i * (sF i)⁻¹) ≤ 1 ∧
        M.red i (f i * (sF i)⁻¹) ∈ pImpl L (wittVectorIdeal M G i)) →
      (∀ β ∈ S.rangeBound, M.ev β (f β.1 / G (σ β)) = M.ev (S.topInProof β) (f (S.topInProof β).1 / G (σ β))) →
      (fun i => M.red i (f i * (sF i)⁻¹)) ∈ S.ArithmeticOrderCarrier 1 (wittVectorIdeal M G) γ' := by
    intro f hf logHeightLeFinrank
    refine ⟨fun i => (hf i).2, fun β hβ => ?_⟩
    show β.2.val (M.red β.1 (f β.1 * (sF β.1)⁻¹) * γ' β) =
      1 * (S.topInProof β).2.val (M.red (S.topInProof β).1 (f (S.topInProof β).1 * (sF (S.topInProof β).1)⁻¹) * γ' (S.topInProof β))
    rw [hkeyImpl β _ (hf β.1).1, hkeyImpl (S.topInProof β) _ (hf _).1, hOrderEqAdd, one_mul]
    exact logHeightLeFinrank β hβ
  obtain ⟨U, hU⟩ : ∃ U : Submodule L (∀ i, S.K i), U = Submodule.span L (S.ArithmeticOrderCarrier 1 (wittVectorIdeal M G) γ') :=
    ⟨_, rfl⟩
  have pullInProof_23 : Module.Finite L U := by
    rw [hU]
    exact regularCondition_3.submoduleSpanInProof_30 hC (wittVectorIdeal M G) _ fun q hq => hq.1
  have hFiniteDimensionalIdentity : FiniteDimensional Ω (pImpl Ω (hdivImpl M G)) := hC.ratFunc_5 Ω F _
  have hfin : FiniteDimensional Ω (pImpl Ω (X.K - hdivImpl M G)) := hC.ratFunc_5 Ω F _
  have hglue := k.form.redInProof_12 L S 1 (wittVectorIdeal M G) γ' T (one_mul 1) (fun β _ => hValueNonneg_24 β) hAddLeL.1 hAddLeL.2.1
    hAddLeL.2.2
  rw [← hU] at hglue
  have hred : ∀ q ∈ pImpl Ω (hdivImpl M G), (∀ i, M.v i (q * (fun i => (sF i)⁻¹) i) ≤ 1) →
      (fun i => M.red i (q * (fun i => (sF i)⁻¹) i)) ∈ U := by
    intro q hq hvImpl
    have hms := hArithmeticEqBy_6 q hq hvImpl
    have hmsImpl : ∀ β, q / G β ∈ M.idealMvPowerSeries β := hms
    rw [hU]
    refine Submodule.subset_span (hgl (fun _ => q) (fun i => hlength i q fun P =>
      ⟨(hmsImpl ⟨i, P⟩).2.1, (hMod.value ⟨i, P⟩ _ (hmsImpl ⟨i, P⟩)).1⟩) fun β hβ => ?_)
    have hO : q / G (σ β) ∈ M.idealMvPowerSeries β := by
      rcases hσ β with e | e <;> rw [e]
      · exact hmsImpl β
      · rw [← M.topIdentity_4]
        exact hmsImpl _
    exact hMod.redEqTop_3 (fun c hc => b.algebraMapEqOne hc) hO
  have hsne : (fun i => (sF i)⁻¹) ≠ 0 := by
    intro h0
    obtain ⟨i⟩ := S.pos
    exact inv_ne_zero (hsF0 i) (congrFun h0 i)
  have hR := k.form.reduce L Ω F t ht X b S M hM (fun i => (sF i)⁻¹) (pImpl Ω (hdivImpl M G)) U hsne
    inferInstance pullInProof_23 hred
  have hCardLeR := hC.saturationInProof Ω F X (hdivImpl M G)
  have hdegImpl := (lKCondition L Ω F t ht X b S M hM G hG).1
  have hd := k.model.degree L Ω F t ht X b S M hM
  have hsum : ∑ i, (2 * (wittVectorIdeal M G i).asIdealEqP - S.d i) =
      2 * (hdivImpl M G).asIdealEqP - (2 * (genusImpl Ω F : ℤ) - 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hd, hdegImpl]
    rfl
  rw [hsum] at hglue
  have h1 := hR.1
  have hK0 : finrank Ω (pImpl Ω (X.K - hdivImpl M G)) = 0 := by omega
  have hUW : finrank L U ≤ finrank Ω (pImpl Ω (hdivImpl M G)) := by omega
  refine ⟨Submodule.finrank_eq_zero.mp hK0, fun h hh logHeightLeFinrank => ?_⟩
  have hLogEqMulNonneg_2 : ∀ i, M.v i (h i * (sF i)⁻¹) ≤ 1 ∧ M.red i (h i * (sF i)⁻¹) ∈ pImpl L (wittVectorIdeal M G i) :=
    fun i => hlength i (h i) fun P =>
      (((hRingsIdentity L Ω F t ht X b S M hM).2 ⟨i, P⟩).1 (h i / G ⟨i, P⟩)).mp (hh ⟨i, P⟩)
  have hy : (fun i => M.red i (h i * (sF i)⁻¹)) ∈ U := by
    rw [hU]
    refine Submodule.subset_span (hgl h hLogEqMulNonneg_2 fun β hβ => ?_)
    rcases hσ β with e | e <;> rw [e]
    · exact logHeightLeFinrank β hβ
    · have := logHeightLeFinrank (S.topInProof β) (S.topMemRangeBound.mpr hβ)
      rw [S.hTopIdentity] at this
      exact this.symm
  obtain ⟨q, hqW, hq⟩ := hR.2 hUW _ hy
  have hq' : ∀ i, M.v i (q * (sF i)⁻¹) ≤ 1 ∧ M.red i (q * (sF i)⁻¹) = M.red i (h i * (sF i)⁻¹) :=
    hq
  refine ⟨q, hArithmeticEqBy_6 q hqW fun i => (hq' i).1, fun i => ?_⟩
  have hr : M.red i ((q - h i) * (sF i)⁻¹) = 0 := by
    rw [sub_mul, hV.redIdentity (hq' i).1 (hLogEqMulNonneg_2 i).1, (hq' i).2, sub_self]
  have hle : M.v i ((q - h i) * (sF i)⁻¹) ≤ 1 := by
    rw [sub_mul]
    exact Valuation.map_sub_le _ (hq' i).1 (hLogEqMulNonneg_2 i).1
  have hlt := (hV.polynomialIdentityEqZero i _ hle).mp hr
  rw [hMulEqArithmetic_2] at hlt
  exact (div_lt_one (pos_iff_ne_zero.mpr (ofFunInProof_14 i))).mp hlt

end Arithmetic.Parshin.NodalReduction
