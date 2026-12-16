module
public import P.DiophantineApplications.CurveFunctionFields.TowerConditionTowerCondition
public import P.DiophantineApplications.CurveFunctionFields.BasisDerivation
public import P.DiophantineApplications.CurveFunctionFields.Submodule
public import P.DiophantineApplications.CurveFunctionFields.MvPolynomialAeval
public import P.DiophantineApplications.CurveFunctionFields.MemOrInvMemHt

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial IntermediateField Corollaries.Curves Arithmetic.CurveFunctionFields

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem isIntegralInProof_3 {S : Subalgebra k K} {z : K} (hz : z ∈ S) : IsIntegral S z :=
  isIntegral_algebraMap (R := S) (x := (⟨z, hz⟩ : S))

theorem valuationLtOne_135 (𝓑 : MatrixIsSymmHermiteHermiteData k K) {O : ValuationSubring K}
    (hO : ∀ c : k, algebraMap k K c ∈ O) (ht : 𝓑.t ∉ O) {u : K} (hu : u ∈ O) :
    O.valuation (𝓑.t * 𝓑.D u) < 1 := by
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have htrImpl := 𝓑.transcendental
  have ht0Impl : 𝓑.t ≠ 0 := htrImpl.ne_zero
  obtain ⟨π, hπ⟩ := memOrInvMemHt k K 𝓑.t htrImpl hfin O hO ⟨𝓑.t, ht⟩
  have transcendentalInProof_70 : Transcendental k π := CharZeroTranscendentalCondition_4.transcendentalInProof_8 hO hπ
  have hFiniteDimensionalIdentity_7 : FiniteDimensional k⟮π⟯ K := CharZeroTranscendentalCondition_7.finiteDimensionalInProof_3 htrImpl hfin transcendentalInProof_70
  have hTranscendentalEqIsAlgebraic : Transcendental k 𝓑.t⁻¹ := fun h => htrImpl (IsAlgebraic.inv_iff.1 h)
  have hFiniteDimensionalIdentity_13 : FiniteDimensional k⟮𝓑.t⁻¹⟯ K := by rw [ArithmeticCondition_120.intermediateFieldIdentity_10]; exact hfin
  have hyO : 𝓑.t⁻¹ ∈ O := (O.mem_or_inv_mem 𝓑.t).resolve_left ht
  have hylt : O.valuation 𝓑.t⁻¹ < 1 := by
    have h1 : 1 < O.valuation 𝓑.t := by
      by_contra h
      exact ht ((O.valuation_le_one_iff _).1 (not_lt.1 h))
    exact (Valuation.one_lt_val_iff _ ht0Impl).1 h1
  have hoverImpl : ArithmeticHeightTransferCondition k K 𝓑.t⁻¹ X O := ⟨hO, hyO, by rwa [aeval_X]⟩
  have isDedekindDomainHeightOneSpectrum_8 := (mvPolynomialAeval_20 finiteDimensionalBas k K 𝓑.t⁻¹ X O π hTranscendentalEqIsAlgebraic hFiniteDimensionalIdentity_13 irreducible_X hoverImpl hπ).1
  have hValuationEqOne := CharZeroValuationSubringCondition_15.kaehlerDifferentialEqMvPolynomial htrImpl
    (CharZeroValuationSubringCondition_15.kaehlerDifferentialDistinct transcendentalInProof_70).1 u
  have integerInProof_25 := CharZeroValuationSubringCondition_15.kaehlerDifferentialEqMvPolynomial htrImpl
    (CharZeroValuationSubringCondition_15.kaehlerDifferentialDistinct hTranscendentalEqIsAlgebraic).1 π
  have hau := finiteDimensionalBas k K 𝓑.t htrImpl hfin O π hO hπ u hu
  set a := mvPolynomialInProof_99 k K π u
  set b := mvPolynomialInProof_99 k K 𝓑.t⁻¹ π
  have e1 : 𝓑.D u = a * 𝓑.D π := by
    simpa using congrArg 𝓑.D.liftKaehlerDifferential hValuationEqOne
  have e2 : 𝓑.D π = b * 𝓑.D 𝓑.t⁻¹ := by
    simpa using congrArg 𝓑.D.liftKaehlerDifferential integerInProof_25
  have e3Impl : 𝓑.D 𝓑.t⁻¹ = -(𝓑.t ^ 2)⁻¹ := by
    rw [Derivation.leibniz_inv, 𝓑.hOneIdentity, smul_eq_mul, mul_one, inv_pow]
  have hw : -(a * (b * aeval 𝓑.t⁻¹ (X : k[X]) / π)) ∈ O := O.neg_mem _ (O.mul_mem _ _ hau isDedekindDomainHeightOneSpectrum_8)
  have heq : 𝓑.t * 𝓑.D u = π * -(a * (b * aeval 𝓑.t⁻¹ (X : k[X]) / π)) := by
    rw [e1, e2, e3Impl, aeval_X]
    field_simp [hπ.2.1]
  have hmem : 𝓑.t * 𝓑.D u ∈ O := heq ▸ O.mul_mem _ _ hπ.1 hw
  exact (hπ.2.2 _ hmem).2 ⟨_, hw, heq⟩

theorem valuationLtOne_107 (𝓑 : MatrixIsSymmHermiteHermiteData k K) {s : K} (hs : RelIndexCondition k 𝓑.t s)
    {O : ValuationSubring K} (hO : ∀ c : k, algebraMap k K c ∈ O) (ht : 𝓑.t ∉ O) :
    O.valuation (𝓑.t * s) < 1 := by
  let lam : Ω[K⁄k] →ₗ[K] K := 𝓑.D.liftKaehlerDifferential
  have hlam : lam (s • KaehlerDifferential.D k K 𝓑.t) = s := by simp [lam, 𝓑.hOneIdentity]
  suffices h : ∀ w ∈ Submodule.span k
      {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}, O.valuation (𝓑.t * lam w) < 1 by
    have := h _ (ArithmeticCondition_120.kaehlerDifferentialMemSubmodule_2 hs O hO)
    rwa [hlam] at this
  intro w hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hz
    have e1 : lam (c • KaehlerDifferential.D k K u) = c * 𝓑.D u := by simp [lam]
    rw [e1, mul_left_comm, map_mul]
    have h1 := (O.valuation_le_one_iff _).2 hc
    calc _ ≤ 1 * O.valuation (𝓑.t * 𝓑.D u) := by gcongr
      _ < 1 := by simpa using valuationLtOne_135             𝓑 hO ht hu
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ =>
    rw [map_add, mul_add]
    exact Valuation.map_add_lt _ h₁ h₂
  | smul c z _ hz =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, mul_left_comm, map_mul]
    have h1 : O.valuation (algebraMap k K c) ≤ 1 := (O.valuation_le_one_iff _).2 (hO c)
    calc _ ≤ 1 * O.valuation (𝓑.t * lam z) := by gcongr
      _ < 1 := by simpa using hz

theorem linearIndependentGtAdjoinSimple_2 (𝓑 : MatrixIsSymmHermiteHermiteData k K) :
    LinearIndependent k fun p : ℕ × Fin (𝓑.m + 1) => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.ω p.2 :=
  linearIndependent_smul (R := k) (S := k⟮𝓑.t⟯) (A := K)
    (ArithmeticCondition_120.linearIndependentGtAdjoinSimple 𝓑.transcendental) 𝓑.ω.linearIndependent

theorem lIdentity_28 (𝓑 : MatrixIsSymmHermiteHermiteData k K) (hsub : Subsingleton 𝓑.CardCarrier) {l l' : Fin (𝓑.m + 1)}
    (hl : l ≠ 0) (hl' : l' ≠ 0) (hd : 𝓑.d l ≠ 1) (hd' : 𝓑.d l' ≠ 1) : l = l' := by
  have h1 := 𝓑.d_pos l hl
  have h2 := 𝓑.d_pos l' hl'
  have := Subsingleton.elim (α := 𝓑.CardCarrier) ⟨l, ⟨0, by omega⟩⟩ ⟨l', ⟨0, by omega⟩⟩
  exact congrArg Sigma.fst this

def arithmeticDeduction_6 (𝓑 : MatrixIsSymmHermiteHermiteData k K) (l : Fin (𝓑.m + 1)) : ℕ × Fin (𝓑.m + 1) :=
  if l = 0 then (1, 0) else if 𝓑.d l = 1 then (0, l) else (0, 0)

theorem injectiveInProof_207 (𝓑 : MatrixIsSymmHermiteHermiteData k K) (hsub : Subsingleton 𝓑.CardCarrier) : Function.Injective (arithmeticDeduction_6 𝓑) := by
  intro l l' h
  unfold arithmeticDeduction_6 at h
  by_cases h0 : l = 0 <;> by_cases h0Impl : l' = 0 <;> by_cases h1 : 𝓑.d l = 1 <;> by_cases h1Impl : 𝓑.d l' = 1 <;>
    simp_all [Prod.ext_iff]
  all_goals first
    | exact lIdentity_28 𝓑 hsub h0 h0Impl h1 h1Impl
    | exact (h0 h.symm).elim
    | exact (h0Impl h).elim
    | skip

theorem linearIndependentEqIsIntegral (𝓑 : MatrixIsSymmHermiteHermiteData k K) (hsub : Subsingleton 𝓑.CardCarrier) :
    ∃ φ : Fin (Module.finrank k⟮𝓑.t⟯ K) → K, LinearIndependent k φ ∧ (∃ i, φ i = 𝓑.t) ∧ ∀ i,
      IsIntegral (Algebra.adjoin k {𝓑.t}) (φ i) ∧ IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) (φ i / 𝓑.t) := by
  have hr : Module.finrank k⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have ht0Impl : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  let F : ℕ × Fin (𝓑.m + 1) → K := fun p => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.ω p.2
  have hvalImpl : ∀ l, F (arithmeticDeduction_6 𝓑 l) = if l = 0 then 𝓑.t else if 𝓑.d l = 1 then 𝓑.ω l else 1 := by
    intro l
    unfold arithmeticDeduction_6
    split_ifs <;> simp [F, Algebra.smul_def, 𝓑.hOneIdentity_2]
  refine ⟨F ∘ arithmeticDeduction_6 𝓑 ∘ Fin.cast hr, ?_, ⟨Fin.cast hr.symm 0, ?_⟩, fun i => ?_⟩
  · exact ((linearIndependentGtAdjoinSimple_2 𝓑).comp _ (injectiveInProof_207 𝓑 hsub)).comp _ (Fin.cast_injective hr)
  · simp [hvalImpl]
  · simp only [Function.comp_apply, hvalImpl]
    set l := Fin.cast hr i
    split_ifs with h0 h1
    · exact ⟨isIntegralInProof_3 (Algebra.self_mem_adjoin_singleton k _), by rw [div_self ht0Impl]; exact isIntegral_one⟩
    · refine ⟨ArithmeticCondition_120.isIntegralAdjoin_21 𝓑 l, ?_⟩
      have := ArithmeticCondition_120.isIntegralAdjoin_34 𝓑 l
      rwa [h1, pow_one] at this
    · exact ⟨isIntegral_one, by rw [one_div]; exact isIntegralInProof_3 (Algebra.self_mem_adjoin_singleton k _)⟩

theorem hconstSubsingleton : ArithmeticConditionCondition_13 := by
  intro _ hSE conjInProof_3 flatAlgebraMap k K _ _ _ _ x hx hfin hconst
  obtain ⟨𝓑, rfl, hsmImpl⟩ := hSE k K ⟨⟨x, hx, hfin⟩, hconst⟩ x hx
  by_cases hsub : Subsingleton 𝓑.CardCarrier
  · exact Or.inl (linearIndependentEqIsIntegral 𝓑 hsub)
  · obtain ⟨a, b, hab⟩ := (not_subsingleton_iff_nontrivial.1 hsub).exists_pair_ne
    have hinj : Function.Injective ![a, b] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    refine Or.inr ⟨𝓑.s ∘ ![a, b], (flatAlgebraMap k K 𝓑).1.comp _ hinj, fun i => ⟨?_, fun O hO ht => ?_⟩⟩
    · exact (conjInProof_3 k K 𝓑.t _ 𝓑.transcendental hfin).1
        fun O hO _ => ArithmeticCondition_120.kaehlerDifferentialMemSubmodule_2 (hsmImpl _) O hO
    · exact valuationLtOne_107 𝓑 (hsmImpl _) hO ht

end Arithmetic.Deduction.RationalValues
