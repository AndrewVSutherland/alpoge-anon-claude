import P.FaltingsHeightBounds.ThetaUniformization.InjInjectiveEq

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K AlgebraicNumberSetting AllData ComplexTori.T ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Matrix Module

open Polynomial IntermediateField in
private theorem fLeFinrank (F : snocLast) [NumberField F] :
    ∃ (L : snocLast) (_ : NumberField L) (_ : IsGalois ℚ L), F ≤ L ∧ finrank ℚ L ≤ (finrank ℚ F).factorial := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have int : IsIntegral ℚ α := .of_finite ℚ α
  have sep := (minpoly.irreducible int).separable
  have := adjoin_rootSet_isSplittingField (IsAlgClosed.splits ((minpoly ℚ α).map (algebraMap ℚ AlgebraicNumbers)))
  have := IsSplittingField.finiteDimensional (adjoin ℚ ((minpoly ℚ α).rootSet AlgebraicNumbers)) (minpoly ℚ α)
  have : Fact ((minpoly ℚ α).map (algebraMap ℚ AlgebraicNumbers)).Splits := ⟨IsAlgClosed.splits _⟩
  refine ⟨adjoin ℚ ((minpoly ℚ α).rootSet AlgebraicNumbers), {}, .of_separable_splitting_field sep, ?_, ?_⟩
  · refine (lift_top ℚ F).ge.trans ?_
    rw [← hα, lift_adjoin_simple, adjoin_simple_le_iff]
    exact subset_adjoin _ _ ((mem_rootSet_of_ne (minpoly.ne_zero int)).2 (minpoly.aeval_algHom _ F.val α))
  · rw [(IsSplittingField.algEquiv _ (minpoly ℚ α)).toLinearEquiv.finrank_eq, ← Polynomial.Gal.card_of_separable sep]
    refine (Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective _ AlgebraicNumbers)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, card_rootSet_eq_natDegree sep this.1]
    exact Nat.factorial_le (minpoly.natDegree_le α)

variable {K : snocLast} [NumberField K] {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g k N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : V (Fin g) →+ EncArrTopEncData A e}

theorem valuationIdentityIdentity_32 (t : subringInProof_7 A Ω j) (k₀ : k ≠ 0) (exponent : ∀ l, j (k • weierstrassPIdentity l) = 0) (N₀ : N ≠ 0) (h8Impl : 8 ∣ N) :
    ∃ (L : snocLast) (_ : NumberField L) (_ : IsGalois ℚ L), K ≤ L ∧
      finrank ℚ L ≤ (((4 * N ^ 2 * k) ^ (2 * g)).factorial * finrank ℚ K * 16).factorial ∧
      ∀ (σ : RingAut ℂ) (hσ : ∀ z ∈ K, σ (e z) = e z), (∀ z ∈ L, σ (e z) = e z) → ∀ a a', IsRat a →
        cjImpl A hσ (j a) = j a' → ∃ t : ℂ, σ ∘ valuationIdentity_4 N Ω ((N : ℝ) • a) = t • valuationIdentity_4 N Ω ((N : ℝ) • a') := by
  have s := t.sg
  obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  obtain ⟨_, _, X, π, factorialBoundIdentity, rfl, hπ⟩ := existsNumberField_3 t hε
  have T₀ : 4 * N ^ 2 * k ≠ 0 := by positivity
  have fin := E3.nsmulAddMonoidHomInProof ChartsAndUniformization.finInf A T₀
  obtain ⟨L₁, _, le₁, logInProof_16, hSpecMapEqCover_2⟩ := BotLtDvdMulTheory.yIdentity_2
    (DistribMulAction.toAddMonoidEnd (DualCondition K) (AllData.MatrixMvPolynomialMatrixZeroLocus A)) fin (ChartsAndUniformization.finInf _ A _ T₀).2.le (E3.pIdentity_2 fin)
  obtain ⟨L₂, _, le₂, root, logSubmatrixDet, -⟩ := BotLtDvdMulTheory.zIdentity_5 (K := L₁) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by rw [map_pow, hε, map_one, ← zpow_natCast, ← mulEqPow_3,
      SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (t := 0) 1 (by push_cast; ring), SpanBoundArithmeticActionCondition.oneIdentity]))
  obtain ⟨L, _, _, hToNNRealIdentity, hYIdentityPowLePowRight⟩ := fLeFinrank L₂
  rw [t.dim] at logInProof_16
  refine ⟨L, ‹_›, ‹_›, le₁.trans (le₂.trans hToNNRealIdentity), hYIdentityPowLePowRight.trans (Nat.factorial_le
    (logSubmatrixDet.trans (Nat.mul_le_mul_right _ logInProof_16))), fun σ hσ hL a a' r p => ?_⟩
  obtain ⟨γ, hγ⟩ := existsIsAlgClosureAlgebraicNumbers e hσ
  replace hL (z) (m : z ∈ L₂) : γ.1 z = z := e.injective ((hγ z).symm.trans (hL z (hToNNRealIdentity m)))
  have inj := AllData.injectiveInProof_3 A (i := algebraMap K AlgebraicNumbers) e rfl
  have act (Q : AllData.MatrixMvPolynomialMatrixZeroLocus A) : cjImpl A hσ (AllData.Pt.map A e rfl Q) = AllData.Pt.map A e rfl (γ • Q) :=
    (subgroupRingAut.hIdentity_2 rfl _ _ (algebraMapIdentity_24 hσ) Q).trans (subgroupRingAut.hIdentity_2 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * N ^ 2 * k) (Q : AllData.MatrixMvPolynomialMatrixZeroLocus A) (h : n • Q = 0) : γ • Q = Q :=
    (hSpecMapEqCover_2 γ).1 (fun z m => hL z (le₂ m)) Q (d.elim fun c q => by rw [q, mul_nsmul, h, nsmul_zero])
  have zero (a) (h : a ∈ ChartsAndUniformization.submoduleInProof_19 _) : π (k • a) = 0 := inj ((addSubgroupIff.1 (addSubgroupIffSubmodule.2 h)).elim fun l q => by
    rw [map_nsmul, map_nsmul, hπ, q, ← map_nsmul, exponent, map_zero])
  obtain ⟨c, θ, minpolyIdentity, law⟩ := (factorialBoundIdentity.detNeAlgebraMap k₀ zero).castGtNeSec
  obtain ⟨a, rfl⟩ := PadicAlgClRingAutTheory.xIdentity_7 r
  obtain ⟨n, n₀, q⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
  obtain ⟨U, ⟨-, u₁⟩, lamSubmodule⟩ := law γ (factorialBoundIdentity.natDegreeEqQ k₀ zero (hL _ root) (fix (Nat.mul_dvd_mul_right
    ((h8Impl.trans (dvd_pow_self N two_ne_zero)).mul_left 4) k))) (4 * N ^ 2 * n) (by positivity)
  replace lamSubmodule : ∀ a, (4 * N ^ 2 * n) • a ∈ ChartsAndUniformization.submoduleInProof_19 _ → γ • π a = π (U a) := fun a h => lamSubmodule a h ()
  have matrixInProof_21 := X.avImpl.matrixInProof_21 2 le_rfl
  have up {m n : ℕ} {a : ZmultiplesCarrier (Fin g)} (d : m ∣ n) (h : m • a ∈ ChartsAndUniformization.submoduleInProof_19 _) : n • a ∈ ChartsAndUniformization.submoduleInProof_19 _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one (a) (h : (4 * N ^ 2) • a ∈ ChartsAndUniformization.submoduleInProof_19 _) : U a - a ∈ ChartsAndUniformization.submoduleInProof_19 _ := factorialBoundIdentity.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← lamSubmodule a (up (dvd_mul_right _ _) h),
      fix dvd_rfl _ (by rw [← map_nsmul, mul_nsmul, zero _ h]), sub_self])
  have c₀ : c ≠ 0 := (algebraicNumbersNeZero minpolyIdentity 0).elim fun _ => left_ne_zero_of_mul
  have val (m a b) : inlIdentity m X.Ω (existsEncArr a) b = c * e (subIffIdeal m ε θ a b) := by
    rw [← RingAutSumUpdateOfMemTheory.intermediateFieldEqInlIdentity, ChartsAndUniformization.subIffIdeal, ChartsAndUniformization.subIffIdeal, map_mul, minpolyIdentity.ex, minpolyIdentity.polynomialMvPolynomial, mul_left_comm]
  replace q := up (dvd_mul_left n (4 * N ^ 2)) q
  have key (b) : σ (inlIdentity N X.Ω (existsEncArr a) b) = σ c / c * inlIdentity N X.Ω (existsEncArr (U a)) b := by
    obtain ⟨y, y₁, y₂, y₃⟩ := addIdentity_110 matrixInProof_21 N₀ (fun x h => one x (up ⟨2, by ring⟩ h)) (NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem N₀ b)
    have rNeEval := up (n := 4 * N ^ 2 * n) ⟨4 * N * n, by ring⟩ (NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem N₀ b)
    have matrixInProof_10 : (4 * N ^ 2 * n) • N • a ∈ ChartsAndUniformization.submoduleInProof_19 _ := by rw [smul_comm]; exact nsmul_mem q N
    have valuationLtOne_3 := (intermediateFieldGt_2 s one_ne_zero).mapsToIdentity (N • U a + natDegreeEqEval b) y y₁
    beta_reduce at valuationLtOne_3
    rw [minpolyIdentity.polynomialMvPolynomial, minpolyIdentity.polynomialMvPolynomial, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at valuationLtOne_3
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀, subIffIdeal, subIffIdeal, map_mul γ.1,
      (u₁ _ rNeEval).2 _ matrixInProof_10, (u₁ _ (by rw [smul_add]; exact add_mem matrixInProof_10 rNeEval)).1, map_add, map_nsmul, y₂, ← add_assoc, valuationLtOne_3,
      ← mul_assoc, ← matrixInProof_21.add, ← mul_one (ε (subIsSymm (natDegreeEqEval b) _)), ← y₃, ← matrixInProof_21.add]
    congr 4
    simp only [subIsSymm, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_comm (N • U a).1,
      dotProduct_comm (N • U a).2]
    ring
  obtain ⟨l, hl⟩ := addSubgroupIff.1 (t.ker.1 (show j (existsEncArr (U a) - a') = 0 by
    rw [map_sub, ← p, ← hπ, ← hπ, act, lamSubmodule a q, sub_self]))
  rw [sub_eq_iff_eq_add'.1 hl, s.inlIdentityEqSym (even_iff_two_dvd.2 (.trans (by decide) h8Impl))] at key
  refine ⟨σ c / c * ex (N ^ 2 * sym a' (weierstrassPIdentity l)), funext fun b => ?_⟩
  rw [Function.comp_apply, Pi.smul_apply, valuationIdentityEqIntermediate s, valuationIdentityEqIntermediate s, smul_eq_mul, mul_assoc]
  exact key b

end ExplicitAbelianVarieties
