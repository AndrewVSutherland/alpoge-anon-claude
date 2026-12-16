import P.PureShimuraBounds.SpreadingOutSubrings.ReduceOptionConsOfSomeReduceOption

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.C.SupMonoMaxSizeTheory
open Matrix MvPolynomial PureShimura PureShimura.IntegralLieConnections PureShimura.IntegralLieConnections.P PureShimuraBounds.K PureShimuraBounds.AckLeAckLtAckRightTheory
open GradedRingModels (subgroupInProof AlgebraicNumbersImpl)
open M (inlEqPow modelInProof_2 SubringMatrixCondition_5)
variable {F : ℕ → ℕ} {T : subgroupInProof} {ξ x : T.X}
theorem valInProof {f c c'} (v : Val ⊥ ξ f c') {g h : T.R} (e : T.φ f * T.ι g = T.ι h) (n : T.ev x g ≠ 0) (k : c * T.ev x g = T.ev x h) :
    Val ⊥ x f c := by
  obtain ⟨j, A, -, B, -, a, b, constantZeroImpl, e1, -⟩ := v
  have fx : ∀ f, f ∈ T.aevalEqU ⊥ := fun f γ q => by rw [Subgroup.mem_bot.1 q, map_one]; rfl
  have e2 : ∀ d, T.φ f * T.ι ((T.gam g).coeff d) = T.ι ((T.gam h).coeff d) := fun d => by
    have := congrArg (fun r => T.ι ((T.gam r).coeff (d + j))) (show g * A = h * B from injectiveInProof_4 (by rw [map_mul, map_mul, ← e, ← e1]; ring))
    simp only [map_mul, subgroupInProof.gamEqMonomial a, subgroupInProof.gamEqMonomial b, Polynomial.coeff_mul_monomial, ← e1] at this
    exact mul_right_cancel₀ ((map_ne_zero_iff _ injectiveInProof_4).2 fun z => constantZeroImpl (by rw [z, map_zero])) (Eq.trans (by ring) this)
  obtain ⟨d, -, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero (((Polynomial.eval₂_eq_sum_range _ _).symm.trans
    ((subgroupInProof.gamIdentity_3 g x 1).trans (by rw [one_smul]))).trans_ne n)
  refine ⟨d, _, fx _, _, fx _, subgroupInProof.matrixGam h d, subgroupInProof.matrixGam g d, left_ne_zero_of_mul q, e2 d, mul_right_cancel₀ n ?_⟩
  rw [mul_right_comm, k, ← map_mul, ← map_mul]
  exact congrArg _ (injectiveInProof_4 (by rw [map_mul, map_mul, ← e, ← e2]; ring))
variable (g : submoduleCompletion F) (r1 : SubringMatrixCondition_5 F)
include g r1

theorem mulIdentityCard_2 (va : FiniteDimensionalFinrankCondition_2) (comapInProof : M.SubmoduleAnalyticOnNhdCondition F) : AlgebraicIndependentAdjoinCondition_2 (casesZero F) := by
  intro T m R m0 ξ ε gp n a i f algebraicIndependentElim h
  obtain rfl := a.hn
  obtain ⟨e, he, hε⟩ := existsIsFractionRingLiftAlgebraMap gp
  have : mulIdentity (monoMvPolynomial g m0.1) (Fintype.card m.κ) 0 := ⟨m0.2.1⟩
  have : mulIdentity (monoMvPolynomial g m0.1) T.k 0 := ⟨m0.2.2.2.2.1⟩
  have t : ∀ b, SubmoduleMatrixCondition ℂ ((monoMvPolynomial g m0.1).mvPolynomialInProof_3 10) (inlEqPow m ξ) (e (T.φ (a.t b))) := fun b => by
    rw [(a.ht b).1, map_div₀, he, he]; exact mvPolynomialEqOrNe (s := monoMvPolynomial g m0.1) r1 (exactsInProof_3 _) (exactsInProof_3 _)
  have v0 : T.integralIdentity a.t ≠ 0 := right_ne_zero_of_mul ((m.jac a.I a.t fun b => (a.ht b).1).symm.trans_ne
    ((map_ne_zero_iff _ injectiveInProof_4).2 fun z => algebraicIndependentElim (by rw [z, mul_zero, map_zero])))
  have v1 : T.integralIdentity (Function.update a.t i f) = T.integralIdentity a.t * T.φ (a.d i f) ^ T.k := by
    have : (of fun p b => T.d p (Function.update a.t i f b)) = (of fun p b => T.d p (a.t b)) * updateCol 1 i fun j => a.d j f :=
      Matrix.ext fun p b => ((((va T).2.2 m _).2 a).1 _ _).trans (Finset.sum_congr rfl fun j _ => congrArg _ (Eq.trans (by
        rw [Function.update_apply]; split_ifs; exacts [rfl, (a.ht b).2 j]) updateCol_apply.symm))
    simp only [subgroupInProof.integralIdentity, this, det_mul, ← cramer_apply, cramer_one, Module.End.one_apply, mul_pow, map_mul, map_pow, mul_assoc]
  have := comapInProof T m _ (modelInProof_7 m0 ((monoMvPolynomial g m0.1).up (i := 0) (j := 10))) ξ e a.t (Function.update a.t i f) gp.1 he (recInProof_5 fun b => recInProof_6 (t b) (by
    rw [Function.update_apply]; split_ifs; exacts [hε f ▸ impAevalIff h ((monoMvPolynomial g m0.1).up (i := 0)), t b]))
  rw [v1, mul_div_cancel_left₀ _ v0, map_pow, hε] at this
  exact impAevalIff (mvPolynomialSubSelf (s := monoMvPolynomial g m0.1) (k := 11) r1 T.kpos (impAevalIff this ((monoMvPolynomial g m0.1).succImpl 10).ge)) ((monoMvPolynomial g m0.1).up (j := 99))

theorem replaceLead (en : M.GeneralPositionMatrixCondition F) (subInProof_11 : M.AddSubgroupMatrixCondition_2 F) : CardValCondition (casesZero F) := by
  intro T m R m0 ξ ε gp ι _ f c h
  classical
  obtain ⟨e, he, hε⟩ := existsIsFractionRingLiftAlgebraMap gp
  replace h : ∀ i, SubmoduleMatrixCondition ℂ R (inlEqPow m ξ) (ε (f i)) := fun i _ => h (i, ())
  choose P p1 p2 u p3Impl using fun i => lead (m := m) he (ω := T.φ (f i)) (hε (f i) ▸ h i)
  have : mulIdentity (monoMvPolynomial g m0.1) (Fintype.card m.κ) 0 := ⟨m0.2.1⟩
  have : mulIdentity (monoMvPolynomial g m0.1) (Fintype.card ι) 0 := ⟨c⟩
  have e1 : ∀ i, ε (f i) * T.ev ξ (aeval m.z (P i)) = T.ev ξ (u i) := fun i => by rw [← hε, ← he, ← he, ← map_mul, p3Impl]
  have t : ∀ i, SubmoduleMatrixCondition ℂ ((monoMvPolynomial g m0.1).mvPolynomialInProof_3 9) (inlEqPow m ξ) (T.ev ξ (aeval m.z (P i))) := fun i => impAevalIff (rangeIffLeTrans m0.1 m0.2.1
    (P := map (algebraMap AlgebraicNumbersImpl ℂ) (P i)) (Q := C ((1 : ℤ) : ℂ)) ⟨(Finset.sup_mono (support_map_subset _ _)).trans (p1 i).1, fun α => by
      rw [coeff_map]; exact K.P.algebraMapIff_2 _ ((p1 i).2 α)⟩ (matrixMvPolynomial_4 (subringInProof_14 (Int.ofNat_le.2 (K.P.starIdentity m0.1 (k := 1))) (K.P.starIdentity m0.1))) (by simp)
        (by rw [eval_C, Int.cast_one, mul_one, eval_map, comp_aeval_apply]; rfl)) (powBoundInProof_5 g (n := 9) (by omega) R)
  have G := subInProof_11 T m _ (modelInProof_7 m0 ((monoMvPolynomial g m0.1).up (i := 0) (j := 11))) (ι ⊕ ι) (Sum.elim (fun i => aeval m.z (P i)) u) (subgroupEquivEval _ _ _) fun i =>
    impImpLeft ((en T m _ (modelInProof_7 m0 ((monoMvPolynomial g m0.1).up (i := 0) (j := 10))) _).1 ξ gp.1 (by
      cases i with
      | inl i => exact impAevalIff (t i) (monoMvPolynomial g m0.1).up
      | inr i => rw [Sum.elim_inr, ← e1]; exact filterUpwardsCastMul (s := monoMvPolynomial g m0.1) r1 (impAevalIff (h i) ((monoMvPolynomial g m0.1).up (i := 0))) (t i))) ((monoMvPolynomial g m0.1).succImpl 10).ge
  obtain ⟨S, G, hS⟩ : ∃ S : (m.κ → ℂ) × (ι ⊕ ι → ℂ) → Prop, ElimCardValuationSubringCondition (F ((monoMvPolynomial g m0.1).mvPolynomialInProof_3 11)) S ∧ ∀ w, S w ↔ ∃ x, (inlEqPow m x, fun i =>
    T.ev x (Sum.elim (fun i => aeval m.z (P i)) u i)) = w := ⟨_, G, fun _ => Iff.rfl⟩
  refine ⟨fun v => ∃ w : (m.κ → ℂ) × (ι ⊕ ι → ℂ), S w ∧ ∀ i, w.2 (.inl i) ≠ 0 ∧ v i * w.2 (.inl i) = w.2 (.inr i), ?_,
    ⟨_, (hS _).2 ⟨ξ, rfl⟩, fun i => ⟨(map_ne_zero_iff _ gp.1).2 (p2 i), e1 i⟩⟩, fun v ⟨w, q, k⟩ => ?_⟩
  · have := ForAllDataInProof.intermediateFieldInProof_11.monoMvPolynomial g m0.1
    have := (logDet.subringLinearMap (s := monoMvPolynomial g m0.1) (K.P.eqvAddSubmonoid G ((monoMvPolynomial g m0.1).succImpl 11).ge)).comp
    exact aMembership_2 (monoMvPolynomial g m0.1) 99
  · obtain ⟨x, rfl⟩ := (hS _).1 q
    exact ⟨x, fun i => valInProof (gp.2 _) (p3Impl i) (k i).1 (k i).2⟩

theorem zilberPinkHeightsIdentity (va : FiniteDimensionalFinrankCondition_2) (en : M.GeneralPositionMatrixCondition F) (fractionRingAlgebraMap : AlgebraicIndependentAdjoinCondition_2 F) : NumberFieldValuationSubringCondition_2 (casesZero F) := by
  intro T m R m0 ξ ε gp D o K μ ψ n a a' c c' γ π prodEqZero h hp valuationLtIsAlgebraic algebraicIndependentElim _
  obtain ⟨e, he, hε⟩ := existsIsFractionRingLiftAlgebraMap gp
  obtain ⟨π₀, p, -⟩ := (va T).2.1 γ
  have valuationLtOne_3 : ∀ f, ψ (π₀ f) = π (ψ f) := fun f => let ⟨_, q, k⟩ := prodEqZero.pull γ π₀ p; (k f).trans (aIdentityIsUnitEq q hp _)
  choose r hr using fun i => surjectiveInProof_8 va p (a.t i)
  obtain ⟨s, sF, matrixInProof_54, a2, hMulLeMulOfNonnegRightIdentity⟩ : ∃ s : Sc, s.F = F ∧ (∀ k, R ≤ s.mvPolynomialInProof_3 k) ∧ (∀ x, A 2 x ≤ s.F x) ∧ s.mvPolynomialInProof_3 99 = casesZero F R :=
    ⟨monoMvPolynomial g m0.1, rfl, fun _ => (monoMvPolynomial g m0.1).up (i := 0), powBoundInProof_5 g (n := 1) (by omega), rfl⟩
  subst sF
  have : mulIdentity s (Fintype.card m.κ) 0 := ⟨m0.2.1.trans (matrixInProof_54 0)⟩
  have : mulIdentity s n 0 := ⟨a.hn.trans_le (m0.2.2.2.1.trans (matrixInProof_54 0))⟩
  have hJImpl : ∀ b i, ψ (a.d i (π₀ (a'.t b))) = c.δ i ((pull c' (isUnitMat γ) hp).t b) := fun b i => by rw [((h i).2.2 _).1, valuationLtOne_3, (h b).2.1]; rfl
  have hY : ∀ i j, ψ (π₀ (a'.d j (r i))) = (pull c' (isUnitMat γ) hp).δ j (c.t i) := fun i j => by
    rw [valuationLtOne_3, ((h j).2.2 _).2, ← derivationIdentity_11, ← valuationLtOne_3, hr, (h i).1]; rfl
  have d : ∀ k i f, SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 k) (inlEqPow m ξ) (ε f) → SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 (k + 1)) (inlEqPow m ξ) (ε (a.d i f)) := fun k i f q =>
    s.succImpl k ▸ fractionRingAlgebraMap T m _ (modelInProof_7 m0 (matrixInProof_54 k)) ξ ε gp n a i f algebraicIndependentElim q
  have fromRowsEqMul : ∀ b i, SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 12) (inlEqPow m ξ) (ε (a.d i (π₀ (a'.t b)))) := fun b i => d 11 i _ (by
    have z := fun j => impAevalIff (((en T m _ (modelInProof_7 m0 (matrixInProof_54 9)) _).2 (impImpLeft (valuationLtIsAlgebraic j) (matrixInProof_54 9))).1 ξ) (s.succImpl 9).ge
    rw [← hε, p, (a'.ht b).1, map_div₀, isFractionRingRingEquivOfRingEquivEq, isFractionRingRingEquivOfRingEquivEq, map_div₀, he, he]
    exact mvPolynomialEqOrNe r1 (z _) (z _))
  have algebraMapTrace : ∀ i j, SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 14) (inlEqPow m ξ) (ε (π₀ (a'.d j (r i)))) := fun i j => filterUpwardsCastInv r1 a2 (J := of fun b i => ε (a.d i (π₀ (a'.t b))))
    (Y := of fun i j => ε (π₀ (a'.d j (r i)))) fromRowsEqMul (Matrix.ext fun b j => by
      have : ∑ i, a.d i (π₀ (a'.t b)) * π₀ (a'.d j (r i)) = if b = j then 1 else 0 := ψ.injective (by
        simp only [map_sum, map_mul, hJImpl, hY, mul_comm (c.δ _ _), ← sumIdentity_47 c, IntegralLieConnections.LstSubgroupCondition.dt, apply_ite ψ, map_one, map_zero, eq_comm])
      simpa only [map_sum, map_mul, apply_ite ε, map_one, map_zero, mul_apply, of_apply, one_apply] using congrArg ε this) i j
  have coeffIffRange : ∀ (a : subalgebraInProof_5 m n) x, a.subalgebraInProof x → ∀ b, ψ (a.t b) ∈ μ.O (o.pr x) ∧ ∀ f, ψ f ∈ μ.O (o.pr x) → ψ (a.d b f) ∈ μ.O (o.pr x) := fun a x q b =>
    let ⟨_, k, v⟩ := prodEqZero.co n a; ⟨(k b).1 ▸ ((v x q).2 b).1, fun f u => (k b).2 f ▸ ((v x q).2 b).2 _ u⟩
  have pm : ∀ x, a.subalgebraInProof x → ∀ f, ψ (π₀ f) ∈ μ.O (o.pr x) ↔ ψ f ∈ μ.O (o.pr (γ • x)) := fun x q f => by
    rw [valuationLtOne_3, o.eqv]; exact ((hp _).2 _ ((prodEqZero.co n a).choose_spec.2 x q).1).1
  have hRatFuncIdentity : ∀ x, a.subalgebraInProof x → a'.subalgebraInProof (γ • x) → ∀ i j, ψ (π₀ (a'.d j (r i))) ∈ μ.O (o.pr x) := fun x q q' i j =>
    (pm x q _).2 ((coeffIffRange a' _ q' j).2 _ ((pm x q _).1 ((hr i).symm ▸ (coeffIffRange a x q i).1)))
  choose κ k1Impl k2Impl using fun u : submoduleInProof_6 n => rowIdentity_2 c _ ψ (a.d · ·) (fun i f => ((h i).2.2 f).1) (J := of _) (Y := of _) hJImpl hY
    (fun k f => SubmoduleMatrixCondition ℂ (s.mvPolynomialInProof_3 (2 * k + 14)) (inlEqPow m ξ) (ε f) ∧ ∀ x, a.subalgebraInProof x → a'.subalgebraInProof (γ • x) → ψ f ∈ μ.O (o.pr x))
    (fun k => by rw [map_zero, map_zero]; exact ⟨inrOneNeZero (PureShimuraBounds.K.P.starIdentity (s.factorialBoundIdentity _)), fun _ _ _ => zero_mem _⟩)
    (fun b i => ⟨impAevalIff (fromRowsEqMul b i) s.up, fun x q q' => (coeffIffRange a x q i).2 _ ((pm x q _).2 (coeffIffRange a' _ q' b).1)⟩) (fun k f ⟨v, w⟩ => ⟨⟨impAevalIff v s.up, w⟩, fun j => by
      simp only [map_sum, map_mul]
      exact ⟨⟨mvPolynomialRec_2 r1 (fun i => impAevalIff (algebraMapTrace i j) s.up) fun i => d _ i f v, fun x q q' => sum_mem fun i _ => mul_mem (hRatFuncIdentity x q q' i j)
        ((coeffIffRange a x q i).2 f (w x q q'))⟩, fun i => ⟨filterUpwardsCastMul r1 (impAevalIff (algebraMapTrace i j) s.up) (impAevalIff v s.up), fun x q q' =>
          mul_mem (hRatFuncIdentity x q q' i j) (w x q q')⟩⟩⟩) 3 u.1 u.2
  exact ⟨κ, recInProof_5 fun u => recInProof_5 fun v => impAevalIff (k1Impl u v).1 (s.up.trans_eq hMulLeMulOfNonnegRightIdentity), fun x q q' u v => ⟨_, (prodEqZero.val x _ _).2 ⟨(k1Impl u v).2 x q q', rfl⟩⟩,
    fun u => (pullEqRow c' _ hp _ _).symm.trans (k2Impl u)⟩

end PureShimuraBounds.C.SupMonoMaxSizeTheory
