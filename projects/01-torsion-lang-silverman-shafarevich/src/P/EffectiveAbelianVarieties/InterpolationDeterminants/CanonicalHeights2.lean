import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckAddSubgroup
import P.EffectiveAbelianVarieties.InterpolationDeterminants.Tower
set_option autoImplicit false

open CanonicalHeights CanonicalHeights.P.SelfLeFactorialThreeNeZeroTheory Matrix in
theorem CanonicalHeights.P.canonicalHeights_10 (canonicalHeights_6 : CanonicalHeights.FactorialAckCondition) (hk : CanonicalHeights.YPairCondition) (ql : CanonicalHeights.IsOfFinAddOrderSubmoduleCondition) (mod : CanonicalHeights.CharZeroCardCondition) (canonicalHeights_12 : CanonicalHeights.SubringMonomialFinrankCondition) (canonicalHeights_22 : CanonicalHeights.ValuationSubringIsHomogeneous_3) (canonicalHeights_14 : CanonicalHeights.SubmoduleCardCondition_9) (canonicalHeights_11 : CanonicalHeights.FiniteDimensionalNumberField) (ker : CanonicalHeights.FinrankSubringCondition) (existsIdealSpan : CanonicalHeights.SubringAddSubgroupCondition) (toFunInvFun_2 : CanonicalHeights.RowMatrixCondition)
    (canonicalHeights_33 : CanonicalHeights.SubringFinrankCondition) (canonicalHeights_8 : CanonicalHeights.NumberFieldMatrixCondition_24) : CanonicalHeights.FinrankAddSubgroupCondition := by
  intro ι T D _ _ _ k R β x ξ τ M d S t hd t0 singleMembership hS totalDegreeIffEval iso
  obtain ⟨L, G₀, E, -, hL⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨⟨-, pr⟩, hq⟩ := canonicalHeights_12 ι T D k R β x ξ τ M L G₀ E
  obtain ⟨q1Impl, -, q3Impl⟩ := ql T _ pr
  have := M.fd
  have d1 : 1 ≤ d := (Module.finrank_pos (R := ℚ) (M := k)).trans_le hd
  have r1 := M.le.1
  replace canonicalHeights_22 := canonicalHeights_22 ι T D k R β x ξ τ M
  replace ker := ker ι T D k R β x ξ τ M
  replace existsIdealSpan := existsIdealSpan ι T D k R β x ξ τ M
  replace toFunInvFun_2 := toFunInvFun_2 ι T D k R β x ξ τ M
  replace canonicalHeights_33 := canonicalHeights_33 ι T D k R β x ξ τ M
  replace canonicalHeights_8 := fun g (k₁ : intermediateFieldAlgebraicNumbers_2) (_ : NumberField k₁) F => canonicalHeights_8 ι T D k R β x ξ τ M g k₁ F (mapDomainEqDegree 9 R)
  beta_reduce at canonicalHeights_22 ker existsIdealSpan toFunInvFun_2 canonicalHeights_33 canonicalHeights_8 hq hL
  have m := fun j j' h => canonicalHeights_6.1 j j' R R h le_rfl
  have c0 := canonicalHeights_6.2.1 3 R
  have c1 := m 1 3 (by omega)
  have c2 := m 2 3 (by omega)
  have ofNatCond := m 4 6 (by omega)
  have ofNatCond_2 := m 6 9 (by omega)
  have dvdRflAlg := (SelfLeFactorialThreeNeZeroTheory.evalEqSum (show 10 ≤ mapDomainEqDegree 3 R by omega)).trans ((canonicalHeights_6.2.2.1 3 R _ le_rfl).trans (m (3 + 1) 9 (by omega)))
  have dvdRflMk := canonicalHeights_6.2.1 6 R
  have g1 := lt_ack_right 7 (mapDomainEqDegree 9 R)
  have g2 : _ ≤ ack 8 R := (canonicalHeights_6.2.2.1 8 _ _ (le_self_add.trans (canonicalHeights_6.2.1 8 (ack 7 (mapDomainEqDegree 9 R))))).trans (canonicalHeights_6.2.2.2.2.2 7 R (by omega) (by omega)).2
  generalize ack 7 (mapDomainEqDegree 9 R) = G at canonicalHeights_8 g1 g2
  generalize ack 8 R = W at g2 ⊢
  generalize mapDomainEqDegree 9 R = κ at canonicalHeights_8 ofNatCond_2 dvdRflAlg g1
  generalize mapDomainEqDegree 6 R = e₆ at ker ofNatCond ofNatCond_2 dvdRflMk
  generalize mapDomainEqDegree 4 R = e₄ at canonicalHeights_33 ofNatCond
  generalize mapDomainEqDegree 3 R = c at canonicalHeights_22 hq c0 c1 c2 dvdRflAlg
  generalize mapDomainEqDegree 2 R = w₂ at toFunInvFun_2 c2
  generalize mapDomainEqDegree 1 R = w₁ at existsIdealSpan hL c1
  clear m canonicalHeights_6
  replace c0 : R + 16 ≤ c := by omega
  replace dvdRflMk : 1 ≤ e₆ := by omega
  have htFinrankBound : c ≤ c ^ 3 := Nat.le_self_pow three_ne_zero c
  have C1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 (by omega)
  have subgroupInProof_6 : (4 : ℝ) ≤ G := by exact_mod_cast (by omega : 4 ≤ G)
  have EvalEvalCondition : (0 : ℝ) < G := by linarith
  have wd : ∀ e ≤ G, ∀ b, b ∈ rowInProof_2 e x {a | a ∈ AddSubgroup.closure S ∧ subringMonomial (ht ∘ x) a ≤ ((G : ℝ) ^ (2 * G)) ^ 2 * t} := fun e he b p hp => by
    have u : ∀ y : ι → Q, (fun r : (Fin e → ι) × (Fin 0 → ι) => p r.1) ⬝ᵥ CanonicalHeights.evalEqSum (optionEquivLeftEqZero e y) (optionEquivLeftEqZero 0 y) = p ⬝ᵥ optionEquivLeftEqZero e y := fun y => by
      simp [dotProduct, CanonicalHeights.evalEqSum, optionEquivLeftEqZero, Fintype.sum_prod_type]
    refine totalDegreeIffEval b e p fun a s => (u _).symm.trans (canonicalHeights_14 ι ι T x x _ _ e 0 _ S E.expIdentity E.expIdentity (fun w r => (u _).trans (hp w ⟨?_,
      (q3Impl S _ t t0 (fun a s => (hS a s).2) w r).trans (mul_le_mul_of_nonneg_right (powBoundInProof_16 (by omega) he (by omega)) t0)⟩)) a s)
    obtain ⟨l, -, h, rfl⟩ := r
    exact list_sum_mem fun b hb => (h b hb).elim (fun z => AddSubgroup.subset_closure z) fun z => neg_mem_iff.1 (AddSubgroup.subset_closure z)
  have submoduleMatrix : (1 : ℝ) ≤ (G : ℝ) ^ (2 * G) := one_le_pow₀ (by linarith)
  obtain ⟨z1Impl, z2Impl, powMemAddSubmonoid⟩ := eeInProof (c := c) (R := G) (E := e₆) (by omega) (by omega) d1 (by omega) (by omega) le_rfl (by omega) g2
  have hZImpl : ((16 * c ^ 2 * G ^ 2 * (G ^ (2 * G)) ^ 2 * d ^ 3 : ℕ) : ℝ) = 16 * c ^ 2 * G ^ 2 * ((G : ℝ) ^ (2 * G)) ^ 2 * d ^ 3 := by push_cast; rfl
  generalize 16 * c ^ 2 * G ^ 2 * (G ^ (2 * G)) ^ 2 * d ^ 3 = Z at z1Impl z2Impl powMemAddSubmonoid hZImpl
  generalize (G : ℝ) ^ (2 * G) = N at wd submoduleMatrix hZImpl
  have eq : ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : intermediateFieldAlgebraicNumbers_2) (H : ℝ), 0 ≤ H → (∀ a ∈ AddSubgroup.closure S, subringMonomial (ht ∘ x) a ≤ 4 * (N ^ 2 * t) → subringMvPolynomial_3 k₁ (g (x a)) ∧ ht (g (x a)) ≤ H) →
      mvPolynomialWittVector_2 ξ (c * (c * (H + 1) + 1)) ∧ ∃ F : Matrix ι (Fin 4 → ι) Q, (∀ i, subalgebraInProof k₁ (F i)) ∧ ∀ a, IdealIndRenameBindData (F *ᵥ optionEquivLeftEqZero 4 (g (x a))) (g (x (2 • a))) := fun g k₁ H H0 h =>
    (toFunInvFun_2 g k₁ _ H (wd (2 * R) (by omega)) fun a ha n hn => h _ (nsmul_mem ha.1 n) (((congrArg _ (natCast_zsmul a n)).symm.trans (q1Impl n a)).trans_le (starIdentity hn (by positivity) ha.2))).imp_left
      fun j n a => ((canonicalHeights_22 _ j).2 n a).trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c2) (by linarith)) le_rfl) c.cast_nonneg)
  have addBoundMinpolyIdentity : ∀ y : ι → Q, subringMvPolynomial_3 ⊤ y := fun y => ⟨y, fun _ => IntermediateField.mem_top, 1, one_ne_zero, (one_smul _ _).symm⟩
  have n0 : ∀ H, mvPolynomialWittVector_2 ξ H → 0 ≤ H := fun H j => (hk _ Unit _ 0).1.trans (j 0 Fin.elim0)
  have h0 := (hk _ Unit (co L G₀) 0).1
  obtain ⟨V, jV, locFinrankCondition⟩ : ∃ V, mvPolynomialWittVector_2 ξ V ∧ ∀ H, mvPolynomialWittVector_2 ξ H → V ≤ H := ⟨sInf {H | mvPolynomialWittVector_2 ξ H}, fun n a => le_csInf ⟨_, (eq (.refl _ _) ⊤ (4 * (N ^ 2 * t) + c * (ht (co L G₀) + 1)) (by positivity)
    fun a _ l => ⟨addBoundMinpolyIdentity _, (hq a).trans (add_le_add l le_rfl)⟩).1⟩ fun H j => j n a, fun H j => csInf_le ⟨0, n0⟩ j⟩
  have valueEqZero_27 := n0 V jV
  have w1Impl : (w₁ : ℝ) ≤ c := Nat.cast_le.2 c1
  obtain ⟨u1, primrecGtUnpair, wittVector⟩ := unitsEqMul_2 C1 w1Impl valueEqZero_27 (hL V jV)
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 2 * c ^ 2 * (V + 1) := ⟨_, rfl⟩
  rw [← hU] at u1 primrecGtUnpair wittVector
  have smImpl : subringInProof_5 k x S t U := ⟨t0, primrecGtUnpair, hS, fun a => (hq a).trans (add_le_add le_rfl u1)⟩
  have SubmoduleMatrixCondition_2 : (1 : ℝ) ≤ Z := Nat.one_le_cast.2 (by omega)
  have key : V ≤ Z ^ e₆ * (t + 1) := not_lt.1 fun h => by
    obtain ⟨ω, rfl⟩ : ∃ ω : ℝ, G * ω = V := ⟨V / G, mul_div_cancel₀ _ EvalEvalCondition.ne'⟩
    obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ := factorialBound (κ := κ) C1 (by exact_mod_cast dvdRflAlg) subgroupInProof_6 submoduleMatrix (Nat.one_le_cast.2 d1) t0 hZImpl hU
      ((mul_le_mul_of_nonneg_right (le_self_pow₀ SubmoduleMatrixCondition_2 (by omega)) (by linarith)).trans h.le)
    have hValuePos_44 : 0 ≤ U / Z := div_nonneg (by linarith) (by linarith)
    obtain ⟨k₁, existsNumberFieldFinrank, kkImpl, fx, morSubalgebraEndGt⟩ := canonicalHeights_11 k (U / Z) M.fd hValuePos_44
    obtain ⟨g, a1, -, a2⟩ := existsIdealSpan S t U smImpl totalDegreeIffEval
    have pMemIdeal := a2 k₁ fun z hz f => fx z hz fun s polynomialMvPolynomial => f s (iso s (ker s Z S t U singleMembership (by omega) smImpl (h.le.trans wittVector) polynomialMvPolynomial))
    have hb : ∀ a, subringMonomial (ht ∘ x) a ≤ ω → ht (g (x a)) ≤ κ * (G * ω) := fun a l =>
      ((a1 _).trans (add_le_add ((smImpl.2.2.2 a).trans (add_le_add l le_rfl)) (mul_le_mul_of_nonneg_right w1Impl (by linarith)))).trans b4Impl
    obtain ⟨F, f1, f2⟩ := (eq g k₁ _ (mul_nonneg κ.cast_nonneg valueEqZero_27) fun a ha l => ⟨pMemIdeal a ha, hb a (l.trans b3Impl)⟩).2
    obtain ⟨g', hg⟩ := canonicalHeights_8 g k₁ existsNumberFieldFinrank F ω (by omega) f1 f2 (asIdealEqP (IntermediateField.finrank_le_of_le_right kkImpl) hd hValuePos_44 morSubalgebraEndGt b1Impl)
      (fun b p hp => wd G le_rfl b p fun a ha => hp a ⟨pMemIdeal a ha.1, (mul_le_mul_of_nonneg_left ha.2 EvalEvalCondition.le).trans b2Impl⟩) hb
    exact pointSubmoduleLePow.not_ge (locFinrankCondition _ (eq g' ⊤ _ (div_nonneg valueEqZero_27 κ.cast_nonneg) fun a ha l => ⟨addBoundMinpolyIdentity _, hg a (pMemIdeal a ha) (l.trans b3Impl)⟩).1)
  obtain ⟨f1, f2⟩ := small (d := d) C1 (by exact_mod_cast z2Impl) (Nat.cast_le.2 (by omega)) (by omega) ofNatCond t0 key fun l =>
    (canonicalHeights_33 (Z ^ (e₆ + 1)) S t U smImpl (((add_le_add (Nat.cast_le.2 hd) hU.le).trans l).trans_eq (Nat.cast_pow _ _).symm) totalDegreeIffEval).trans_eq (by rw [Nat.cast_pow])
  have finCasesExacts : (Z : ℝ) ^ (e₆ + 1) ^ 2 * t ≤ (2 * d) ^ W * t := mul_le_mul_of_nonneg_right (by exact_mod_cast powMemAddSubmonoid) t0
  exact ⟨f1.trans finCasesExacts, fun n a => (jV n a).trans (f2.trans finCasesExacts)⟩
