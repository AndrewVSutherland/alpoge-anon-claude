import P.SiegelModularVarieties.PureShimuraAssembly.ExistsIntermediateFieldSubmodule

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex SiegelModularVarieties.IntegralClosureBounds SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open MvPolynomial (aeval eval monomial)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelModularVarieties.GaloisOrbitLemmas (SubringValuationCondition IsAlgebraicValuationCondition natDegreeNeEval_2)
open scoped IntermediateField
variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData) {ζ : ℂ}

theorem existsCharZeroIsAlgClosed_3 (r : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialCardCondition) (m : ℕ) : ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N (I : CardZModCondition C m), ModelInProof S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z →
    (∀ f : MvPolynomial (Fin m) ℤ, submoduleInProof_10 f X (2 ^ X) → aeval S f = 0 → aeval ξ f = 0) ∧ (Is I X S → Is I X ξ) := by
  obtain ⟨c, H⟩ := r m
  refine ⟨(C.r 3 + 1) * c, fun σ _ L _ _ _ S X Z T ξ ev N I h x2Impl hZImpl => ?_⟩
  obtain ⟨Y, y1Impl, y2, hRLeY⟩ : ∃ Y, C.r 3 + 1 ≤ Y ∧ X ≤ Y ∧ Y ^ c ≤ Z :=
    ⟨X ^ (C.r 3 + 1), (Nat.lt_pow_self x2Impl).le, Nat.le_self_pow (by omega) X, pow_mul X _ c ▸ hZImpl⟩
  replace H := H σ L S X Y Z T ξ ev N h (by omega) y2 hRLeY
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, submoduleInProof_10 f D B → submoduleInProof_10 f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H _ (((p.mono d le_rfl).intermediateFieldGt (p'.mono d' le_rfl)).mono le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := submoduleInProof_10.X (σ := Fin m)
  have cd : ∀ Q : Finset (Fin (C.r 3)), Q.card + 1 ≤ Y := fun Q => by have := Q.card_le_univ.trans_eq (Fintype.card_fin _); omega
  refine ⟨fun f p => H f (p.mono y2 (pow_le_pow_right₀ one_le_two y2)), fun ⟨⟨Q, q, A, a, a', e⟩, e1, e2⟩ =>
    ⟨⟨Q, q, A, a, a', fun j => ?_⟩, fun t => ⟨(e1 t).1.imp fun c e => ?_, fun c => ?_⟩, fun t Q q => ?_⟩⟩
  · have := cd Q
    simpa using K ((x (I.χ j)).mul (SiegelModularVarieties.GaloisOrbitLemmas.I.submoduleMemCard Q (I.u j))) ((x I.z).pow A) (by omega) (by omega) (by norm_num)
      (by simpa using e j)
  · simpa using K (x I.z) ((x (I.u false c)).intermediateFieldGt (x (I.u true c))) (by omega) (by omega) (by norm_num) (by simpa using e)
  · simpa using K ((x (I.u false c)).intermediateFieldGt (x (I.u true c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega) (by norm_num)
      (by simpa using (e1 t).2 c)
  · have := cd Q
    simpa using K (SiegelModularVarieties.GaloisOrbitLemmas.I.submoduleMemCard Q (I.u false)) ((x I.z).mul (x (I.μ Q))) (by omega) (by omega) (by norm_num)
      (by simpa using e2 t Q q)

theorem sMemEval (modInProof : CharZeroIsAlgClosedCondition_10) (hST : CharZeroIsAlgClosedCondition_4) (modInProof_5 : SiegelModularVarieties.GaloisOrbitLemmas.SubalgebraIsTranscendenceBasis) (modInProof_4 : SiegelModularVarieties.GaloisOrbitLemmas.FiniteDimensionalFinrankCondition_2) (modInProof_14 : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldIsAlgebraicCondition) (cjImpl : CharZeroIsAlgClosedCondition_17) (hH : SubgroupModelCondition) (hBoundaryEqCanonicalHeights : CanonicalHeightsImpl)
    (z : IsIntegralSubgroupCondition C ζ) (m₀ m c₁ n : ℕ) (evalMemMul : SubalgebraSubIffCondition C) (smImpl : CanonicalHeightsCondition_2 C ζ m₀) : ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : CardZModCondition C m) x (k : snocLast) [NumberField k] (y : Fin m → k) (P X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : subringInProof_12 T →+* ℂ)
    (N : ℕ) U (N₀ : ℕ) v (𝒬 : Finset ℕ) w, CardSubMembershipCondition I ζ x (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    LieValuationPrimesCondition_3 D U (x false) → D.AddSubmonoidFormIsHomogeneousData U N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X → P ≤ X →
    (∀ f : MvPolynomial (Fin m) ℤ, submoduleInProof_10 f X (2 ^ X) → aeval (fun i => (y i : ℂ)) f = 0 → aeval ξ f = 0) →
    PrimeValuationCondition I ζ m₀ c₁ P x y v 𝒬 w → MatrixDerivationCondition D (x false) (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, hBoundaryEqCanonicalHeights⟩ := hBoundaryEqCanonicalHeights D C ζ z m n evalMemMul
  obtain ⟨c3Impl, hH⟩ := hH D C ζ z m n evalMemMul
  obtain ⟨ofNatCond_2, modInProof⟩ := modInProof n
  obtain ⟨dvdRflAlg, smImpl⟩ := smImpl
  obtain ⟨dvdRflMk, h7⟩ := (((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.idImpl.add (SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.idImpl.pow dvdRflAlg)).pow c₁).add (SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.idImpl.pow dvdRflAlg)).add
    ((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.const m).add ((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.const 2).mul ((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.const m₀).mul (SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.idImpl.pow dvdRflAlg))))
  obtain ⟨c, hc⟩ := nLePow_7 n c2 (c3Impl + 1) 3 ofNatCond_2 dvdRflMk
  refine ⟨c, fun L _ _ _ I x k _ y P X Z T ξ ev N U N₀ v 𝒬 w hd hZImpl hz sumBound hpr hk hN₀ argInProof_3 rel hQ => ?_⟩
  have logLeSubmodule := hd.two
  have hc2Impl : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X logLeSubmodule 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases hBoundaryEqCanonicalHeights L I x _ X Z T ξ ev N U N₀ v (submoduleZMod_8 n c2 X) hd (hc2Impl.trans hZImpl) sumBound hpr hN₀ with h | ⟨J, mulIdentity, hJImpl, hJdImpl, mulIdentity_1575, hMulIdentityEqSqrt, hl⟩
  · exact .inl (natDegreeScaleRoots h (by exact_mod_cast hc2Impl))
  right
  have hSubmoduleZModEqLeAddLeft : X ≤ submoduleZMod_11 n c2 X := Nat.le_add_left _ _
  obtain ⟨l, lp, charpolyCarrier, naturalInProof_2, lamIdentity, ⟨Λ⟩⟩ := smImpl (submoduleZMod_11 n c2 X) mulIdentity (logLeSubmodule.trans hSubmoduleZModEqLeAddLeft) mulIdentity_1575
    (hMulIdentityEqSqrt.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  replace h7 := h7 _ (logLeSubmodule.trans hSubmoduleZModEqLeAddLeft)
  replace hc := fun N => hc X logLeSubmodule _ N le_rfl
  beta_reduce at h7
  generalize submoduleZMod_11 n c2 X ^ dvdRflAlg = Y at naturalInProof_2 Λ h7
  generalize submoduleZMod_11 n c2 X ^ dvdRflMk = b at h7 hc
  obtain ⟨G, evalEqZero_5, O, hd', ok, hto, sep, pMemIdeal, hex, hB⟩ := hl m₀ l Y Λ lp lamIdentity (by omega)
  obtain ⟨M, v', M0, hM1, hM⟩ := hQ.2 l Y Λ lp (by omega) (by omega)
  replace hM1 : M ≤ 2 ^ b := hM1.trans (Nat.pow_le_pow_right two_pos
    ((Nat.pow_le_pow_left (show P + Y ≤ submoduleZMod_11 n c2 X + Y by omega) c₁).trans (by omega)))
  obtain ⟨B, hBc, sat, hB⟩ := hB v'
  obtain ⟨hx, fd, hN⟩ := hH L I T ξ _ X Z evalEqZero_5 N m₀ l Y Λ G hd'.mod logLeSubmodule ok
  have hF := hc _ (hN.trans ((Nat.mul_le_mul (Nat.le_add_right X b) (Nat.pow_le_pow_left (show Y ≤ X + b by omega) 2)).trans_eq
    (pow_succ' _ 2).symm))
  have inlInr_2 : 0 < Module.finrank (submoduleMatrix_5 T) (G.K T ξ) := Module.finrank_pos
  have submoduleInProof_24 : 0 < (X + b) ^ (c3Impl + 1) := pow_pos (by omega) _
  have uniformPointsIffValuationSubring : X + b ≤ (X + b) ^ (c3Impl + 1) := Nat.le_self_pow (by omega) _
  have IsOpenConvexCondition : (X + Y) ^ c3Impl ≤ (X + b) ^ (c3Impl + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have un : ∀ (E : IntermediateField (submoduleMatrix_5 T) L) (j : ℕ) a, (N : L) ^ j * a ∈ E ↔ a ∈ E := fun E j a => ⟨fun h => by
    have := mul_mem (inv_mem (pow_mem (natCast_mem E N) j)) h
    rwa [inv_mul_cancel_left₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hd'.mod.pos.ne'))] at this, mul_mem (pow_mem (natCast_mem E N) j)⟩
  have constantCoeffEqAdd := IntermediateField.subset_adjoin (submoduleMatrix_5 T) (E := L)
  obtain ⟨ψ, castAddEqEval, hψ, hAlgebraMapIdentity_18⟩ := modInProof L T hd'.mod.basis (Fin m ⊕ Bool × Λ.A)
    (Sum.elim (fun i => N ^ 1 * ξ i) fun p => N ^ Y * G.U p.1 p.2) ((X + b) ^ (c3Impl + 1)) (X ^ c2) _ _ _ J O (G.K T ξ) B
    (le_antisymm (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ((⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
        exacts [(un _ 1 _).1 (constantCoeffEqAdd _ ⟨.inl i, rfl⟩), (un _ Y _).1 (constantCoeffEqAdd _ ⟨.inr (false, a), rfl⟩), (un _ Y _).1 (constantCoeffEqAdd _ ⟨.inr (true, a), rfl⟩)]))
      (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨i | ⟨_ | _, a⟩, rfl⟩
        exacts [(un _ 1 _).2 (constantCoeffEqAdd _ (.inl (.inl ⟨i, rfl⟩))), (un _ Y _).2 (constantCoeffEqAdd _ (.inl (.inr ⟨a, rfl⟩))), (un _ Y _).2 (constantCoeffEqAdd _ (.inr ⟨a, rfl⟩))])))
    rfl (le_trans (by
      have := Nat.mul_le_mul_left m₀ Λ.card.1
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega) Nat.lt_two_pow_self.le)
    (by
      rintro (i | p)
      · rw [Sum.elim_inl, pow_one]
        exact (hd'.mod.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
      · exact (hx p.1 p.2).mono IsOpenConvexCondition (pow_le_pow_right₀ one_le_two IsOpenConvexCondition)) hJImpl hJdImpl sep pMemIdeal sat (powStrictBound_5 inlInr_2 submoduleInProof_24 hBc)
  clear hc uniformPointsIffValuationSubring IsOpenConvexCondition
  have hdegImpl : asIdealEqP T (ψ : L) ≤ Module.finrank (submoduleMatrix_5 T) (G.K T ξ) := finrankPos _ ψ
  generalize Module.finrank (submoduleMatrix_5 T) (G.K T ξ) = N₁ at hF inlInr_2 hψ hAlgebraMapIdentity_18 hdegImpl
  generalize (X + b) ^ (c3Impl + 1) = W at hF submoduleInProof_24 hψ hAlgebraMapIdentity_18
  have eD : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have mulBoundInProof_3 : N₁ * W * submoduleZMod_10 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold submoduleZMod_10; ring
  rw [eD] at hψ
  change HsImpl T (ψ : L) _ (2 ^ submoduleZMod n ofNatCond_2 X W N₁) at hψ
  rw [mulBoundInProof_3] at hAlgebraMapIdentity_18
  unfold submoduleZMod_2 at hF
  have D0Impl : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ hAlgebraMapIdentity_18 D0Impl
  generalize submoduleZMod n ofNatCond_2 X W N₁ = E at hF hψ
  have x0 : val evalEqZero_5 (ψ : L) ≠ 0 := fun e => castAddEqEval (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ evalEqZero_5 ψ D E N₁ Z hd'.mod.indep hψ hdegImpl (by omega) (by omega) e))
  have B1Impl : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := modInProof_4 m _ L _ X Z T ξ evalEqZero_5 N ψ D _ hd'.mod B1Impl hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have main := modInProof_14 k (Fin m) y (y I.z) (val evalEqZero_5 ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * M) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le B1Impl (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, filterIdentity⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, wp, wyImpl, wz⟩ := hQ.1 p hp
      refine ⟨pp, w p, wp, wz, fun O' e => ?_⟩
      rw [← e] at wp wyImpl
      have nIdentity_3 := valuationEqOne_16 O' (by simpa using (comapIffValuation_6 _ O' _).1 wp) pp fun h : p ∣ N => filterIdentity (h.mul_right _)
      obtain ⟨F, _, le, hE⟩ := existsIntermediateFieldSubmodule cjImpl hd'.mod ok hto nIdentity_3 (fun f a => rel f (a.mono argInProof_3 (pow_le_pow_right₀ one_le_two argInProof_3))) _
        (hM p hp (fun h => filterIdentity (h.mul_left _)) O' e)
      refine modInProof_5 m n L _ X Z T ξ evalEqZero_5 N I.z Q F O O' ψ _ hd'.mod hT (le (constantCoeffEqAdd _ (.inl (.inl ⟨_, rfl⟩)))) (le ψ.2) hψ.1 pMemIdeal nIdentity_3 wyImpl
        fun σ h1 h2 => hAlgebraMapIdentity_18 _ (hB σ h1 (hE _ (fun i => ?_) h2 fun ht => hex ht σ h1))
      simpa [mvPolynomialInProof_8] using (overInProof_2 pMemIdeal σ (MvPolynomial.X i)).1)
  have l2Impl : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have differentiableOnEqExp : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) l2Impl
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left differentiableOnEqExp (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := sLeAdd (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) D0Impl)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := infinitePlaceLeC (𝒬.filter fun p => p ∣ N * M) (Nat.mul_pos hd'.mod.pos M0) fun p hp =>
    ⟨(hQ.1 p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have s3Impl := logLeA (a := X + b) (Nat.mul_pos hd'.mod.pos M0)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le hM1)
  have s4Impl : ((X * (E + X * D) : ℕ) : ℝ) + (X + b : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + b) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * M]
  linarith

theorem hcomapRange : CanonicalHeightsPowerSeriesCondition := by
  intro h2 modInProof hST modInProof_2 modInProof_5 modInProof_4 modInProof_14 cjImpl hH hBoundaryEqCanonicalHeights D K ζ z m₀ m c₁ evalMemMul smImpl
  choose cn hcnImpl using fun n => sMemEval K modInProof hST modInProof_5 modInProof_4 modInProof_14 cjImpl hH hBoundaryEqCanonicalHeights z m₀ m c₁ n evalMemMul smImpl
  obtain ⟨c1, hR⟩ := existsCharZeroIsAlgClosed_3 K modInProof_2 m
  obtain ⟨C, hcomapImpl, hC⟩ : ∃ C, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨c1 + ∑ n ∈ Finset.range m, cn n, Nat.le_add_right _ _,
    fun n hn => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨C', h2⟩ := h2 m C
  refine ⟨C' * (C + 1), fun I x k _ y U N P v 𝒬 w hat his hz sumBound hpr BinaryPolynomialImpl hk hN hQ => ?_⟩
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) BinaryPolynomialImpl with ⟨G, Q, EvalEvalCondition, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, argInProof_3, hMulEqZero_9, mod, hdivImpl⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have submonoidInProof : 0 < G.natAbs := Int.natAbs_pos.2 EvalEvalCondition
    have s1 := infinitePlaceLeC 𝒬 submonoidInProof fun p hp => by
      obtain ⟨pp, wp, wyImpl, wz⟩ := hQ.1 p hp
      generalize w p = w at wp wyImpl wz
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := valuationEqOne_16 w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (aevalMemAdjoin w wyImpl Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := logLeA (a := P ^ C') submonoidInProof (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have s3Impl : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have logLeSubmodule : 2 ≤ X := BinaryPolynomialImpl.trans argInProof_3
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left hMulEqZero_9 _)
    exact_mod_cast this
  obtain ⟨r1, r2⟩ := hR _ L _ X _ T ξ ev N' I mod logLeSubmodule (up _ hcomapImpl)
  rcases hcnImpl n L I x k y P X (X ^ C) T ξ ev N' U N v 𝒬 w ⟨logLeSubmodule, mod, hdivImpl, hat, r2 (impGt (algebraMap k ℂ) his argInProof_3)⟩
    (up _ (hC n nm)) hz sumBound hpr (hk.trans argInProof_3) (hN.trans (Nat.pow_le_pow_right two_pos argInProof_3)) argInProof_3 r1 hQ with h | h
  · exact .inl (natDegreeScaleRoots h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 argInProof_3)) top))

end PureShimura.H.U
