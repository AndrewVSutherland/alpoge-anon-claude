import P.SiegelThetaBounds.ThetaNullValues.MemNonunitsIffOrValuationSubring
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open Matrix Complex
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.MumfordTateBounds (snocLast subalgebraInProof DerivationMvPolynomialCondition)

def submoduleZMod_10 (n X : ℕ) : ℕ := (n + 3) * X * X
def submoduleZMod_8 (n c X : ℕ) : ℕ := c * (submoduleZMod_10 n X * (n + 4 + (X ^ c + 1) * submoduleZMod_10 n X) ^ n) + 1
def submoduleZMod_11 (n c X : ℕ) : ℕ := (X + submoduleZMod_8 n c X) ^ c + X ^ c + X
def submoduleZMod (n c X W N : ℕ) : ℕ := (W + N + N * W + N * W * submoduleZMod_10 n X + 2) ^ c
def submoduleZMod_2 (n c c' X l W N : ℕ) : ℕ := N * ((n + 3) * (N * W)) + N * (submoduleZMod n c' X W N + 1) +
  (X * (submoduleZMod n c' X W N + X * ((n + 3) * (N * W))) + X + l) + X ^ c

theorem nLePow_7 (n c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg : ℕ) : ∃ c : ℕ, ∀ X, 2 ≤ X → ∀ l N, l ≤ submoduleZMod_11 n c2 X ^ dvdRflAlg → N ≤ (X + l) ^ ofNatCond →
    submoduleZMod_2 n c2 ofNatCond_2 X l ((X + l) ^ c3Impl) N ≤ X ^ c := by
  have hR : PbImpl (submoduleZMod_10 n) := ((PbImpl.const _).mul PbImpl.idImpl).mul PbImpl.idImpl
  have hK : PbImpl (submoduleZMod_8 n c2) := ((PbImpl.const _).mul (hR.mul (((PbImpl.const (n + 4)).add
    (((PbImpl.idImpl.pow c2).add (PbImpl.const 1)).mul hR)).pow n))).add (PbImpl.const 1)
  have hY : PbImpl (submoduleZMod_11 n c2) := (((PbImpl.idImpl.add hK).pow c2).add (PbImpl.idImpl.pow c2)).add PbImpl.idImpl
  have hl : PbImpl fun X => submoduleZMod_11 n c2 X ^ dvdRflAlg := hY.pow dvdRflAlg
  have hW := (PbImpl.idImpl.add hl).pow c3Impl
  have hN := (PbImpl.idImpl.add hl).pow ofNatCond
  have hE := ((((hW.add hN).add (hN.mul hW)).add ((hN.mul hW).mul hR)).add (PbImpl.const 2)).pow ofNatCond_2
  have hD := (PbImpl.const (n + 3)).mul (hN.mul hW)
  obtain ⟨c, hc⟩ := (((hN.mul hD).add (hN.mul (hE.add (PbImpl.const 1)))).add
    (((PbImpl.idImpl.mul (hE.add (PbImpl.idImpl.mul hD))).add PbImpl.idImpl).add hl)).add (PbImpl.idImpl.pow c2)
  refine ⟨c, fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h3 : N ≤ (X + submoduleZMod_11 n c2 X ^ dvdRflAlg) ^ ofNatCond := h2.trans (by gcongr)
  have h4 : (X + l) ^ c3Impl ≤ (X + submoduleZMod_11 n c2 X ^ dvdRflAlg) ^ c3Impl := by gcongr
  generalize (X + l) ^ c3Impl = W at h4
  unfold submoduleZMod_2 submoduleZMod
  beta_reduce
  gcongr

theorem powStrictBound_5 {n c C R N W b : ℕ} (hN : 0 < N) (hW : 0 < W)
    (h : b * (c * (R * (n + 4 + (C + 1) * R) ^ n) + 1) ≤ c * N) :
    N * W * R * b * ((n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + 1) ^ n < N * (N * W) ^ (n + 1) := by
  have D0Impl : 0 < N * W := Nat.mul_pos hN hW
  have h1 : (n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + 1 ≤ N * W * (n + 4 + (C + 1) * R) := by
    have : N * W * (n + 4 + (C + 1) * R) = (n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + N * W := by ring
    omega
  have h2 : R * (n + 4 + (C + 1) * R) ^ n * b < N := by
    generalize R * (n + 4 + (C + 1) * R) ^ n = a at h ⊢
    by_contra hh
    have h3 := Nat.mul_le_mul_left c (not_lt.1 hh)
    have h4 : b * (c * a + 1) = c * (a * b) + b := by ring
    have : b = 0 := by omega
    subst this
    simp at hh
    omega
  calc _ ≤ N * W * R * b * (N * W * (n + 4 + (C + 1) * R)) ^ n := by gcongr
    _ = R * (n + 4 + (C + 1) * R) ^ n * b * (N * W) ^ (n + 1) := by rw [mul_pow (N * W), pow_succ (N * W)]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right h2 (pow_pos D0Impl _)

theorem sLeAdd {a X s b h : ℝ} (ha : 1 ≤ a) (hX : 1 ≤ X) (hb : 0 ≤ b) (e : a * X * s ≤ b + a * h) :
    s ≤ h / X + b := by
  have xNeZeroIsHomogeneousXNotMem : 0 < X := by linarith
  have h1 : 1 ≤ a * X := one_le_mul_of_one_le_of_one_le ha hX
  have h2 : a * X * (h / X + b) = a * h + a * X * b := by field_simp
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < a * X)
  rw [h2]
  nlinarith

theorem finrankPos {K L : Type} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L) [FiniteDimensional K E]
    (x : E) : (minpoly K (x : L)).natDegree ≤ Module.finrank K E := by
  rw [← IntermediateField.minpoly_eq]
  exact minpoly.natDegree_le x

theorem sMemEval (modInProof : IntegralClosureBounds.CharZeroIsAlgClosedCondition_10) (hST : IntegralClosureBounds.CharZeroIsAlgClosedCondition_4) (hBoundaryEqCanonicalHeights : CanonicalHeightsImpl) (hH : CharZeroIsAlgClosedCondition_23) (hD : BinaryPolynomialIsAlgClosedCondition) (modInProof_13 : SubringCharZeroCondition_8) (modInProof_5 : SubalgebraIsTranscendenceBasis) (modInProof_4 : FiniteDimensionalFinrankCondition_2)
    (modInProof_14 : NumberFieldIsAlgebraicCondition) (hP : MvPolynomialCardCondition_6) (g M m n : ℕ) (lv : subringInProof g M) : ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : CardZModCondition g M m) (c₀ : toLexInProof g M) (t : PrimrecPrimrecRelCondition g M) (τ τ' : Pt g) (k : snocLast) [NumberField k] (y : Fin m → k) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : subringInProof_12 T →+* ℂ) (N : ℕ) (𝔥 : Lie g) (N₀ : ℕ) (v : DerivationConstLinOrdCases g ℤ)
    (v' : ℕ → DerivationConstLinOrdCases g ℤ) (𝒬 : Finset ℕ), CardSubMembershipCondition I c₀ t τ τ' (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    LieValuationPrimesCondition_3 𝔥 τ → AddSubmonoidFormIsHomogeneousData 𝔥 N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → X < l →
        l ≠ p → subalgebraInProof_6 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (detNeAlgebraMap l c₀ τ) (detNeAlgebraMap l c₀ τ') O t) →
    MatrixDerivationCondition τ (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, hBoundaryEqCanonicalHeights⟩ := hBoundaryEqCanonicalHeights g M m n lv
  obtain ⟨c3Impl, hH⟩ := hH g M m n lv.1 (mPos_2 lv)
  obtain ⟨ofNatCond, hD⟩ := hD g M m n lv
  obtain ⟨ofNatCond_2, modInProof⟩ := modInProof n
  obtain ⟨dvdRflAlg, hP⟩ := hP
  obtain ⟨c, hc⟩ := nLePow_7 n c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg
  refine ⟨c, fun L _ _ _ I c₀ t τ τ' k _ y X Z T ξ ev N 𝔥 N₀ v v' 𝒬 hd hZImpl hz sumBound hpr hk hN₀ hQ => ?_⟩
  have logLeSubmodule := hd.two
  have hc2Impl : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X logLeSubmodule 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases hBoundaryEqCanonicalHeights L I c₀ t τ τ' _ X Z T ξ ev N 𝔥 N₀ v (submoduleZMod_8 n c2 X) hd (hc2Impl.trans hZImpl) sumBound hpr hN₀ with
    h | ⟨J, mulIdentity, hJImpl, hJdImpl, mulIdentity_1575, hMulIdentityEqSqrt, hl⟩
  · exact .inl (sizeInProof_2 h (by exact_mod_cast hc2Impl))
  right
  obtain ⟨l, lp, charpolyCarrier, naturalInProof_2, lamIdentity⟩ := hP (submoduleZMod_11 n c2 X) mulIdentity (logLeSubmodule.trans (Nat.le_add_left _ _)) mulIdentity_1575
    (hMulIdentityEqSqrt.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have hExpIdentityIdentity : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) charpolyCarrier
  obtain ⟨G, evalEqZero_5, O, hd', ok, hto, sep, pMemIdeal, hex, hB⟩ := hl l lp lamIdentity
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) charpolyCarrier)
  obtain ⟨B, hBc, sat, hB⟩ := hB (v' l)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ _ X Z T ξ evalEqZero_5 N l G hd'.mod logLeSubmodule odd ok
  obtain ⟨fd, hN⟩ := hD L I c₀ _ X Z T ξ evalEqZero_5 N l G hd'.mod logLeSubmodule lp.pos ok
  have hF := hc X logLeSubmodule l _ naturalInProof_2 hN
  have inlInr_2 : 0 < Module.finrank (submoduleMatrix_5 T) (G.K T ξ) := Module.finrank_pos
  have submoduleInProof_24 : 0 < (X + l) ^ c3Impl := pow_pos (by omega) _
  have RowSideCondition : X ^ c3Impl ≤ (X + l) ^ c3Impl := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, castAddEqEval, hψ, hAlgebraMapIdentity_18⟩ := modInProof L T hd'.mod.basis κ x ((X + l) ^ c3Impl) (X ^ c2) _ _ _ J O (G.K T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono RowSideCondition (pow_le_pow_right₀ one_le_two RowSideCondition)) hJImpl hJdImpl sep pMemIdeal sat
    (powStrictBound_5 inlInr_2 submoduleInProof_24 hBc)
  have hdegImpl : IntegralClosureBounds.asIdealEqP T (ψ : L) ≤ Module.finrank (submoduleMatrix_5 T) (G.K T ξ) := finrankPos _ ψ
  generalize Module.finrank (submoduleMatrix_5 T) (G.K T ξ) = N₁ at hF inlInr_2 hψ hAlgebraMapIdentity_18 hdegImpl
  generalize (X + l) ^ c3Impl = W at hF submoduleInProof_24 hψ hAlgebraMapIdentity_18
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
  have hz' : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  have main := modInProof_14 k (Fin m) y (y I.z) (val evalEqZero_5 ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * l) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le B1Impl (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, filterIdentity⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, p2, w, wp, wyImpl, wz, hM⟩ := hQ p hp
      refine ⟨pp, w, wp, wz, fun O' e => ?_⟩
      subst e
      have vp : O'.valuation (p : ℂ) < 1 := by simpa using (comapIffValuation_6 _ O' _).1 wp
      have hFilterIdentityIdentity : ¬ p ∣ N := fun h => filterIdentity (h.mul_right _)
      have nIdentity_3 := valuationEqOne_16 O' vp pp hFilterIdentityIdentity
      have hValuationIdentity_68 : O'.valuation (2 * N : ℂ) = 1 := by
        have := valuationEqOne_16 O' vp pp (n := 2 * N) fun h => ((Nat.Prime.dvd_mul pp).1 h).elim
          (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 h)) hFilterIdentityIdentity
        simpa using this
      have hM' := hM O' rfl l lp hExpIdentityIdentity (by rintro rfl; exact filterIdentity (Dvd.intro_left _ rfl))
      refine modInProof_5 m n L _ X Z T ξ evalEqZero_5 N I.z Q (G.K T ξ) O O' ψ _ hd'.mod hT
        (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) ψ.2 hψ.1 pMemIdeal nIdentity_3 wyImpl fun σ h1 h2 => ?_
      exact hAlgebraMapIdentity_18 _ (hB σ h1 (modInProof_13 g M m n lv L I c₀ t τ τ' _ X Z T ξ evalEqZero_5 N l G v (v' l) O' (natDegreeNeEval_2 O σ) hd' lp odd ok hto
        hz' hValuationIdentity_68 wyImpl hM' (overInProof_2 pMemIdeal σ) ((comapIffValuation_6 _ O _).2 h1) h2 fun ht => hex ht σ h1)))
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
  have s2 := infinitePlaceLeC (𝒬.filter fun p => p ∣ N * l) (Nat.mul_pos hd'.mod.pos lp.pos) fun p hp =>
    ⟨(hQ p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have s3Impl := logLeA (a := X + l) (Nat.mul_pos hd'.mod.pos lp.pos)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le Nat.lt_two_pow_self.le)
  have s4Impl : ((X * (E + X * D) : ℕ) : ℝ) + (X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * l]
  linarith

theorem hcomapRange : CanonicalHeightsPowerSeriesCondition := by
  intro h2 modInProof hST modInProof_2 hBoundaryEqCanonicalHeights hH hD modInProof_13 modInProof_5 modInProof_4 modInProof_14 hP g M m lv
  choose cn hcnImpl using fun n => sMemEval modInProof hST hBoundaryEqCanonicalHeights hH hD modInProof_13 modInProof_5 modInProof_4 modInProof_14 hP g M m n lv
  obtain ⟨c1, hR⟩ := modInProof_2 g M m
  obtain ⟨C, hcomapImpl, hC⟩ : ∃ C, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨c1 + ∑ n ∈ Finset.range m, cn n, Nat.le_add_right _ _,
    fun n hn => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨C', h2⟩ := h2 m C
  refine ⟨C' * (C + 1), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 hat his hz sumBound hpr BinaryPolynomialImpl hk hN hQ => ?_⟩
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
      obtain ⟨pp, -, w, wp, wyImpl, wz, -⟩ := hQ p hp
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := valuationEqOne_16 w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (IntegralClosureBounds.aevalMemAdjoin w wyImpl Q))) wz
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
  rcases hcnImpl n L I c₀ t τ τ' k y X (X ^ C) T ξ ev N' 𝔥 N v v' 𝒬
    ⟨logLeSubmodule, mod, hdivImpl, hat, hR _ L _ X _ T ξ ev N' I t mod logLeSubmodule (up _ hcomapImpl) (memNonunitsIffOrGt (algebraMap k ℂ) his argInProof_3)⟩
    (up _ (hC n nm)) hz sumBound hpr (hk.trans argInProof_3) (hN.trans (Nat.pow_le_pow_right two_pos argInProof_3)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, wyImpl, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, wyImpl, wz, fun O e l lp hl => hM O e l lp (lt_of_le_of_lt argInProof_3 hl)⟩) with h | h
  · exact .inl (sizeInProof_2 h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 argInProof_3)) top))
end SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
