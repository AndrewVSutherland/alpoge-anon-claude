import P.SiegelThetaBounds.ThetaNullValues.SubmoduleZMod
import P.SiegelThetaBounds.ThetaMapImages.NatCastMemPowMem
import P.SiegelThetaBounds.ThetaNullValues.OddIsLeft

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.K
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition MvPolynomial
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas.I (submoduleMemCard)
variable {g r M m : ℕ}

theorem postCarrier {𝔲 : Sub r} {Y Y' : ℝ} {B B' : ℕ} {T T' : Pt (g + r)} {t : ExpCondition_3 g r M} (h : PostCarrier 𝔲 Y B T T' t)
    (hY : Y ≤ Y') (hB : B ≤ B') : PostCarrier 𝔲 Y' B' T T' t := by
  rcases t with a | a
  · obtain ⟨⟨q, N, h1, h2⟩, 𝔫, a1, a2, ⟨γ, b1Impl, b2Impl⟩, a3⟩ := h
    exact ⟨⟨q, N, h1.trans hY, h2⟩, 𝔫, a1, a2, ⟨γ, b1Impl, b2Impl.trans (Submodule.span_mono fun A ⟨c1, B₀, c2, c3Impl⟩ =>
      ⟨c1, B₀, fun i j => (c2 i j).trans (by exact_mod_cast hB), c3Impl⟩)⟩, a3⟩
  · obtain ⟨γ, N, h1, h2, h3⟩ := h
    exact ⟨γ, N, h1, h2.trans hY, h3⟩

theorem memNonunitsIffOrGt {E F : Type} [CommRing E] [CommRing F] (φ : E →+* F) {I : submoduleSubmoduleZMod g r M m} {C C' X X' : ℕ}
    {ξ : Fin m → E} {t : ExpCondition_3 g r M} (h : Is I C X ξ t) (hC : C' ≤ C) (hX : X ≤ X') :
    Is I C' X' (fun i => φ (ξ i)) t := by
  rcases t with ⟨T, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using congrArg φ h2
    · simpa using congrArg φ h3
    · simpa using congrArg φ h4
    · simpa using congrArg φ (h5 c)
  · obtain ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl, N₀, h0⟩ := h
    refine ⟨h1, h2, fun c => (h3 c).trans hX, congrArg φ h4, fun c => congrArg φ (h5 c), fun c hc => ?_,
      fun c hc => ⟨?_, ?_⟩, h8Impl, h9Impl, N₀, fun c hc =>
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hC) (abs_nonneg _)).trans (h0 c hc)⟩
    · simpa using congrArg φ (h6Impl c hc)
    · simpa using congrArg φ (h7 c hc).1
    · simpa using congrArg φ (h7 c hc).2

theorem existsCharZeroIsAlgClosed_3 (h : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialCardCondition) (g r M m : ℕ) : ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L] (S : Fin m → ℂ) (C X Z : ℕ) (T : σ → L) ξ ev N (I : submoduleSubmoduleZMod g r M m) t, ModelInProof S X Z T ξ ev N → 2 ≤ X →
    X ^ c ≤ Z → Is I C X S t → Is I C X ξ t := by
  obtain ⟨c, H⟩ := h m
  obtain ⟨c', hc⟩ := ((PbImpl.idImpl.add (PbImpl.const (Fintype.card (elimAddCases g r M) + 1))).pow c)
  refine ⟨c', fun σ _ L _ _ _ S C X Z T ξ ev N I t h x2Impl hZImpl => ?_⟩
  obtain ⟨Y, y1Impl, hRLeY⟩ : ∃ Y, Y = X + (Fintype.card (elimAddCases g r M) + 1) ∧ Y ^ c ≤ Z := ⟨_, rfl, (hc X x2Impl).trans hZImpl⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, submoduleInProof_10 f D B → submoduleInProof_10 f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) hRLeY _ (((p.mono d le_rfl).intermediateFieldGt (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := submoduleInProof_10.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := Finset.card_le_univ T
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (submoduleMemCard T I.u)) submoduleInProof_10.ackMembership (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (submoduleMemCard T I.u')) submoduleInProof_10.ackMembership (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).intermediateFieldGt (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).intermediateFieldGt (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨q1Impl, q2Impl, q3Impl, h1, h2, h3, h4, q⟩
    refine ⟨q1Impl, q2Impl, q3Impl, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u (none, c₁))) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (submoduleInProof_10.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := q3Impl c
      have := q3Impl (none, c₁)
      simpa using K ((x (I.u c)).pow (a (none, c₁))) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) submoduleInProof_10.ackMembership (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)

theorem prodLeProdPowLePowLeftLe {k : snocLast} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {s t : ℝ} (h : submoduleInProof_3 k P s)
    (h1 : ∀ O, Q O → P O) (h2 : s ≤ t) : submoduleInProof_3 k Q t := fun S hS =>
  (h S fun v hvImpl => (hS v hvImpl).imp fun O a => ⟨h1 O a.1, a.2⟩).trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))

theorem submoduleInProof_114 (hW : kroneckerMapTraceEnd) {k : snocLast} [NumberField k] {P P' Q : ValuationSubring ℂ → Prop} {s s' : ℝ} (h : submoduleInProof_3 k P s)
    (h' : submoduleInProof_3 k P' s') (h1 : ∀ O, Q O → ¬ P O → P' O) : submoduleInProof_3 k Q (s + s') := by
  simpa using (hW k).1 Bool Finset.univ (fun b => cond b P P') (fun b => cond b s s') Q
    (fun b _ => by cases b; exacts [h', h]) fun O _ q => by
      by_cases p : P O
      exacts [⟨true, Finset.mem_univ _, p⟩, ⟨false, Finset.mem_univ _, h1 O q p⟩]

theorem valueNonneg_2 {k : snocLast} [NumberField k] {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun i _ => by rw [Height.logHeight₁_eq_logHeight]; exact Height.logHeight_nonneg _)
    (Nat.cast_nonneg _)

def dotProductInProof (n c X : ℕ) : ℕ := X ^ c * (submoduleZMod_10 n X * (n + 4 + (X ^ c + 1) * submoduleZMod_10 n X) ^ n) + 1
def mvPolynomialInl_2 (n c X : ℕ) : ℕ := (X + dotProductInProof n c X) ^ c + X ^ c + X
def equivFinInProof (n c c' X l W N : ℕ) : ℕ := N * ((n + 3) * (N * W)) + N * (submoduleZMod n c' X W N + 1) +
  (submoduleZMod n c' X W N + X * ((n + 3) * (N * W)) + 2 * X + l) + X ^ c

theorem nLeEquivFin (n c2 c3Impl ofNatCond_2 dvdRflAlg : ℕ) : ∃ c : ℕ, ∀ X, 2 ≤ X → ∀ l N, l ≤ mvPolynomialInl_2 n c2 X ^ dvdRflAlg → N ≤ (X + l) ^ c3Impl →
    equivFinInProof n c2 ofNatCond_2 X l ((X + l) ^ c3Impl) N ≤ X ^ c := by
  have hR : PbImpl (submoduleZMod_10 n) := ((PbImpl.const _).mul PbImpl.idImpl).mul PbImpl.idImpl
  have hK : PbImpl (dotProductInProof n c2) := ((PbImpl.idImpl.pow c2).mul (hR.mul (((PbImpl.const (n + 4)).add
    (((PbImpl.idImpl.pow c2).add (PbImpl.const 1)).mul hR)).pow n))).add (PbImpl.const 1)
  have hY : PbImpl (mvPolynomialInl_2 n c2) := (((PbImpl.idImpl.add hK).pow c2).add (PbImpl.idImpl.pow c2)).add PbImpl.idImpl
  have hl : PbImpl fun X => mvPolynomialInl_2 n c2 X ^ dvdRflAlg := hY.pow dvdRflAlg
  have hW := (PbImpl.idImpl.add hl).pow c3Impl
  have hE := ((((hW.add hW).add (hW.mul hW)).add ((hW.mul hW).mul hR)).add (PbImpl.const 2)).pow ofNatCond_2
  have hD := (PbImpl.const (n + 3)).mul (hW.mul hW)
  obtain ⟨c, hc⟩ := (((hW.mul hD).add (hW.mul (hE.add (PbImpl.const 1)))).add
    (((hE.add (PbImpl.idImpl.mul hD)).add ((PbImpl.const 2).mul PbImpl.idImpl)).add hl)).add (PbImpl.idImpl.pow c2)
  refine ⟨c, fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h4 : (X + l) ^ c3Impl ≤ (X + mvPolynomialInl_2 n c2 X ^ dvdRflAlg) ^ c3Impl := by gcongr
  have h3 := h2.trans h4
  generalize (X + l) ^ c3Impl = W at h4
  unfold equivFinInProof submoduleZMod
  beta_reduce
  gcongr

theorem sMemEval (modInProof : IntegralClosureBounds.CharZeroIsAlgClosedCondition_10) (hST : IntegralClosureBounds.CharZeroIsAlgClosedCondition_4) (hBoundaryEqCanonicalHeights : CharZeroIsAlgClosedCondition_61) (hH : CharZeroIsAlgClosedCondition_28) (modInProof_13 : CharZeroIsAlgClosedCondition_36) (modInProof_5 : SiegelModularVarieties.GaloisOrbitLemmas.SubalgebraIsTranscendenceBasis) (modInProof_4 : SiegelModularVarieties.GaloisOrbitLemmas.FiniteDimensionalFinrankCondition_2)
    (modInProof_15 : NumberFieldIsAlgebraicCondition_2) (hW : kroneckerMapTraceEnd) (hP : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialCardCondition_6) (g r M m n : ℕ) (lv : Lw g M) (M0 : 0 < M) : ∃ C c : ℕ, ∀ X : ℕ, ∃ B : ℕ,
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : submoduleSubmoduleZMod g r M m) (c₀ : toLexInProof g M) (t : ExpCondition_3 g r M)
    (T₁ T₂ : Pt (g + r)) (𝔲 : Sub r) (k : snocLast) [NumberField k] (y : Fin m → k) (Z : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (ev : subringInProof_12 T →+* ℂ) (N : ℕ), Dt I C t (fun i => y i) X Z T ξ ev N → RelativeInequalityAt I c₀ T₁ T₂ (fun i => y i) →
    X ^ c ≤ Z → M ≤ X → IsSymmSubCondition 𝔲 → Module.finrank ℚ (closedBallMembership 𝔲 T₁) = Module.finrank ℚ (closedBallMembership 𝔲 T₂) → PostCarrier 𝔲 (X ^ c) B T₁ T₂ t ∨
    submoduleInProof_3 k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → X < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → subalgebraInProof_6 (l ^ n) (submoduleInProof_44 (l ^ n) 𝔲 T₁ T₂ t) (y I.ζ : ℂ) (y I.z : ℂ) (mulNotMemNonunits (l ^ n) c₀ T₁)
          (mulNotMemNonunits (l ^ n) c₀ T₂) O' t) (ht y / X + X ^ c) := by
  classical
  obtain ⟨C, c2, hBoundaryEqCanonicalHeights⟩ := hBoundaryEqCanonicalHeights g r M m n lv
  obtain ⟨c3Impl, hH⟩ := hH g r M m n lv
  obtain ⟨ofNatCond_2, modInProof⟩ := modInProof n
  obtain ⟨dvdRflAlg, hP⟩ := hP
  obtain ⟨c, hc⟩ := nLeEquivFin n c2 c3Impl ofNatCond_2 dvdRflAlg
  refine ⟨C, c, fun X => ?_⟩
  obtain ⟨B₀, hBoundaryEqCanonicalHeights⟩ := hBoundaryEqCanonicalHeights X
  refine ⟨B₀, fun L _ _ _ I c₀ t T₁ T₂ 𝔲 k _ y Z T ξ ev N hd hat hZImpl MX subIsSymm rk => ?_⟩
  have logLeSubmodule := hd.two
  have hc2Impl : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X logLeSubmodule 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases hBoundaryEqCanonicalHeights L I c₀ t T₁ T₂ _ Z T ξ ev N 𝔲 (dotProductInProof n c2 X) hd hat (hc2Impl.trans hZImpl) subIsSymm rk with h | ⟨J, mulIdentity, hJImpl, hJdImpl, mulIdentity_1575, hMulIdentityEqSqrt, hl⟩
  · exact .inl (postCarrier h (by exact_mod_cast hc2Impl) le_rfl)
  right
  obtain ⟨l, lp, charpolyCarrier, naturalInProof_2, lamIdentity⟩ := hP (mvPolynomialInl_2 n c2 X) mulIdentity (logLeSubmodule.trans (Nat.le_add_left _ _)) mulIdentity_1575
    (hMulIdentityEqSqrt.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have hExpIdentityIdentity : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) charpolyCarrier
  obtain ⟨n₀, e, G, evalEqZero_5, O, B, n0, hd', ok, hto, hU, sep, pMemIdeal, hBc, sat, hB⟩ := hl l lp lamIdentity
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) charpolyCarrier)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, fd, hN, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ C t _ X Z T ξ evalEqZero_5 N G l hd' odd ok
  obtain ⟨-, -, hFiniteDimensionalIdentity_3, -, up, -⟩ := hH L I c₀ C t _ X Z T ξ evalEqZero_5 N G (l ^ n₀) hd' odd.pow ok
  replace up := up l (dvd_pow_self l n0.ne')
  have hF := hc X logLeSubmodule l _ naturalInProof_2 hN
  have inlInr_2 : 0 < Module.finrank (submoduleMatrix_5 T) (G.K l T ξ) := Module.finrank_pos
  have submoduleInProof_24 : 0 < (X + l) ^ c3Impl := pow_pos (by omega) _
  have RowSideCondition : X ^ c3Impl ≤ (X + l) ^ c3Impl := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, castAddEqEval, hψ, hAlgebraMapIdentity_18⟩ := modInProof L T hd'.mod.basis κ x ((X + l) ^ c3Impl) (X ^ c2) _ _ _ J O (G.K l T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono RowSideCondition (pow_le_pow_right₀ one_le_two RowSideCondition)) hJImpl hJdImpl sep pMemIdeal sat
    (powStrictBound_5 inlInr_2 submoduleInProof_24 hBc)
  have hdegImpl : IntegralClosureBounds.asIdealEqP T (ψ : L) ≤ Module.finrank (submoduleMatrix_5 T) (G.K l T ξ) := finrankPos _ ψ
  generalize Module.finrank (submoduleMatrix_5 T) (G.K l T ξ) = N₁ at hF inlInr_2 hψ hAlgebraMapIdentity_18 hdegImpl
  generalize (X + l) ^ c3Impl = W at hF submoduleInProof_24 hψ hAlgebraMapIdentity_18
  have eD : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have mulBoundInProof_3 : N₁ * W * submoduleZMod_10 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold submoduleZMod_10; ring
  rw [eD] at hψ
  change HsImpl T (ψ : L) _ (2 ^ submoduleZMod n ofNatCond_2 X W N₁) at hψ
  rw [mulBoundInProof_3] at hAlgebraMapIdentity_18
  unfold equivFinInProof at hF
  have D0Impl : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ hAlgebraMapIdentity_18 D0Impl
  generalize submoduleZMod n ofNatCond_2 X W N₁ = E at hF hψ
  have x0 : val evalEqZero_5 (ψ : L) ≠ 0 := fun e => castAddEqEval (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ evalEqZero_5 ψ D E N₁ Z hd'.mod.indep hψ hdegImpl (by omega) (by omega) e))
  have z0 : val evalEqZero_5 (T 0) ≠ 0 := fun e => MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin (n + 1))
    (hd'.mod.indep _ ((submoduleInProof_10.X 0).mono (by omega) (one_le_pow₀ one_le_two)) (by simpa using e))
  have B1Impl : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := modInProof_4 m _ L _ X Z T ξ evalEqZero_5 N ψ D _ hd'.mod B1Impl hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hMulEqMulPos : 0 < X * D := Nat.mul_pos (by omega) D0Impl
  have p0 : 0 < M * N * l := Nat.mul_pos (Nat.mul_pos M0 hd'.mod.pos) lp.pos
  refine prodLeProdPowLePowLeftLe (submoduleInProof_114 hW ((hW k).2.1 _ p0) (modInProof_15 k (Fin m) y (y I.z) (val evalEqZero_5 ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le B1Impl (one_le_pow₀ one_le_two)) (Nat.mul_pos hMulEqMulPos (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · rintro valuationSubringRatFunc_4 ⟨wyImpl, wz, hM⟩ hn
    refine ⟨wz, fun O' e => ?_⟩
    have u : ∀ a : ℕ, a ∣ M * N * l → O'.valuation (a : ℂ) = 1 := by
      rintro a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (M * N * l : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← comapIffValuation_6, e, comapIffValuation_6, map_natCast] at this
    have hComapIdentity_2 : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ wyImpl i)
    refine modInProof_5 m n L _ X Z T ξ evalEqZero_5 N I.z Q (G.K (l ^ n₀) T ξ) O O' ψ _ hd'.mod hT
      (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) (up ψ.2) hψ.1 pMemIdeal
      (u N ((Dvd.intro_left _ rfl).mul_right _)) hComapIdentity_2 fun σ h1 h2 => ?_
    exact hAlgebraMapIdentity_18 _ ((hB σ h1).2 (modInProof_13 g r M m n lv L I c₀ C t T₁ T₂ _ X Z T ξ evalEqZero_5 N (l ^ n₀) _ G _ O' (SiegelModularVarieties.GaloisOrbitLemmas.natDegreeNeEval_2 O σ) hd'
      hat odd.pow ok hto hU z0 (by exact_mod_cast u (M * N) (Dvd.intro _ rfl)) hComapIdentity_2
      (hM O' e l n₀ lp hExpIdentityIdentity n0 (u l (Dvd.intro_left _ rfl))) (overInProof_2 pMemIdeal σ) ((comapIffValuation_6 _ O _).2 h1) h2 (hB σ h1).1))
  have l2Impl : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have differentiableOnEqExp : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) l2Impl
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 hMulEqMulPos
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := sLeAdd (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    a1 a2 (Nat.cast_nonneg (E + X * D)) (by
      rw [Nat.cast_mul (X * D), mul_div_cancel₀ _ (by positivity)]; linarith)
  have s3Impl := logLeA (a := X + X + l) p0 (by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (MX.trans Nat.lt_two_pow_self.le) hd'.mod.le) Nat.lt_two_pow_self.le)
  have s4Impl : ((E + X * D : ℕ) : ℝ) + (X + X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : E + X * D + (X + X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith

theorem posHcomap (pos : ∀ g M, Lw g M → 0 < M) : OddCondition := by
  intro h2 modInProof hST modInProof_2 hBoundaryEqCanonicalHeights hH modInProof_13 modInProof_5 modInProof_4 modInProof_15 hW hP g r M m lv
  choose addSubgroupLam cn MvPolynomialCardCondition_2 hcnImpl using fun n => sMemEval modInProof hST hBoundaryEqCanonicalHeights hH modInProof_13 modInProof_5 modInProof_4 modInProof_15 hW hP g r M m n lv (pos g M lv)
  obtain ⟨c1, hR⟩ := existsCharZeroIsAlgClosed_3 modInProof_2 g r M m
  obtain ⟨C, hcomapImpl, hC⟩ : ∃ C, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨c1 + ∑ n ∈ Finset.range m, cn n, Nat.le_add_right _ _,
    fun n hn => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨C', h2⟩ := h2 m C
  obtain ⟨c, hc⟩ := (((PbImpl.idImpl.add (PbImpl.const M)).add (PbImpl.const (2 * (g + r)))).pow C').pow (C + 1)
  refine ⟨(Finset.range m).sup addSubgroupLam, c, fun P BinaryPolynomialImpl => ⟨(Finset.range m ×ˢ Finset.range ((P + M + 2 * (g + r)) ^ C' + 1)).sup
    fun p => MvPolynomialCardCondition_2 p.1 p.2, fun I c₀ t T₁ T₂ 𝔲 k _ y hat his hz subIsSymm rk => ?_⟩⟩
  replace hc : ((P + M + 2 * (g + r)) ^ C') ^ (C + 1) ≤ P ^ c := hc P BinaryPolynomialImpl
  have h0 := valueNonneg_2 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have z0 : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  rcases h2 ℂ (fun i => y i) I.z (P + M + 2 * (g + r)) z0 (by omega) with ⟨G, Q, EvalEvalCondition, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, argInProof_3, hMulEqZero_9, mod, hdivImpl⟩
  · have submonoidInProof : 0 < G.natAbs := Int.natAbs_pos.2 EvalEvalCondition
    refine .inr (prodLeProdPowLePowLeftLe ((hW k).2.1 _ submonoidInProof) (fun O ⟨wyImpl, wz, _⟩ => ?_) ?_)
    · have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (IntegralClosureBounds.aevalMemAdjoin O wyImpl Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simpa only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg] using a2
    · have s2 := logLeA (a := P ^ c) submonoidInProof (by
        rw [Int.abs_eq_natAbs] at hG
        exact le_trans (by exact_mod_cast hG) (Nat.pow_le_pow_right two_pos ((Nat.le_self_pow (by omega) _).trans hc)))
      have := div_nonneg h0 P0.le
      push_cast at s2 ⊢
      linarith
  have logLeSubmodule : 2 ≤ X := by omega
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ c := by
    exact_mod_cast ((Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans
      (Nat.pow_le_pow_left hMulEqZero_9 _)).trans hc
  rcases hcnImpl n X L I c₀ t T₁ T₂ 𝔲 k y (X ^ C) T ξ ev N' ⟨logLeSubmodule, mod, hdivImpl, hR _ L _ _ X _ T ξ ev N' I t mod logLeSubmodule (up _ hcomapImpl)
    (memNonunitsIffOrGt (algebraMap k ℂ) his (Finset.le_sup (f := addSubgroupLam) (Finset.mem_range.2 nm)) (by omega)), z0⟩ hat
    (up _ (hC n nm)) (by omega) subIsSymm rk with h | h
  · exact .inl (postCarrier h top (Finset.le_sup (f := fun p : ℕ × ℕ => MvPolynomialCardCondition_2 p.1 p.2) (b := (n, X))
      (Finset.mem_product.2 ⟨Finset.mem_range.2 nm, Finset.mem_range.2 (Nat.lt_succ_of_le hMulEqZero_9)⟩)))
  · exact .inr (prodLeProdPowLePowLeftLe h (fun O ⟨a, b, d⟩ => ⟨a, b, fun O' e l n lp hl => d O' e l n lp (lt_of_le_of_lt argInProof_3 hl)⟩)
      (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 (by omega))) top))

theorem mPos {g M : ℕ} (h : Lw g M) : 0 < M := by
  obtain ⟨c, 𝒯, G, -⟩ := h.2.1 g (.inl rfl)
  exact G.maxIdentity.1

theorem posHcomapMPos : OddCondition := posHcomap fun _ _ => mPos

end OptimalSubvarieties.ThetaGaloisOrbits.K
