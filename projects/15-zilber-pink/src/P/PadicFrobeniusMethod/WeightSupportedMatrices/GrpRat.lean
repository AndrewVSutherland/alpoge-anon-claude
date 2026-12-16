import P.PadicFrobeniusMethod.FrobeniusEigenvalues.InjInjectivePadicValNatData
import P.PadicFrobeniusMethod.WeightSupportedMatrices.ModularFormCard
import P.PadicFrobeniusMethod.WeightSupportedMatrices.GrpLoc
import P.PadicFrobeniusMethod.WeightSupportedMatrices.IsNilpotentExpEqSum

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.A
open Matrix Finset PureShimura.L
open Real (log log_pow log_le_self log_natCast_nonneg log_nonneg)
section
variable {n c c₀ q : ℕ} [Fact q.Prime] {L : LieLattice n} {h : MatrixMvPolynomialCondition n ℚ_[q]} {E : ℤ → FlipCondition n ℚ_[q]} {τ τ' κ κ' : FlipCondition n ℚ_[q]}
abbrev addSubgroupInProof_12 (q : ℕ) [Fact q.Prime] : Subring ℚ_[q] := (NormedField.valuation (K := ℚ_[q])).integer
theorem matrixEqZero_15 : (q : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
variable (H : CastCharZeroIntegerData L c h E)
include H
theorem subalgebraAddSubgroup_2 (i : ∀ i, subalgebraInProof (addSubgroupInProof_12 q) (E i)) {s : ℤ} (hs : |s| ≤ c₀) (t : ∀ i, τ * E i = (q : ℚ_[q]) ^ (s * i) • E i) :
    subalgebraInProof (addSubgroupInProof_12 q) (((q ^ (c₀ * c) : ℕ) : ℚ_[q]) • τ) := fun a b => by
  rw [← mul_one τ, ← H.sum, mul_sum, smul_sum, Matrix.sum_apply]
  refine sum_mem fun k m => ?_
  obtain ⟨l, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ((c₀ * c : ℕ) : ℤ) + s * k by
    have := mul_le_mul hs (abs_le.2 (mem_Icc.1 m)) (abs_nonneg _) (Int.natCast_nonneg _)
    rw [← abs_mul] at this
    rw [Nat.cast_mul]
    linarith [neg_abs_le (s * k)])
  rw [t, smul_smul, Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ matrixEqZero_15, e, zpow_natCast]
  exact mul_mem (pow_mem (natCast_mem _ q) l) (i k a b)
theorem rankIdentity_11 (c0 : 0 < c₀) (t : ∀ i, τ * E i = (q : ℚ_[q]) ^ ((c₀ : ℤ) * i) • E i) (u : IsUnit τ) (a : MvPolynomialIsHomogeneousCondition L κ) (e : κ' * κ = 1)
    (i : subalgebraInProof (addSubgroupInProof_12 q) κ) (i' : subalgebraInProof (addSubgroupInProof_12 q) κ') (z : τ * κ * E 0 = E 0) :
    (∀ m, 0 < m → ∀ a b, (τ * κ) ^ m *ᵥ a = a → (τ * κ) ^ m *ᵥ b = b → ad L _ a *ᵥ b = 0) ∧
      (τ * κ - 1).rank ≤ (minpoly ℚ_[q] (τ * κ)).natDegree - 1 := by
  have z' : κ * E 0 = E 0 := u.mul_left_cancel (by rw [← mul_assoc, z, t, mul_zero, zpow_zero, one_smul])
  obtain ⟨w, finsuppStrictBound, hw⟩ := H.mvPolynomialIdentity _ ((a h).trans (by rw [show κ *ᵥ h = h by
    simpa only [← mulVec_mulVec, H.self] using congrArg    (· *ᵥ h) z'])) e i i' z'
  have N : ∀ k : ℤ, ‖w k * (q : ℚ_[q]) ^ ((c₀ : ℤ) * k)‖ = ‖(q : ℚ_[q])‖ ^ ((c₀ : ℤ) * k) := fun k => by
    rw [norm_mul, norm_zpow, show ‖w k‖ = 1 from congrArg NNReal.toReal (hw k).1, one_mul]
  have J := zpow_right_injective₀ (norm_pos_iff.2 (matrixEqZero_15 (q := q))) Padic.norm_p_lt_one.ne
  have c1 : (c₀ : ℤ) ≠ 0 := by omega
  refine H.singleEqDiagonal (s := fun k => w k * (q : ℚ_[q]) ^ ((c₀ : ℤ) * k)) (fun k => by
    rw [mul_assoc, (hw k).2, mul_smul_comm, t, smul_smul]) (by simp [finsuppStrictBound]) (fun k l e => mul_left_cancel₀ c1
      (J ((N k).symm.trans ((congrArg norm e).trans (N l))))) fun k mvPolynomialInProof m m0 e => mul_ne_zero c1 mvPolynomialInProof (J ?_)
  have := congrArg norm e
  rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) m0.ne', N] at this
  exact this.trans (zpow_zero _).symm
end
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p N N' : ℕ} {a b g : FlipCondition D.n (expAevalIdentity p)} {𝔱 : CoeffConstantZeroCondition D.n} {π : FlipCondition D.n ℚ}
abbrev ev (q : primesSubringMonomial p) : FlipCondition D.n (expAevalIdentity p) →+* FlipCondition D.n ℚ_[q.1.1] := (Pi.evalRingHom _ q).mapMatrix
theorem fIdentity_2 (h : ∀ q, ev q a = ev q b) : a = b := Matrix.ext fun i j => funext fun q => congrFun₂ (h q) i j
theorem subalgebraAddSubgroup {q : primesSubringMonomial p} (h : PosLinMonLinData q 1 a) : subalgebraInProof (addSubgroupInProof_12 q.1.1) (ev q a) := h
theorem mulPosCastMul_2 (h : IsUnitMvPolynomialCondition N a) (h' : IsUnitMvPolynomialCondition N' b) : IsUnitMvPolynomialCondition (N * N') (a * b) := ⟨mul_pos h.1 h'.1, h.2.1.mul h'.2.1,
  iffMatrixMatrix.2 fun q => by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact (iffMatrixMatrix.1 h.2.2.1 q).valuationIdentity_13 (iffMatrixMatrix.1 h'.2.2.1 q), iffMatrixMatrix.2 fun q => by
    rw [Matrix.mul_inv_rev, mul_comm N, Nat.cast_mul, ← smul_mul_smul_comm]; exact (iffMatrixMatrix.1 h'.2.2.2 q).valuationIdentity_13 (iffMatrixMatrix.1 h.2.2.2 q)⟩
theorem isUnitNonsingInvIffNonsingInv (h : IsUnitMvPolynomialCondition N a) : IsUnitMvPolynomialCondition N a⁻¹ := ⟨h.1, isUnit_nonsing_inv_iff.2 h.2.1, h.2.2.2, by
  rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h.2.1)]; exact h.2.2.1⟩
theorem matrixInProof_666 {θ : FlipCondition D.n ℚ} (h : matrixInProof_3.DenEqvCondition D D N θ) : IsUnitMvPolynomialCondition N (matrixInProof_10 p θ) := by
  obtain ⟨h0, -, -, -, ⟨A, e⟩, B, e'⟩ := K.addIff_2.1 h
  exact ⟨h0, .of_mul_eq_one _ (K.matrixEqOne_13 h), iffMatrixMatrix.2 fun q => by rw [← matrixIdentity_83, ← e]; exact matrixInProof_126 A,
    iffMatrixMatrix.2 fun q => by rw [K.matrixIdentity_45 h, ← matrixIdentity_83, ← e']; exact matrixInProof_126 B⟩
theorem matrixIff_40 (j : diagonalFMembership 𝔱 π) (e : a * a⁻¹ = 1) : subalgebraExpSym a 𝔱 g ↔ g * (a⁻¹ * matrixInProof_10 p π * a) = a⁻¹ * matrixInProof_10 p π * a := by
  refine ⟨fun h => ?_, fun h x m => ?_⟩
  · have : a * g * (a⁻¹ * matrixInProof_10 p π) = matrixInProof_10 p π := Matrix.ext fun i k => by
      have := congrFun (h _ (j.1 (Pi.single k 1))) i
      rwa [mulVec_single_one, mulVec_mulVec, ← mul_assoc] at *
    conv_rhs => rw [← this, ← mul_assoc, ← mul_assoc a⁻¹, mul_eq_one_comm.1 e, one_mul, mul_assoc]
  · have := congrArg (a * · * a⁻¹) h
    simp only [← mul_assoc, e, one_mul] at this
    rw [mul_assoc _ a, mul_assoc _ a, e, mul_one, mul_one] at this
    rw [← j.2.1 x m, ← matrixIdentity_136, mulVec_mulVec, mulVec_mulVec, this]
theorem logBound_20 (s c₁ c₂ : ℕ) : ∃ K : ℕ, ∀ (Z a l : ℝ) (N p : ℕ), Le Z a 1 → Le Z l 2 → Le Z p 1 → Le Z N 1 →
    (a + (p + ((p ^ s + 1) * ((3 * N * p) ^ c₁ + 1) : ℕ) * l) + 2) ^ c₂ ≤ Z ^ K :=
  ⟨_, fun _ _ _ _ _ a l p N => (((a.add (p.add ((((p.valuationIdentity_7 s).sumLeMul (Le.c a.1 1)).dNotMemAdjoin ((((((Le.c a.1 3).dNotMemAdjoin N).dNotMemAdjoin p).valuationIdentity_7 c₁).sumLeMul
    (Le.c a.1 1)))).mul l))).add (Le.c a.1 2)).pow c₂).2.2⟩
variable [Fact p.Prime]
theorem onePosOfMulEqOne (h3 : 3 < p) (h : a ∈ existsSingle D p 3) : IsUnitMvPolynomialCondition 1 a := ⟨one_pos, .of_mul_eq_one _ (K.mulEqOne_4 h3 h.1),
  iffMatrixMatrix.2 fun q => by rw [Nat.cast_one, one_smul]; exact K.existsSingleNormNonneg h, by rw [Nat.cast_one, one_smul]; exact h.2.2⟩
theorem rankLeMinpoly (h3 : 3 < p) {G : Set (FlipCondition D.n (expAevalIdentity p))} (G2 : G ⊆ subgroupZMod D p) (auImpl : ∀ g ∈ subgroupZMod D p, Lie.IsUnitCondition D.L g) {c c₀ : ℕ} (c0 : 0 < c₀)
    (q : primesSubringMonomial p) (AddValuationCondition : ∀ h, MulFinTwoEtaFinTwoTheory.Zd D q.1.1 h → ∃ τ ∈ G, (∀ q', q' ≠ q → τ.map (· q') = 1) ∧ ∀ (x : MatrixMvPolynomialCondition D.n ℚ_[q.1.1]) (i : ℤ),
      ad D.L _ h *ᵥ x = (i : ℚ_[q.1.1]) • x → τ.map (· q) *ᵥ x = (q.1.1 : ℚ_[q.1.1]) ^ (c₀ * i : ℤ) • x)
    (k : a ∈ existsSingle D p 3) (j : diagonalFMembership 𝔱 π) (s : InjInjectivePadicValNatData D c π q.1.1) : ∃ τ ∈ G, (∀ q', q' ≠ q → ev q' τ = 1 ∧ ev q' τ⁻¹ = 1) ∧ subalgebraExpSym a 𝔱 τ ∧
      IsUnitMvPolynomialCondition (q.1.1 ^ (c₀ * c)) τ ∧ ∀ η, ∀ κ ∈ existsSingle D p 3, ev q η = ev q τ * ev q κ → subalgebraExpSym a 𝔱 η → FlipConditionCondition_3 D q η ∧
        ((η - 1).map (· q)).rank ≤ (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree - 1 := by
  classical
  obtain ⟨_, h, E, H, e0, hBoundedDegreeIdentity_2⟩ := s
  have r := K.mulEqOne_4 h3 k.1
  have hm := fun g (m : g ∈ subgroupZMod D p) => B.mapMatrixInProof (Pi.evalRingHom _ q) (auImpl g m).2
  have l : ∀ g ∈ subgroupZMod D p, ∀ q, ev q g⁻¹ * ev q g = 1 := fun g m q => by rw [← map_mul, K.mulEqOne_5 h3 m, map_one]
  have H' := H.conj (g := ev q a⁻¹) (hm _ (K.existsSingleMembership h3 k).1) (mul_eq_one_comm.1 (l a k.1 q))
  have SubDegCondition : ∀ i, subalgebraInProof (addSubgroupInProof_12 q.1.1) (ev q a⁻¹ * E i * ev q a) := fun i => ((subalgebraAddSubgroup (existsSingleNormNonneg k q).2).mul (hBoundedDegreeIdentity_2 i)).mul (subalgebraAddSubgroup (existsSingleNormNonneg k q).1)
  have e1 : ev q a⁻¹ * E 0 * ev q a = ev q (a⁻¹ * matrixInProof_10 p π * a) := by rw [map_mul, map_mul, e0]; rfl
  obtain ⟨τ, m, t1, t2⟩ := AddValuationCondition _ ⟨_, H'.cardIdentityEqZero⟩
  have t : ∀ i, ev q τ * (ev q a⁻¹ * E i * ev q a) = (q.1.1 : ℚ_[q.1.1]) ^ (c₀ * i : ℤ) • _ := fun i =>
    mulVec_injective (funext fun x => by
      rw [← mulVec_mulVec, smul_mulVec]; exact t2 _ i (by rw [mulVec_mulVec, H'.le, smul_mulVec]))
  have t3Impl : ∀ q', q' ≠ q → ev q' τ = 1 ∧ ev q' τ⁻¹ = 1 := fun q' z => ⟨t1 q' z, by
    rw [← l τ (G2 m) q', show ev q' τ = 1 from t1 q' z, mul_one]⟩
  have d : ∀ (g : FlipCondition D.n (expAevalIdentity p)) (N : ℕ), (∀ q', q' ≠ q → ev q' g = 1) → subalgebraInProof (addSubgroupInProof_12 q.1.1) ((N : ℚ_[q.1.1]) • ev q g) →
      SubfieldCoprimeCondition 1 ((N : expAevalIdentity p) • g) 0 := fun g N o i => iffMatrixMatrix.2 fun q' a b => by
    rcases eq_or_ne q' q with rfl | z
    · exact i a b
    · exact (norm_mul_le (N : ℚ_[q'.1.1]) (g a b q')).trans (mul_le_one₀ (normLeHouse q' N) (norm_nonneg _)
        ((congrArg norm (congrFun₂ ((o q' z).trans (map_one (ev q')).symm) a b)).trans_le (outEqF a b)))
  refine ⟨τ, m, t3Impl, (matrixIff_40 j r).2 (fIdentity_2 fun q' => ?_), ⟨pow_pos q.1.2.pos _, (auImpl τ (G2 m)).1,
    d _ _ t1 (subalgebraAddSubgroup_2 H' SubDegCondition (Nat.abs_cast c₀).le t), d _ _ (fun q' z => (t3Impl q' z).2) (subalgebraAddSubgroup_2 H' SubDegCondition (s := -c₀)
      ((abs_neg _).trans (Nat.abs_cast c₀)).le fun i => ?_)⟩, fun η κ k' e ta => ?_⟩
  · rw [map_mul]
    rcases eq_or_ne q' q with rfl | z
    · rw [← e1, t, mul_zero, zpow_zero, one_smul]
    · rw [(t3Impl q' z).1, one_mul]
  · rw [neg_mul, _root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ matrixEqZero_15), ← mul_smul_comm, ← t, ← mul_assoc, l τ (G2 m), one_mul]
  have := rankIdentity_11 H' c0 t ((auImpl τ (G2 m)).1.map (ev q)) (κ := ev q κ) (hm κ k'.1) (l κ k'.1 q) (subalgebraAddSubgroup (existsSingleNormNonneg k' q).1)
    (subalgebraAddSubgroup (existsSingleNormNonneg k' q).2) (by
    rw [← e, e1, ← map_mul, (matrixIff_40 j r).1 ta])
  rw [← e] at this
  refine ⟨fun m m0 a b u v => this.1 m m0 a b (map_pow (ev q) η m ▸ u) (map_pow (ev q) η m ▸ v), ?_⟩
  rw [show (η - 1).map (· q) = ev q η - 1 from (map_sub (ev q) η 1).trans (by rw [map_one])]
  exact this.2
omit [Fact p.Prime] in
theorem small (grp : AddSubgroupMatrixCondition) (withLpEqStar : SubsemiringDepCoprimeCondition) (logPos_2 : CardNcardCondition_2) (rat : MvPolynomialAnalyticOnNhdCondition) (wr : CharZeroCastCondition) (auImpl : SpecialPointFrobenius.DetMatrixCondition_2) (f1 : ThetaFunctions.hcoordEach) (hasDerivAtEqEta : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition)
    (valuationBound_5 : SiegelModularVarieties.GaloisOrbitLemmas.IntermediateFieldIsAlgClosed) (ch : NumberFieldDifferentiableOnCondition → E.EqvSymCondition) : CoprimeMatrixCondition_5 := fun valuationSubringValuation D C g selImpl => by
  obtain ⟨c₀, c0, grp⟩ := grp D C g selImpl
  obtain ⟨c1, -, withLpEqStar⟩ := withLpEqStar D C g selImpl
  obtain ⟨c2, -, logPos_2⟩ := logPos_2 D C g selImpl
  obtain ⟨c3Impl, -, rat⟩ := rat D C g selImpl
  obtain ⟨c, c', logBound_4⟩ := logBound_4 wr auImpl f1 hasDerivAtEqEta valuationBound_5 (ch valuationSubringValuation) D
  obtain ⟨K₀, hK⟩ := logBound_20 (g.s.N * g.s.N) c2 c'
  refine ⟨c₀ + c1 + c2 + c3Impl + K₀ + 3 + K₀ * (c₀ * c) * 4, by omega, fun p _ e he hc P b γ θ N a 𝔱 δ N₀ j bs cN hθ θy grpInProof_2
    ⟨isNonarchimedeanFactorial, ⟨x, mt⟩, tg⟩ i f inlInr_2 integrableGt totalDegreeIffEval => ?_⟩
  obtain ⟨submonoidInProof, G2, MvPolynomialIdealCondition, -, AddValuationCondition⟩ := grp p e he (by omega)
  obtain ⟨subringInProof_8, r1, r2⟩ := rat p e he (by omega) P b γ bs
  replace withLpEqStar := (withLpEqStar p e he (by omega)).2
  replace logPos_2 := logPos_2 p e he (by omega) 3 N γ (matrixInProof_10 p θ)
  subst he
  have h3 : 3 < p := by omega
  have existsNumberFieldFinrank := subringCover MvPolynomialIdealCondition
  have I := (submonoidInProof e.subfieldOneMem (.inl (.inr rfl))).2
  obtain ⟨π, pj, logBound_4⟩ := logBound_4 𝔱 x δ N₀ j mt i f inlInr_2 integrableGt totalDegreeIffEval
  have a0 := log_natCast_nonneg N₀
  have z1Impl : (p : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_left p hθ.1
  have z2Impl : (N : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_right N (by omega)
  have powMemAddSubmonoid : (K₀ : ℝ) + 3 ≤ p := by exact_mod_cast (by omega : K₀ + 3 ≤ p)
  have finCasesExacts := K₀.cast_nonneg (α := ℝ)
  generalize hZImpl : N * p + log N₀ = Z
  have DerivationMvPowerSeriesCondition : 2 ≤ Z := by linarith
  have hMap_4 := one_le_pow₀ (n := K₀) (show 1 ≤ Z by linarith)
  obtain ⟨s, sc, hs⟩ := lNeCard (fun q ⟨u, _⟩ => u.out.pos) (by omega) a0 hMap_4 logBound_4 (hK Z _ _ N p ⟨DerivationMvPowerSeriesCondition, a0, by linarith⟩
    ⟨DerivationMvPowerSeriesCondition, log_nonneg hMap_4, by
      rw [log_pow, pow_two]; exact mul_le_mul (by linarith) (log_le_self (by linarith)) (log_nonneg (by linarith)) (by linarith)⟩
    ⟨DerivationMvPowerSeriesCondition, by linarith, by linarith⟩ ⟨DerivationMvPowerSeriesCondition, N.cast_nonneg, by linarith⟩) _ le_rfl
  let ε := finProdFinEquiv.trans (equivFinOfCardEq sc).symm
  obtain ⟨Q, idealAddSubmonoid_3, hQ⟩ : ∃ Q : _ × _ → primesSubringMonomial p, Function.Injective Q ∧ ∀ t, InjInjectivePadicValNatData D c π (Q t).1.1 ∧ ((Q t).1.1 : ℝ) ≤ Z ^ K₀ :=
    ⟨fun t => ⟨⟨ε t, (hs _ (ε t).2).1.elim fun u _ => u.out⟩, (hs _ (ε t).2).2.1⟩,
      fun t t' u => ε.injective (Subtype.ext (congrArg (·.1.1) u)), fun t => ⟨(hs _ (ε t).2).1, (hs _ (ε t).2).2.2⟩⟩
  choose τ m t1 ta totalDegreeIffEval lc using fun t => rankLeMinpoly h3 G2 (fun g u => (withLpEqStar g u).1) c0 (Q t) (AddValuationCondition _) isNonarchimedeanFactorial pj (hQ t).1
  obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -, hCopy, -⟩ := id bs
  have hMatrixIdentity_17 : KillingFormToSubmoduleCondition P (P.existsDetNatAbs (matrixInProof_10 p θ)) := polynomialIdentityEqIdeal SubmoduleSubalgebraMonoConditionData.reflImpl (SubmoduleSubalgebraMonoConditionData.symm ⟨N, θ, cN, hθ, θy.symm, by
    change P.a * _ = _; rw [a1, one_mul, mul_one]⟩) (a1 ▸ K.oneMemExistsSingle) (intermediateFieldFrame.reflImpl ok.1)
  have cjImpl : ∀ t z, τ t * z = z * τ t → (τ t)⁻¹ * z * τ t = z := fun t z u => by
    rw [mul_assoc, ← u, ← mul_assoc, K.mulEqOne_5 h3 (G2 (m t)), one_mul]
  choose i₁ _ i₂ _ ne κ hExistsSingleMembership_2 hOneBound_26 hNormEqBy hMulEqLeMulOfOneLeLeft_3 hLtInProof using fun k => logPos_2 _ univ (fun _ => P) (fun i => τ (k, i)) ⟨three_pos, dvd_rfl, K.c3Impl h3⟩
    (by simp) (K.matrixMemSubgroupZMod hθ) fun i _ => have u := (tg _ (m (k, i))).1.2 (ta _)
      ⟨subringInProof_8, hMatrixIdentity_17, G2 (m _), by rw [cjImpl _ _ u.1]; exact onePosOfMulEqOne h3 hCopy, by rw [cjImpl _ _ u.2]; exact matrixInProof_666 hθ⟩
  choose jjImpl st using fun k => r2 _ (hOneBound_26 k) (powBoundCoprimeMatrix h3 (hLtInProof k))
  have w := fun k => (r1 _ _ (st k)).2 (hNormEqBy k)
  have finiteSet_10 : ∀ g ∈ ChevalleyGroups.G e.H ⊤ e.W.toSubring, e.I g := fun g h => ChevalleyGroups.aMembership_3 (e.starIdentity (by omega)) h
  obtain ⟨F, hF⟩ := e.idealInclusion e.s.N
  obtain ⟨k₁, k₂, mulIdentity_16, algebraMapIdentity_6⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k => F (jjImpl k)) (by simp)
  have hPowBoundIdentity := fun k => mulPosCastMul_2 (mulPosCastMul_2 (totalDegreeIffEval (k, i₁ k)) (onePosOfMulEqOne h3 (hExistsSingleMembership_2 k))) (isUnitNonsingInvIffNonsingInv (totalDegreeIffEval (k, i₂ k)))
  have subIffIdeal : ev (Q (k₂, i₂ k₂)) ((τ (k₂, i₁ k₂) * κ k₂ * (τ (k₂, i₂ k₂))⁻¹)⁻¹ * (τ (k₁, i₁ k₁) * κ k₁ * (τ (k₁, i₂ k₁))⁻¹)) =
      ev _ (τ (k₂, i₂ k₂)) * ev _ ((κ k₂)⁻¹ * κ k₁) := by
    have o := fun i => t1 (k₁, i) _ (idealAddSubmonoid_3.ne (a₁ := (k₂, i₂ k₂)) fun u => mulIdentity_16 (congrArg Prod.fst u).symm)
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (K.mulEqOne_4 h3 (G2 (m (k₂, i₂ k₂))))]
    simp only [map_mul, (o _).1, (o _).2, (t1 (k₂, i₁ k₂) _ (idealAddSubmonoid_3.ne (a₁ := (k₂, i₂ k₂)) fun u => ne k₂ (congrArg Prod.snd u).symm)).2,
      mul_one, one_mul, mul_assoc]
  have L : ∀ t, Le Z ((Q t).1.1 ^ (c₀ * c) : ℕ) (K₀ * (c₀ * c)) := fun t => Le.valuationIdentity_7 ⟨DerivationMvPowerSeriesCondition, Nat.cast_nonneg _, (hQ t).2⟩ _
  have ddImpl := mulPosCastMul_2 (isUnitNonsingInvIffNonsingInv (hPowBoundIdentity k₂)) (hPowBoundIdentity k₁)
  obtain ⟨η, hη⟩ : ∃ η : _ → FlipCondition D.n (expAevalIdentity p), ∀ k, τ (k, i₁ k) * κ k * (τ (k, i₂ k))⁻¹ = η k := ⟨_, fun _ => rfl⟩
  simp only [hη] at hOneBound_26 hNormEqBy hMulEqLeMulOfOneLeLeft_3 hLtInProof st subIffIdeal ddImpl
  have ilImpl := K.mulEqOne_5 h3 (G2 (hOneBound_26 k₂))
  have ir := K.mulEqOne_4 h3 (G2 (hOneBound_26 k₂))
  have g1 := (I _ (hOneBound_26 k₂)).2.1
  have g2 := (I _ g1).2.2 _ (hOneBound_26 k₁)
  have cm : ∀ z, (∀ k, η k * z = z * η k) → (η k₂)⁻¹ * η k₁ * z = z * ((η k₂)⁻¹ * η k₁) := fun z u => by
    rw [mul_assoc, u, ← one_mul (z * (_ * _)), ← ilImpl, mul_assoc, ← mul_assoc (η k₂), u, mul_assoc z, ← mul_assoc (η k₂), ir, one_mul]
  have R1Impl := coprimeMatrix_3 h3 existsNumberFieldFinrank (hLtInProof k₂) (G2 g2)
  rw [mulIdentity_54, ← mul_assoc, ir, one_mul] at R1Impl
  obtain ⟨j', s'⟩ := r2 _ g2 (powBoundInProof_82 h3 (powBoundCoprimeMatrix h3 (hLtInProof k₁)) R1Impl)
  have e1 : jjImpl k₂ * j' = jjImpl k₁ := ((r1 _ _ ((r1 _ _ (st k₂)).1 _ _ s').1).1 _ _ (st k₁)).2.1 (by rw [← mul_assoc, ir, one_mul])
  have gi := emptyMembership e.hH.1 (w k₂).1
  have smImpl := Loc.S.mul (finiteSet_10 _ gi.1) (hF _ _ (finiteSet_10 _ (w k₁).1) (finiteSet_10 _ (w k₂).1) (w k₁).2.1 (w k₂).2.1 algebraMapIdentity_6)
  rw [← e1, mul_sub, ← mul_assoc, gi.2.2, one_mul] at smImpl
  have t' := (tg _ g2).1.1 ⟨cm _ hNormEqBy, cm _ hMulEqLeMulOfOneLeLeft_3⟩
  refine ⟨_, j', _, _, ⟨s', cm _ hNormEqBy, fun i => ?_⟩, t', ddImpl, ?_, lc _ _ _ (K.mulMemExistsSingle (K.existsSingleMembership h3 (hExistsSingleMembership_2 k₂)) (hExistsSingleMembership_2 k₁)) subIffIdeal t'⟩
  · rw [← pow_sub_one_mul i.pos.ne']
    exact Loc.S.mul (smImpl.i.pow _) smImpl i
  · rw [mul_one, mul_one]
    exact (((L _).dNotMemAdjoin (L _)).dNotMemAdjoin ((L _).dNotMemAdjoin (L _))).up (by omega)

end PureShimura.PadicFrobenius.A
