import P.SiegelModularVarieties.ThetaValueFields.TendstoGtSym
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.R
open Matrix Complex Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13 castAddNatAdd)
open SiegelModularVarieties.IntegralClosureBounds (IC subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof HsImpl submoduleInProof_10)
variable {g M m n : ℕ}

section
variable {r : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} {f f' : ℂ → ℂ}
theorem orderBound (pu : AlgebraicIndependentValuation) (o : ValuationLamCondition r y u₀ O) (h : AnalyticOnNhdPolynomialCondition r y f) : O.valuation (f u₀) ≤ 1 := by
  by_cases h0 : f u₀ = 0
  · simp [h0]
  obtain ⟨q, hq, a⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  simpa using (o.2.2 _ _ _ _ h (analyticOnNhdConstPolynomialGt r y).1 a (analyticOnNhdConstPolynomialGt r y).2).2 hq
theorem valuationLtOne_45 (pu : AlgebraicIndependentValuation) (o : ValuationLamCondition r y u₀ O) (h : AnalyticOnNhdPolynomialCondition r y f) (z : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 0)) :
    O.valuation (f u₀) < 1 := by
  by_cases h0 : f u₀ = 0
  · simp [h0]
  obtain ⟨q, hq, a⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  rcases hq.eq_or_lt with rfl | hq
  · obtain ⟨c, hc, b⟩ := cNeTendsto a
    exact absurd (tendsto_nhds_unique b z) hc
  · simpa using (o.2.2 _ _ _ _ (analyticOnNhdConstPolynomialGt r y).1 h (analyticOnNhdConstPolynomialGt r y).2 a).not.2 hq.not_ge
theorem isUnitIdentity {a b : ℂ} (h : O.valuation a ≤ 1) (h' : O.valuation b ≤ 1) (e : a * b = 1) : O.valuation a = 1 := by
  refine le_antisymm h ?_
  have := mul_le_mul' (le_refl (O.valuation a)) h'
  rwa [← map_mul, e, map_one, mul_one] at this
end
theorem subringIdentityEqOne (hM : 0 < M) : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
  have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← zpow_natCast, ← ThetaGaloisAction.powEqMul_4]
  refine Eq.trans (congrArg ex ?_) (ThetaGaloisAction.mulEqPow 1)
  push_cast; field_simp
theorem matrixZModMembership (N : ℕ) (γ : submoduleAddSubmonoid g) : ThetaGaloisAction.matrixZMod N γ.1 * ThetaGaloisAction.matrixZMod N (γ⁻¹).1 = 1 ∧ ThetaGaloisAction.matrixZMod N (γ⁻¹).1 * ThetaGaloisAction.matrixZMod N γ.1 = 1 := by
  constructor <;> rw [← map_mul, ← Submonoid.coe_mul] <;> simp
theorem coreCondition_10 {N : ℕ} {γ : submoduleAddSubmonoid g} (h : CoreCondition N γ.1 1) : CoreCondition N (γ⁻¹).1 1 := ThetaGaloisAction.subalgebraIffIdeal.2 (by
  have := (matrixZModMembership N γ).1
  rwa [ThetaGaloisAction.subalgebraIffIdeal.1 h, map_one, one_mul, ← map_one (ThetaGaloisAction.matrixZMod N)] at this)
theorem valuationIff_4 {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ} {A B : Matrix ι ι ℤ} :
    Dv l (A - B) ↔ ThetaGaloisAction.matrixZMod l A = ThetaGaloisAction.matrixZMod l B := ThetaGaloisAction.subalgebraIffIdeal
theorem matrixZModIdentity_55 {l : ℕ} {a b : submoduleAddSubmonoid g} (h : CoreCondition l a.1 b.1 ∨ CoreCondition l a.1 (-b.1)) : ThetaGaloisAction.matrixZMod l (kroneckerMapCast_2 a) = ThetaGaloisAction.matrixZMod l (kroneckerMapCast_2 b) := by
  obtain ⟨ε, e1, e2⟩ : ∃ ε : ZMod l, ε * ε = 1 ∧ ThetaGaloisAction.matrixZMod l a.1 = ε • ThetaGaloisAction.matrixZMod l b.1 := by
    rcases h with h | h
    · exact ⟨1, by simp, by rw [one_smul]; exact ThetaGaloisAction.subalgebraIffIdeal.1 h⟩
    · exact ⟨-1, by simp, by rw [ThetaGaloisAction.subalgebraIffIdeal.1 h]; simp⟩
  have e3Impl : ThetaGaloisAction.matrixZMod l (b⁻¹).1 = ε • ThetaGaloisAction.matrixZMod l (a⁻¹).1 := by
    rw [← mul_one (ThetaGaloisAction.matrixZMod l (b⁻¹).1), ← (matrixZModMembership l a).1, e2, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      (matrixZModMembership l b).2, one_mul]
  ext p q
  have a1 := congrFun (congrFun e2 p.1) q.1
  have a2 := congrFun (congrFun e3Impl q.2) p.2
  simp only [Matrix.smul_apply, smul_eq_mul, ThetaGaloisAction.matrixZModEqAlgebraMap] at a1 a2
  simp only [ThetaGaloisAction.matrixZModEqAlgebraMap, kroneckerMapCast_2, kroneckerMap_apply, transpose_apply, Int.cast_mul, a1, a2]
  ring
theorem zModIntCastZmodEqZeroIffDvd_2 {l : ℕ} (hl : l.Prime) {A N : matrixSymplecticGroup g ℤ} {s b : ℤ} {v : DerivationConstLinOrdCases g ℤ} (hs : ¬ (l : ℤ) ∣ s)
    (h : Dv l (s • A - b • N)) (h' : Dv l (kroneckerMapCast N * v - v * kroneckerMapCast N)) : Dv l (kroneckerMapCast A * v - v * kroneckerMapCast A) := by
  have := Fact.mk hl
  have h0 : (s : ZMod l) ≠ 0 := fun e => hs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  rw [valuationIff_4, ThetaGaloisAction.matrixZModEqZMod, ThetaGaloisAction.matrixZModEqZMod] at h
  have e : (s : ZMod l) • ThetaGaloisAction.matrixZMod l (kroneckerMapCast A) = (b : ZMod l) • ThetaGaloisAction.matrixZMod l (kroneckerMapCast N) := by
    ext p q
    have a1 := congrFun (congrFun h p.1) q.1
    have a2 := congrFun (congrFun h q.2) p.2
    simp only [Matrix.smul_apply, smul_eq_mul, ThetaGaloisAction.matrixZModEqAlgebraMap, kroneckerMapCast, Matrix.sub_apply, kroneckerMap_apply,
      transpose_apply, Int.cast_mul, Int.cast_sub] at a1 a2 ⊢
    linear_combination (((1 : matrixSymplecticGroup g ℤ) p.2 q.2 : ℤ) : ZMod l) * a1 - (((1 : matrixSymplecticGroup g ℤ) p.1 q.1 : ℤ) : ZMod l) * a2
  rw [valuationIff_4, map_mul, map_mul] at h' ⊢
  refine smul_right_injective _ h0 ?_
  change _ • _ = _ • _
  rw [← smul_mul_assoc, ← mul_smul_comm, e, smul_mul_assoc, mul_smul_comm, h']
theorem mulIdentity_635 (γ R : submoduleAddSubmonoid g) (h : (R.1 - 1) * (R.1 - 1) = 0) (h' : SubringIsHomogeneousOneData (R.1 - 1)) :
    ((γ * R * γ⁻¹).1 - 1) * ((γ * R * γ⁻¹).1 - 1) = 0 ∧ SubringIsHomogeneousOneData ((γ * R * γ⁻¹).1 - 1) := by
  have a1 : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  have a2 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have e : (γ * R * γ⁻¹).1 - 1 = γ.1 * (R.1 - 1) * (γ⁻¹).1 := by rw [mul_sub, sub_mul, mul_one, a1]; rfl
  have a3 := SymplecticGroup.mem_iff'.1 γ.2
  rw [e]
  generalize R.1 - 1 = N at h h' ⊢
  generalize (γ⁻¹).1 = w at a1 a2 ⊢
  refine ⟨by rw [mul_assoc, mul_assoc γ.1 N w, ← mul_assoc w, a2, one_mul, ← mul_assoc, mul_assoc γ.1, h]; simp, ?_⟩
  have b1Impl : γ.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * w := by rw [← mul_one (γ.1ᵀ * _), ← a1, ← mul_assoc, a3]
  have b2Impl : J (Fin g) ℤ * γ.1 = wᵀ * J (Fin g) ℤ := by
    have := congrArg transpose b1Impl
    simpa [J_transpose] using this
  have : (γ.1 * N * w)ᵀ * J (Fin g) ℤ + J (Fin g) ℤ * (γ.1 * N * w) = wᵀ * (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) * w := by
    rw [transpose_mul, transpose_mul, mul_assoc wᵀ, mul_assoc Nᵀ, b1Impl, ← mul_assoc (J _ _), ← mul_assoc (J _ _), b2Impl]
    simp only [mul_add, add_mul, mul_assoc]
  exact this.trans (by rw [show Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N = 0 from h']; simp)
theorem arithmeticActionIdentity (l2Impl : TendstoFilterCondition) (δ γ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) : arithmeticActionImpl (δ * γ).1 τ = arithmeticActionImpl δ.1 (arithmeticActionImpl γ.1 τ) := by
  rw [(l2Impl g).1, (l2Impl g).1, (l2Impl g).1, Submonoid.coe_mul, ThetaGaloisAction.mulIdentity_12,
    (((l2Impl g).2.2.2 _ ((l2Impl g).2.1 γ).1).2 τ h).2.2 _ ((l2Impl g).2.1 δ).1]
theorem arithmeticActionEqPow (hA : SubringCoreConditionCondition) (lv : subringInProof g M) (hM : 0 < M) (c₀ : toLexInProof g M) {γ : submoduleAddSubmonoid g} (h : γ ∈ adjoinLeSubmodule g M ∧ CoreCondition 4 γ.1 1) {l : ℕ}
    (hl : 0 < l) : ∃ k : ℕ, ∀ τ ∈ pNeEval g, spanBound M τ c₀ ≠ 0 → ∀ a,
      detNeAlgebraMap l c₀ (arithmeticActionImpl γ.1 τ) a = ex (1 / (8 * M ^ 2)) ^ k * detNeAlgebraMap l c₀ τ ((γ⁻¹).1 *ᵥ a) := by
  obtain ⟨-, k, hk⟩ := hA g M lv c₀ γ h.1 h.2
  obtain ⟨e, he⟩ : ∃ e, 8 * M ^ 2 = e + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  refine ⟨e * k, fun τ h1 h2 a => ?_⟩
  rw [((hk τ h1 h2).2.2 l hl).1, mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec,
    ← mul_assoc, ← pow_add, ← add_one_mul, ← he, pow_mul, subringIdentityEqOne hM, one_pow, one_mul]
theorem matrixZModIdentity_50 (adjoinIffSubmodule : PrimeOddCondition) (hM : 0 < M) {l : ℕ} (hl : l.Prime) (ho : Odd l) {τ : Pt g} (hτ : τ ∈ pNeEval g)
    {c₀ : toLexInProof g M} {O : ValuationSubring ℂ} (h2 : O.valuation (2 * l : ℂ) = 1) (le : ∀ a, O.valuation (detNeAlgebraMap l c₀ τ a) ≤ 1)
    {T : Finset (toLexInProof g M)} (hT : CardSubalgebraCondition T) (one : ∀ c ∈ T, O.valuation (matrixIdentity_3 M c₀ τ c) = 1) {U : LtImpl g → ℂ} {ω : ℂ}
    (hValuationEqOne_6 : O.valuation ω = 1) {a b : submoduleAddSubmonoid g} (pa : submonoidInProof_3 32 a.1) (pb : submonoidInProof_3 32 b.1) (aevalMemSubmodule : ValuationSubmonoidCondition ω U (detNeAlgebraMap l c₀ τ) O a.1)
    (normLeC : ValuationSubmonoidCondition ω U (detNeAlgebraMap l c₀ τ) O b.1) : ThetaGaloisAction.matrixZMod l (kroneckerMapCast_2 a) = ThetaGaloisAction.matrixZMod l (kroneckerMapCast_2 b) := by
  obtain ⟨k, aevalMemSubmodule⟩ := aevalMemSubmodule
  obtain ⟨k', normLeC⟩ := normLeC
  have euImpl : ∀ x, (spanBound M τ c₀)⁻¹ * submoduleInProof_74 (2 * l) τ x = detNeAlgebraMap l c₀ τ x := fun x => by rw [detNeAlgebraMap, div_eq_inv_mul]
  have h0 : ω ^ k ≠ 0 := pow_ne_zero k fun h => by simp [h] at hValuationEqOne_6
  have F := adjoinIffSubmodule g l hl ho τ hτ (spanBound M τ c₀)⁻¹ (ω ^ k' / ω ^ k) O a.1 b.1 h2
    (by rw [map_div₀, map_pow, map_pow, hValuationEqOne_6]; simp)
    (fun c => by
      simp only [euImpl]
      obtain ⟨c', hc', cl⟩ := hT.2 c
      choose x hx using cl
      refine ⟨le _, x, ?_⟩
      rw [show (l : ℤ) • c + (2 * (l : ℤ)) • x = (l : ℤ) • (c + (2 : ℤ) • x) by module,
        matrixIdentityIdentity_8 hM hl.pos (c := c') fun i => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hx i]
      exact one c' hc')
    pa pb (ThetaGaloisAction.subalgebraIffIdeal.2 (congrArg _ (SymplecticGroup.mem_iff'.1 a.2)))
    (ThetaGaloisAction.subalgebraIffIdeal.2 (congrArg _ (SymplecticGroup.mem_iff'.1 b.2))) fun x => by
      have := O.valuation.map_sub_lt (normLeC x) (aevalMemSubmodule x)
      rw [sub_sub_sub_cancel_left, ← mul_div_cancel₀ (ω ^ k') h0, mul_assoc, ← mul_sub, map_mul, map_pow, hValuationEqOne_6, one_pow,
        one_mul] at this
      rwa [euImpl, euImpl]
  exact matrixZModIdentity_55 (F.imp (fun h => ThetaGaloisAction.expSym.actionInProof h (Dvd.intro_left _ rfl))
    fun h => ThetaGaloisAction.expSym.actionInProof h (Dvd.intro_left _ rfl))
theorem tendstoGtSym_3 (maxNumInProof : AnalyticOnNhdSymCondition) {β : ℂ → submoduleInProof_9 g} {b : submoduleInProof_9 g} (h : subfieldInProof_3 β b) {c₀ : toLexInProof g M} (h0 : spanBound M (sym b) c₀ ≠ 0) (l : ℕ)
    (a : LtImpl g) : Tendsto (fun t : ℝ => detNeAlgebraMap l c₀ (sym (β (t * I))) a) atTop (𝓝 (detNeAlgebraMap l c₀ (sym b) a)) :=
  (tendstoGtSym maxNumInProof h _).div (tendstoGtSym maxNumInProof h _) h0

theorem colIdentityReplace (l2Impl : TendstoFilterCondition) (maxNumInProof : AnalyticOnNhdSymCondition) (pu : AlgebraicIndependentValuation) (colIdentity : SubringCharZeroCondition_5) (hA : SubringCoreConditionCondition) (adjoinIffSubmodule : PrimeOddCondition) (isUnitDet_3 : SubringPrimeCondition_2) : SubringCharZeroCondition_7 := by
  intro g M m n lv L _ _ _ I c₀ t X T ξ Y J 𝒮 Γ ρ r y β e l R γ κ u₀ O v v' hT hξ ty _ C B o z0 hl lamInProof_80 he mapsToIdentity u1 primrecGtUnpair hκ
  obtain ⟨A1, A2⟩ := colIdentity g M m n lv L I c₀ T ξ Y J 𝒮 Γ ρ r y β hT hξ C B
  replace A2 := A2 l hl.pos
  have ⟨expInProof_148, ⟨_, ⟨hM, _⟩, _⟩, _⟩ := lv
  have pt : ∀ u ∈ HsInProof, RelativeInequalityAt I c₀ (linearIndependentIff (β u)) (spanIff (β u)) (β u).2 := fun u hu => (C.pts _ (B.2 u hu)).1
  have hByIdentity_506 : Is I X (β u₀).2 t := by
    obtain ⟨-, φ, -, a2⟩ := C.pts _ (B.2 _ o.1)
    exact (funext a2 : (β u₀).2 = _) ▸ prodIdentityAlgebraMapGt φ hξ ty
  have hPowIdentity_86 : ∀ k : ℕ, AnalyticOnNhdPolynomialCondition r y fun _ => ex (1 / (8 * M ^ 2)) ^ k := fun k =>
    powGt_15 (isOpenLtContinuousConst (A1 I.ζ) fun u hu => (pt u hu).2.2.2.2.1) k
  obtain ⟨k₁, i1Impl⟩ := arithmeticActionEqPow hA lv hM c₀ (C.st false γ) hl.pos
  obtain ⟨k₂, i2Impl⟩ := arithmeticActionEqPow hA lv hM c₀ (C.st true γ) hl.pos
  have U1Impl : ∀ a, AnalyticOnNhdPolynomialCondition r y fun u => detNeAlgebraMap l c₀ (arithmeticActionImpl (ρ false γ).1 (linearIndependentIff (β u))) a := fun a =>
    isOpenLtContinuousConst (mulGt_13 (hPowIdentity_86 k₁) (A2 _).1) fun u hu => (i1Impl _ (pt u hu).1 (pt u hu).2.2.1 a).symm
  have U2Impl : ∀ a, AnalyticOnNhdPolynomialCondition r y fun u => detNeAlgebraMap l c₀ (arithmeticActionImpl (ρ true γ).1 (spanIff (β u))) a := fun a =>
    isOpenLtContinuousConst (mulGt_13 (hPowIdentity_86 k₂) (A2 _).2) fun u hu => (i2Impl _ (pt u hu).2.1 (pt u hu).2.2.2.1 a).symm
  obtain ⟨g1, k₀, j1Impl⟩ := hA g M lv c₀ _ (C.st false γ).1 (C.st false γ).2
  obtain ⟨g2, k₃, j2Impl⟩ := hA g M lv c₀ _ (C.st true γ).1 (C.st true γ).2
  obtain ⟨q1Impl, q2Impl⟩ := C.zMod_5 γ _ (B.2 _ o.1)
  rw [show linearIndependentIff (inrIdentity γ.1 (β u₀)) = _ from q1Impl, show spanIff (inrIdentity γ.1 (β u₀)) = _ from q2Impl, (pt _ o.1).2.2.2.2.1]
  obtain ⟨p1, p2, p3Impl, primrecGtPair, -, primrecGt⟩ := pt _ o.1
  rcases t with ⟨T₀, c₁⟩ | ⟨Z₀, w, c₁⟩
  · obtain ⟨realInProof_50, hPowEqMulLeMulLeft, b, b0Impl, b1Impl, b2Impl⟩ := hκ rfl
    obtain ⟨-, k, hValuationSubringGtPowerSeries⟩ := hA g M lv c₀ κ realInProof_50 (ThetaGaloisAction.expSym.actionInProof hPowEqMulLeMulLeft ⟨8, rfl⟩)
    obtain ⟨hPowerSeriesGt, -, gcdCondition_10⟩ := hValuationSubringGtPowerSeries _ b1Impl.1 b0Impl
    have constantCoeffEqAdd : sym (submoduleInProof_13 κ b) = arithmeticActionImpl κ.1 (sym b) := symIdentity_2 (ThetaGaloisAction.arithmeticActionIdentity_16 l2Impl κ b1Impl.1).1.1
    have hMulEqMulDvdMulLeft : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 expInProof_148
    have pm : submonoidInProof_3 32 (ρ true γ * κ * (ρ false γ)⁻¹).1 := Or.inl (ThetaGaloisAction.subalgebraIffIdeal.2 (by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, map_mul, map_mul, ThetaGaloisAction.subalgebraIffIdeal.1 (ThetaGaloisAction.expSym.actionInProof g2 hMulEqMulDvdMulLeft), ThetaGaloisAction.subalgebraIffIdeal.1 hPowEqMulLeMulLeft,
        ThetaGaloisAction.subalgebraIffIdeal.1 (coreCondition_10 (ThetaGaloisAction.expSym.actionInProof g1 hMulEqMulDvdMulLeft))]; simp))
    have hValuationEqOne_6 : O.valuation (ex (1 / (8 * M ^ 2))) = 1 := hPowIdentity_8.oneIdentity_27 _ (by positivity) (subringIdentityEqOne hM)
    have rel : ∀ x, O.valuation (detNeAlgebraMap l c₀ (arithmeticActionImpl (ρ false γ).1 (linearIndependentIff (β u₀))) x - ex (1 / (8 * M ^ 2)) ^ (k₁ + k + k₃) *
        detNeAlgebraMap l c₀ (arithmeticActionImpl (ρ true γ).1 (spanIff (β u₀))) ((ρ true γ * κ * (ρ false γ)⁻¹).1 *ᵥ x)) < 1 := fun x => by
      rw [i1Impl _ p1 p3Impl, Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec, pow_add, mul_assoc,
        ← ((j2Impl _ p2 primrecGtPair).2.2 l hl.pos).1, pow_add, mul_assoc, ← mul_sub, map_mul, map_pow, hValuationEqOne_6, one_pow, one_mul]
      generalize ((ρ false γ)⁻¹).1 *ᵥ x = a
      have t0 := (tendstoGtSym_3 maxNumInProof b1Impl b0Impl l a).sub
        ((tendstoGtSym_3 maxNumInProof b2Impl (by rw [constantCoeffEqAdd]; exact hPowerSeriesGt) l (κ.1 *ᵥ a)).const_mul (ex (1 / (8 * M ^ 2)) ^ k))
      rw [constantCoeffEqAdd, ← (gcdCondition_10 l hl.pos).1 a, sub_self] at t0
      have := valuationLtOne_45 pu o (subGt_10 (A2 a).1 (mulGt_13 (hPowIdentity_86 k) (A2 (κ.1 *ᵥ a)).2)) t0
      exact this
    refine ⟨fun _ => ⟨_, pm, _, rel⟩, ?_⟩
    rintro ⟨γ', pm', uniformBounds_27, natDegreeBound⟩
    have le : ∀ i, O.valuation ((β u₀).2 i) ≤ 1 := fun i => by have := orderBound pu o (A1 i); exact this
    have isUnitInProof_123 : (2 * l : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hl.ne_zero)
    have := matrixZModIdentity_50 adjoinIffSubmodule hM hl (hl.odd_of_ne_two (by have := Nat.le_of_dvd hM expInProof_148; omega))
      (ThetaGaloisAction.arithmeticActionIdentity_16 l2Impl (ρ true γ) p2).1
      (isUnitIdentity (by have := orderBound pu o (analyticOnNhdConstIsOpenLtGt (2 * l)); push_cast at this; exact this)
        (by have := orderBound pu o (analyticOnNhdConstIsOpenLtGt (2 * l)⁻¹); push_cast at this; exact this) (mul_inv_cancel₀ isUnitInProof_123))
      (fun a => by have := orderBound pu o (U2Impl a); exact this) hByIdentity_506.1 (fun c' hc' => by
        have := hByIdentity_506.2.2.1
        rw [← Finset.mul_prod_erase _ _ hc', mul_left_comm] at this
        rw [(j2Impl _ p2 primrecGtPair).2.1, ← (primrecGt c').2]
        refine isUnitIdentity (le _) ?_ this
        rw [map_mul, map_prod]
        exact mul_le_one' (le _) (Finset.prod_le_one' fun _ _ => le _)) hValuationEqOne_6 pm pm' ⟨_, rel⟩ uniformBounds_27
    refine valuationIff_4.2 ?_
    rw [map_mul, map_mul, this, ← map_mul, ← map_mul]; exact valuationIff_4.1 natDegreeBound
  · refine ⟨by simp, ?_⟩
    rintro ⟨N, s, hs, nlImpl, ha⟩
    obtain ⟨s₀, -, az⟩ := pu _ r y _ (A1 I.z) ⟨u₀, o.1, z0⟩
    have eRImpl : ρ false (γ * R * γ⁻¹) = ρ false γ * ρ false R * (ρ false γ)⁻¹ := by rw [map_mul, map_mul, map_inv]
    obtain ⟨c1, c2⟩ := mulIdentity_635 (ρ false γ) _ u1 primrecGtUnpair
    rw [← eRImpl] at c1 c2
    obtain ⟨b, hb⟩ := isUnitDet_3 g M lv c₀ (fun u => arithmeticActionImpl (ρ false γ).1 (linearIndependentIff (β u))) (fun u => (β u).2 I.z) _ e l s₀ N s hl lamInProof_80 he (C.st false _).1
      (C.st false _).2 c1 c2 (fun u hu => ⟨(ThetaGaloisAction.arithmeticActionIdentity_16 l2Impl _ (pt u hu).1).1, (j1Impl _ (pt u hu).1 (pt u hu).2.2.1).1, by
        rw [mapsToIdentity u hu, show linearIndependentIff (inrIdentity R.1 (β u)) = _ from (C.zMod_5 R _ (B.2 u hu)).1, ← arithmeticActionIdentity l2Impl _ _ (pt u hu).1,
          ← arithmeticActionIdentity l2Impl _ _ (pt u hu).1, eRImpl, inv_mul_cancel_right], by rw [mapsToIdentity u hu]; rfl⟩) az nlImpl.1 fun a => by
        obtain ⟨η, D, k, ⟨hD, sl⟩, qc⟩ := ha a
        rw [← map_pow, ← map_pow] at sl
        obtain ⟨q, -, aMembership⟩ := pu _ r y _ (U1Impl ((4 : ℤ) • a + (2 * l : ℤ) • η)) ⟨u₀, o.1, fun h => by
          rw [h, zero_pow hD.ne', map_zero] at sl
          exact pow_ne_zero k z0 ((map_eq_zero _).1 sl.symm)⟩
        exact ⟨η, D, k, q, hD, aMembership, le_antisymm
          ((o.2.2 _ _ _ _ (powGt_15 (A1 _) k) (powGt_15 (U1Impl _) D) (powGt_30 az k) (powGt_30 aMembership D)).1 sl.ge)
          ((o.2.2 _ _ _ _ (powGt_15 (U1Impl _) D) (powGt_15 (A1 _) k) (powGt_30 aMembership D) (powGt_30 az k)).1 sl.le), qc⟩
    exact zModIntCastZmodEqZeroIffDvd_2 hl hs hb nlImpl.2

end SiegelModularVarieties.GaloisOrbitLemmas.R
