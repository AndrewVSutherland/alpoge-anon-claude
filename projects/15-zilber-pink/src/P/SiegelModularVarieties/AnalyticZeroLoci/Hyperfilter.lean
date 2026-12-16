import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation
import P.SiegelModularVarieties.AnalyticZeroLoci.ExistsMvPolynomialTotalDegree
import P.SiegelModularVarieties.AnalyticZeroLoci.ExistsMvPolynomialMonic
import P.SiegelModularVarieties.AnalyticZeroLoci.ThreePosLim

set_option autoImplicit false
noncomputable section
namespace MixedShimura.R.toRingHomInProof
open Matrix Filter Topology PureShimura PureShimura.H PureShimura.Z PureShimura.Z.subringInProof PureShimura.Z.TotalDegreeCondition IntermediateField NumberField
open SiegelModularVarieties.F (AlgebraicNumbersImpl totalDegreeEqAeval)
open OptimalSubvarieties.ThetaGaloisOrbits (sInfAlg logDiscr_2 ht rtImpl submoduleInProof_3 kroneckerMapTraceEnd NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition numberFieldHeight)
open Module (finrank)

section
variable {k : snocLast} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {s t : ℝ}
theorem natDegreeLeN_2 (k : snocLast) [NumberField k] : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
theorem tNonneg (h : submoduleInProof_3 k P t) : 0 ≤ t :=
  nonneg_of_mul_nonneg_left (Finset.sum_empty.ge.trans (h ∅ (by simp))) (one_pos.trans_le (natDegreeLeN_2 k))
theorem prodLeProdPowLePowLeftLe (wt : kroneckerMapTraceEnd) (h : submoduleInProof_3 k P t) (e : ∀ O (p : ℕ), p.Prime → O.valuation (p : ℂ) < 1 → Q O → P O) : submoduleInProof_3 k Q t := by
  simpa using (wt k).1 Unit Finset.univ (fun _ => P) (fun _ => t) Q (fun _ _ => h)
    fun O ⟨p, a, b⟩ q => ⟨(), Finset.mem_univ _, e O p a b q⟩
theorem submoduleInProof_114 (wt : kroneckerMapTraceEnd) (h : submoduleInProof_3 k P s) (h' : submoduleInProof_3 k Q t) : submoduleInProof_3 k (fun O => P O ∨ Q O) (s + t) := by
  simpa using (wt k).1 Bool Finset.univ (fun b => cond b P Q) (fun b => cond b s t) (fun O => P O ∨ Q O)
    (fun b _ => by cases b; exacts [h', h]) fun O _ q => q.elim (fun a => ⟨true, Finset.mem_univ _, a⟩) fun a => ⟨false, Finset.mem_univ _, a⟩
end

theorem polynomialIdentity_2 (supportEqUpdate : NumberFieldLamCondition_2) (wt : kroneckerMapTraceEnd) (f1 : ThetaFunctions.hcoordEach) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (K : snocLast) [NumberField K] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
    (S : Finset (κ → ℂ)) (n : ℕ) (Q : ValuationSubring ℂ → Prop) (l : ℝ), S.card ≤ n →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (fun i => σ (ξ i)) ∈ S) → submoduleInProof_3 K Q l →
    (∀ (O : ValuationSubring ℂ) (p : ℕ) (σ τ : ℂ ≃+* ℂ), p.Prime → O.valuation (p : ℂ) < 1 → IsAlgebraicValuationCondition O σ → (∀ i, IsAlgebraic ℚ (ξ i)) →
      (∀ a ∈ K, τ a = a) → (∀ i, τ (ξ i) = σ (ξ i)) → (¬ ∀ i, τ (ξ i) = ξ i) → Q O) →
    ∃ (k : snocLast) (_ : NumberField k), K ≤ k ∧ (∀ i, ξ i ∈ k) ∧ (finrank ℚ k : ℝ) ≤ finrank ℚ K * n ∧
      logDiscr_2 k ≤ logDiscr_2 K + c * (finrank ℚ k : ℝ) ^ 2 + n * l := by
  obtain ⟨c, hc⟩ := supportEqUpdate
  refine ⟨|c|, abs_nonneg c, fun K _ κ _ ξ S n Q l hn hS hQ h => ?_⟩
  classical
  obtain ⟨K', _, K0, K1, K2⟩ := f1 K κ ξ S hS
  have le : K ⊔ adjoin ℚ (Set.range ξ) ≤ K' := sup_le K0 (adjoin_le_iff.2 (Set.range_subset_iff.2 K2))
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI existsNumberFieldFinrank : NumberField ↥(K ⊔ adjoin ℚ (Set.range ξ)) := {}
  have key := hc K _ κ ξ (S.filter (· ∈ numberFieldHeight K ξ \ {ξ})) (fun _ => l) rfl
    (Set.ext fun v => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨And.right, fun a => ⟨by obtain ⟨⟨σ, s, rfl⟩, -⟩ := a; exact hS σ s, a⟩⟩)
    fun v m k' _ le' _ => prodLeProdPowLePowLeftLe wt (((wt K).2.2.2 k' Q l 0 (le_sup_left.trans le')).1 hQ) fun O p a b ⟨σ, i, e⟩ => by
      obtain ⟨⟨τ, s, rfl⟩, ne⟩ := (Finset.mem_filter.1 m).2
      exact h O p σ τ a b i (fun j => isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, K2 j⟩ : K'))) s (congrFun e)
        fun z => ne (funext z)
  refine ⟨_, existsNumberFieldFinrank, le_sup_left, fun i => le_sup_right (a := K) (subset_adjoin _ _ ⟨i, rfl⟩), ?_, key.trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _))) ?_)⟩
  · exact_mod_cast (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap) (inclusion le).injective).trans
      (K1.trans (Nat.mul_le_mul_left _ hn))
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans hn)) (tNonneg hQ)

theorem natDegreeNeEval {c e w f n L L₁ L₂ t d d₁ d₂ : ℝ} (c0 : 0 ≤ c) (e0 : 0 ≤ e) (finsuppStrictBound : 0 ≤ w) (pairIdentity : 0 ≤ f) (n0 : 0 ≤ n) (hLNonneg : 0 ≤ L) (t0 : 0 ≤ t)
    (d0 : 1 ≤ d) (a0 : 0 ≤ d₁) (b0Impl : 0 ≤ d₂) (a : d₁ ≤ d * e) (b : d₂ ≤ d₁ * f) (h₁ : L₁ ≤ L + c * d₁ ^ 2 + e * w)
    (h₂ : L₂ ≤ L₁ + c * d₂ ^ 2 + f * (t + n)) :
    L₂ + d₂ ≤ (1 + c * e ^ 2 + e * w + c * (e * f) ^ 2 + f + f * n + e * f) * (L + t + d ^ 2) := by
  have b' : d₂ ≤ d * (e * f) := b.trans ((mul_le_mul_of_nonneg_right a pairIdentity).trans (mul_assoc _ _ _).le)
  have ddImpl : d ≤ d ^ 2 := le_self_pow₀ d0 two_ne_zero
  obtain ⟨R, hR⟩ : ∃ R, R = L + t + d ^ 2 := ⟨_, rfl⟩
  have r2 : d ^ 2 ≤ R := by linarith
  have sq : ∀ {x u : ℝ}, 0 ≤ x → x ≤ d * u → c * x ^ 2 ≤ c * (R * u ^ 2) := fun x0 h => mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ x0 h 2).trans ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_right r2 (sq_nonneg _)))) c0
  have s1 := sq a0 a
  have s2 := sq b0Impl b'
  have s3Impl := le_mul_of_one_le_right (mul_nonneg e0 finsuppStrictBound) (show 1 ≤ R by linarith)
  have s4Impl := le_mul_of_one_le_right (mul_nonneg pairIdentity n0) (show 1 ≤ R by linarith)
  have cardGt := mul_le_mul_of_nonneg_left (show t ≤ R by linarith) pairIdentity
  have synthInstanceCheckSynthOrder := mul_le_mul_of_nonneg_right (ddImpl.trans r2) (mul_nonneg e0 pairIdentity)
  have valuationSubringMembership : L ≤ R := by linarith
  rw [← hR]
  linarith

theorem existsMvPolynomialTotalDegree (wt : kroneckerMapTraceEnd) (f1 : ThetaFunctions.hcoordEach) (r2 : NumberFieldValuationSubringCondition_3) (ga : FiniteDimensionalFinrankCondition) (fr : PrimeOddCondition) (supportEqUpdate : NumberFieldLamCondition_2) {D : Dt} (C : D.BaseBaseIsAlgebraicYData) {M a : ℕ}
    {𝒜 : Fin a → FlipCondition D.n ℚ} (L : MatrixZModCondition M 𝒜) : ∃ c : ℝ, 0 ≤ c ∧ ∀ y (k : snocLast) [NumberField k] (t : ℝ), C.subalgebraInProof k y → submoduleInProof_3 k (notInPrime C y) t →
      ∀ x ∈ D.X, SiegelModularVarieties.IdealIndRenameBindData (C.θ 3 y) (C.θ 3 x) → ∃ (k' : snocLast) (_ : NumberField k'), (∀ c₀ j, subringMembership C M 𝒜 c₀ x j ∈ k') ∧
        logDiscr_2 k' + finrank ℚ k' ≤ c * (logDiscr_2 k + t + (finrank ℚ k : ℝ) ^ 2) := by
  classical
  have M3Impl := aevalIdentity_8 L
  obtain ⟨N, inlInr_2, hN⟩ := fr D C M L.1 M3Impl
  obtain ⟨Δ, hΔ⟩ := submoduleZModEqAlg D L.1
  obtain ⟨c, c0, hc⟩ := polynomialIdentity_2 supportEqUpdate wt f1
  haveI := adjoin.finiteDimensional (C.base M L.1 M3Impl).2.isIntegral
  haveI : NumberField ℚ⟮C.ζ M⟯ := {}
  obtain ⟨S, hS⟩ : ∃ S : Finset (Unit → ℂ), ∀ σ : ℂ ≃+* ℂ, (fun _ => σ (C.ζ M)) ∈ S := by
    obtain ⟨P, P0, hP⟩ := (C.base M L.1 M3Impl).2
    exact ⟨(P.aroots ℂ).toFinset.image fun z _ => z, fun σ => Finset.mem_image.2 ⟨σ (C.ζ M), Multiset.mem_toFinset.2
      (Polynomial.mem_aroots.2 ⟨P0, (Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toRatAlgHom _ P).trans (by rw [hP, map_zero])⟩), rfl⟩⟩
  have submoduleInProof_24 := Int.natAbs_pos.2 (discr_ne_zero ℚ⟮C.ζ M⟯)
  have logLeNatAbs : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  have v1 : ∀ (O : ValuationSubring ℂ) (q : ℕ), O.valuation (q : ℂ) ≤ 1 := fun O q => (O.valuation_le_one_iff _).2 (natCast_mem O q)
  refine ⟨1 + c * (S.card : ℝ) ^ 2 + S.card * Real.log ((discr ℚ⟮C.ζ M⟯).natAbs : ℕ) + c * ((S.card : ℝ) * Δ.card) ^ 2 + Δ.card +
    Δ.card * Real.log N + S.card * Δ.card, by have := logLeNatAbs N; have := logLeNatAbs (discr ℚ⟮C.ζ M⟯).natAbs; positivity,
    fun y k _ t I supportLeLog x m p => ?_⟩
  obtain ⟨k₁, _, l1, z1Impl, d1, b1Impl⟩ := hc k Unit (fun _ => C.ζ M) S _ _ _ le_rfl (fun σ _ => hS σ) ((wt k).2.1 _ submoduleInProof_24)
    fun O q σ τ qp v valuationLtOne_6 _ _ e ne => by
      obtain ⟨u, hu⟩ := Int.natCast_dvd.1 (r2 _ q O σ qp v valuationLtOne_6 ⟨_, mem_adjoin_simple_self ℚ _, fun z => ne fun i => (e i).trans z⟩)
      rw [hu, Nat.cast_mul, map_mul]
      exact (mul_le_of_le_one_right' (v1 O u)).trans_lt v
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((b3Impl C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k₁, σ b = b) → ∃ γ ∈ D.subMembership 3,
      SiegelModularVarieties.F.ClosedConditionDimCondition_2 D.X (C.θ M) σ x (arithmeticAction γ x) ∧ ∀ c₀ j, σ (subringMembership C M 𝒜 c₀ x j) = subringMembership C M 𝒜 c₀ (arithmeticAction γ x) j := fun σ s => by
    have wittVectorLow := s _ (z1Impl ())
    have powMemAddSubmonoid := s _ (l1 I.2.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := powEqZero C L.1 M3Impl powMemAddSubmonoid wittVectorLow m n1 fun i =>
      s _ (l1 (Set.mem_of_eq_of_mem (mulDivMulLeftMulNeZeroIffLeftEq p c₁ i) (I.2.2.2 i c₁)))
    exact ⟨γ, g, (C.ex M σ L.1 M3Impl wittVectorLow).2 _ _ _ a1 a2, ga D C M a 𝒜 σ x _ u L powMemAddSubmonoid wittVectorLow a1 a2⟩
  obtain ⟨k₂, existsNumberFieldFinrank, -, z2Impl, d2, b2Impl⟩ := hc k₁ _ (fun j : _ × _ => subringMembership C M 𝒜 j.1 x j.2)
    (Δ.image fun δ j => subringMembership C M 𝒜 j.1 (arithmeticAction δ x) j.2) _ _ _ Finset.card_image_le
    (fun σ s => by
      obtain ⟨γ, g, -, h⟩ := key σ s
      obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
      refine Finset.mem_image.2 ⟨δ, d1, funext fun j => ?_⟩
      rw [h, ← subringMembershipIdentity_3 C L d3 (addSubgroupMembership d2 m), ← AutomorphicForms.P.arithmeticActionIdentity, inv_mul_cancel_right])
    (submoduleInProof_114 wt (((wt k).2.2.2 k₁ _ t 0 l1).1 supportLeLog) ((wt k₁).2.1 N inlInr_2)) fun O q σ τ _ _ valuationLtOne_6 al s e ne => by_contra fun h' => by
      obtain ⟨γ, g, j, h⟩ := key τ s
      obtain ⟨s, s1, s2⟩ := finrankIdentityBound O ((C.base M L.1 M3Impl).1.model.ne x m)
      have intermediateFieldInProof_7 := hN x m γ g O s ((v1 O N).eq_or_lt.resolve_right fun z => h' (.inr z))
        (fun ⟨t, t1, t2, t3Impl⟩ => h' (.inl ⟨t, by simpa only [mulDivMulLeftMulNeZeroIffLeftEq p] using t1, (parNeZero p t).1 t2,
          by simpa only [mulDivMulLeftMulNeZeroIffLeftEq p] using t3Impl⟩)) s1 ((vEqZero_3 j s).2 s1) fun i => ⟨s2 i, by
            rw [← mapDivSubMembershipEq j, show τ (totalDegreeEqAeval (C.θ M) s x i) = σ (totalDegreeEqAeval (C.θ M) s x i) from e (s, .inl i)]
            exact valuationLtOne_6 _ (al (s, .inl i)) (s2 i)⟩
      exact ne fun i => (h i.1 i.2).trans (congrFun (subringMembershipIdentity_3 C L intermediateFieldInProof_7 m i.1) i.2)
  exact ⟨k₂, existsNumberFieldFinrank, fun c₀ j => z2Impl (c₀, j), natDegreeNeEval c0 (Nat.cast_nonneg _) (logLeNatAbs _) (Nat.cast_nonneg _) (logLeNatAbs _) (logDiscrNonneg_3 k) (tNonneg supportLeLog) (natDegreeLeN_2 k)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) d1 d2 b1Impl b2Impl⟩

theorem ackBound {r m R H h u c : ℝ} (tendstoGtAtTop : 0 ≤ r) (m0 : 0 ≤ m) (R1Impl : 1 ≤ R) (c0 : 0 ≤ c) (a : r * (m + 1) * R < H) (b : H ≤ r * h)
    (e : u ≤ c * R) : 1 ≤ h ∧ u / h ≤ c * (1 / (m + 1)) := by
  have k : (m + 1) * R < h := lt_of_mul_lt_mul_left ((mul_assoc _ _ _).ge.trans_lt (a.trans_le b)) tendstoGtAtTop
  have h1 : 1 ≤ h := (one_le_mul_of_one_le_of_one_le (by linarith) R1Impl).trans k.le
  refine ⟨h1, ?_⟩
  rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
  exact (mul_le_mul_of_nonneg_right e (by linarith)).trans
    ((by ring : c * R * (m + 1) = c * ((m + 1) * R)).trans_le (mul_le_mul_of_nonneg_left k.le c0))

theorem plusSubMembership_3 (lim : OptimalSubvarieties.SubringCharZeroCondition_2) (h0 : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField) (wt : kroneckerMapTraceEnd) (dq : SiegelModularVarieties.GaloisOrbitLemmas.SubfieldCountableCondition_3) (f1 : ThetaFunctions.hcoordEach) (r2 : NumberFieldValuationSubringCondition_3) : ExpSymCondition_2 :=
    fun valuationBoundImage plus subMembership ga fr supportEqUpdate S D => by
  classical
  generalize S.C D = C
  refine by_contra fun h => ?_
  have h' : ∀ m : ℕ, ∃ (y : MatrixMvPolynomialCondition D.n ℝ) (k : snocLast) (_ : NumberField k) (ξ : _) (t : ℝ), SubalgebraNumberFieldCondition_2 C y k ξ ∧ submoduleInProof_3 k (notInPrime C y) t ∧
      (Fintype.card (Fin (C.r 3)) : ℝ) ^ 2 * (m + 1) * (logDiscr_2 k + t + (finrank ℚ k : ℝ) ^ 2) < ht ξ :=
    fun m => by_contra fun n => h ⟨_, fun y k existsNumberFieldFinrank ξ t a b => not_lt.1 fun c => n ⟨y, k, existsNumberFieldFinrank, ξ, t, a, b, c⟩⟩
  choose y k existsNumberFieldFinrank η t hi hr hh using h'
  have ne : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ c, C.θ 3 (y m) c ≠ 0 := .of_forall fun m =>
    Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (hi m).1.1)
  obtain ⟨c₁, n⟩ := Ultrafilter.eventually_exists_iff.1 ne
  obtain ⟨ξ, l⟩ := (lim _ AlgebraicNumbersImpl (hyperfilter ℕ) (fun m => totalDegreeEqAeval (C.θ 3) c₁ (y m)) algebraicNumbersCountable).1
  obtain ⟨p, hp, p1, rfl⟩ := existsBaseThreePos C dq (fun m => (hi m).1.1) n l
  obtain ⟨M, a, s, 𝒜, c₀, I, A0Impl, lv, p0, bas, inrGt_2⟩ := plus D C p hp c₁ p1
  obtain ⟨x, l2Impl, hx⟩ := TotalDegreeCondition.lift C lim subMembership n hp p1 l A0Impl lv p0
  obtain ⟨c, c0, hc⟩ := existsMvPolynomialTotalDegree wt f1 r2 ga fr supportEqUpdate C lv
  have e1 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ k' : {k' : snocLast // NumberField k'}, (∀ j, subringMembership C M 𝒜 c₀ (x m) j ∈ k'.1) ∧
      @logDiscr_2 k'.1 k'.2 + finrank ℚ k'.1 ≤ c * (logDiscr_2 (k m) + t m + (finrank ℚ (k m) : ℝ) ^ 2) := hx.mono fun m b =>
    let ⟨k', hyperfilterInProof_5, u⟩ := hc (y m) (k m) (t m) (hi m).1 (hr m) (x m) b.1 b.2.2
    ⟨⟨k', hyperfilterInProof_5⟩, u.1 c₀, u.2⟩
  obtain ⟨k', hk⟩ := e1.choice
  have e2 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), 1 ≤ sInfAlg (totalDegreeEqAeval (C.θ 3) c₁ (y m)) ∧
      (@logDiscr_2 (k' m).1 (k' m).2 + finrank ℚ (k' m).1) / sInfAlg (totalDegreeEqAeval (C.θ 3) c₁ (y m)) ≤ c * (1 / ((m : ℝ) + 1)) := by
    filter_upwards [hk, n] with m b1Impl b2Impl
    exact ackBound (sq_nonneg _) m.cast_nonneg
      (le_add_of_nonneg_of_le (add_nonneg (logDiscrNonneg_3 _) (tNonneg (hr m))) (one_le_pow₀ (natDegreeLeN_2 _))) c0 (hh m)
      ((h0.1 _ (totalDegreeEqAeval (C.θ 3) c₁ (y m))).2.2.2 (k m) (η m) (fun z => div_ne_zero b2Impl b2Impl (congrFun z c₁))
        fun i => ((hi m).2 i).trans (div_div_div_cancel_right₀ b2Impl _ _).symm).2 b1Impl.2
  have pos : ∀ m, 0 < max 1 (sInfAlg (totalDegreeEqAeval (C.θ 3) c₁ (y m))) := fun m => lt_max_of_lt_left one_pos
  let T : OptimalSubvarieties.ThetaGaloisOrbits.UltrafilterNumberFieldPosGermData := ⟨hyperfilter ℕ, fun m => (k' m).1, fun m => (k' m).2, fun m => max 1 (sInfAlg (totalDegreeEqAeval (C.θ 3) c₁ (y m))), pos,
    squeeze_zero' (.of_forall fun m => div_nonneg (add_nonneg (@logDiscrNonneg_3 _ (k' m).2) (Nat.cast_nonneg _)) (pos m).le)
      (e2.mono fun m b => by rw [max_eq_right b.1]; exact b.2)
      ((mul_zero c ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c).mono_left Nat.hyperfilter_le_atTop)⟩
  obtain ⟨w, hw⟩ : ∃ w : _ → ∀ m, (k' m).1, ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), subringMembership C M 𝒜 c₀ (x m) = fun j => (w j m : ℂ) :=
    ⟨fun j m => if b : subringMembership C M 𝒜 c₀ (x m) j ∈ (k' m).1 then ⟨_, b⟩ else 0, hk.mono fun m b => funext fun j => by
      simp only [dif_pos (b.1 j)]⟩
  have e3Impl : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (fun i => (w (.inr (0, c₁, i)) m : ℂ)) = totalDegreeEqAeval (C.θ 3) c₁ (y m) := by
    filter_upwards [hw, hx] with m b1Impl b2Impl
    exact funext fun i => (congrFun b1Impl _).symm.trans ((injectiveEqCard C A0Impl c₀ (x m) i).trans (congrFun b2Impl.2.1 i))
  have key := valuationBoundImage T s _ _ w _ _ _ (fun b => ⟨_, 1, rfl, ?_⟩) (eventuallyCongrMono l2Impl hw) bas ⟨c₁, (injectiveEqCard C A0Impl c₀ p c₁).trans (div_self p1)⟩ inrGt_2
    (1 / 2) one_half_pos
  · obtain ⟨m, b1Impl, b2Impl, b3Impl⟩ := (Eventually.and (f := (hyperfilter ℕ : Filter ℕ)) key (e3Impl.and e2)).exists
    replace b1Impl : sInfAlg (fun i => (w (.inr (0, c₁, i)) m : ℂ)) ≤ 1 / 2 * max 1 (sInfAlg (totalDegreeEqAeval (C.θ 3) c₁ (y m))) := b1Impl
    rw [b2Impl, max_eq_right b3Impl.1] at b1Impl
    linarith [b3Impl.1]
  refine (e3Impl.and n).mono fun m u => (div_le_one (pos m)).2 (le_max_of_le_right ?_)
  haveI := (k' m).2
  rw [← u.1]
  exact heightLogHeight h0 (w := fun i => w (.inr (0, c₁, i)) m) (Subtype.ext ((congrFun u.1 c₁).trans (div_self u.2))) (I b)

theorem hyperfilterInProof_2 (a : SubmoduleFrameSubalgebraEmbGraphData) (dq : SiegelModularVarieties.GaloisOrbitLemmas.SubfieldCountableCondition_3) (f1 : ThetaFunctions.hcoordEach) (r2 : NumberFieldValuationSubringCondition_3) : ExpSymCondition_2 := plusSubMembership_3 a.k.conjInProof_10 a.h0 a.wt dq f1 r2

end MixedShimura.R.toRingHomInProof
