import P.MixedShimuraVarieties.MixedShimuraBounds.LamCondition
import P.SiegelModularVarieties.AnalyticZeroLoci.Hyperfilter
import P.SiegelModularVarieties.AnalyticZeroLoci.LogDiscrBound
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree

set_option autoImplicit false
noncomputable section
namespace MixedShimura.R.toRingHomInProof
open Matrix Filter Topology PureShimura PureShimura.H PureShimura.Z PureShimura.Z.subringInProof PureShimura.Z.TotalDegreeCondition IntermediateField NumberField
open SiegelModularVarieties.F (AlgebraicNumbersImpl totalDegreeEqAeval)
open OptimalSubvarieties.ThetaGaloisOrbits (sInfAlg logDiscr_2 ht rtImpl submoduleInProof_3 kroneckerMapTraceEnd NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition numberFieldHeight)
open Module (finrank)
open PureShimuraBounds (A IsAlgebraicSubringCondition)
open PureShimuraBounds.Z (finrankEqSubmodule addIdentity_20)

theorem existsCharZeroIsAlgClosed_4 (hc : MixedShimuraBounds.NumberFieldLamCondition_3) (wt : kroneckerMapTraceEnd) (f1 : ThetaFunctions.hcoordEach) : ∀ (K : snocLast) [NumberField K] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
    (S : Finset (κ → ℂ)) (n : ℕ) (Q : ValuationSubring ℂ → Prop) (l : ℝ), S.card ≤ n →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (fun i => σ (ξ i)) ∈ S) → submoduleInProof_3 K Q l →
    (∀ (O : ValuationSubring ℂ) (p : ℕ) (σ τ : ℂ ≃+* ℂ), p.Prime → O.valuation (p : ℂ) < 1 → IsAlgebraicValuationCondition O σ → (∀ i, IsAlgebraic ℚ (ξ i)) →
      (∀ a ∈ K, τ a = a) → (∀ i, τ (ξ i) = σ (ξ i)) → (¬ ∀ i, τ (ξ i) = ξ i) → Q O) →
    ∃ (k : snocLast) (_ : NumberField k), K ≤ k ∧ (∀ i, ξ i ∈ k) ∧ (finrank ℚ k : ℝ) ≤ finrank ℚ K * n ∧
      logDiscr_2 k ≤ logDiscr_2 K + 2 * (finrank ℚ k : ℝ) ^ 2 + n * l := by
  intro K _ κ _ ξ S n Q l hn hS hQ h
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
  refine ⟨_, existsNumberFieldFinrank, le_sup_left, fun i => le_sup_right (a := K) (subset_adjoin _ _ ⟨i, rfl⟩), ?_, key.trans (add_le_add le_rfl ?_)⟩
  · exact_mod_cast (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap) (inclusion le).injective).trans
      (K1.trans (Nat.mul_le_mul_left _ hn))
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans hn)) (tNonneg hQ)

attribute [local irreducible] A
theorem logDiscrBound (wt : kroneckerMapTraceEnd) (f1 : ThetaFunctions.hcoordEach) (r2 : NumberFieldValuationSubringCondition_3) (ga : FiniteDimensionalFinrankCondition) (fl : PureShimuraBounds.K.ContainsSpecialLinearNcardCondition) (fr : PureShimuraBounds.Z.SubMembershipNotInPrimeCondition) (supportEqUpdate : MixedShimuraBounds.NumberFieldLamCondition_3) {D : Dt} {C : D.BaseBaseIsAlgebraicYData}
    {b M a : ℕ} {𝒜 : Fin (a + 1) → FlipCondition D.n ℚ} (B : PureShimuraBounds.ContainsSpecialLinearImpl b) (addSubgroupInProof : PureShimuraBounds.Z.ZMembershipSubMembershipAnalyticAt C b M 𝒜) {y} {k : snocLast} [NumberField k] {t : ℝ}
    (I : C.subalgebraInProof k y) (supportLeLog : submoduleInProof_3 k (notInPrime C y) t) {x} (m : x ∈ D.X) (p : SiegelModularVarieties.IdealIndRenameBindData (C.θ 3 y) (C.θ 3 x)) : ∃ (k' : snocLast) (_ : NumberField k'),
      (∀ c₀ j, subringMembership C M 𝒜 c₀ x j ∈ k') ∧ (∀ z : ℂ, IsAlgebraicSubringCondition b z → z ∈ k') ∧
        logDiscr_2 k' + finrank ℚ k' ≤ A 32 b * (logDiscr_2 k + t + (finrank ℚ k : ℝ) ^ 2) := by
  classical
  have L := addSubgroupInProof.lv.1
  have M3Impl := aevalIdentity_8 L
  have hN := fr D C b M a 𝒜 B addSubgroupInProof
  have z := addSubgroupInProof.sz.1
  obtain ⟨Δ, hEvalEqMvPolynomial_2, hΔ⟩ := cardLeSubMembership D L.1
  replace hEvalEqMvPolynomial_2 : Δ.card ≤ A 31 b := hEvalEqMvPolynomial_2.trans (PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule (j := 30) B (PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule (j := 29) B (PureShimuraBounds.ValInvImpTheory.powIdentity_2 (by omega)) (PureShimuraBounds.ValInvImpTheory.powIdentity_2 (by omega)))
    (PureShimuraBounds.ValInvImpTheory.powIdentity_2 (by omega)))
  have hc := existsCharZeroIsAlgClosed_4 supportEqUpdate wt f1
  obtain ⟨-, -, ζ, ⟨P, P0, derivationSubmodule, -, hP⟩, isIntegralInProof, e, -, uniformPointsIffValuationSubring⟩ := fl b {z | IsAlgebraicSubringCondition b z} B fun _ => id
  rw [← e] at uniformPointsIffValuationSubring
  haveI := adjoin.finiteDimensional (isIntegralInProof.tower_top (A := ℚ))
  haveI : NumberField ℚ⟮ζ⟯ := {}
  replace uniformPointsIffValuationSubring : (discr ℚ⟮ζ⟯).natAbs ≤ A 31 b := PureShimuraBounds.ValInvImpTheory.up (j := 1) (Nat.cast_le.1 ((Int.natCast_natAbs _).trans_le uniformPointsIffValuationSubring.2))
  obtain ⟨S, cS, hS⟩ : ∃ S : Finset (Unit → ℂ), S.card ≤ A 31 b ∧ ∀ σ : ℂ ≃+* ℂ, (fun _ => σ ζ) ∈ S :=
    ⟨(P.aroots ℂ).toFinset.image fun z _ => z, Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (PureShimuraBounds.ValInvImpTheory.up derivationSubmodule)))), fun σ => Finset.mem_image.2
        ⟨σ ζ, Multiset.mem_toFinset.2 (Polynomial.mem_aroots.2 ⟨P0, (Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toIntAlgHom _ P).trans
          (by rw [hP, map_zero])⟩), rfl⟩⟩
  have submoduleInProof_24 := Int.natAbs_pos.2 (discr_ne_zero ℚ⟮ζ⟯)
  have logLeNatAbs : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  have v1 : ∀ (O : ValuationSubring ℂ) (q : ℕ), O.valuation (q : ℂ) ≤ 1 := fun O q => (O.valuation_le_one_iff _).2 (natCast_mem O q)
  obtain ⟨k₁, _, l1, z1Impl, d1, b1Impl⟩ := hc k Unit (fun _ => ζ) S _ _ _ cS (fun σ _ => hS σ) ((wt k).2.1 _ submoduleInProof_24)
    fun O q σ τ qp v valuationLtOne_6 _ _ e ne => by
      obtain ⟨u, hu⟩ := Int.natCast_dvd.1 (r2 _ q O σ qp v valuationLtOne_6 ⟨_, mem_adjoin_simple_self ℚ _, fun z => ne fun i => (e i).trans z⟩)
      rw [hu, Nat.cast_mul, map_mul]
      exact (mul_le_of_le_one_right' (v1 O u)).trans_lt v
  have smImpl : ∀ z : ℂ, IsAlgebraicSubringCondition b z → z ∈ k₁ := fun z h => adjoin_simple_le_iff.2 (z1Impl ()) (e.ge (subset_adjoin _ _ h))
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((b3Impl C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k₁, σ b = b) → ∃ γ ∈ D.subMembership 3,
      SiegelModularVarieties.F.ClosedConditionDimCondition_2 D.X (C.θ M) σ x (arithmeticAction γ x) ∧ ∀ c₀ j, σ (subringMembership C M 𝒜 c₀ x j) = subringMembership C M 𝒜 c₀ (arithmeticAction γ x) j := fun σ s => by
    have wittVectorLow := s _ (smImpl _ addSubgroupInProof.sz.2.1)
    have powMemAddSubmonoid := s _ (l1 I.2.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := powEqZero C L.1 M3Impl powMemAddSubmonoid wittVectorLow m n1 fun i =>
      s _ (l1 (Set.mem_of_eq_of_mem (mulDivMulLeftMulNeZeroIffLeftEq p c₁ i) (I.2.2.2 i c₁)))
    exact ⟨γ, g, (C.ex M σ L.1 M3Impl wittVectorLow).2 _ _ _ a1 a2, ga D C M _ 𝒜 σ x _ u L powMemAddSubmonoid wittVectorLow a1 a2⟩
  obtain ⟨k₂, existsNumberFieldFinrank, l2Impl, z2Impl, d2, b2Impl⟩ := hc k₁ _ (fun j : _ × _ => subringMembership C M 𝒜 j.1 x j.2)
    (Δ.image fun δ j => subringMembership C M 𝒜 j.1 (arithmeticAction δ x) j.2) _ _ _ (Finset.card_image_le.trans hEvalEqMvPolynomial_2)
    (fun σ s => by
      obtain ⟨γ, g, -, h⟩ := key σ s
      obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
      refine Finset.mem_image.2 ⟨δ, d1, funext fun j => ?_⟩
      rw [h, ← subringMembershipIdentity_3 C L d3 (addSubgroupMembership d2 m), ← AutomorphicForms.P.arithmeticActionIdentity, inv_mul_cancel_right])
    (submoduleInProof_114 wt (((wt k).2.2.2 k₁ _ t 0 l1).1 supportLeLog) ((wt k₁).2.1 _ (A 30 b).factorial_pos)) fun O q σ τ qp v valuationLtOne_6 al s e ne => by_contra fun h' => by
      obtain ⟨γ, g, j, h⟩ := key τ s
      obtain ⟨s, s1, s2⟩ := finrankIdentityBound O ((C.base M L.1 M3Impl).1.model.ne x m)
      have intermediateFieldInProof_7 := hN q qp (not_le.1 fun l => h' (.inr ((v1 O _).lt_of_ne fun z =>
        v.ne (valuationEqOne_45 O (Nat.dvd_factorial qp.pos l) z)))) O v x m γ g s
        (fun ⟨t, t1, t2, t3Impl⟩ => h' (.inl ⟨t, by simpa only [mulDivMulLeftMulNeZeroIffLeftEq p] using t1, (parNeZero p t).1 t2,
          by simpa only [mulDivMulLeftMulNeZeroIffLeftEq p] using t3Impl⟩)) s1 ((vEqZero_3 j s).2 s1) fun i => ⟨s2 i, by
            rw [← mapDivSubMembershipEq j, show τ (totalDegreeEqAeval (C.θ M) s x i) = σ (totalDegreeEqAeval (C.θ M) s x i) from e (s, .inl i)]
            exact valuationLtOne_6 _ (al (s, .inl i)) (s2 i)⟩
      exact ne fun i => (h i.1 i.2).trans (congrFun (subringMembershipIdentity_3 C L intermediateFieldInProof_7 m i.1) i.2)
  have xNeZeroIsHomogeneousXNotMem : (0 : ℝ) ≤ A 31 b := Nat.cast_nonneg _
  have instNoIndexOfNat : ∀ {q : ℕ}, q ≤ A 31 b → A 31 b * Real.log q ≤ A 31 b * A 31 b := fun h =>
    mul_le_mul_of_nonneg_left ((Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 h)) xNeZeroIsHomogeneousXNotMem
  refine ⟨k₂, existsNumberFieldFinrank, fun c₀ j => z2Impl (c₀, j), fun z h => l2Impl (smImpl z h), (natDegreeNeEval zero_le_two xNeZeroIsHomogeneousXNotMem (logLeNatAbs _) xNeZeroIsHomogeneousXNotMem (logLeNatAbs _) (logDiscrNonneg_3 k) (tNonneg supportLeLog) (natDegreeLeN_2 k)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) d1 d2 b1Impl b2Impl).trans (mul_le_mul_of_nonneg_right ?_
      (add_nonneg (add_nonneg (logDiscrNonneg_3 k) (tNonneg supportLeLog)) (sq_nonneg _)))⟩
  have a1 := instNoIndexOfNat uniformPointsIffValuationSubring
  have a2 := instNoIndexOfNat (PureShimuraBounds.ValInvImpTheory.traceEqZero (j := 30) B le_rfl)
  have a3 : ((A 31 b + 3 : ℕ) : ℝ) ^ 5 ≤ A 32 b := by
    exact_mod_cast (finrankEqSubmodule le_rfl (le_add_right (PureShimuraBounds.ValInvImpTheory.coeffEqSupport B (by decide)))).trans_eq (addIdentity_20 1 31 b)
  push_cast at a3
  generalize (A 31 b : ℝ) = X at xNeZeroIsHomogeneousXNotMem a1 a2 a3 ⊢
  nlinarith [pow_nonneg xNeZeroIsHomogeneousXNotMem 2, pow_nonneg xNeZeroIsHomogeneousXNotMem 3, pow_nonneg xNeZeroIsHomogeneousXNotMem 4, pow_nonneg xNeZeroIsHomogeneousXNotMem 5]
end MixedShimura.R.toRingHomInProof
