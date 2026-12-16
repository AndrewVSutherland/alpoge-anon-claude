import P.SiegelThetaBounds.IntegralClosureBounds.ResidualByPow
import P.SiegelThetaBounds.IntegralClosureBounds.BNNatCast

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.IsPrimeMvPolynomialCondition
open Polynomial SiegelModularVarieties.IntegralClosureBounds PureShimura.N
variable {σ K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {n : ℕ} {O : ValuationSubring L}

theorem algebraicIndependent_46 [Finite σ] {B A : Type} [CommRing B] [IsDomain B] [CommRing A] [IsDomain A] [Algebra ℚ B] [Algebra ℚ A]
    [Algebra B A] [IsScalarTower ℚ B A] [Algebra.IsIntegral B A] (inj : Function.Injective (algebraMap B A)) {x : σ → A}
    {t : σ → B} (hx : AlgebraicIndependent ℚ x) (ht : ∀ b, b ∈ Algebra.adjoin ℚ (Set.range t)) : AlgebraicIndependent ℚ t := by
  have := (faithfulSMul_iff_algebraMap_injective B A).2 inj
  have e := trdeg_add_eq ℚ B (A := A)
  rw [trdeg_eq_zero (R := B), add_zero] at e
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range t)) B :=
    ⟨fun b => isAlgebraic_algebraMap (⟨b, ht b⟩ : Algebra.adjoin ℚ (Set.range t))⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ t (e ▸ hx.cardinalMk_le_trdeg)).1
theorem algebraicIndependent_9 [Finite σ] {x t : σ → K} (hx : AlgebraicIndependent ℚ x) (h : ∀ i, x i ∈ subringInProof_12 t) : AlgebraicIndependent ℚ t := by
  let B := Algebra.adjoin ℚ (Set.range t)
  let t' : σ → B := fun i => ⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let x' : σ → integralClosure B K := fun i => ⟨x i, (isIntegralIffPolynomial (algebraMap B K)).2 fun O hO =>
    aMemO_2.1 (h i) O (fun i => hO (t' i)) fun q => hO (algebraMap ℚ B q)⟩
  have s : (Subtype.val : B → K) ⁻¹' Set.range t ⊆ Set.range t' := fun c ⟨i, e⟩ => ⟨i, Subtype.ext e⟩
  have inj : Function.Injective (algebraMap B (integralClosure B K)) := fun _ _ e =>
    Subtype.ext (congrArg (fun c : integralClosure B K => (c : K)) e)
  exact (algebraicIndependent_46 (x := x') (t := t') inj
    (.of_comp ((integralClosure B K).val.restrictScalars ℚ) hx) fun b => Algebra.adjoin_mono s
      ((Algebra.adjoin_adjoin_coe_preimage (R := ℚ) (s := Set.range t)).ge Algebra.mem_top)).map' (f := B.val) Subtype.val_injective

theorem valuationEqAeval {t : σ → K} {b : K} (h : b ∈ subringInProof_12 t) : ∃ M : ℕ, 0 < M ∧ M * b ∈ subringInProof_15 t := by
  letI : Algebra (MvPolynomial σ ℤ) (MvPolynomial σ ℚ) := MvPolynomial.algebraMvPolynomial
  letI := (mvPolynomialInProof_8 t).toAlgebra
  letI := (mvPolynomialInProof_87 t).toAlgebra
  haveI : IsScalarTower (MvPolynomial σ ℤ) (MvPolynomial σ ℚ) K :=
    .of_algebraMap_eq fun f => (MvPolynomial.aeval_map_algebraMap ℚ t f).symm
  obtain ⟨⟨_, m, hm, rfl⟩, i⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    ((nonZeroDivisors ℤ).map (MvPolynomial.C (σ := σ))) (Rₘ := MvPolynomial σ ℚ) b ((isIntegralIffPolynomial (mvPolynomialInProof_87 t)).2 fun O hO =>
      aMemO_2.1 h O (fun i => by simpa using hO (.X i)) fun q => by simpa using hO (.C q))
  replace i : mvPolynomialInProof_8 t (.C m) * b ∈ subringInProof_15 t := subringIffIsIntegralElem.2 i
  rw [eq_intCast, map_intCast] at i
  refine ⟨(m * m).natAbs, Int.natAbs_pos.2 (mul_self_ne_zero.2 (nonZeroDivisors.ne_zero hm)), ?_⟩
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg (mul_self_nonneg m), Int.cast_mul, mul_assoc]
  exact mul_mem (intCast_mem _ m) i
theorem valuationIdentity_2 {ι : Type} (s : Finset ι) (t : ι → σ → K) (b : ι → K) :
    ∃ M : ℕ, 0 < M ∧ ∀ i ∈ s, b i ∈ subringInProof_12 (t i) → M * b i ∈ subringInProof_15 (t i) := by
  choose! M h1 h2 using fun i (h : b i ∈ subringInProof_12 (t i)) => valuationEqAeval h
  refine ⟨_, Nat.factorial_pos (s.sup M), fun i hi h => ?_⟩
  obtain ⟨q, e⟩ := Nat.dvd_factorial (h1 i h) (Finset.le_sup hi)
  rw [e, mul_comm (M i), Nat.cast_mul, mul_assoc]
  exact mul_mem (natCast_mem _ q) (h2 i h)

theorem aMembership_23 {S : Type} [SetLike S L] [SubringClass S L] {A : S} {M N : ℕ} (h : (N : L)⁻¹ ∈ A) (inlInr_2 : 0 < N) (d : M ∣ N) :
    (M : L)⁻¹ ∈ A := by
  obtain ⟨q, rfl⟩ := d
  have := mul_mem h (natCast_mem A q)
  rwa [Nat.cast_mul, mul_inv, inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_left inlInr_2).ne')] at this
omit [CharZero L] in
theorem aEqOne_3 {a b : O.ValueGroup} (h : a ≤ 1) (h' : b ≤ 1) (e : a * b = 1) : a = 1 :=
  h.eq_or_lt.resolve_right fun l => (mulStrictBound h' l).ne (mul_comm a b ▸ e)
theorem monicEqZero_2 {N : ℕ} (h : (N : L)⁻¹ ∈ O) (inlInr_2 : 0 < N) {c : ℤ} (d : c ∣ N) : O.valuation c = 1 := by
  obtain ⟨q, e⟩ := d
  refine aEqOne_3 (oneBound_70 _ c) (oneBound_70 O.valuation q) ?_
  rw [← map_mul, ← Int.cast_mul, ← e, Int.cast_natCast]
  exact rangeIdentity_18 (natCast_mem O N) h (Nat.cast_ne_zero.2 inlInr_2.ne')

omit [CharZero K] in
theorem fNeMvPolynomial [Finite σ] {x : σ → K} (D : Finset K) (h : ∀ d ∈ D, d ∈ subringInProof_15 x) : ∃ F, F ≠ 0 ∧ ∀ d ∈ D, mvPolynomialInProof_8 x F / d ∈ subringInProof_15 x := by
  classical
  have : ∀ d, ∃ F, F ≠ 0 ∧ (d ∈ D → mvPolynomialInProof_8 x F / d ∈ subringInProof_15 x) := fun d => by
    by_cases c : d ∈ D ∧ d ≠ 0
    · obtain ⟨P, finsuppAntidiagIffDegree, e⟩ := subringIffIsIntegralElem.1 (h d c.1)
      obtain ⟨m, Q, nd, rfl⟩ := WfDvdMonoid.max_power_factor finsuppAntidiagIffDegree.ne_zero irreducible_X
      rw [eval₂_mul, eval₂_pow, eval₂_X] at e
      have := logHeightLeFinrank_8 (j := mvPolynomialInProof_8 x) Q d
      rw [(mul_eq_zero.1 e).resolve_left (pow_ne_zero _ c.2), zero_sub, ← neg_eq_iff_eq_neg, ← neg_mul] at this
      exact ⟨_, mt X_dvd_iff.2 nd, fun _ => by
        rw [← this, mul_div_cancel_right₀ _ c.2]; exact neg_mem (evalMemCard (aevalMemAdjoin _ (subringMembership_6 x)) (h d c.1) _)⟩
    · exact ⟨1, one_ne_zero, fun m => by rw [not_not.1 fun n => c ⟨m, n⟩, div_zero]; exact zero_mem _⟩
  choose F h0 hF using this
  refine ⟨∏ d ∈ D, F d, Finset.prod_ne_zero_iff.2 fun d _ => h0 d, fun d m => ?_⟩
  rw [← Finset.prod_erase_mul _ _ m, map_mul, mul_div_assoc]
  exact mul_mem (aevalMemAdjoin _ (subringMembership_6 x) _) (hF d m)

omit [CharZero K] in
theorem conj [IsAlgClosed K] {x : σ → K} {φ : K} (h : φ ∈ subringInProof_15 x) : ∃ s : Finset K, (∀ r ∈ s, r ∈ subringInProof_15 x) ∧
    ∀ (L : Type) [Field L] (j : K →+* L) (ι : L ≃+* L), (∀ i, ι (j (x i)) = j (x i)) → ∃ r ∈ s, j r = ι (j φ) := by
  classical
  obtain ⟨P, finsuppAntidiagIffDegree, e⟩ := subringIffIsIntegralElem.1 h
  have p0 := (finsuppAntidiagIffDegree.map (mvPolynomialInProof_8 x)).ne_zero
  refine ⟨(P.map (mvPolynomialInProof_8 x)).roots.toFinset, fun r hr => subringIffIsIntegralElem.2 ⟨P, finsuppAntidiagIffDegree, by
    rwa [Multiset.mem_toFinset, mem_roots p0, IsRoot, eval_map] at hr⟩, fun L _ j ι hι => ?_⟩
  have z : ((P.map (mvPolynomialInProof_8 x)).map j).IsRoot (ι (j φ)) := by
    have := congrArg ((ι : L →+* L).comp j) e
    rwa [hom_eval₂, map_zero, show ((ι : L →+* L).comp j).comp (mvPolynomialInProof_8 x) = j.comp (mvPolynomialInProof_8 x) from RingHom.ext
      (aevalMemAdjoin (((ι : L →+* L).comp j).eqLocus j) hι), ← eval_map, ← Polynomial.map_map] at this
  obtain ⟨r, hr⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot p0 z
  exact ⟨r, Multiset.mem_toFinset.2 ((mem_roots p0).2 ((isRoot_map_iff j.injective).1 (hr ▸ z))), hr⟩

theorem valuationLePow_3 [IsAlgClosed K] (sh : MvPolynomialTotalDegreeCondition_17) {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x) {F : MvPolynomial (Fin (n + 1)) ℤ}
    (subfieldInProof_4 : F ≠ 0) : ∃ (x' : Fin n → K) (P : Finset K) (y : K) (N : ℕ) (S : Multiset K) (μ ν : ℤ) (k : ℕ), 0 < N ∧
      (∀ i, x' i ∈ subringInProof_15 x) ∧ y ∈ subringInProof_15 x ∧ y ∈ P ∧ (∀ p ∈ P, p ≠ 0 ∧ p - y ∈ subringInProof_15 x') ∧
      (∀ A : Subring K, (∀ i, x' i ∈ A) → y ∈ A → (N : K)⁻¹ ∈ A → ∀ i, x i ∈ A) ∧ (∀ p ∈ S, p ∈ P) ∧ μ ∣ N ∧ ν ∣ N ∧
      μ ^ k * mvPolynomialInProof_8 x F = ν * S.prod := by
  classical
  obtain ⟨c, ν, hValuePos_28, hc, hd, hl, -⟩ := sh _ F subfieldInProof_4
  obtain ⟨Q, hd, hl, ev⟩ : ∃ Q : (MvPolynomial (Fin (n + 1)) ℤ)[X], Q.natDegree = F.totalDegree ∧
      Q.coeff F.totalDegree = .C ν ∧ Q.eval₂ (mvPolynomialInProof_8 fun i => x i - c i * (x 0 / c 0)) (x 0 / c 0) = MvPolynomial.aeval x F :=
    ⟨_, hd, hl, by simpa only [sub_add_cancel] using mvPolynomialIdentity_80 c F (fun i => x i - c i * (x 0 / c 0)) (x 0 / c 0)⟩
  have c0 : (c 0 : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (hc 0).1)
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, ∀ i, x' i = c 0 * x i.succ - c i.succ * x 0 := ⟨_, fun _ => rfl⟩
  have hw : ∀ i, x i - c i * (x 0 / c 0) ∈ subringInProof_12 x' := fun i => aMembership_16 (hc 0).1 (by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [mul_div_cancel₀ _ c0, sub_self, mul_zero]
      exact zero_mem _
    · rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ c0, ← hx']
      exact aMembershipSubringMembershipMem x' i)
  have lc : mvPolynomialInProof_8 (fun i => x i - c i * (x 0 / c 0)) Q.leadingCoeff = ν := by rw [leadingCoeff, hd, hl, eq_intCast, map_intCast]
  have hr : ∀ ρ ∈ (Q.map (mvPolynomialInProof_8 fun i => x i - c i * (x 0 / c 0))).roots, ρ ∈ subringInProof_12 x' := fun ρ h => aMembership_5 hValuePos_28 (aMemO_2.2 fun O a b =>
    lc ▸ (isIntegralIffPolynomial _).1 (RingHom.isIntegralElem_leadingCoeff_mul _ Q ρ ((eval_map _ ρ).symm.trans (isRoot_of_mem_roots h))) O
      (aevalMemAdjoin O fun i => aMemO_2.1 (hw i) O a b))
  rw [← eval_map, (IsAlgClosed.splits _).eval_eq_prod_roots, leadingCoeff_map_of_leadingCoeff_ne_zero _
    (lc ▸ Int.cast_ne_zero.2 hValuePos_28), lc] at ev
  generalize (Q.map (mvPolynomialInProof_8 fun i => x i - c i * (x 0 / c 0))).roots = Z at hr ev
  obtain ⟨M, M0, hM⟩ := valuationIdentity_2 Z.toFinset (fun _ => x') id
  have m0 : (M : K) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have inlInr_2 : 0 < M * c 0 * ν.natAbs := mul_pos (mul_pos M0 (hc 0).1) (Int.natAbs_pos.2 hValuePos_28)
  refine ⟨x', insert (M * x 0) (Z.map fun ρ => M * c 0 * (x 0 / c 0 - ρ)).toFinset, M * x 0, _,
    Z.map fun ρ => M * c 0 * (x 0 / c 0 - ρ), M * c 0, ν, Z.card, inlInr_2, fun i => hx' i ▸ sub_mem
      (mul_mem (natCast_mem _ _) (subringMembership_6 x _)) (mul_mem (natCast_mem _ _) (subringMembership_6 x _)), mul_mem (natCast_mem _ _) (subringMembership_6 x 0),
    Finset.mem_insert_self _ _, fun p hp => ?_, fun A a b d => ?_, fun p h => Finset.mem_insert_of_mem (Multiset.mem_toFinset.2 h),
    by exact_mod_cast dvd_mul_right _ _, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)), ?_⟩
  · obtain rfl | hp := Finset.mem_insert.1 hp
    · exact ⟨mul_ne_zero m0 (hx.ne_zero 0), sub_self (M * x 0) ▸ zero_mem _⟩
    obtain ⟨ρ, h, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hp)
    refine ⟨mul_ne_zero (mul_ne_zero m0 c0) fun e => (subfieldClosureSubfield hx).evalIffFilter subfieldInProof_4 (ev.symm.trans (mul_eq_zero_of_right _
      (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨ρ, h, e⟩)))), ?_⟩
    convert neg_mem (mul_mem (natCast_mem _ (c 0)) (hM ρ (Multiset.mem_toFinset.2 h) (hr ρ h))) using 1
    rw [id]
    field_simp
    ring
  · have x0 : x 0 ∈ A := inv_mul_cancel_left₀ m0 (x 0) ▸ mul_mem (aMembership_23 d inlInr_2 ((dvd_mul_right _ _).mul_right _)) b
    refine Fin.cases x0 fun i => inv_mul_cancel_left₀ c0 (x i.succ) ▸ mul_mem (aMembership_23 d inlInr_2 ((dvd_mul_left _ _).mul_right _)) ?_
    exact sub_add_cancel (c 0 * x i.succ) (c i.succ * x 0) ▸ add_mem (hx' i ▸ a i) (mul_mem (natCast_mem _ _) x0)
  · rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, aevalIdentity_32, ← ev]
    push_cast
    ring

end PureShimura.H.IsPrimeMvPolynomialCondition
