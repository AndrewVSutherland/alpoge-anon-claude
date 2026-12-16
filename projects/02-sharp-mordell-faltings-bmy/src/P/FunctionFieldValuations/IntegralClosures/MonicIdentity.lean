import P.FunctionFieldValuations.IntegralClosures.ExistsIdealIsPrime

noncomputable section
namespace Arithmetic.FunctionFieldValuations.PowerBasisBivariateTheory
open AlgebraicFunctionFields.V Polynomial Module IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem coeffMemDep {R : Subring K} {p q : K[X]} (hp : ∀ n, p.coeff n ∈ R) (hq : ∀ n, q.coeff n ∈ R) :
    ∀ n, (p * q).coeff n ∈ R := fun n => by
  rw [coeff_mul]
  exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hp _) (hq _)

theorem coeffMemDep_3 {R : Subring K} {ι : Type} (s : Finset ι) (p : ι → K[X])
    (hp : ∀ i ∈ s, ∀ n, (p i).coeff n ∈ R) : ∀ n, (∏ i ∈ s, p i).coeff n ∈ R := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; rw [Finset.prod_empty, coeff_one]; split_ifs <;> simp [R.one_mem, R.zero_mem]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeffMemDep (hp a (Finset.mem_insert_self a s))
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))

theorem polynomialMemR {R : Subring K} {a : K} (ha : a ∈ R) : ∀ n, (X - Polynomial.C a).coeff n ∈ R := by
  intro n
  rw [coeff_sub, coeff_X, coeff_C]
  split_ifs
  all_goals first
    | exact R.sub_mem R.one_mem ha
    | exact R.sub_mem R.one_mem R.zero_mem
    | exact R.sub_mem R.zero_mem ha
    | exact R.sub_mem R.zero_mem R.zero_mem

theorem derivativeMemR_2 {R : Subring K} {G : K[X][Y]} (hG : ∀ i j, (G.coeff i).coeff j ∈ R) :
    ∀ i j, ((derivative G).coeff i).coeff j ∈ R := fun i j => by
  rw [coeff_derivative, show ((i : K[X]) + 1) = Polynomial.C ((i : K) + 1) by simp, coeff_mul_C]
  exact R.mul_mem (hG _ _) (R.add_mem (natCast_mem R _) R.one_mem)

variable [IsAlgClosed K] [CharZero K] [submoduleInProof_4 K L]

theorem monicIdentity_4 (h : ContractDataContractData) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    {Q : Fin m → valuationSubringInProof K L} (ν : ValuationSubringTranscendentalPair W f Q) (hν : ν.ContinuousOnClosedBallCondition) (d : Derivation K L L) (C : Dv K L)
    (hd : d ≠ 0) (hC : ValuationSubringValuationIdentity d C) (k : ℕ) (η : L) (hη : MonicSubalgebraMetricCondition W d k (C + ∑ j, mvPolynomialEqAeval (Q j)) f η)
    (B : PowerBasis K⟮f⟯ L) (D : K[X]) (hz : B.gen ∈ subringInProof_23 W.toSubring f) (hDW : ∀ n, D.coeff n ∈ W)
    (hValuationEqOne : W.valuation D.leadingCoeff = 1)
    (hDeq : aeval f D = ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L)) :
    ∃ (c : EtaleCoordinates K L m) (p : K[X]), c.φ = f ∧ p.Monic ∧ c.h = Polynomial.C p ∧ c.AlgebraMapHahnSeriesCondition W ⊤ ∧
      c.ValuationCondition W.toSubring Q ∧ SubringCondition_4 (c.ring W.toSubring) (η / c.valuationBound_8 Q d ^ k) := by
  classical
  have hf := ν.tr
  have := finiteDimensionalInProof hf
  have hc := h.closure K L W hW f hf
  have hb := h.basic K L W hW
  have hNeInProof := hc.2.1
  have hc4Impl := hc.2.2.2.1
  have complexInProof_9 := hc.2.2.2.2.1
  have hbV := hb.2.2.1
  clear hc hb
  obtain ⟨G, monicInProof_33, hAevalNeZero_5, hGEqMvPolynomial⟩ := monicEqMinpoly h W hW hf hz
  have hQ := rangeIffComap h W hW ν hν
  have hu0 : D.leadingCoeff ≠ 0 := fun e => by simp [e] at hValuationEqOne
  have hElimInrIdentity : D.leadingCoeff⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, hValuationEqOne, inv_one])
  obtain ⟨p, hSpanIdentity⟩ : ∃ p : K[X], p = Polynomial.C D.leadingCoeff⁻¹ * D *
      ∏ j, (X - Polynomial.C ((Q j).ev f)) := ⟨_, rfl⟩
  have hpmImpl : p.Monic := by
    rw [hSpanIdentity]
    refine Monic.mul ?_ (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _)
    exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hu0)
  have hpW : ∀ n, p.coeff n ∈ W.toSubring := by
    rw [hSpanIdentity]
    refine coeffMemDep (coeffMemDep (fun n => ?_) fun n => hDW n)
      (coeffMemDep_3 _ _ fun j _ => polynomialMemR (hQ j).2)
    rw [coeff_C]
    split_ifs
    exacts [hElimInrIdentity, W.zero_mem]
  let c : EtaleCoordinates K L m := ⟨f, B.gen, G, Polynomial.C p, none⟩
  have hh : c.val c.h = aeval f p := polynomialEqAeval_10 c p
  have hpf0 : aeval f p ≠ 0 := fun e => hf ⟨p, hpmImpl.ne_zero, e⟩
  have hAevalEqAlgebraMap_19 : aeval f p = algebraMap K L D.leadingCoeff⁻¹ * aeval f D *
      ∏ j, (f - algebraMap K L ((Q j).ev f)) := by
    simp [hSpanIdentity, map_prod]
  have hP0 : ∏ j, (f - algebraMap K L ((Q j).ev f)) ≠ 0 := fun e => hpf0 (by rw [hAevalEqAlgebraMap_19, e, mul_zero])
  have hD0 : aeval f D ≠ 0 := fun e => hpf0 (by rw [hAevalEqAlgebraMap_19, e, mul_zero, zero_mul])
  have hu' : algebraMap K L D.leadingCoeff⁻¹ ≠ 0 := by simpa using hu0
  have hAlgebraMapEqBy_13 : ∀ R : Subring K, (aeval f p)⁻¹ ∈ c.ring R := fun R => by
    rw [← hh]
    exact genMembership (by simp)
  have hHahnSeriesIdentity_2 : ∀ R : Subring K, W.toSubring ≤ R → (aeval f D)⁻¹ ∈ c.ring R := fun R hR => by
    have e : (aeval f D)⁻¹ = algebraMap K L D.leadingCoeff⁻¹ * (∏ j, (f - algebraMap K L ((Q j).ev f))) *
        (aeval f p)⁻¹ := by
      rw [hAevalEqAlgebraMap_19]
      field_simp
      rw [div_self (by simpa using hu0)]
    rw [e]
    refine Subring.mul_mem _ (Subring.mul_mem _ (algebraMapMemGen (hR hElimInrIdentity)) (Subring.prod_mem _ fun j _ =>
      Subring.sub_mem _ (genMembership (Set.mem_insert _ _)) (algebraMapMemGen (hR (hQ j).2)))) (hAlgebraMapEqBy_13 R)
  have hpowImpl : ∀ i : ℕ, B.gen ^ i ∈ subringInProof_23 W.toSubring f := fun i => Subring.pow_mem _ hz i
  have hWT : ∀ y, y ∈ subringInProof_23 W.toSubring f → y ∈ subringInProof_23 (⊤ : Subring K) f := fun y hy => ((complexInProof_9 y).1 hy).1
  have hdisc : ∀ R : Subring K, W.toSubring ≤ R →
      ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L)⁻¹ ∈ c.ring R := fun R hR => hDeq ▸ hHahnSeriesIdentity_2 R hR
  have hSubringToSubring : ∀ R : Subring K, W.toSubring ≤ R → ∀ y,
      (∀ i : Fin B.dim, ((Algebra.trace K⟮f⟯ L (y * B.gen ^ (i : ℕ)) : K⟮f⟯) : L) ∈ gen R {f}) →
        y ∈ c.ring R := fun R hR y hy =>
    yMembership_19 B R c rfl rfl (hdisc R hR) (fun i j => genBound_2 hR le_rfl
      (isIntegralEqAeval h W hW hf (Subring.mul_mem _ (hpowImpl _) (hpowImpl _)))) hy
  have hToSubringIdentity_6 : ∀ y ∈ subringInProof_23 W.toSubring f, y ∈ c.ring W.toSubring := fun y hy =>
    hSubringToSubring _ le_rfl y fun i => isIntegralEqAeval h W hW hf (Subring.mul_mem _ hy (hpowImpl _))
  have hTopIdentity_55 : ∀ y ∈ subringInProof_23 (⊤ : Subring K) f, y ∈ c.ring ⊤ := fun y hy =>
    hSubringToSubring _ le_top y fun i => traceMemGen h hf (Subring.mul_mem _ hy (hWT _ (hpowImpl _)))
  have hDerivativeEqAeval : c.val (derivative G) = aeval B.gen (derivative (minpoly K⟮f⟯ B.gen)) := by
    rw [aevalEqC, ← Polynomial.derivative_map, hGEqMvPolynomial, Polynomial.derivative_map, eval_map_algebraMap]
  have hg'inv : ∀ R : Subring K, W.toSubring ≤ R → (c.val (derivative G))⁻¹ ∈ c.ring R :=
    fun R hR => hSubringToSubring R hR _ fun i => by
      rw [hDerivativeEqAeval, traceEqDim B i]
      split_ifs
      · simp
      · simp
  have hDerivativeIdentity_15 : c.val (derivative G) ∈ c.ring W.toSubring := aevalAevalMemGen c (derivativeMemR_2 hAevalNeZero_5)
  have hHgIdentity : c.val (derivative G) ≠ 0 := by
    rw [hDerivativeEqAeval]
    exact (Algebra.IsSeparable.isSeparable K⟮f⟯ B.gen).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have oneLeExpExp : c.val c.G = 0 := by
    change c.val G = 0
    rw [aevalEqC]
    change (G.map (aeval f).toRingHom).eval B.gen = 0
    rw [hGEqMvPolynomial, eval_map_algebraMap, minpoly.aeval]
  have hpV : ∀ V ∈ isReducedCompleteOrthogonal W f, aeval f p ∈ V.V := fun V hV => ((hbV V).2.2.2 f hV).2 p |>.2 hpW
  have hvalImpl : ∀ x : L, (∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V) →
      (∀ P : valuationSubringInProof K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 x ≤ 1) → x ∈ c.ring W.toSubring := by
    intro x hxV hxP
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Subring.zero_mem _
    obtain ⟨S, hS⟩ : ∃ S : Finset (valuationSubringInProof K L), ∀ P : valuationSubringInProof K L, P.1 (aeval f p) ≠ 1 → P ∈ S :=
      ⟨(rangeStep_2 hpf0).toFinset, fun P hP =>
        (Set.Finite.mem_toFinset _).2 (show P ∈ {P : valuationSubringInProof K L | P.1 (aeval f p) ≠ 1} from hP)⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.sup fun P => (-P.valuationIdentity x).toNat := ⟨_, rfl⟩
    have hy : aeval f p ^ n * x ∈ subringInProof_23 W.toSubring f := by
      refine (complexInProof_9 _).2 ⟨(hc4Impl _).2 fun P hP => ?_, fun V hV =>
        Subring.mul_mem _ (Subring.pow_mem _ (hpV V hV) _) (hxV V hV)⟩
      by_cases hP1 : P.1 (aeval f p) = 1
      · rw [map_mul, map_pow, hP1, one_pow, one_mul]
        exact hxP P hP hP1
      · have hpP : P.1 (aeval f p) < 1 := lt_of_le_of_ne (aevalLeOne P hP p) hP1
        have h1 : 0 < P.valuationIdentity (aeval f p) := (P.valuationIdentityPos hpf0).2 hpP
        have h2 : (-P.valuationIdentity x).toNat ≤ n := hn ▸ Finset.le_sup (f := fun P => (-P.valuationIdentity x).toNat) (hS P hP1)
        rw [← P.vAddIffValuation, P.orderIdentity_2 (pow_ne_zero _ hpf0) hx0, ← zpow_natCast, P.valuationIdentityIdentity]
        have h3 : ((-P.valuationIdentity x).toNat : ℤ) ≤ n := by exact_mod_cast h2
        have h4 : -P.valuationIdentity x ≤ ((-P.valuationIdentity x).toNat : ℤ) := Int.self_le_toNat _
        nlinarith
    have e : x = aeval f p ^ n * x * ((aeval f p)⁻¹) ^ n := by
      rw [mul_comm (aeval f p ^ n), mul_assoc, ← mul_pow, mul_inv_cancel₀ hpf0, one_pow, mul_one]
    rw [e]
    exact Subring.mul_mem _ (hToSubringIdentity_6 _ hy) (Subring.pow_mem _ (hAlgebraMapEqBy_13 _) _)
  have hreg : ∀ P : valuationSubringInProof K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → ∀ y ∈ c.ring ⊤, P.1 y ≤ 1 := by
    intro P hP hP1 y hy
    have hle : c.ring ⊤ ≤ P.1.valuationSubring.toSubring := by
      refine genBound.2 ⟨fun a _ => algebraMapLeOne P a, fun y hy => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hP
      · exact (hc4Impl _).1 (hWT _ hz) P hP
      · change P.1 (c.val c.h)⁻¹ ≤ 1
        rw [hh, map_inv₀, hP1, inv_one]
    exact hle hy
  have hHg'inv : d f ≠ 0 := evalNeZero_4 hd hf
  have hValuationSubringAeval : ∀ P : valuationSubringInProof K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 (d f) = P.1 (d P.u) := by
    intro P hP hP1
    obtain ⟨w, hw, hw1⟩ := existsIdealIsPrime_2 h hf P hP
    have hDistBound_9 := topMembership_6 c d hHg'inv oneLeExpExp hHgIdentity (hg'inv ⊤ le_top) w (hTopIdentity_55 w hw)
    have e : d w = d w / d f * d f := (div_mul_cancel₀ _ hHg'inv).symm
    have h1 : P.1 (d w) ≤ P.1 (d f) := by
      rw [e, map_mul]
      exact mul_le_of_le_one_left' (hreg P hP hP1 _ hDistBound_9)
    have h2 := (isSeparableMapDivNe hd P hw1).2
    exact le_antisymm (evalLeAevalIdentity d P hP) (h2 ▸ h1)
  have hoff : ∀ j, (Q j).1 (aeval f p) < 1 := by
    intro j
    rw [hAevalEqAlgebraMap_19, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_mul, map_mul]
    have h1 := (Q j).specMapIdentity (hQ j).1
    have h2 : (Q j).1 (∏ i ∈ Finset.univ.erase j, (f - algebraMap K L ((Q i).ev f))) ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one fun i _ => (Q j).1.map_sub_le (hQ j).1 (algebraMapLeOne _ _)
    have h3 : (Q j).1 (algebraMap K L D.leadingCoeff⁻¹) * (Q j).1 (aeval f D) ≤ 1 :=
      mul_le_one' (algebraMapLeOne _ _) (aevalLeOne _ (hQ j).1 D)
    exact ((mul_le_of_le_one_left' h3).trans (mul_le_of_le_one_right' h2)).trans_lt h1
  obtain ⟨valueEqZero_27, hV0⟩ := hNeInProof
  have hPowDistinct_21 : η / d f ^ k ≠ 0 := fun e => by simpa [e] using hη.1 valueEqZero_27 hV0
  have hValueNonneg_21 : η ≠ 0 := fun e => hPowDistinct_21 (by rw [e, zero_div])
  have hPowIdentity_594 : ∀ V ∈ isReducedCompleteOrthogonal W f, η / d f ^ k ∈ V.V ∧ (η / d f ^ k)⁻¹ ∈ V.V := fun V hV =>
    ⟨(V.V.valuation_le_one_iff _).1 (hη.1 V hV).le,
      (V.V.valuation_le_one_iff _).1 (by rw [map_inv₀, hη.1 V hV, inv_one])⟩
  have hPowIdentity_862 : ∀ P : valuationSubringInProof K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 (η / d f ^ k) = 1 := by
    intro P hP hP1
    have hPQ : ∀ j, Q j ≠ P := fun j e => (hoff j).ne (e ▸ hP1)
    have ho : P.valuationIdentity η = k * P.valuationIdentity (d P.u) := by
      rw [hη.2 P hP]
      simp [hPQ, hC P]
    have hdfImpl : P.valuationIdentity (d f) = P.valuationIdentity (d P.u) := by simp [valuationSubringInProof.valuationIdentity, hValuationSubringAeval P hP hP1]
    have e : η = η / d f ^ k * d f ^ (k : ℤ) := by
      rw [zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ hHg'inv)]
    have hPrimrecSuccIdentity_2 : P.valuationIdentity (η / d f ^ k) = 0 := by
      have := congrArg P.valuationIdentity e
      rw [P.orderIdentity_2 hPowDistinct_21 (zpow_ne_zero _ hHg'inv), P.valuationIdentityIdentity, hdfImpl, ho] at this
      linarith
    rw [P.subtypeIdentity hPowDistinct_21, hPrimrecSuccIdentity_2, neg_zero, WithZero.exp_zero]
  have hToSubringIdentity_2 : η / d f ^ k ∈ c.ring W.toSubring := hvalImpl _ (fun V hV => (hPowIdentity_594 V hV).1)
    fun P hP hP1 => (hPowIdentity_862 P hP hP1).le
  have hToSubringIdentity_3 : (η / d f ^ k)⁻¹ ∈ c.ring W.toSubring := hvalImpl _ (fun V hV => (hPowIdentity_594 V hV).2)
    fun P hP hP1 => by rw [map_inv₀, hPowIdentity_862 P hP hP1, inv_one]
  have differentiableOnEqExp : c.valuationBound_8 Q d = d f / c.val (derivative G) := by
    simp [EtaleCoordinates.valuationBound_8, EtaleCoordinates.existsMvPolynomialAeval_2, c]
  have e : η / c.valuationBound_8 Q d ^ k = η / d f ^ k * c.val (derivative G) ^ k := by
    rw [differentiableOnEqExp, div_pow, div_div_eq_mul_div, mul_div_right_comm]
  have hdegImpl : G.natDegree = finrank K⟮f⟯ L := by
    have h1 : (G.map (aeval f).toRingHom).natDegree = G.natDegree :=
      natDegree_map_eq_of_injective (transcendental_iff_injective.1 hf) G
    rw [← h1, hGEqMvPolynomial, natDegree_map, B.natDegree_minpoly, B.finrank]
  have htop : K⟮f, B.gen⟯ = ⊤ := by
    have h1 : K⟮f⟯⟮B.gen⟯ = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Algebra.adjoin K⟮f⟯ {B.gen} := by rw [B.adjoin_gen_eq_top]; trivial
      exact IntermediateField.algebra_adjoin_le_adjoin _ _ hx
    rw [← adjoin_simple_adjoin_simple, h1, IntermediateField.restrictScalars_top]
  refine ⟨c, p, rfl, hpmImpl, rfl, ⟨hz, fun y hy => hToSubringIdentity_6 y hy, fun _ _ => trivial⟩, ?_, ?_⟩
  · refine ⟨hf, monicInProof_33, hdegImpl, oneLeExpExp, htop, fun i j => ⟨hAevalNeZero_5 i j, ?_⟩, hh ▸ hpf0,
      ⟨derivative G, Set.mem_insert_of_mem _ (Set.mem_insert _ _), hHgIdentity, hDerivativeIdentity_15, hg'inv _ le_rfl⟩,
      fun j _ => Or.inr (hh ▸ hoff j),
      fun j hj => absurd hj (by simp [c])⟩
    change ((Polynomial.C p).coeff i).coeff j ∈ W.toSubring
    rw [coeff_C]
    split_ifs
    exacts [hpW j, W.zero_mem]
  · rw [e]
    refine ⟨mul_ne_zero hPowDistinct_21 (pow_ne_zero _ hHgIdentity), Subring.mul_mem _ hToSubringIdentity_2 (Subring.pow_mem _ hDerivativeIdentity_15 _), ?_⟩
    rw [mul_inv, ← inv_pow]
    exact Subring.mul_mem _ hToSubringIdentity_3 (Subring.pow_mem _ (hg'inv _ le_rfl) _)

end Arithmetic.FunctionFieldValuations.PowerBasisBivariateTheory
