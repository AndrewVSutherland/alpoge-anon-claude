import P.AbcPolynomialMethod.NullSpaceVanishing.DepTotalDegree
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import P.AbcPolynomialMethod.NumberFieldAtomBounds.MonomialMemSubmoduleDep

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable [CardNatAbsCondition]

namespace DivLeDivOfNonnegLeftHQTheory

theorem valueEqZero_128 : intLogHeight 0 = 0 := by simp [intLogHeight]

theorem logBound_44 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    intLogHeight (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have hALeB : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have differentiableOnEqExp : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : intLogHeight (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith

theorem valueEqZero_23 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
    (hL : toAffinePoint_2 ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ CardNatAbsCondition.sz k ∧ 2 / (CardNatAbsCondition.sz k : ℝ) ≤ eCImpl k / k ∧ eCImpl k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((gBImpl (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤
        eCImpl k / k * CardNatAbsCondition.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : eCImpl k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold eCImpl; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have zModCastHom_3 : 24 * (k:ℝ) ^ 3 ≤ CardNatAbsCondition.sz k := by
    exact_mod_cast (show 24 * k ^ 3 ≤ CardNatAbsCondition.sz k by have := CardNatAbsCondition.factorialBound k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

theorem hasDerivAtGtAeval {a τ t e R J : ℝ} (hJImpl : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) hJImpl
  linarith

theorem arrIdentity {a t R J : ℝ} (ht : t = 1) (hJImpl : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hJImpl
  nlinarith

theorem mulBoundInProof_16 {a t R J : ℝ} (ht : t = 1) (hJImpl : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hJImpl
  nlinarith

theorem intermediateFieldBound {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (hJImpl : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith

theorem valuationBound_18 {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q')
    (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (hJImpl : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have hIdealEqPosOfNeZero : 0 < R := by linarith
  have hJ0Impl : 0 ≤ J := by nlinarith
  have hLtOfLtOfLeIdentity_12 : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ hLtOfLtOfLeIdentity_12 hIdealEqPosOfNeZero]; nlinarith
  have h1Impl : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 hJ0Impl
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJ0Impl (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have h6Impl : Q * R ≤ J := by nlinarith
  nlinarith

end DivLeDivOfNonnegLeftHQTheory

end Arithmetic.ConstantTuple.RuleSystem

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable [CardNatAbsCondition]

section arith

theorem factorialBoundLe (k : ℕ) : 2 ≤ CardNatAbsCondition.sz k := by have := CardNatAbsCondition.factorialBound k; omega

theorem powBoundInProof_271 (k : ℕ) : 36 * k ^ 3 ≤ CardNatAbsCondition.sz k := by have := CardNatAbsCondition.factorialBound k; omega

private theorem arithmeticConstantTupleLt (k : ℕ) : (0 : ℝ) < CardNatAbsCondition.sz k := by
  have := factorialBoundLe k
  exact_mod_cast (show 0 < CardNatAbsCondition.sz k by omega)

theorem mulBoundInProof_62 {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / CardNatAbsCondition.sz k ≤ eCImpl k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ CardNatAbsCondition.sz k := by exact_mod_cast powBoundInProof_271 k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hIdealEqPosOfNeZero := arithmeticConstantTupleLt k
  have hk2Impl : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [eCImpl, div_le_div_iff₀ hIdealEqPosOfNeZero hk2Impl]
  nlinarith

theorem valuePos_58 {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < intermediateFieldInProof_2 k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < mvPolynomialGt k := by unfold mvPolynomialGt; positivity
  have he : 0 < eCImpl k := by unfold eCImpl; positivity
  have hc : 0 < mvPolynomialBound k s 1 := by
    unfold mvPolynomialBound
    rw [if_neg one_ne_zero]
    positivity
  unfold intermediateFieldInProof_2
  positivity

end arith

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem oneBound_99 (x : CardZModCondition ι φ s k) (l : ι) : (maxSubgroup x l : ℝ) ≤ 1 := by
  have h2 := factorialBoundLe k
  have hx : (x.1 l : ℕ) < CardNatAbsCondition.sz k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ CardNatAbsCondition.sz k := max_le h2 hx.le
  simp only [maxSubgroup, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (arithmeticConstantTupleLt k)]
  exact_mod_cast hle

private theorem subgroupLeOne (x : CardZModCondition ι φ s k) (l : subgroupInProof ι κ φ s) : (subgroupInProof_14 x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact oneBound_99 x l
  · simp [subgroupInProof_14]
  · simp [subgroupInProof_14]
  · exact oneBound_99 x l
  · simp [subgroupInProof_14]

theorem inlIdentity_20 (x : CardZModCondition ι φ s k) (i : Fin s) (l : ι) : (subgroupInProof_25 κ x i (.inl l) : ℝ) = maxSubgroup x l := by
  have hT : (Sum.inl l : subgroupInProof ι κ φ s) ∈ subgroupInProof_10 κ i := by simp [subgroupInProof_10]
  simp only [subgroupInProof_25, hT, ↓reduceIte]
  rfl

theorem reduceIteLe (x : CardZModCondition ι φ s k) (i : Fin s) (l : subgroupInProof ι κ φ s) :
    (subgroupInProof_25 κ x i l : ℝ) ≤ valuationLtOne_2 (subgroupInProof_10 κ i) l := by
  by_cases h : l ∈ subgroupInProof_10 κ i
  · simp only [subgroupInProof_25, valuationLtOne_2, h, ↓reduceIte]
    exact subgroupLeOne x l
  · simp [subgroupInProof_25, valuationLtOne_2, h]

theorem addIdentity_154 {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : ProjectiveVarietiesCondition dep) :
    asIdealEqP p (fun l => τ l + c) b = asIdealEqP p τ b + c * asIdealEqP p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [asIdealEqP]
  | add a b ha hb =>
    rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
  | single v e =>
    simp only [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
theorem injectiveInProof_53 : Function.Injective (elimInrSubgroup (ι := ι) (κ := κ) (φ := φ) (s := s) n) := by
  intro v w h
  have h' := congrArg (fun u : elimInr (subgroupInProof_11 ι κ φ n s) => u.1) h
  simp only [elimInrSubgroup, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

theorem finsuppMapDomain_2 (ω : subgroupInProof ι κ φ s → ℝ) (b : ProjectiveVarietiesCondition (fun _ : ι => n)) :
    asIdealEqP p ω (Finsupp.mapDomain (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n) b) =
            asIdealEqP p (fun l => ω (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [asIdealEqP]
  | add a b ha hb => rw [Finsupp.mapDomain_add, mLeAdd, mLeAdd, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [asIdealEqP, Finsupp.weight_single]
    rfl

theorem supIdentity_9 {ω : subgroupInProof ι κ φ s → ℝ} {γ : ℝ} {P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)}
    (h : P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (fun l => ω (.inl l)) γ) :
    supIdentity (κ := κ) (φ := φ) (s := s) p n P ∈ submoduleDep p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) ω γ := by
  classical
  refine depIffSupport.2 fun a ha => ?_
  change a ∈ (rename (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective injectiveInProof_53] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [finsuppMapDomain_2]
  exact depIffSupport.1 h b hb

theorem prodMemDep {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ} {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → idealMvPowerSeries K dep), (∀ a, Q a ∈ submoduleDep p dep K ω γ) → ∏ a, Q a ∈ submoduleDep p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using powMemDep (Submodule.zero_mem (submoduleDep p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := mulMemDep (h 0) (prodMemDep m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh

end

theorem ltOfLtOfLeUnfold : CardPrimeCondition_2 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N elimSym_2 hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have hValueEqZero_15 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, hAevalNeZero_6⟩ := elimSym_2
  have hUnfoldIdentity_8 : 0 ≤ subEvalIdentity x i := by unfold subEvalIdentity; positivity
  have hExpIdentity_2 := mulBoundInProof_62 hk
  have he : 0 ≤ eCImpl k := by unfold eCImpl; positivity
  have hfac : ∀ a, supIdentity (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      submoduleDep p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) (fun l => (subgroupInProof_25 κ x i l : ℝ)) (subEvalIdentity x i) := by
    intro a
    apply supIdentity_9
    refine depIffSupport.2 fun b hb => ?_
    have h1 : asIdealEqP p 1 b ≤ k := depIffSupport.1 (hP a).1 b hb
    have h2 : asIdealEqP p τ b ≤ γ i := depIffSupport.1 (hP a).2 b hb
    have hc : 0 ≤ eCImpl k / k + 3 / CardNatAbsCondition.sz k := by unfold eCImpl; positivity
    have h3 : (eCImpl k / k + 3 / CardNatAbsCondition.sz k) * asIdealEqP p 1 b ≤ (eCImpl k / k + 3 / CardNatAbsCondition.sz k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have lamInProof_86 : eCImpl k / k * k = eCImpl k := by field_simp
    have lamInProof_87 : 3 / (CardNatAbsCondition.sz k : ℝ) * k = 3 * k / CardNatAbsCondition.sz k := by ring
    have h4 : (eCImpl k / k + 3 / CardNatAbsCondition.sz k) * k = eCImpl k + 3 * k / CardNatAbsCondition.sz k := by rw [add_mul, lamInProof_86, lamInProof_87]
    have h5 := hAevalNeZero_6 i
    have key : asIdealEqP p (fun l => τ l + (eCImpl k / k + 3 / CardNatAbsCondition.sz k)) b ≤ subEvalIdentity x i := by
      rw [addIdentity_154]
      linarith
    refine (supportIdentitySumLeSumLe (fun l => ?_) b).trans key
    show (subgroupInProof_25 κ x i (.inl l) : ℝ) ≤ _
    rw [inlIdentity_20]
    linarith [(hfτ l).2]
  have hprodImpl := prodMemDep m (fun a => supIdentity (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := SupportMonomialSubsetWeightTheory.qMemDep_2 (reduceIteLe (κ := κ) x i) le_rfl hR
  have hmul := mulMemDep hprodImpl hR'
  have hθ := valuePos_58 s hk
  have hNpos : 0 < N := lt_of_lt_of_le (arithmeticConstantTupleLt k) hN
  have hmgImpl := mul_le_mul_of_nonneg_right hm hUnfoldIdentity_8
  have hNBound_7 := mul_pos hθ hNpos
  refine depIffSupport_4.2 fun a ha => ?_
  have hd := depIffSupport.1 hmul a ha
  unfold intermediateFieldInProof_14
  nlinarith

end Arithmetic.ConstantTuple.RuleSystem

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem

variable [CardNatAbsCondition]

theorem powBoundInProof_257 (k : ℕ) : 100 * k ^ 3 ≤ CardNatAbsCondition.sz k := by have := CardNatAbsCondition.factorialBound k; omega

theorem powPos_5 (k s j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    0 < mvPolynomialBound k s j ∧ 0 ≤ mvPolynomialBound k s (j - 1) ∧ mvPolynomialBound k s (j - 1) ≤ mvPolynomialBound k s j * (1 / (12 * (k : ℝ) ^ 4)) ∧
      0 ≤ intermediateFieldInProof_2 k s ∧ intermediateFieldInProof_2 k s ≤ mvPolynomialBound k s j * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 / (4 * mvPolynomialGt k) := by
    unfold mvPolynomialGt; apply one_div_pos.mpr; nlinarith
  have hr : eCImpl k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold eCImpl; ring
  have h12 : (0 : ℝ) < 12 * (k : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0 : 0 < 1 / (12 * (k : ℝ) ^ 4) := one_div_pos.mpr h12
  have hr1 : 1 / (12 * (k : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h12]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
    linarith
  have hcj : mvPolynomialBound k s j = 1 / (4 * mvPolynomialGt k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - j) := by
    unfold mvPolynomialBound; rw [if_neg (by omega), hr]
  have hc1 : mvPolynomialBound k s 1 = 1 / (4 * mvPolynomialGt k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - 1) := by
    unfold mvPolynomialBound; rw [if_neg (by omega), hr]
  have hcpos : 0 < mvPolynomialBound k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have hMulPosIdentity_3 : 0 < mvPolynomialBound k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have hprev : 0 ≤ mvPolynomialBound k s (j - 1) ∧ mvPolynomialBound k s (j - 1) ≤ mvPolynomialBound k s j * (1 / (12 * (k : ℝ) ^ 4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc' : mvPolynomialBound k s (j - 1) = 1 / (4 * mvPolynomialGt k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - (j - 1)) := by
        unfold mvPolynomialBound; rw [if_neg (by omega), hr]
      have hsj : s - (j - 1) = s - j + 1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0 : mvPolynomialBound k s (j - 1) = 0 := by
        have : j - 1 = 0 := by omega
        rw [this]; unfold mvPolynomialBound; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have intermediateFieldAdjoin_53 : intermediateFieldInProof_2 k s = mvPolynomialBound k s 1 * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
    unfold intermediateFieldInProof_2; rw [← hr]; ring
  have hValuationIdentity_20 : mvPolynomialBound k s 1 ≤ mvPolynomialBound k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, hprev.1, hprev.2, ?_, ?_⟩
  · rw [intermediateFieldAdjoin_53]; exact div_nonneg (mul_nonneg hMulPosIdentity_3.le hr0.le) (by norm_num)
  · rw [intermediateFieldAdjoin_53]
    have := mul_le_mul_of_nonneg_right hValuationIdentity_20 hr0.le
    linarith

theorem addLeS_2 (K R w c e c1 polynomialMvPolynomial mu ga placeMaxMembership S : ℝ) (hK : 1 ≤ K) (hR : 100 * K ^ 3 ≤ R) (hw : 0 ≤ w)
    (hc : c = 12 * K ^ 4 * w) (he : e = 1 / (12 * K ^ 2)) (hC1Nonneg : 0 ≤ c1) (hc1 : c1 ≤ w)
    (hValueNonneg_62 : 0 ≤ polynomialMvPolynomial) (intermediateFieldAdjoin_53 : polynomialMvPolynomial ≤ w / 20) (hmuImpl : mu ≤ (1 + 2 * K) * polynomialMvPolynomial) (hGaNonneg : 0 ≤ ga)
    (hga : ga ≤ K ^ 2 / 4) (hAddBound_25 : placeMaxMembership ≤ ga + 2 * e + 1 / R)
    (hS : (c - 2 * c1 - 4 * polynomialMvPolynomial) * (ga + 1 / K - K ^ 2 * (1 / R)) - K * polynomialMvPolynomial ≤ S) :
    c * placeMaxMembership + mu + polynomialMvPolynomial + c * e ≤ S := by
  subst hc he
  have hK0 : 0 < K := by linarith
  have subgroupInProof_124 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hR0Impl : 0 < R := by linarith
  have hv0Impl : 0 ≤ 1 / R := one_div_nonneg.mpr hR0Impl.le
  have hu1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  have h12 : 12 * K ^ 2 * (1 / (12 * K ^ 2)) = 1 :=
    mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF : 100 * K ^ 3 * (1 / R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR hv0Impl
    have hValueEqZero_16 : R * (1 / R) = 1 := mul_one_div_cancel hR0Impl.ne'
    linarith
  have hExpEqExpLeExp_2 : 0 ≤ K * w := mul_nonneg hK0.le hw
  have hPowEqMulNonneg_3 : 0 ≤ K ^ 3 * w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have hcoordEach := mul_le_mul_of_nonneg_left hF hExpEqExpLeExp_2
  have NumberFieldLamCondition := mul_le_mul_of_nonneg_left hF hPowEqMulNonneg_3
  have E1Impl : K ^ 4 * w * (1 / K) = K ^ 3 * w := by linear_combination (K ^ 3 * w) * hKu
  have E2 : K ^ 4 * w * (1 / (12 * K ^ 2)) = K ^ 2 * w / 12 := by
    linear_combination (K ^ 2 * w / 12) * h12
  have colIdentityMemValuationSubring : c1 * (1 / K) ≤ c1 := mul_le_of_le_one_right hC1Nonneg hu1
  have BinaryPolynomialImpl : polynomialMvPolynomial * (1 / K) ≤ polynomialMvPolynomial := mul_le_of_le_one_right hValueNonneg_62 hu1
  have subIff : 0 ≤ c1 * (K ^ 2 * (1 / R)) := mul_nonneg hC1Nonneg (mul_nonneg (by positivity) hv0Impl)
  have ModelSpecCondition : 0 ≤ polynomialMvPolynomial * (K ^ 2 * (1 / R)) := mul_nonneg hValueNonneg_62 (mul_nonneg (by positivity) hv0Impl)
  have ModelSpecCondition_2 : c1 * ga ≤ w * (K ^ 2 / 4) := mul_le_mul hc1 hga hGaNonneg hw
  have AlgebraicNumbersSubgroupCondition : polynomialMvPolynomial * ga ≤ w / 20 * (K ^ 2 / 4) := mul_le_mul intermediateFieldAdjoin_53 hga hGaNonneg (by linarith)
  have logLeFinrank_2 : K * polynomialMvPolynomial ≤ K * (w / 20) := mul_le_mul_of_nonneg_left intermediateFieldAdjoin_53 hK0.le
  have NumberFieldAlgebraicNumbersCondition_3 : polynomialMvPolynomial ≤ K * polynomialMvPolynomial := le_mul_of_one_le_left hValueNonneg_62 hK
  have hMulEqMulLeMulOfNonnegLeft : 12 * K ^ 4 * w * placeMaxMembership ≤ 12 * K ^ 4 * w * (ga + 2 * (1 / (12 * K ^ 2)) + 1 / R) :=
    mul_le_mul_of_nonneg_left hAddBound_25 (mul_nonneg (by positivity) hw)
  have M0 : K ≤ K ^ 2 := by nlinarith
  have M1Impl : K ^ 2 ≤ K ^ 3 := by nlinarith
  have M2 : K ^ 2 * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right M1Impl hw
  have M3Impl : K * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right (M0.trans M1Impl) hw
  have NumberFieldValuationCondition : w ≤ K ^ 3 * w := le_mul_of_one_le_left hw subgroupInProof_124
  linarith

theorem maxLePow_3 {φ : Type} [Fintype φ] (A : Finset φ) (K c b θ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : b ≤ c) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K) :
    ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ c * K ^ 2 / 3 := by
  have hKc : 0 ≤ K * c := mul_nonneg hK hc
  have htermImpl : ∀ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ 1 / 4 * (K * c) := by
    intro f
    have hG0Impl : (0 : ℝ) ≤ G f := Nat.cast_nonneg _
    have hm : max 0 ((G f : ℝ) * b - 4 * θ) ≤ K * c := by
      apply max_le hKc
      have : (G f : ℝ) * b ≤ (G f : ℝ) * c := mul_le_mul_of_nonneg_left hb hG0Impl
      have : (G f : ℝ) * c ≤ K * c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have hMulNonnegIdentity_6 := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ ∑ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f : φ, 1 / 4 * (K * c) := Finset.sum_le_sum (fun f _ => htermImpl f)
    _ = (Fintype.card φ : ℝ) * (1 / 4 * (K * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (1 / 4 * (K * c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c * K ^ 2 / 3 := by linarith

theorem powLeMax_5 {φ : Type} [Fintype φ] (A : Finset φ) (K R a θ γ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hR0Impl : 0 < R) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K)
    (hA : ∀ f, f ∉ A → G f = 0 ∨ d f < 1 / R)
    (hsum : γ + 1 / K ≤ ∑ f, (G f : ℝ) * d f) :
    a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) := by
  classical
  have hMulDistinct_2 : 0 ≤ K * (1 / R) := mul_nonneg hK (one_div_nonneg.mpr hR0Impl.le)
  have hdA : ∑ f ∈ A, d f ≤ K / 4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f : φ, (1 / 4 : ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ : ℝ) * (1 / 4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K / 4 := by linarith
  have hex : ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K ^ 2 * (1 / R) := by
    have htermImpl : ∀ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K * (1 / R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact hMulDistinct_2
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ ∑ _f ∈ Aᶜ, K * (1 / R) := Finset.sum_le_sum htermImpl
      _ ≤ ∑ _f : φ, K * (1 / R) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hMulDistinct_2)
      _ = (Fintype.card φ : ℝ) * (K * (1 / R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (K * (1 / R)) := mul_le_mul_of_nonneg_right hcard hMulDistinct_2
      _ = K ^ 2 * (1 / R) := by ring
  have hsplit : ∑ f ∈ A, (G f : ℝ) * d f + ∑ f ∈ Aᶜ, (G f : ℝ) * d f = ∑ f, (G f : ℝ) * d f :=
    Finset.sum_add_sum_compl A _
  have hinImpl : γ + 1 / K - K ^ 2 * (1 / R) ≤ ∑ f ∈ A, (G f : ℝ) * d f := by linarith
  have hlowImpl : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) ≤ ∑ f ∈ A,
      d f * max 0 ((G f : ℝ) * a - 4 * θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have hexpImpl : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) =
      a * ∑ f ∈ A, (G f : ℝ) * d f - 4 * θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1 : a * (γ + 1 / K - K ^ 2 * (1 / R)) ≤ a * ∑ f ∈ A, (G f : ℝ) * d f :=
    mul_le_mul_of_nonneg_left hinImpl ha
  have h2 : 4 * θ * ∑ f ∈ A, d f ≤ 4 * θ * (K / 4) := mul_le_mul_of_nonneg_left hdA (by linarith)
  linarith

theorem oneLePow_2 : CardCondition_14 := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ natIdealIdentity_2 hτ hj
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have subgroupInProof_124 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hR : 100 * (k : ℝ) ^ 3 ≤ (CardNatAbsCondition.sz k : ℝ) := by exact_mod_cast powBoundInProof_257 k
  have hR0Impl : (0 : ℝ) < CardNatAbsCondition.sz k := by linarith
  have hRangeMembership : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
  have heC : eCImpl k = 1 / (12 * (k : ℝ) ^ 2) := rfl
  have he0 : 0 ≤ eCImpl k := by rw [heC]; positivity
  have hOneDivIdentity : eCImpl k ≤ 1 / 12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have mvPolynomialOptionEquivPolynomial : eCImpl k / k ≤ 1 / 12 := le_trans (div_le_self he0 hK) hOneDivIdentity
  have hMulEqMulNonneg_9 : 0 ≤ eCImpl k / k := div_nonneg he0 hK0.le
  have hZModIdentity_12 : ∀ j, j < s → ∑ f, (g j f : ℝ) * natIdealIdentity_2 j f ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f : ℝ) * natIdealIdentity_2 j f ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
          Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) := mul_le_mul_of_nonneg_right hRangeMembership (by positivity)
      _ = (k : ℝ) ^ 2 / 4 := by ring
  have hCardIdentity_22 : ∀ j, j < s → γ j ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := hZModIdentity_12 j hj'
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have cardLeOfAddLeRight : ∀ l, ⌈(τ l + eCImpl k / k) * (CardNatAbsCondition.sz k : ℝ)⌉₊ < CardNatAbsCondition.sz k := by
    intro l
    have hy0 : 0 ≤ (τ l + eCImpl k / k) * (CardNatAbsCondition.sz k : ℝ) := mul_nonneg (by linarith [(hτ l).1]) hR0Impl.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (τ l + eCImpl k / k) * (CardNatAbsCondition.sz k : ℝ) ≤ (1 / 4 + 1 / 12) * (CardNatAbsCondition.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) hR0Impl.le
    have h3 : (⌈(τ l + eCImpl k / k) * (CardNatAbsCondition.sz k : ℝ)⌉₊ : ℝ) < CardNatAbsCondition.sz k := by linarith
    exact_mod_cast h3
  have hgq : ∀ i : Fin s, ⌈(γ i + 2 * eCImpl k) * (CardNatAbsCondition.sz k : ℝ)⌉₊ ≤ k * k * CardNatAbsCondition.sz k := by
    intro i
    have hIsLtIdentity := hCardIdentity_22 i i.isLt
    have hValueNonneg_24 := (hj i i.isLt).2.1
    have hy0 : 0 ≤ (γ i + 2 * eCImpl k) * (CardNatAbsCondition.sz k : ℝ) := mul_nonneg (by linarith) hR0Impl.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (γ i + 2 * eCImpl k) * (CardNatAbsCondition.sz k : ℝ) ≤ ((k : ℝ) ^ 2 / 4 + 1 / 6) * (CardNatAbsCondition.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hR0Impl.le
    have h4 : (CardNatAbsCondition.sz k : ℝ) ≤ (k : ℝ) ^ 2 * (CardNatAbsCondition.sz k : ℝ) := le_mul_of_one_le_left hR0Impl.le hK2
    have h3 : (⌈(γ i + 2 * eCImpl k) * (CardNatAbsCondition.sz k : ℝ)⌉₊ : ℝ) ≤ ((k * k * CardNatAbsCondition.sz k : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  refine ⟨(fun l => ⟨⌈(τ l + eCImpl k / k) * (CardNatAbsCondition.sz k : ℝ)⌉₊, cardLeOfAddLeRight l⟩,
      fun i => ⟨⌈(γ i + 2 * eCImpl k) * (CardNatAbsCondition.sz k : ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩,
      fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1 / (CardNatAbsCondition.sz k : ℝ) ≤ natIdealIdentity_2 i f)), ?_, ?_, ?_⟩

  · unfold MaxSubgroupCondition
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0 : 0 ≤ (τ l + eCImpl k / k) * (CardNatAbsCondition.sz k : ℝ) :=
          mul_nonneg (by linarith [(hτ l).1]) hR0Impl.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l + eCImpl k / k) * (CardNatAbsCondition.sz k : ℝ))
      have h3 : (τ l + eCImpl k / k + 3 / (CardNatAbsCondition.sz k : ℝ)) * (CardNatAbsCondition.sz k : ℝ) =
          (τ l + eCImpl k / k) * (CardNatAbsCondition.sz k : ℝ) + 3 := by
        rw [add_mul, div_mul_cancel₀ (3 : ℝ) hR0Impl.ne']
      unfold maxSubgroup
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ hR0Impl]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ hR0Impl, h3]
        apply max_le <;> linarith
    · intro i
      unfold subEvalIdentity
      dsimp only
      rw [le_div_iff₀ hR0Impl]
      exact Nat.le_ceil _
  · unfold FilterExpCondition_3
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      unfold intermediateFieldInProof_14 maxIntermediateField maxInProof_7 subEvalIdentity
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hValueNonneg_36, hByIdentity_20, hValuePos_26, hEmbeddingEqNormEmbeddingLeHouse⟩ := powPos_5 k s (↑i + 1) hk (by omega) (by omega)
      have h12 : 12 * (k : ℝ) ^ 4 * (1 / (12 * (k : ℝ) ^ 4)) = 1 :=
        mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw : 0 ≤ mvPolynomialBound k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) :=
        mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc : mvPolynomialBound k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) ≤ mvPolynomialBound k s (↑i + 1) * (1 / 12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
        linarith
      have hmuImpl : intermediateFieldIoc k s (↑i + 1) ≤ (1 + 2 * (k : ℝ)) * intermediateFieldInProof_2 k s := by
        unfold intermediateFieldIoc
        have : ((s - (↑i + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - (↑i + 1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) hValuePos_26
      have hAddBound_25 : (⌈(γ ↑i + 2 * eCImpl k) * (CardNatAbsCondition.sz k : ℝ)⌉₊ : ℝ) / (CardNatAbsCondition.sz k : ℝ) ≤
          γ ↑i + 2 * eCImpl k + 1 / (CardNatAbsCondition.sz k : ℝ) := by
        have h5 : (γ ↑i + 2 * eCImpl k + 1 / (CardNatAbsCondition.sz k : ℝ)) * (CardNatAbsCondition.sz k : ℝ) =
            (γ ↑i + 2 * eCImpl k) * (CardNatAbsCondition.sz k : ℝ) + 1 := by
          linear_combination one_div_mul_cancel hR0Impl.ne'
        rw [div_le_iff₀ hR0Impl, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) hR0Impl.le)).le
      refine addLeS_2 (k : ℝ) (CardNatAbsCondition.sz k : ℝ) (mvPolynomialBound k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4))) _ _
        (mvPolynomialBound k s (↑i + 1 - 1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-mvPolynomialBound k s (↑i + 1)) * h12) heC hValueNonneg_36 hByIdentity_20 hValuePos_26 hEmbeddingEqNormEmbeddingLeHouse hmuImpl hi.2.1
        (hCardIdentity_22 i i.isLt) hAddBound_25 ?_
      refine powLeMax_5 _ (k : ℝ) (CardNatAbsCondition.sz k : ℝ) _ (intermediateFieldInProof_2 k s) (γ ↑i) (fun f => g ↑i f)
        (fun f => natIdealIdentity_2 ↑i f) hK0.le hR0Impl (by linarith) hValuePos_26 hRangeMembership (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and,
        not_le] at hf
      by_cases hg : g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      unfold maxIntermediateField maxInProof_7
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hValueNonneg_36, -, hValuePos_26, -⟩ := powPos_5 k s (↑i + 1) hk (by omega) (by omega)
      have hb : mvPolynomialBound k s (↑i + 1) - 2 * mvPolynomialBound k s (↑i + 1 - 1) - 4 * intermediateFieldInProof_2 k s ≤ mvPolynomialBound k s (↑i + 1) := by
        linarith
      exact maxLePow_3 _ (k : ℝ) (mvPolynomialBound k s (↑i + 1)) _ (intermediateFieldInProof_2 k s) (fun f => g ↑i f)
        (fun f => natIdealIdentity_2 ↑i f) hK0.le hcpos.le hb hValuePos_26 hRangeMembership
        (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩) (fun f => by exact_mod_cast (hi.1 f).1)
  · intro i f
    simp only [decide_eq_true_eq]

end Arithmetic.ConstantTuple.RuleSystem

end

end
