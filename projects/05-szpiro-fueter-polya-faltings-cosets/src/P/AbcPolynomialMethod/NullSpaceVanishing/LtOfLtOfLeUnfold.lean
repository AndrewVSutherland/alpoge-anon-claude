import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTupleCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import P.AbcPolynomialMethod.NumberFieldAtomBounds.MonomialMemSubmoduleDep

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section arith

theorem factorialBoundLe (k : ℕ) : 2 ≤ constantSizeC k := by
  unfold constantSizeC
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem powBoundInProof_271 (k : ℕ) : 36 * k ^ 3 ≤ constantSizeC k := by
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h3 : k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left h1.le 3
  have expInProof_148 : 2 ^ (k + 4) = 16 * 2 ^ k := by ring
  have h4 : 6 + 3 * k ≤ 2 ^ (k + 4) := by omega
  have h5 : 2 ^ (k + 4) ≤ 2 ^ 2 ^ (k + 4) := Nat.lt_two_pow_self.le
  unfold constantSizeC
  calc 36 * k ^ 3 ≤ 2 ^ 6 * (2 ^ k) ^ 3 := Nat.mul_le_mul (by norm_num) h3
    _ = 2 ^ (6 + 3 * k) := by ring
    _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) (h4.trans h5)

private theorem arithmeticConstantTupleLt (k : ℕ) : (0 : ℝ) < constantSizeC k := by
  have := factorialBoundLe k
  exact_mod_cast (show 0 < constantSizeC k by omega)

theorem mulBoundInProof_62 {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / constantSizeC k ≤ eCImpl k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ constantSizeC k := by exact_mod_cast powBoundInProof_271 k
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
  have hx : (x.1 l : ℕ) < constantSizeC k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ constantSizeC k := max_le h2 hx.le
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
    asIdealEqP p ω (Finsupp.mapDomain (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n) b) = asIdealEqP p (fun l => ω (.inl l)) b := by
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
    have hc : 0 ≤ eCImpl k / k + 3 / constantSizeC k := by unfold eCImpl; positivity
    have h3 : (eCImpl k / k + 3 / constantSizeC k) * asIdealEqP p 1 b ≤ (eCImpl k / k + 3 / constantSizeC k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have lamInProof_86 : eCImpl k / k * k = eCImpl k := by field_simp
    have lamInProof_87 : 3 / (constantSizeC k : ℝ) * k = 3 * k / constantSizeC k := by ring
    have h4 : (eCImpl k / k + 3 / constantSizeC k) * k = eCImpl k + 3 * k / constantSizeC k := by rw [add_mul, lamInProof_86, lamInProof_87]
    have h5 := hAevalNeZero_6 i
    have key : asIdealEqP p (fun l => τ l + (eCImpl k / k + 3 / constantSizeC k)) b ≤ subEvalIdentity x i := by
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

end Arithmetic.ConstantTuple
