import P.SpecialClosureComplexity.AdicCongruenceSubgroups.UniformPointsMax
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix NumberField
open E (snocLast PushLamCondition)
open SpecialClosureComplexity (EvalElimCondition DimFinrankCondition KeepKeepData SubalgebraEndIdemSupportIdentityData MatrixSubmoduleCondition_6 MvPolynomialEvalCondition_6)
open W (IsStarProjectionCondition)
theorem uniformPointsMax_2 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.SizedImpl Dt] [SizedSubringUnivDescPochhammerClass] (uniformPoints_32 : PureShimura.AdicIndexBounds.T.MvPolynomialTotalDegreeCondition_3) (factorizationInProof_5 : MatrixSubalgebraCondition) (hF : SubringCondition_3) : PureShimura.AdicIndexBounds.T.SubalgebraFactorialCondition := by
  intro D D'
  obtain ⟨c₀, hc₀⟩ := uniformPoints_32 D.n D'.n
  refine ⟨max c₀ 2, fun c hc => ?_⟩
  have c2 : 2 ≤ c := le_of_max_le_right hc
  obtain ⟨C, hC⟩ := hc₀ c (le_of_max_le_left hc)
  obtain ⟨T', hT'⟩ : ∃ T' : ℕ, T' = (2 * c + 1) ^ D.n * ((2 * c + 1) ^ D.n * (D.n * (D.n * ((2 * c + 1) ^ D.n * 2)))) :=
    ⟨_, rfl⟩
  have hRelativeInequalityAtIdentity_5 := PureShimuraBounds.T.IteratedSizeBoundAt.differentiableOnGtEval hT'.le
  refine ⟨2 * c * C + 8 * c ^ 2 * T', fun i q s => ?_⟩
  classical
  beta_reduce
  have hq : 0 < q := s.rtImpl.1.pt.2.1
  have hN : IsLeast {N | MatrixSubmoduleCondition_6 i.ψ (i.p * i.p') N} i.N := s.hy.2.2.2.2.2.2.2.2
  have inlInr : i.N ≠ 0 := hN.1.1.ne'
  have frInProof_2 : FiniteDimensional ℚ s.L := s.rtImpl.1.pt.2.2.1
  have hFiniteDimensionalIdentity_5 : FiniteDimensional ℚ s.L' := s.rtImpl.2.1.pt.2.2.1
  have hdegImpl : Module.finrank ℚ ↥(s.L ⊔ s.L') ≤ c := s.rtImpl.2.2
  have hAlgebraMapIdentity_25 : ∀ a b, i.ψ a b ∈ s.L := fun a b => (inf_le_left : s.L ⊓ i.F ≤ s.L) (s.fl.2.2.2.2.1 a b)
  obtain ⟨hPderivIdentity_2, -, hDetBound_2, hSingleEqFinsupp, -⟩ := s.detBound.1.mu
  let ContainsSpecialLinearImpl : Finset PrImpl := (i.N.primeFactors.subtype Nat.Prime).filter
    (fun l => 2 * c * C * q.factorization l < i.N.factorization l)
  have key : ∀ l : PrImpl, ∃ (v : valuationSubringInProof l) (h x E F hw : MatrixMvPolynomialCondition D.n ℂ) (B : Prop) (r : ℝ) (a : ℕ), l ∈ ContainsSpecialLinearImpl →
      (isKillingDistinct D.L ℂ).det ≠ 0 ∧ TotalDegreeValuationSubringCondition s.R (integralBound i.divisorsInProof_3) c i.e s.μ h x E F hw B ∧
      (¬ l.1 ∣ i.p * i.p' ∧ 0 < a ∧ l.1 ^ a ∣ i.N ∧ 0 < r ∧ r * l.1 ^ (2 * a - 2) < 1 ∧ r ^ c ^ 3 * l.1 ^ a ≤ 1 ∧
        FiltrationStabilizerIndexBound D.L v.toVal (integralBound i.𝔱) c i.e i.ψ h hw r) ∧
      i.N.factorization l ≤ 2 * c * C * q.factorization l + 8 * c ^ 2 * a := by
    intro l
    by_cases hl : l ∈ ContainsSpecialLinearImpl
    swap
    · exact ⟨(factorizationInProof_5 l).1.some, 0, 0, 0, 0, 0, True, 0, 0, fun h => absurd h hl⟩
    obtain ⟨hl1Impl, hl2Impl⟩ := Finset.mem_filter.1 hl
    have hGLeLamIdentity : l.1 ∣ i.N := Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hl1Impl)
    have hA : 1 ≤ i.N.factorization l := by omega
    have hcop : ¬ l.1 ∣ i.p * i.p' := fun h => hNPosOfNeZero hN l.2 h hGLeLamIdentity
    obtain ⟨m, j, k, hm, hint, hIsIntegralEqBy_2⟩ := isIntegralDivisibility_2 hN l.2 hcop hA
    have hz : ((m : ℂ) * i.ψ j k) ∈ s.L := mul_mem (natCast_mem _ _) (hAlgebraMapIdentity_25 j k)
    obtain ⟨v, hvImpl⟩ := (factorizationInProof_5 l).2.2 c (i.N.factorization l - 1) _ (minpolyLeC frInProof_2 hFiniteDimensionalIdentity_5 hdegImpl hz) hint hIsIntegralEqBy_2
    rw [map_mul, oneIdentity_180 v hm, one_mul, Nat.sub_add_cancel hA] at hvImpl
    have hpd := s.pd v.toVal (by have := oneIdentity_180 v hcop; simpa using this)
    have hb : (v.toVal.ν (q : ℂ))⁻¹ = (l.1 : ℝ) ^ q.factorization l := factorizationIdentity_3 v hq.ne'
    have hdetImpl : (isKillingDistinct D.L ℂ).det ≠ 0 := fun h0 => by
      have := hpd.ok.1.2
      rw [h0, mul_zero, map_zero, mul_zero] at this
      linarith
    have l1 : (1 : ℝ) < l.1 := by exact_mod_cast l.2.one_lt
    have hMem_29 : 0 ≤ v.ν (i.ψ j k) := AbsoluteValue.nonneg _ _
    have e3Impl : (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) = (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
      rw [← pow_mul, ← pow_mul]; ring_nf
    have hbig : ((v.toVal.ν (q : ℂ))⁻¹) ^ C < v.toVal.ν (i.ψ j k) := by
      rw [hb]
      by_contra hh
      have h1 : v.ν (i.ψ j k) ^ (2 * c) ≤ (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) :=
        pow_le_pow_left₀ hMem_29 (not_lt.1 hh) _
      rw [e3Impl] at h1
      have h2 : (l.1 : ℝ) ^ (2 * c * C * q.factorization l) < (l.1 : ℝ) ^ i.N.factorization l := pow_lt_pow_right₀ l1 hl2Impl
      linarith
    have hP := hC D.L D'.L ℂ (integralBound i.𝔱) (integralBound i.divisorsInProof_3) s.R s.R' v.toVal _ i.e i.e' i.ψ hpd
    beta_reduce at hP
    obtain ⟨h, x, E, F, hw, B, r, htp, hr0, hr, hat⟩ := hP s.μ hPderivIdentity_2 hDetBound_2 hSingleEqFinsupp j k hbig
    rw [hb] at hr
    have hK : r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) ≤ 1 := by
      have hr2Impl : 0 ≤ r ^ (2 * c ^ 2) := by positivity
      have hpos : 0 < (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by positivity
      have e4 : (l.1 : ℝ) ^ i.N.factorization l = (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) *
          (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
        rw [← pow_add]; congr 1; omega
      have e1 : (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) ≤ (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr0.le _) hMem_29) hr _
      have e2 : (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) = r ^ (2 * c ^ 2) * v.ν (i.ψ j k) ^ (2 * c) := by
        rw [mul_pow, ← pow_mul]; ring_nf
      have h6Impl : r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) *
          (l.1 : ℝ) ^ (2 * c * C * q.factorization l) ≤ 1 * (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
        calc _ = r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ i.N.factorization l := by rw [e4, mul_assoc]
          _ ≤ r ^ (2 * c ^ 2) * v.ν (i.ψ j k) ^ (2 * c) := mul_le_mul_of_nonneg_left hvImpl hr2Impl
          _ = (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) := e2.symm
          _ ≤ _ := e1
          _ = _ := by rw [e3Impl, one_mul]
      exact le_of_mul_le_mul_right h6Impl hpos
    obtain ⟨c1, c3Impl, a0, ackBound_6, isNonarchimedeanFactorial⟩ := powStrictBound_25 l1 hr0 c2 (by omega) hK rfl
    refine ⟨v, h, x, E, F, hw, B, r, _, fun _ => ⟨hdetImpl, htp, ⟨hcop, a0, ?_, hr0, c1, c3Impl, hat⟩, ?_⟩⟩
    · exact (Nat.pow_dvd_pow l.1 (ackBound_6.trans (Nat.sub_le _ _))).trans (Nat.ordProj_dvd i.N l.1)
    · have a1 : 4 * c ^ 2 * 1 ≤ 4 * c ^ 2 * max 1 ((i.N.factorization l - 2 * c * C * q.factorization l) / (4 * c ^ 2)) :=
        Nat.mul_le_mul_left _ a0
      have hsub : i.N.factorization l - 2 * c * C * q.factorization l + 2 * c * C * q.factorization l =
          i.N.factorization l := by omega
      nlinarith
  choose v h x E F hw B r a hs using key
  let ty : PrImpl → MatrixMvPolynomialCondition D.n ℂ × MatrixMvPolynomialCondition D.n ℂ × MatrixMvPolynomialCondition D.n ℂ × MatrixMvPolynomialCondition D.n ℂ × MatrixMvPolynomialCondition D.n ℂ × Prop :=
    fun l => (h l, x l, E l, F l, hw l, B l)
  have hbdImpl : i.N ≤ q ^ (2 * c * C) * (∏ l ∈ ContainsSpecialLinearImpl, l.1 ^ a l) ^ (8 * c ^ 2) := by
    refine nLeProd inlInr hq.ne' ContainsSpecialLinearImpl a (fun l hl => ?_) (fun l hl hnot => ?_) (fun l hl => (hs l hl).2.2.2)
    · exact Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 (Finset.mem_filter.1 hl).1)
    · have hl1Impl : l ∈ i.N.primeFactors.subtype Nat.Prime := Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨l.2, hl, inlInr⟩)
      by_contra hh
      exact hnot (Finset.mem_filter.2 ⟨hl1Impl, not_le.1 hh⟩)
  rcases ContainsSpecialLinearImpl.eq_empty_or_nonempty with hB | hB
  · left
    rw [hB, Finset.prod_empty, one_pow, mul_one] at hbdImpl
    exact hbdImpl.trans (Nat.pow_le_pow_right hq (Nat.le_add_right _ _))
  right
  obtain ⟨t, ht, hKeysEqBy⟩ := prodLeImage ContainsSpecialLinearImpl ty (fun l => l.1 ^ a l) hB
  obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.1 ht
  have hdetImpl := (hs l₀ hl₀).1
  have hsub : ContainsSpecialLinearImpl.image ty ⊆ ContainsSpecialLinearImpl.image h ×ˢ (ContainsSpecialLinearImpl.image x ×ˢ (ContainsSpecialLinearImpl.image E ×ˢ (ContainsSpecialLinearImpl.image F ×ˢ
      (ContainsSpecialLinearImpl.image hw ×ˢ ContainsSpecialLinearImpl.image B)))) := by
    intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    simp only [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl,
      Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl⟩
  have isHomogeneousInProof_97 : (ContainsSpecialLinearImpl.image h).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(ContainsSpecialLinearImpl.image h)) hdetImpl (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨(hs l hl).2.1.ty.cardIdentityEqZero.1, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R.mulEqDiagonal_2 _ (hs l hl).2.1.mem.1).1 _ (hs l' hl').2.1.mem.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have hstalk : (ContainsSpecialLinearImpl.image x).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(ContainsSpecialLinearImpl.image x)) hdetImpl (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨unfoldEqTopIff_5 c2 (hs l hl).2.1.ty.cardIdentityEqZero.2.1, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R.mulEqDiagonal_2 _ (hs l hl).2.1.mem.2.1).1 _ (hs l' hl').2.1.mem.2.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have hContinuousIdentity : (ContainsSpecialLinearImpl.image hw).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(ContainsSpecialLinearImpl.image hw)) hdetImpl (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨(hs l hl).2.1.w.2.2.2, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R'.mulEqDiagonal_2 _ (hs l hl).2.1.w.1).1 _ (hs l' hl').2.1.w.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have isLtInProof_6 : (Finset.univ.image s.R.z).card ≤ D.n :=
    Finset.card_image_le.trans (by simpa using nBound_23 s.R)
  have hFE : (ContainsSpecialLinearImpl.image E).card ≤ D.n := by
    refine (Finset.card_le_card fun y hy => ?_).trans isLtInProof_6
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj⟩ := (hs l hl).2.1.mem.2.2.1
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  have logHeightInProof_9 : (ContainsSpecialLinearImpl.image F).card ≤ D.n := by
    refine (Finset.card_le_card fun y hy => ?_).trans isLtInProof_6
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj⟩ := (hs l hl).2.1.mem.2.2.2.1
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  have hcard : (ContainsSpecialLinearImpl.image ty).card ≤ T' := by
    refine (Finset.card_le_card hsub).trans ?_
    simp only [Finset.card_product]
    rw [hT']
    exact Nat.mul_le_mul isHomogeneousInProof_97 (Nat.mul_le_mul hstalk (Nat.mul_le_mul hFE (Nat.mul_le_mul logHeightInProof_9
      (Nat.mul_le_mul hContinuousIdentity (cardBound_186 _)))))
  have hmem : ∀ l ∈ ContainsSpecialLinearImpl.filter (fun l => ty l = ty l₀), l ∈ ContainsSpecialLinearImpl ∧ h l = h l₀ ∧ hw l = hw l₀ := fun l hl => by
    obtain ⟨hl1Impl, hl2Impl⟩ := Finset.mem_filter.1 hl
    simp only [ty, Prod.mk.injEq] at hl2Impl
    exact ⟨hl1Impl, hl2Impl.1, hl2Impl.2.2.2.2.1⟩
  let τ : periodPair_4 s := ⟨h l₀, x l₀, E l₀, F l₀, hw l₀, B l₀, ContainsSpecialLinearImpl.filter (fun l => ty l = ty l₀), a, v, r,
    (hs l₀ hl₀).2.1, fun l hl => by
      obtain ⟨hlB, hh, hHEqEval⟩ := hmem l hl
      obtain ⟨-, -, ⟨p1, p2, p3Impl, primrecGtPair, primrecGt, mulVecAddMulVecSmul, baseInProof⟩, -⟩ := hs l hlB
      refine ⟨p1, p2, p3Impl, primrecGtPair, primrecGt, mulVecAddMulVecSmul, ?_⟩
      rw [← hh, ← hHEqEval]
      exact baseInProof⟩
  refine ⟨τ, ?_⟩
  have hG : 0 < ∏ l ∈ ContainsSpecialLinearImpl.filter (fun l => ty l = ty l₀), l.1 ^ a l :=
    Finset.prod_pos fun l _ => pow_pos l.2.pos _
  show i.N ≤ (q * ∏ l ∈ ContainsSpecialLinearImpl.filter (fun l => ty l = ty l₀), l.1 ^ a l) ^ (2 * c * C + 8 * c ^ 2 * T')
  calc i.N ≤ q ^ (2 * c * C) * (∏ l ∈ ContainsSpecialLinearImpl, l.1 ^ a l) ^ (8 * c ^ 2) := hbdImpl
    _ ≤ q ^ (2 * c * C) * ((∏ l ∈ ContainsSpecialLinearImpl.filter (fun l => ty l = ty l₀), l.1 ^ a l) ^ T') ^ (8 * c ^ 2) := by
        gcongr
        exact hKeysEqBy.trans (Nat.pow_le_pow_right hG hcard)
    _ ≤ _ := by
        rw [← pow_mul, mul_pow]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hq (Nat.le_add_right _ _))
          (Nat.pow_le_pow_right hG (by rw [Nat.mul_comm T']; exact Nat.le_add_left _ _))
end PureShimura.AdicIndexBounds
