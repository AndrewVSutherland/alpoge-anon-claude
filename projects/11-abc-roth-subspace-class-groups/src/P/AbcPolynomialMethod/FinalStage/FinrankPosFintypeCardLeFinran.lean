import P.AbcPolynomialMethod.FinalStage.LinearOrderArchPlaceData
import P.AbcPolynomialMethod.FinalStage.DisjointUnion
import P.AbcPolynomialMethod.FinalStage.ArithmeticSubmoduleMatrix3
import P.AbcPolynomialMethod.FinalStage.ToRingHomToAlgebra2
import P.AbcPolynomialMethod.FinalStage.Shift

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.SymbolBound
open NumberField IsDedekindDomain NumberFieldAbc.FinalStage
  NumberFieldAbc.primeAlgebraicNumbers

namespace ArithmeticVariantsCondition_7

open SubLeSubImpliesTrueTheory

theorem qIdentity_2 {F : Type} [Field F] [NumberField F] {P : SharpInequalityReduction.heightOneSpectrum_3 F} {q q' : ℕ} (h
    : SharpInequalityReduction.AlgebraMapDefsCondition P q)
    (h' : SharpInequalityReduction.AlgebraMapDefsCondition P q') :
    q = q' := by
  by_contra hNeInProof
  have hc : IsCoprime (q : ℤ) (q' : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes h.1 h'.1).2 hNeInProof)
  obtain ⟨u, u', hIdealGtElim⟩ := hc.map (Int.castRingHom (𝓞 F))
  have h1 : (1 : 𝓞 F) ∈ P.asIdeal := by
    rw [← hIdealGtElim]
    exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left _ (by simpa using h.2))
      (P.asIdeal.mul_mem_left _ (by simpa using h'.2))
  exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem finitePlaceIsUnramifiedIn (F : Type) [Field F] [NumberField F] :
    {q : Nat.Primes | ∃ P : SharpInequalityReduction.heightOneSpectrum_3 F, SharpInequalityReduction.AlgebraMapDefsCondition P q ∧ SharpInequalityReduction.sInfMatrixGt P
        ((q : ℕ) : F) ≠ 1}.Finite := by
  have hD : differentIdeal ℤ (𝓞 F) ≠ 0 := differentIdeal_ne_bot
  refine ((Ideal.finite_factors hD).biUnion fun P _ =>
    (?_ : {q : Nat.Primes | SharpInequalityReduction.AlgebraMapDefsCondition P q}.Subsingleton).finite).subset ?_
  · exact fun q hq q' hq' => Subtype.ext (qIdentity_2 hq hq')
  · rintro q ⟨P, hP, hNeInProof⟩
    refine Set.mem_biUnion (x := P) ?_ hP
    change P.asIdeal ∣ differentIdeal ℤ (𝓞 F)
    rw [dvd_differentIdeal_iff]
    intro hunImpl
    apply hNeInProof
    rw [primeAlgebraicNumbers.IntValuationLiesOverMemUnderTheory_2.valuationIdentityEqAsIdeal P hP.1 hP.2,
        Ideal.ramificationIdx_eq_one_of_isUnramifiedAt]
    rfl

theorem valuationEqOne_98 {L : Type} [Field L] [NumberField L] {y : L} {w :
    SharpInequalityReduction.heightOneSpectrum_3 L}
    {q : Nat.Primes}
    (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q) (hq : q ∉ primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.primesInProof_7 y) (g : L ≃ₐ[ℚ] L) :
        w.valuation L (g y) = 1 := by
  rw [← primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.valuationIdentity_34]
  by_contra h
  exact hq ⟨primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.heightOneSpectrumComap g w, primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.overInProof_5 g hw,
      h⟩

theorem matrixIdentity_538 {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ}
    (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) (g : L ≃ₐ[ℚ] L) :
    (matrixInProof_164 x₀ (fun a => (g : L →ₐ[ℚ] L).comp (ψ a)) u).det = g (matrixInProof_164 x₀ ψ u).det := by
  rw [AlgEquiv.map_det]
  rfl

theorem valuationIdentity_79 {F : Type} [Field F] [NumberField F] (P : SharpInequalityReduction.heightOneSpectrum_3 F) (q : ℕ) (x₀ :
    F) :
    valuationValuationIdentity P q x₀ = if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
        1 then 1 - 1 / (SharpInequalityReduction.sInfMatrixGt P (q : F) : ℝ) else 1 := by
  unfold valuationValuationIdentity
  split_ifs <;> rfl

theorem cardLeC {G : Type} [Fintype G] [Nonempty G] (f : G → ℝ) {c : ℝ} (h : ∀ g, f g ≤ c) :
    (∑ g, f g) / Nat.card G ≤ c := by
  have hn : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  rw [div_le_iff₀ hn, Nat.card_eq_fintype_card]
  calc ∑ g, f g ≤ ∑ _g : G, c := Finset.sum_le_sum fun g _ => h g
    _ = c * Fintype.card G := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem logLeMul_12 {d : ℕ} (hd : 1 ≤ d) : Real.log (4 * d * 4 ^ d) ≤ 5 * d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
  have := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have h4Impl : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith

theorem padicValNatLeD {q : ℕ} (hq : q.Prime) (d : ℕ) :
    padicValNat q d.factorial ≤ d := by
  have := Fact.mk hq
  have h := sub_one_mul_padicValNat_factorial (p := q) d
  have h1 : 1 ≤ q - 1 := by have := hq.two_le; omega
  calc padicValNat q d.factorial ≤ (q - 1) * padicValNat q d.factorial :=
        Nat.le_mul_of_pos_left _ h1
    _ ≤ d := by rw [h]; exact Nat.sub_le _ _

theorem padicValNatLePow {d s q : ℕ} (hd : 1 ≤ d) (hs : s ≤ d) (hq : q.Prime) (hNatDegreeStrictBound : q ≤ d) :
    (s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) : ℝ) * Real.log q ≤
        7 * d ^ 4 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hLogBound_53 : Real.logb q (4 * d * 4 ^ d) * Real.log q = Real.log (4 * d * 4 ^ d) := by
    rw [Real.logb, div_mul_cancel₀ _ hlq.ne']
  have hLogEqBy_77 : Real.log q ≤ d := by
    have := Real.log_le_sub_one_of_pos (by exact_mod_cast hq.pos : (0 : ℝ) < q)
    have : (q : ℝ) ≤ d := by exact_mod_cast hNatDegreeStrictBound
    linarith
  have hvImpl : (padicValNat q d.factorial : ℝ) ≤ d := by exact_mod_cast padicValNatLeD hq d
  have hK := logLeMul_12 hd
  have hK0 : 0 ≤ Real.log (4 * d * 4 ^ d) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
    nlinarith)
  have e : (s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) : ℝ) *
      Real.log q = s * Real.log q + s * d *
          (padicValNat q d.factorial * Real.log q) + s * d * Real.log (4 * d * 4 ^ d) := by
    rw [← hLogBound_53]; ring
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hv0Impl : (0 : ℝ) ≤ padicValNat q d.factorial := Nat.cast_nonneg _
  have t1 : (s : ℝ) * Real.log q ≤ d * d := mul_le_mul hs' hLogEqBy_77 hlq.le (by linarith)
  have t2 : (padicValNat q d.factorial : ℝ) * Real.log q ≤ d * d :=
      mul_le_mul hvImpl hLogEqBy_77 hlq.le (by linarith)
  have t3Impl : (s : ℝ) * d ≤ d * d := mul_le_mul_of_nonneg_right hs' (by linarith)
  have univPiFinset : (s : ℝ) * d * (padicValNat q d.factorial * Real.log q) ≤ d * d * (d * d) :=
    mul_le_mul t3Impl t2 (mul_nonneg hv0Impl hlq.le) (by positivity)
  have ltOfLeOfNeSubAddCancel : (s : ℝ) * d * Real.log (4 * d * 4 ^ d) ≤ d * d * (5 * d) :=
      mul_le_mul t3Impl hK hK0 (by positivity)
  have hdd : (1 : ℝ) ≤ d * d := by nlinarith
  have hd2Impl : (d : ℝ) * d ≤ d ^ 4 := by
    calc (d : ℝ) * d = d * d * 1 := by ring
      _ ≤ d * d * (d * d) := mul_le_mul_of_nonneg_left hdd (by positivity)
      _ = d ^ 4 := by ring
  have hD3EqAdd : (d : ℝ) * d * (5 * d) ≤ 5 * d ^ 4 := by
    have : (d : ℝ) ^ 3 ≤ d ^ 4 := pow_le_pow_right₀ hd' (by norm_num)
    nlinarith
  rw [e]
  nlinarith

theorem logBound_5 {d s : ℕ} (hd : 1 ≤ d) (hs : s ≤ d) :
    s * Real.log 2 + (d + 1) * (7 * d ^ 4) +
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
            (factorialInProof_3 d : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hl2Impl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hLogEqLogNonneg_6 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hK := logLeMul_12 hd
  have hfac : Real.log s.factorial ≤ d.factorial := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast Nat.factorial_le hs
  have a1 : (s : ℝ) * Real.log 2 ≤ d := by nlinarith
  have a2 : (s : ℝ) * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) ≤ d * (d * (5 * d) + 2) := by
    have : (d : ℝ) * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2 ≤ d * (5 * d) + 2 := by
      have := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ d)
      linarith
    have hp : 0 ≤ (d : ℝ) * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2 := by
      have hK0 : 0 ≤ Real.log (4 * d * 4 ^ d) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
        nlinarith)
      positivity
    exact mul_le_mul hs' this hp (by linarith)
  have hRealEqTrue : s * Real.log 2 + (d + 1) * (7 * d ^ 4) +
      (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      ((22 * d ^ 5 + d.factorial : ℕ) : ℝ) := by
    push_cast
    have p1 : (d : ℝ) ≤ d ^ 5 := by
      calc (d : ℝ) = d ^ 1 := (pow_one _).symm
        _ ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have p3Impl : (d : ℝ) ^ 3 ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have primrecGtPair : (d : ℝ) ^ 4 ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have e2 : (d : ℝ) * (d * (5 * d) + 2) = 5 * d ^ 3 + 2 * d := by ring
    have e3Impl : ((d : ℝ) + 1) * (7 * d ^ 4) = 7 * d ^ 5 + 7 * d ^ 4 := by ring
    nlinarith
  refine hRealEqTrue.trans ?_
  have hN : 24 ≤ (d + 3).factorial := by
    have := Nat.factorial_le (show 4 ≤ d + 3 by omega)
    simpa [Nat.factorial] using this
  have hDLeN : d ≤ (d + 3).factorial := (by omega : d ≤ d + 3).trans (Nat.self_le_factorial _)
  have hfN : d.factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have key : 22 * d ^ 5 + d.factorial ≤ (d + 3).factorial ^ 6 := by
    set N := (d + 3).factorial
    have q1Impl : d ^ 5 ≤ N ^ 5 := Nat.pow_le_pow_left hDLeN 5
    have q2Impl : N ≤ N ^ 5 := Nat.le_self_pow (by norm_num) N
    have q3Impl : 23 * N ^ 5 ≤ N ^ 6 := by
      calc 23 * N ^ 5 ≤ N * N ^ 5 := Nat.mul_le_mul_right _ (by omega)
        _ = N ^ 6 := by ring
    omega
  unfold factorialInProof_3
  exact_mod_cast key

end ArithmeticVariantsCondition_7

open ArithmeticVariantsCondition_7 SubLeSubImpliesTrueTheory in
theorem finrankPosFintypeCardLeFinran : ArithmeticVariantsCondition_7 := by
  intro errInProof_15 hSM hMulEqOne_2 monicInProof_37 locInProof_62 pointInProof_17 hCA setInProof_2 hPCImpl supportCoeff_37 F ι _ _ d s e x₀ v x V hd hx0 hx1 hli lmulCharpoly_4 hsym
  have hCoeffInProof_9 : FinrankLinearIndependentCondition d s e x₀ v x V := ⟨hd, hx0, hx1, hli, lmulCharpoly_4, hsym⟩
  have hd1Impl : 1 ≤ d := hd ▸ Module.finrank_pos
  have hsdImpl : s ≤ d := by
    have := hli.fintype_card_le_finrank
    simpa using this
  obtain ⟨L, _, _, _, ⟨σ⟩⟩ := errInProof_15 F d hd
  obtain ⟨A, hA⟩ := hSM F L d s x₀ σ v hd hli fun b => by
    obtain ⟨γ, hγ⟩ := lmulCharpoly_4 (Pi.single b 1)
    refine ⟨γ, ?_⟩
    have hu : (fun l => ∑ b', (Pi.single b (1 : ℚ) : Fin s → ℚ) b' * v b' l) = v b := by
      funext l
      simp [Pi.single_apply]
    rwa [hu] at hγ
  set M := (matrixInProof_164 x₀ (fun a => σ (A a)) v).det
  have hM0Impl : M ≠ 0 := hA
  set ψ : (L ≃ₐ[ℚ] L) → Fin s → (F →ₐ[ℚ] L) := fun g a => (g : L →ₐ[ℚ] L).comp (σ (A a))
  have hDetIdentity_3 : ∀ g (C : Matrix (Fin s) (Fin s) ℚ), (matrixInProof_164 x₀ (ψ g) (C * v)).det =
      (C.det : L) * g M := fun g C => by
    rw [hMulEqOne_2 F L d s x₀ (ψ g) C v]
    exact congrArg _ (matrixIdentity_538 x₀ (fun a => σ (A a)) v g)
  have hψ : ∀ g a y, ψ g a y = g (σ (A a) y) := fun _ _ _ => rfl
  have hGLeM : ∀ g : L ≃ₐ[ℚ] L, g M ≠ 0 := fun g => (map_ne_zero g).2 hM0Impl
  have hMatrixDistinct_6 : ∀ g, (matrixInProof_164 x₀ (ψ g) v).det ≠ 0 := fun g => by
    rw [show (matrixInProof_164 x₀ (ψ g) v).det = g M from matrixIdentity_538 x₀ (fun a => σ (A a)) v g]
    exact hGLeM g
  have hOverIdentity_2 : ∀ q : Nat.Primes, ∃ w : SharpInequalityReduction.heightOneSpectrum_3 L, SharpInequalityReduction.AlgebraMapDefsCondition w q :=
      fun q => primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.existsHeightOneSpectrumAsIdeal q.2
  choose w hw using hOverIdentity_2
  obtain ⟨τ⟩ : Nonempty (L →+* ℂ) := inferInstance
  have hMvPolynomial_2 :=
      fun (q : Nat.Primes) (g : L ≃ₐ[ℚ] L) (a : Fin s) =>
          primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.asIdealIdentity (ψ g a) (hw q)
  choose P hP using hMvPolynomial_2
  have algebraMapInProof_146 : ∀ a, σ (A a) x₀ ≠ 0 := fun a => (map_ne_zero (σ (A a))).2 hx0
  have hσ1 : ∀ a, 1 - σ (A a) x₀ ≠ 0 := fun a => by
    rw [← map_one (σ (A a)), ← map_sub]
    exact (map_ne_zero (σ (A a))).2 (sub_ne_zero.2 hx1.symm)
  have hfin : ((⋃ a : Fin s, primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.primesInProof_7 (σ (A a) x₀) ∪
      primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.primesInProof_7
          (1 - σ (A a) x₀)) ∪ primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.primesInProof_7 M ∪
      {q : Nat.Primes | ∃ Q : SharpInequalityReduction.heightOneSpectrum_3 F, SharpInequalityReduction.AlgebraMapDefsCondition Q q ∧ SharpInequalityReduction.sInfMatrixGt
          Q ((q : ℕ) : F) ≠ 1}).Finite :=
    ((Set.finite_iUnion
        fun a => (primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.primesInProof_9 (algebraMapInProof_146 a)).union
            (primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.primesInProof_9 (hσ1 a))).union
      (primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.primesInProof_9 hM0Impl)).union (finitePlaceIsUnramifiedIn F)
  obtain ⟨S, hSdef⟩ : ∃ S : Finset Nat.Primes, S = (Finset.range (d + 1)).preimage
      (fun q : Nat.Primes => (q : ℕ)) (fun _ _ _ _ h => Subtype.ext h) ∪ hfin.toFinset :=
    ⟨_, rfl⟩
  have hoff : ∀ q ∉ S, d < (q : ℕ) ∧ (∀ a, q ∉ primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.primesInProof_7 (σ (A a) x₀) ∧
      q ∉ primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.primesInProof_7 (1 - σ (A a) x₀)) ∧ q ∉
          primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.primesInProof_7 M ∧ ∀ Q : SharpInequalityReduction.heightOneSpectrum_3 F,
              SharpInequalityReduction.AlgebraMapDefsCondition Q q →
          SharpInequalityReduction.sInfMatrixGt Q ((q : ℕ) : F) = 1 := by
    intro q hq
    have h1 : q ∉ (Finset.range (d + 1)).preimage (fun q : Nat.Primes => (q : ℕ))
        (fun _ _ _ _ h => Subtype.ext h) := fun h => hq (hSdef ▸ Finset.mem_union_left _ h)
    have h2 : q ∉ hfin.toFinset := fun h => hq (hSdef ▸ Finset.mem_union_right _ h)
    replace h1 : ¬ (q : ℕ) < d + 1 := fun h => h1 (Finset.mem_preimage.2 (Finset.mem_range.2 h))
    rw [Set.Finite.mem_toFinset] at h2
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_and,
        not_not] at h2
    exact ⟨by omega, h2.1.1, h2.1.2, h2.2⟩
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  have padicValIntInProof_4 := fun q : Nat.Primes => NumberFieldAbc.FiniteDimensionalSubalgebraCondition.arithmeticSubmoduleMatrix_35 L (w q) q (hw q)
  have hunit : ∀ q ∉ S, ∀ (g : L ≃ₐ[ℚ] L) a, (w q).valuation L (g (σ (A a) x₀)) = 1 ∧
      (w q).valuation L (1 - g (σ (A a) x₀)) = 1 := by
    intro q hq g a
    refine ⟨valuationEqOne_98 (hw q) ((hoff q hq).2.1 a).1 g, ?_⟩
    rw [show 1 - g (σ (A a) x₀) = g (1 - σ (A a) x₀) by simp]
    exact valuationEqOne_98 (hw q) ((hoff q hq).2.1 a).2 g
  let differentiableOnIdentity_2 : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => ∑ a, SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 (w q) q) (g (σ (A a) x₀))
  let logInProof : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => if d < (q : ℕ) then ∑ a, valuationValuationIdentity (P q g a) q x₀ else
    s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d)))
  let finsuppAntidiagIffDegree : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ := fun q g => SharpInequalityReduction.clsInProof_2 (w q) q (g M)
  let subInProof_56 : (L ≃ₐ[ℚ] L) → ℝ :=
      fun g => ∑ a, SharpInequalityReduction.maxInProof_10 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))
  let negativeLogConjugateNorm : (L ≃ₐ[ℚ] L) → ℝ := fun g => -Real.log ‖τ (g M)‖
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log
      s.factorial :=
    ⟨_, rfl⟩
  have hloc : ∀ (q : Nat.Primes) g (C : Matrix (Fin s) (Fin s) ℚ), C.det ≠ 0 →
      (∀ a, IdealAbsNormCondition q x ((C * V) a)) → differentiableOnIdentity_2 q g - logInProof q g - finsuppAntidiagIffDegree q g ≤ padicValRat q C.det := by
    intro q g C hC submoduleSpanInProof_52
    have hb : differentiableOnIdentity_2 q g - logInProof q g ≤ SharpInequalityReduction.clsInProof_2 (w q) q (matrixInProof_164 x₀ (ψ g) (C *
        v)).det := by
      by_cases hq : d < (q : ℕ)
      · have := monicInProof_37 F L ι d s e x₀ v x V (ψ g) (P q g) (w q) q C hCoeffInProof_9 (hw q) hq (hP q g)
            (hMatrixDistinct_6 g) hC submoduleSpanInProof_52
        simp only [logInProof, ite_eq_left hq, differentiableOnIdentity_2, ← Finset.sum_sub_distrib]
        exact this
      · have := locInProof_62 F L ι d s e x₀ v x V (ψ g) (w q) q C hCoeffInProof_9 (hw q) (hMatrixDistinct_6 g) hC submoduleSpanInProof_52
        simp only [logInProof, ite_eq_right hq, differentiableOnIdentity_2]
        exact this
    have hC' : ((C.det : ℚ) : L) ≠ 0 := by exact_mod_cast hC
    rw [hDetIdentity_3, (padicValIntInProof_4 q).2.1 _ _ hC' (hGLeM g), (padicValIntInProof_4 q).1 _ hC] at hb
    simp only [finsuppAntidiagIffDegree]
    linarith
  have hinf : ∀ g (C : Matrix (Fin s) (Fin s) ℚ), C.det ≠ 0 → (∀ a l, |(C * V) a l / x l| ≤ 1) →
      subInProof_56 g - K - negativeLogConjugateNorm g ≤ -Real.log |(C.det : ℝ)| := by
    intro g C hC hsmImpl
    have := pointInProof_17 F L ι d s e x₀ v x V (ψ g) τ C hCoeffInProof_9 (hMatrixDistinct_6 g) hC hsmImpl
    have h1 : |((C.det : ℚ) : ℝ)| ≠ 0 := abs_ne_zero.2 (by exact_mod_cast hC)
    have h2 : ‖τ (g M)‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero τ).2 (hGLeM g))
    rw [hDetIdentity_3, map_mul, map_ratCast, norm_mul, Complex.norm_ratCast, Real.log_mul h1 h2,
        ← hK] at this
    simp only [hψ] at this
    simp only [subInProof_56, negativeLogConjugateNorm]
    linarith
  let o : Nat.Primes → ℝ := fun q =>
    if q ∈ S then (∑ g, (differentiableOnIdentity_2 q g - logInProof q g - finsuppAntidiagIffDegree q g)) / Nat.card (L ≃ₐ[ℚ] L) else 0
  let o' : ℝ := (∑ g, (subInProof_56 g - K - negativeLogConjugateNorm g)) / Nat.card (L ≃ₐ[ℚ] L)
  refine ⟨S, o, o', fun q hq => by simp [o, hq], ?_, fun C hC => ⟨fun q submoduleSpanInProof_52 => ?_, fun hsmImpl => ?_⟩⟩
  rotate_left
  · by_cases hqS : q ∈ S
    · simp only [o, ite_eq_left hqS]
      exact cardLeC _ fun g => hloc q g C hC submoduleSpanInProof_52
    · simp only [o, ite_eq_right hqS]
      have h := hloc q 1 C hC submoduleSpanInProof_52
      obtain ⟨hNatDegreeStrictBound, -, hMq, isDedekindDomainHeightOneSpectrum_8⟩ := hoff q hqS
      have hc : differentiableOnIdentity_2 q 1 = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hu := hunit q hqS 1 a
        have h0 := ((padicValIntInProof_4 q).2.2 _ ((map_ne_zero _).2 (algebraMapInProof_146 a))).2.1 hu.1
        have h1 := ((padicValIntInProof_4 q).2.2 _ (by simpa using hσ1 a)).2.1 hu.2
        simp only [SharpInequalityReduction.maxInProof_10, h0, h1, max_self, neg_zero, add_zero, sub_zero]
      have hl : logInProof q 1 = 0 := by
        simp only [logInProof, ite_eq_left hNatDegreeStrictBound]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hPa := hP q 1 a
        have hoverImpl : SharpInequalityReduction.AlgebraMapDefsCondition (P q 1 a) q := ⟨q.2,
            (primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.valuationIffAsIdeal _ q).1 ((hPa q).2 (by
          rw [map_natCast]
          exact (primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.valuationIffAsIdeal _ q).2 (hw q).2))⟩
        have hv0Impl : (P q 1 a).valuation F x₀ = 1 :=
            (primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.valuationIff_13 hPa hx0).2 (hunit q hqS 1 a).1
        have hv1 : (P q 1 a).valuation F (x₀ - 1) = 1 := by
          refine (primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.valuationIff_13 hPa (sub_ne_zero.2 hx1)).2
              ?_
          rw [map_sub, map_one, Valuation.map_sub_swap]
          exact (hunit q hqS 1 a).2
        rw [valuationIdentity_79, ite_eq_left ⟨hv0Impl, hv1⟩, isDedekindDomainHeightOneSpectrum_8 _ hoverImpl]
        simp
      have hm : finsuppAntidiagIffDegree q 1 = 0 := by
        simp only [finsuppAntidiagIffDegree, AlgEquiv.one_apply]
        exact primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.valueEqZero_161 (hw q) hMq
      rw [hc, hl, hm] at h
      linarith
  · exact cardLeC _ fun g => hinf g C hC hsmImpl
  · have hT : ∑ q ∈ S, o q * Real.log (q : ℕ) + o' =
        primeAlgebraicNumbers.SubLeSubImpliesTrueTheory.disjointUnionImpl S
            (fun q g => differentiableOnIdentity_2 q g - logInProof q g - finsuppAntidiagIffDegree q g) (fun g => subInProof_56 g - K - negativeLogConjugateNorm g) / Nat.card
            (L ≃ₐ[ℚ] L) := by
      simp only [primeAlgebraicNumbers.SubLeSubImpliesTrueTheory.disjointUnionImpl, o, o']
      rw [add_div, Finset.sum_div S]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q hq => ?_) rfl
      rw [ite_eq_left hq, div_mul_eq_mul_div, Finset.sum_mul]
    have hsplit : primeAlgebraicNumbers.SubLeSubImpliesTrueTheory.disjointUnionImpl S
        (fun q g => differentiableOnIdentity_2 q g - logInProof q g - finsuppAntidiagIffDegree q g) (fun g => subInProof_56 g - K - negativeLogConjugateNorm g) =
        primeAlgebraicNumbers.SubLeSubImpliesTrueTheory.disjointUnionImpl S differentiableOnIdentity_2 subInProof_56 - ∑ q ∈ S, ∑ g, logInProof q g * Real.log (q : ℕ) -
            Nat.card (L ≃ₐ[ℚ] L) * K -
          primeAlgebraicNumbers.SubLeSubImpliesTrueTheory.disjointUnionImpl S finsuppAntidiagIffDegree negativeLogConjugateNorm := by
      simp only [primeAlgebraicNumbers.SubLeSubImpliesTrueTheory.disjointUnionImpl, sub_mul, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ,
        nsmul_eq_mul, Nat.card_eq_fintype_card]
      ring
    have h1 : (s : ℝ) * ((AbcStatement.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L)) ≤
        primeAlgebraicNumbers.SubLeSubImpliesTrueTheory.disjointUnionImpl S differentiableOnIdentity_2 subInProof_56 := by
      have he : primeAlgebraicNumbers.SubLeSubImpliesTrueTheory.disjointUnionImpl S differentiableOnIdentity_2 subInProof_56 = ∑ a,
          primeAlgebraicNumbers.SubLeSubImpliesTrueTheory.disjointUnionImpl S
              (fun q g => SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 (w q) q) (g (σ (A a) x₀)))
          (fun g => SharpInequalityReduction.maxInProof_10 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))) := by
        rw [← primeAlgebraicNumbers.SubLeSubImpliesTrueTheory.disjointUnionIdentity S Finset.univ
            (fun a q g => SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 (w q) q) (g (σ (A a) x₀)))
          (fun a g => SharpInequalityReduction.maxInProof_10 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀)))]
        congr 1
        · funext q g
          simp [differentiableOnIdentity_2, Finset.sum_apply]
        · funext g
          simp [subInProof_56, Finset.sum_apply]
      rw [he]
      have hper : ∀ a, (AbcStatement.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L) ≤
          primeAlgebraicNumbers.SubLeSubImpliesTrueTheory.disjointUnionImpl S
              (fun q g => SharpInequalityReduction.maxInProof_10 (SharpInequalityReduction.clsInProof_2 (w q) q) (g (σ (A a) x₀)))
            (fun g => SharpInequalityReduction.maxInProof_10 (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))) := by
        intro a
        have := hCA L F (σ (A a)) w τ x₀ S hw hx0 hx1 (fun q hq g => hunit q hq g a)
        simp only [finsum_eq_sum_of_fintype] at this
        rw [le_div_iff₀ hn] at this
        exact this
      calc (s : ℝ) * ((AbcStatement.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L)) =
            ∑ _a : Fin s, (AbcStatement.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L) := by simp
        _ ≤ _ := Finset.sum_le_sum fun a _ => hper a
    have h2 : ∑ q ∈ S, ∑ g, logInProof q g * Real.log (q : ℕ) ≤
        Nat.card (L ≃ₐ[ℚ] L) * (s * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) +
          Nat.card (L ≃ₐ[ℚ] L) * ((d + 1) * (7 * d ^ 4)) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun q : Nat.Primes => d < (q : ℕ))]
      refine add_le_add ?_ ?_
      · have hr : ∀ a, ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g,
            valuationValuationIdentity (P q g a) q x₀ * Real.log (q : ℕ) ≤
              Nat.card (L ≃ₐ[ℚ] L) * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) := by
          intro a
          have := supportCoeff_37 hPCImpl L F (σ (A a)) w x₀ (fun q g => P q g a)
              (S.filter fun q : Nat.Primes => d < (q : ℕ))
            hw hx0 hx1 (fun q g y => hP q g a y)
          simp only [finsum_eq_sum_of_fintype, hd] at this
          rw [div_le_iff₀ hn] at this
          simp only [valuationIdentity_79]
          linarith
        calc ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g, logInProof q g * Real.log (q : ℕ) =
              ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g, ∑ a,
                valuationValuationIdentity (P q g a) q x₀ * Real.log (q : ℕ) :=
            Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun g _ => by
              simp only [logInProof, ite_eq_left (Finset.mem_filter.1 hq).2, Finset.sum_mul]
          _ = ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ a, ∑ g,
                valuationValuationIdentity (P q g a) q x₀ * Real.log (q : ℕ) :=
            Finset.sum_congr rfl fun q _ => Finset.sum_comm
          _ = ∑ a, ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g,
                valuationValuationIdentity (P q g a) q x₀ * Real.log (q : ℕ) := Finset.sum_comm
          _ ≤ ∑ _a : Fin s, Nat.card (L ≃ₐ[ℚ] L) *
              (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) :=
            Finset.sum_le_sum fun a _ => hr a
          _ = _ := by simp; ring
      · have hcard : (S.filter fun q : Nat.Primes => ¬ d < (q : ℕ)).card ≤ d + 1 := by
          have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => ¬ d < (q : ℕ))
            (t := Finset.range (d + 1)) (fun q : Nat.Primes => (q : ℕ))
            (fun q hq => by
              rw [Finset.mem_coe, Finset.mem_filter] at hq
              rw [Finset.mem_coe, Finset.mem_range]
              show (q : ℕ) < d + 1
              omega)
            (fun a _ b _ hab => Subtype.ext hab)
          simpa using this
        calc ∑ q ∈ S.filter (fun q : Nat.Primes => ¬ d < (q : ℕ)), ∑ g, logInProof q g * Real.log (q : ℕ)
            ≤ ∑ q ∈ S.filter (fun q : Nat.Primes => ¬ d < (q : ℕ)),
                (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (7 * d ^ 4) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hNatDegreeStrictBound := (Finset.mem_filter.1 hq).2
              simp only [logInProof, ite_eq_right hNatDegreeStrictBound, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← Nat.card_eq_fintype_card]
              exact mul_le_mul_of_nonneg_left (padicValNatLePow hd1Impl hsdImpl q.2 (by omega)) hn.le
          _ = (S.filter fun q : Nat.Primes => ¬ d < (q : ℕ)).card *
              (Nat.card (L ≃ₐ[ℚ] L) * (7 * d ^ 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (7 * d ^ 4)) := by
              refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = _ := by ring
    have h3 : primeAlgebraicNumbers.SubLeSubImpliesTrueTheory.disjointUnionImpl S finsuppAntidiagIffDegree negativeLogConjugateNorm = 0 := by
      have := primeAlgebraicNumbers.SubLeSubImpliesTrueTheory.primesLogEqDisjointUnion w τ id M S fun q hq g => by
        rw [id, ← primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.adicAbvEq]
        exact primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.valueEqZero_161
            (primeAlgebraicNumbers.MapRingEquivApplyMapRingHomApplyTheory.overInProof_5 g (hw q)) (hoff q hq).2.2.1
      rw [setInProof_2 L w τ M hw hM0Impl, zero_mul] at this
      exact this.symm
    have hc := mul_le_mul_of_nonneg_left (logBound_5 hd1Impl hsdImpl) hn.le
    rw [← hK] at hc
    rw [hT, le_div_iff₀ hn, hsplit, h3]
    nlinarith

end ExplicitBounds.NumberFieldAbc.SymbolBound
