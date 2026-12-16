module
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition
import P.EffectiveHeightBounds.WittVectorHeights.LogLePow

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial NumberField Height Module ISupNonnegNonemptySubtypeTheory_2

private def arithmeticAbelianHeights_16 (N r : ℕ) : ℕ := 2 * N + r + 1

private def arithmeticAbelianHeights_273 (N p r : ℕ) : ℕ := p * (N * N + 2 * arithmeticAbelianHeights_16 N r)

private def arithmeticAbelianHeights_9 (N p r : ℕ) : ℕ := (1 + N) * arithmeticAbelianHeights_273 N p r + N

private def arithmeticAbelianHeights_172 (N p r : ℕ) : ℕ := N * (N + 1) ^ (2 * N) + N * (2 * N * arithmeticAbelianHeights_9 N p r)

private def arithmeticAbelianHeights_351 (N p r : ℕ) : ℕ := p * (N * arithmeticAbelianHeights_172 N p r + 2 * arithmeticAbelianHeights_16 N r)

private def arithmeticAbelianHeights_7 (N p b r : ℕ) : ℕ :=
  b * (N * (arithmeticAbelianHeights_351 N p r + arithmeticAbelianHeights_172 N p r) + 2 * arithmeticAbelianHeights_16 N r)

private def arithmeticAbelianHeights_258 (N m p b r : ℕ) : ℕ :=
  m * (0 + 2 * arithmeticAbelianHeights_16 N r) + arithmeticAbelianHeights_273 N p r + arithmeticAbelianHeights_9 N p r + arithmeticAbelianHeights_351 N p r +
    arithmeticAbelianHeights_7 N p b r

section Computability

variable {α : Type} [Primcodable α] {f g : α → ℕ}

private lemma computableGtAdd_12 (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private lemma computableGtMul_8 (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private lemma computableGtPow_12 (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

variable {N m p b r : α → ℕ}

private lemma computableGt_281 (hN : Computable N) (hr : Computable r) :
    Computable fun a => arithmeticAbelianHeights_16 (N a) (r a) := by
  unfold arithmeticAbelianHeights_16
  exact computableGtAdd_12 (computableGtAdd_12 (computableGtMul_8 (Computable.const 2) hN) hr)
    (Computable.const 1)

private lemma computableGt_172 (hN : Computable N) (hp : Computable p) (hr : Computable r) :
    Computable fun a => arithmeticAbelianHeights_273 (N a) (p a) (r a) := by
  unfold arithmeticAbelianHeights_273
  exact computableGtMul_8 hp (computableGtAdd_12 (computableGtMul_8 hN hN)
    (computableGtMul_8 (Computable.const 2) (computableGt_281 hN hr)))

private lemma computableGt_112 (hN : Computable N) (hp : Computable p) (hr : Computable r) :
    Computable fun a => arithmeticAbelianHeights_9 (N a) (p a) (r a) := by
  unfold arithmeticAbelianHeights_9
  exact computableGtAdd_12 (computableGtMul_8 (computableGtAdd_12 (Computable.const 1) hN)
    (computableGt_172 hN hp hr)) hN

private lemma computableGt_270 (hN : Computable N) (hp : Computable p) (hr : Computable r) :
    Computable fun a => arithmeticAbelianHeights_172 (N a) (p a) (r a) := by
  unfold arithmeticAbelianHeights_172
  exact computableGtAdd_12 (computableGtMul_8 hN (computableGtPow_12
    (computableGtAdd_12 hN (Computable.const 1)) (computableGtMul_8 (Computable.const 2) hN)))
    (computableGtMul_8 hN (computableGtMul_8 (computableGtMul_8 (Computable.const 2) hN)
      (computableGt_112 hN hp hr)))

private lemma computableGt_221 (hN : Computable N) (hp : Computable p)
    (hr : Computable r) : Computable fun a => arithmeticAbelianHeights_351 (N a) (p a) (r a) := by
  unfold arithmeticAbelianHeights_351
  exact computableGtMul_8 hp (computableGtAdd_12
    (computableGtMul_8 hN (computableGt_270 hN hp hr))
    (computableGtMul_8 (Computable.const 2) (computableGt_281 hN hr)))

private lemma computableGt_236 (hN : Computable N) (hp : Computable p) (hb : Computable b)
    (hr : Computable r) : Computable fun a => arithmeticAbelianHeights_7 (N a) (p a) (b a) (r a) := by
  unfold arithmeticAbelianHeights_7
  exact computableGtMul_8 hb (computableGtAdd_12 (computableGtMul_8 hN (computableGtAdd_12
    (computableGt_221 hN hp hr) (computableGt_270 hN hp hr)))
    (computableGtMul_8 (Computable.const 2) (computableGt_281 hN hr)))

private lemma computableGt_262 (hN : Computable N) (hm : Computable m)
    (hp : Computable p) (hb : Computable b) (hr : Computable r) :
    Computable fun a => arithmeticAbelianHeights_258 (N a) (m a) (p a) (b a) (r a) := by
  unfold arithmeticAbelianHeights_258
  exact computableGtAdd_12 (computableGtAdd_12 (computableGtAdd_12 (computableGtAdd_12
    (computableGtMul_8 hm (computableGtAdd_12 (Computable.const 0)
      (computableGtMul_8 (Computable.const 2) (computableGt_281 hN hr))))
    (computableGt_172 hN hp hr)) (computableGt_112 hN hp hr))
    (computableGt_221 hN hp hr)) (computableGt_236 hN hp hb hr)

end Computability

private lemma logLeLogHeight_10 {c₀ submoduleFrame FP MvPolynomialSubringCondition_2 FS RelAevalAllRelData : ℕ → ℕ}
    (submoduleFrame_35 : NumberFieldFinrankCondition_138 c₀ submoduleFrame) (computableInProof_150 : CardNumberFieldCondition_5 FP)
    (computableInProof_152 : CardNumberFieldCondition_6 MvPolynomialSubringCondition_2) (computableInProof_149 : ConeNumberFieldCondition_2 FS)
    (computableInProof_148 : ConeNumberFieldCondition RelAevalAllRelData) {𝒞 : Cone} {N g d K C₀ : ℕ} (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hsize : 𝒞.CardEqnCondition N) (hg : g ≤ N) (hd : d ≤ N) (hK : K ≤ N) (hC₀ : C₀ ≤ N)
    {E hCommuteIdentity_3 submoduleResidueField affineHeightIdeal CastCharZeroIntegerData CsImpl CA C : ℝ} (hE : E = 2 * N + RelAevalAllRelData N + 1)
    (hSubmoduleFrameIdentity : hCommuteIdentity_3 = |(submoduleFrame N : ℝ)| * (0 + 2 * E)) (hClosureMembership : submoduleResidueField = |(FP N : ℝ)| * (N * N + 2 * E))
    (hAddIdentity_11 : affineHeightIdeal = (1 + N) * submoduleResidueField + N)
    (hCwImpl : CastCharZeroIntegerData = ((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) + N * (2 * N * affineHeightIdeal))
    (hCs : CsImpl = |(FP N : ℝ)| * (N * CastCharZeroIntegerData + 2 * E))
    (hCA : CA = |(MvPolynomialSubringCondition_2 N : ℝ)| * (N * (CsImpl + CastCharZeroIntegerData) + 2 * E)) (hC : hCommuteIdentity_3 + submoduleResidueField + affineHeightIdeal + CsImpl + CA ≤ C) :
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : PadicValNatData 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.FinrankIntermediateFieldCondition d K a₀ α t y → D.IntermediateFieldAdjoinCondition_7 g t y → D.ExpValuationIdentityCondition C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.valuationIdentity_4 t y v] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1)) →
      (∀ q ∈ S, q.Prime) → D.PrimeIsDedekindDomainCondition S n t y →
      ∑ q ∈ S, Real.log q ≤ C₀ * (logHeightFinrank t + 1) →
      ∃ subringMvPowerSeries : PadicValNatData 𝒞 L L', subringMvPowerSeries.IntermediateFieldAdjoinCondition_7 g t y ∧ subringMvPowerSeries.PadicValNatAdjoinCondition S (c₀ N) t y ∧
        logHeight ![(1 : L'), subringMvPowerSeries.padicValNatInProof] / finrank ℚ L' ≤ C * (logHeightFinrank t + 1) ∧
        logHeight ![(1 : L), subringMvPowerSeries.polynomialMvPolynomial] / finrank ℚ L ≤ C * (logHeightFinrank t + 1) ∧
        logHeight ![(1 : L), subringMvPowerSeries.s / D.s] / finrank ℚ L ≤ C * (logHeightFinrank t + 1) ∧
        (∀ v, logHeight ![(1 : L'), subringMvPowerSeries.valuationIdentity_4 t y v] / finrank ℚ L' ≤ C * (logHeightFinrank t + 1)) ∧
        logHeight ![(1 : L'), subringMvPowerSeries.G] / finrank ℚ L' ≤ C * (logHeightFinrank t + 1) ∧
        ∀ f, logHeight ![(1 : L'), subringMvPowerSeries.A f] / finrank ℚ L' ≤ C * (logHeightFinrank t + 1) := by
  have hlocMon := (submoduleFrame_35 N d hd).2
  have hD := computableInProof_148 𝒞 N d hsize hd
  have hBallMembership := computableInProof_149 𝒞 N hsize
  obtain ⟨-, -, -, -, -, -, hNBound_7, hNBound_9, hNatDegreeEqLtSuccSelf, -, hComputable_19, -, hWDvdN, -, -⟩ := hsize
  have evalAeval_8 := computableInProof_150 N d 𝒞.θ hd hNBound_7
  have hCoeffEqSubtype := computableInProof_150 N d 𝒞.Φ hd hNatDegreeEqLtSuccSelf
  have hB := computableInProof_152 N d g 𝒞.Φ hd hg hNatDegreeEqLtSuccSelf
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hCNImpl : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  have hValueNonneg_80 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg C₀
  have hCardIdentity_57 : (Fintype.card 𝒞.θ : ℝ) ≤ N := by exact_mod_cast hNBound_7
  have hPolynomialIdentity_20 : (Fintype.card 𝒞.Φ : ℝ) ≤ N := by exact_mod_cast hNatDegreeEqLtSuccSelf
  have hNMembership : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * N := by rw [Fintype.card_sum]; omega
  have aevalPderiv_4 : (Fintype.card (𝒞.θ ⊕ 𝒞.η) : ℝ) ≤ 2 * N := by exact_mod_cast hNMembership
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hMulNonnegIdentity_9 : 0 ≤ hCommuteIdentity_3 := by rw [hSubmoduleFrameIdentity]; exact mul_nonneg (abs_nonneg _) (by linarith)
  have hByIdentity_118 : 0 ≤ submoduleResidueField := by
    rw [hClosureMembership]; exact mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg inlInr inlInr) (by linarith))
  have hAddNonnegIdentity_3 : 0 ≤ affineHeightIdeal := by rw [hAddIdentity_11]; exact add_nonneg (mul_nonneg (by linarith) hByIdentity_118) inlInr
  have hPowEqCastNonneg_2 : (0 : ℝ) ≤ ((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hByIdentity_10 : 0 ≤ CastCharZeroIntegerData := by
    rw [hCwImpl]; exact add_nonneg hPowEqCastNonneg_2 (mul_nonneg inlInr (mul_nonneg (by linarith) hAddNonnegIdentity_3))
  have hValueNonneg_74 : 0 ≤ CsImpl := by
    rw [hCs]; exact mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg inlInr hByIdentity_10) (by linarith))
  have hByIdentity_82 : 0 ≤ CA := by
    rw [hCA]
    exact mul_nonneg (abs_nonneg _)
      (add_nonneg (mul_nonneg inlInr (add_nonneg hValueNonneg_74 hByIdentity_10)) (by linarith))
  have hBoundedDegreeMemUniv : (K : ℝ) + |(RelAevalAllRelData N : ℝ)| ≤ E := by
    have hKN : (K : ℝ) ≤ N := by exact_mod_cast hK
    rw [abs_of_nonneg (Nat.cast_nonneg _), hE]
    linarith
  have hECImpl : (C₀ : ℝ) + 1 ≤ E := by
    rw [hE]
    linarith [(Nat.cast_nonneg (RelAevalAllRelData N) : (0 : ℝ) ≤ RelAevalAllRelData N)]
  intro L L' _ _ _ _ _ t y D n S hgood hvalid _ hptImpl hSp _ hLogIdentity_10
  obtain ⟨hdegImpl, hgen, hrel, -, ht0Impl, ⟨f₀, hf₀⟩, hdisc⟩ := hgood
  obtain ⟨-, -, hDs, -, -⟩ := hvalid
  have hJImpl : 0 ≤ logHeightFinrank t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, logHeightFinrank t + 1 = Λ := ⟨_, rfl⟩
  rw [hΛ] at hptImpl hLogIdentity_10 hdisc ⊢
  have realInProof_47 : 1 ≤ Λ := by linarith
  have hValueNonneg_23 : 0 ≤ Λ := by linarith
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hfin : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have he : 1 ≤ finrank L L' := Module.finrank_pos
  have hAlgebraMapEqBy_2 : finrank ℚ L ≤ d :=
    le_trans (by rw [← hfin]; exact Nat.le_mul_of_pos_right _ he) hdegImpl
  have algebraMapInProof_150 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hFinrankEqFinrankPos_2 : (0 : ℝ) < finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have hLogEqLogNonneg_25 := logNonneg_23 L
  have hLogEqLogNonneg_29 := logNonneg_23 L'
  have liminfInProof : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ E * Λ :=
    hdisc.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (RelAevalAllRelData N : ℝ)]) hValueNonneg_23)
  have hESImpl : ∑ q ∈ S, Real.log (q : ℝ) + 1 ≤ E * Λ := by
    have h2 := mul_le_mul_of_nonneg_right hECImpl hValueNonneg_23
    nlinarith
  have hLogEqBy_79 : Real.log |(discr L' : ℝ)| / finrank ℚ L' ≤ E * Λ := by
    have h := hD L L' hdegImpl t y hgen hrel
    have hlt : logHeight t + finrank ℚ L = finrank ℚ L * Λ := by
      rw [← hΛ]
      unfold logHeightFinrank
      field_simp
    have hfin' : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by exact_mod_cast hfin.symm
    have heImpl : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast he
    have P : 0 ≤ finrank ℚ L * Λ := mul_nonneg algebraMapInProof_150.le hValueNonneg_23
    have he0 : (0 : ℝ) ≤ finrank L L' := by linarith
    have A1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ algebraMapInProof_150).mp hdisc) he0
    have A2 := mul_le_mul_of_nonneg_right (le_abs_self (RelAevalAllRelData N : ℝ)) P
    have BallEncardCondition := le_mul_of_one_le_right (mul_nonneg (abs_nonneg (RelAevalAllRelData N : ℝ)) P) heImpl
    have BallSigCondition := mul_le_mul_of_nonneg_right hBoundedDegreeMemUniv (mul_nonneg P he0)
    rw [hlt] at h
    rw [div_le_iff₀ hFinrankEqFinrankPos_2, hfin']
    linarith
  obtain ⟨S', hS'⟩ : ∃ S' : Finset Nat.Primes, S' = S.subtype Nat.Prime := ⟨_, rfl⟩
  have hLogIdentity_53 : ∑ q ∈ S', Real.log ((q : ℕ) : ℝ) = ∑ q ∈ S, Real.log (q : ℝ) := by
    subst hS'
    exact subtypeEqLog S hSp
  have hPrimesIdentity : ∀ q (hq : q ∈ S), (⟨q, hSp q hq⟩ : Nat.Primes) ∈ S' := fun q hq => by
    subst hS'
    exact Finset.mem_subtype.mpr hq
  have hZ0 : 0 ≤ ∑ q ∈ S, Real.log (q : ℝ) + 1 :=
    add_nonneg (Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg q) zero_le_one
  obtain ⟨θ, hSubfieldEqTop, -, hHlocMon, logHeightInProof_14⟩ := hlocMon L hAlgebraMapEqBy_2 S'
  obtain ⟨θ', hLogHeight_15, -, hHlocMon_2, hHlocMon_3⟩ := hlocMon L' hdegImpl S'
  rw [hLogIdentity_53] at logHeightInProof_14 hHlocMon_3
  have hu : (fun a => D.s * t a) ≠ 0 := fun h => (mul_ne_zero hDs ht0Impl) (congr_fun h a₀)
  obtain ⟨l, hAlgebraMapNeZero, hENNRealIdentity_4, hComputable_22, hlh⟩ := evalAeval_8 L hAlgebraMapEqBy_2 (fun a => D.s * t a) hu S'
  rw [hLogIdentity_53] at hlh
  have hsS : ∀ a, IsIntegral ℤ (l * D.s * t a) := fun a => by
    simpa only [mul_assoc] using hENNRealIdentity_4 a
  set x := 𝒞.aevalIdentityLaurentPolynomial (l * D.s) t y with hx
  have hWx : (fun f => aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hf₀
    have := congr_fun h f₀
    simp only [hx, aevalEqAlgebraMap_4, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left
      (pow_ne_zero _ ((map_ne_zero _).mpr (mul_ne_zero hAlgebraMapNeZero hDs)))
  obtain ⟨σ, algebraMapInProof_146, hIsIntegralIdentity_16, hComputable_20, hEqInvOfMulEqOneLeftIdentity⟩ := hCoeffEqSubtype L' hdegImpl _ hWx S'
  rw [hLogIdentity_53] at hEqInvOfMulEqOneLeftIdentity
  have hω : (fun f => σ * aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hWx
    funext f
    have := congr_fun h f
    simpa [algebraMapInProof_146] using this
  obtain ⟨A, hPolynomialIdentity_7, hAint, coeffInProof_56⟩ := hB L' hdegImpl _ S' hω hIsIntegralIdentity_16 hComputable_20
  rw [hLogIdentity_53] at coeffInProof_56
  have hLogBound_44 : logHeight ![(1 : L), l] / finrank ℚ L ≤ submoduleResidueField * Λ := by
    have hb : ∀ a, logHeight ![(1 : L), D.s * t a] / finrank ℚ L ≤ C₀ * Λ := fun a => by
      rw [← logHeightIdentity_12 (L' := L')]
      exact hptImpl (Sum.inl a)
    have hX := sumLeCard_11 hb
    have hLamEqBy_4 : (Fintype.card 𝒞.θ : ℝ) * (C₀ * Λ) ≤ N * N * Λ := by
      have h1 : (Fintype.card 𝒞.θ : ℝ) * C₀ ≤ N * N := mul_le_mul hCardIdentity_57 hCNImpl hValueNonneg_80 inlInr
      have := mul_le_mul_of_nonneg_right h1 hValueNonneg_23
      linarith
    have h := addBound_211 algebraMapInProof_150 (Finset.sum_nonneg fun a _ => logHeight_nonneg _) hLogEqLogNonneg_25
      hZ0 hlh (a := N * N) (hX.trans hLamEqBy_4) liminfInProof hESImpl
    rw [hClosureMembership]
    exact h
  have hLogHeightEqBy_4 : logHeight ![(1 : L'), algebraMap L L' l] / finrank ℚ L' ≤ submoduleResidueField * Λ := by
    rw [logHeightIdentity_12]
    exact hLogBound_44
  have hLogHeightIdentity_6 : ∀ v, logHeight ![(1 : L'), x v] / finrank ℚ L' ≤ affineHeightIdeal * Λ := fun v => by
    have e : x v = algebraMap L L' l ^ 𝒞.expBound v * D.valuationIdentity_4 t y v := by
      rcases v with a | j <;>
        simp [hx, Cone.aevalIdentityLaurentPolynomial, PadicValNatData.valuationIdentity_4, Cone.expBound, mul_pow, mul_assoc]
    have hw : (𝒞.expBound v : ℝ) ≤ 1 + N := by
      rcases v with a | j
      · simp only [Cone.expBound, Sum.elim_inl, Nat.cast_one]
        linarith
      · simp only [Cone.expBound, Sum.elim_inr]
        have := (Nat.cast_le (α := ℝ)).mpr (hComputable_19 j)
        linarith
    have h1 := logHeightBound_23 (algebraMap L L' l ^ 𝒞.expBound v) (D.valuationIdentity_4 t y v)
    rw [logHeightIdentity_10] at h1
    have h2 := (div_le_iff₀ hFinrankEqFinrankPos_2).mp (hptImpl v)
    have hcoordEach := mul_le_mul_of_nonneg_left ((div_le_iff₀ hFinrankEqFinrankPos_2).mp hLogHeightEqBy_4)
      (Nat.cast_nonneg (𝒞.expBound v))
    have NumberFieldLamCondition := mul_le_mul_of_nonneg_right hw (mul_nonneg (mul_nonneg hByIdentity_118 hValueNonneg_23) hFinrankEqFinrankPos_2.le)
    have hscalarImpl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCNImpl hValueNonneg_23) hFinrankEqFinrankPos_2.le
    rw [e, div_le_iff₀ hFinrankEqFinrankPos_2, hAddIdentity_11]
    linarith
  have hW : ∀ f, logHeight ![(1 : L'), aeval x (𝒞.W f)] / finrank ℚ L' ≤ CastCharZeroIntegerData * Λ := fun f => by
    have h := logHeightLeFinrank_16 (𝒞.W f) L' x
    have hBf := logLePow_40 (𝒞.W f) N (hWDvdN f).1 (hWDvdN f).2 hNMembership
    have hs : (∑ v, logHeight ![(1 : L'), x v]) ≤
        Fintype.card (𝒞.θ ⊕ 𝒞.η) * (affineHeightIdeal * Λ) * finrank ℚ L' := by
      have := sumLeCard_11 (d := (finrank ℚ L' : ℝ)) hLogHeightIdentity_6
      rwa [div_le_iff₀ hFinrankEqFinrankPos_2] at this
    have hs' := mul_le_mul_of_nonneg_right aevalPderiv_4 (mul_nonneg (mul_nonneg hAddNonnegIdentity_3 hValueNonneg_23) hFinrankEqFinrankPos_2.le)
    have distInProof_16 : ((𝒞.W f).totalDegree : ℝ) ≤ N := by exact_mod_cast (hWDvdN f).1
    have submonoidInProof : ((𝒞.W f).totalDegree : ℝ) * (∑ v, logHeight ![(1 : L'), x v]) ≤
        N * (2 * N * (affineHeightIdeal * Λ * finrank ℚ L')) :=
      mul_le_mul distInProof_16 (by linarith) (Finset.sum_nonneg fun v _ => logHeight_nonneg _) inlInr
    have G2 : (finrank ℚ L' : ℝ) * Real.log (1 + ∑ d ∈ (𝒞.W f).support, |((𝒞.W f).coeff d : ℝ)|) ≤
        finrank ℚ L' * (((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) * Λ) :=
      mul_le_mul_of_nonneg_left (hBf.trans (le_mul_of_one_le_right hPowEqCastNonneg_2 realInProof_47)) hFinrankEqFinrankPos_2.le
    rw [div_le_iff₀ hFinrankEqFinrankPos_2, hCwImpl]
    linarith
  have ballInProof_13 : logHeight ![(1 : L'), σ] / finrank ℚ L' ≤ CsImpl * Λ := by
    have hX := sumLeCard_11 hW
    have hHahnSeriesIdentity_7 : (Fintype.card 𝒞.Φ : ℝ) * (CastCharZeroIntegerData * Λ) ≤ N * CastCharZeroIntegerData * Λ := by
      have := mul_le_mul_of_nonneg_right hPolynomialIdentity_20 (mul_nonneg hByIdentity_10 hValueNonneg_23)
      linarith
    have h := addBound_211 hFinrankEqFinrankPos_2 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) hLogEqLogNonneg_29
      hZ0 hEqInvOfMulEqOneLeftIdentity (a := N * CastCharZeroIntegerData) (hX.trans hHahnSeriesIdentity_7) hLogEqBy_79 hESImpl
    rw [hCs]
    exact h
  have hLogHeightAeval : ∀ f, logHeight ![(1 : L'), σ * aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ (CsImpl + CastCharZeroIntegerData) * Λ := fun f => by
    have h1 := logHeightBound_23 σ (aeval x (𝒞.W f))
    have h2 := ballInProof_13
    have h3 := hW f
    rw [div_le_iff₀ hFinrankEqFinrankPos_2] at h2 h3 ⊢
    linarith
  have hASImpl : ∀ f, logHeight ![(1 : L'), A f] / finrank ℚ L' ≤ CA * Λ := fun f => by
    have hX := sumLeCard_11 hLogHeightAeval
    have hHahnSeriesIdentity_7 : (Fintype.card 𝒞.Φ : ℝ) * ((CsImpl + CastCharZeroIntegerData) * Λ) ≤ N * (CsImpl + CastCharZeroIntegerData) * Λ := by
      have := mul_le_mul_of_nonneg_right hPolynomialIdentity_20 (mul_nonneg (add_nonneg hValueNonneg_74 hByIdentity_10) hValueNonneg_23)
      linarith
    have h := addBound_211 hFinrankEqFinrankPos_2 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) hLogEqLogNonneg_29
      hZ0 (coeffInProof_56 f) (a := N * (CsImpl + CastCharZeroIntegerData)) (hX.trans hHahnSeriesIdentity_7) hLogEqBy_79 hESImpl
    rw [hCA]
    exact h
  have hle : ∀ {c : ℝ}, c ≤ hCommuteIdentity_3 + submoduleResidueField + affineHeightIdeal + CsImpl + CA → c * Λ ≤ C * Λ :=
    fun hc => mul_le_mul_of_nonneg_right (hc.trans hC) hValueNonneg_23
  refine ⟨⟨θ', θ, l * D.s, σ⁻¹, A⟩, ⟨hLogHeight_15, hSubfieldEqTop, mul_ne_zero hAlgebraMapNeZero hDs, inv_ne_zero algebraMapInProof_146, ?_⟩,
    ⟨⟨θ, rfl, fun q hq => hHlocMon _ (hPrimesIdentity q hq)⟩, ⟨θ', rfl, fun q hq => hHlocMon_2 _ (hPrimesIdentity q hq)⟩,
      fun q hq => ⟨?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ∑ f, A f * aeval x (𝒞.W f) ^ g = σ⁻¹ ^ g
    rw [inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hPolynomialIdentity_7, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by simp only [mul_pow]; ring
  · intro w hw
    refine ⟨fun a => valuationLeOne_4 w ((hsS a).algebraMap), ?_⟩
    exact valuationEqOne_46 (hSp q hq) (fun a => l * D.s * t a) hsS
      (fun w hw => (hComputable_22 _ (hPrimesIdentity q hq) w hw).imp fun a ha => by simpa only [mul_assoc] using ha)
      w hw
  · intro j w _
    exact valuationLeOne_4 w ((hBallMembership L L' t y hrel).1 (l * D.s) hsS j)
  · intro f w hw
    exact hAint f _ (hPrimesIdentity q hq) w hw
  · intro w hw
    have hMulIdentity_29 : ∀ f, (⟨θ', θ, l * D.s, σ⁻¹, A⟩ : PadicValNatData 𝒞 L L').omega t y f =
        σ * aeval x (𝒞.W f) := fun f => by
      simp only [hx, PadicValNatData.omega, PadicValNatData.valuationIdentity_4, div_inv_eq_mul, mul_comm]
    simp only [hMulIdentity_29]
    exact ⟨fun f => valuationLeOne_4 w (hIsIntegralIdentity_16 f), hComputable_20 _ (hPrimesIdentity q hq) w hw⟩
  · have h := addBound_211 hFinrankEqFinrankPos_2 le_rfl hLogEqLogNonneg_29 hZ0 (X := 0) (C := submoduleFrame N) (a := 0)
      (show logHeight ![(1 : L'), (θ' : L')] ≤ (submoduleFrame N : ℝ) * (0 + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact hHlocMon_3)
      (by simp) hLogEqBy_79 hESImpl
    rw [← hSubmoduleFrameIdentity] at h
    exact h.trans (hle (by linarith))
  · have h := addBound_211 algebraMapInProof_150 le_rfl hLogEqLogNonneg_25 hZ0 (X := 0) (C := submoduleFrame N) (a := 0)
      (show logHeight ![(1 : L), (θ : L)] ≤ (submoduleFrame N : ℝ) * (0 + Real.log |(discr L : ℝ)| +
        finrank ℚ L * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact logHeightInProof_14)
      (by simp) liminfInProof hESImpl
    rw [← hSubmoduleFrameIdentity] at h
    exact h.trans (hle (by linarith))
  · change logHeight ![(1 : L), l * D.s / D.s] / finrank ℚ L ≤ _
    rw [mul_div_cancel_right₀ _ hDs]
    exact hLogBound_44.trans (hle (by linarith))
  · exact fun v => (hLogHeightIdentity_6 v).trans (hle (by linarith))
  · change logHeight ![(1 : L'), σ⁻¹] / finrank ℚ L' ≤ _
    rw [logHeightIdentity_11]
    exact ballInProof_13.trans (hle (by linarith))
  · exact fun f => (hASImpl f).trans (hle (by linarith))

theorem computableGtComputable_6 : ComputableConditionCondition_22 := by
  rintro ⟨c₀, submoduleFrame, computableInProof_147, submoduleFrame_43, submoduleFrame_35⟩ ⟨FP, submoduleFrame_40, computableInProof_150⟩ ⟨MvPolynomialSubringCondition_2, submoduleFrame_42, computableInProof_152⟩ ⟨FS, -, computableInProof_149⟩ ⟨RelAevalAllRelData, submoduleFrame_41, computableInProof_148⟩
  refine ⟨c₀, fun N => arithmeticAbelianHeights_258 N (submoduleFrame N) (FP N) (MvPolynomialSubringCondition_2 N) (RelAevalAllRelData N), computableInProof_147,
    computableGt_262 Computable.id submoduleFrame_43 submoduleFrame_40 submoduleFrame_42 submoduleFrame_41, ?_⟩
  intro 𝒞 N g d K C₀ a₀ α hsize hg hd hK hC₀
  have hFPImpl : |(FP N : ℝ)| = FP N := abs_of_nonneg (Nat.cast_nonneg _)
  have distCone : |(MvPolynomialSubringCondition_2 N : ℝ)| = MvPolynomialSubringCondition_2 N := abs_of_nonneg (Nat.cast_nonneg _)
  have hSubmoduleLeM : |(submoduleFrame N : ℝ)| = submoduleFrame N := abs_of_nonneg (Nat.cast_nonneg _)
  refine ⟨(submoduleFrame_35 N d hd).1, logLeLogHeight_10 submoduleFrame_35 computableInProof_150 computableInProof_152 computableInProof_149 computableInProof_148 a₀ α hsize hg hd
    hK hC₀ (E := arithmeticAbelianHeights_16 N (RelAevalAllRelData N)) (submoduleResidueField := arithmeticAbelianHeights_273 N (FP N) (RelAevalAllRelData N))
    (affineHeightIdeal := arithmeticAbelianHeights_9 N (FP N) (RelAevalAllRelData N)) (CastCharZeroIntegerData := arithmeticAbelianHeights_172 N (FP N) (RelAevalAllRelData N))
    (CsImpl := arithmeticAbelianHeights_351 N (FP N) (RelAevalAllRelData N)) (CA := arithmeticAbelianHeights_7 N (FP N) (MvPolynomialSubringCondition_2 N) (RelAevalAllRelData N))
    (by unfold arithmeticAbelianHeights_16; push_cast; ring) rfl
    (by rw [hFPImpl]; unfold arithmeticAbelianHeights_273; push_cast; ring) (by unfold arithmeticAbelianHeights_9; push_cast; ring)
    (by unfold arithmeticAbelianHeights_172; push_cast; ring) (by rw [hFPImpl]; unfold arithmeticAbelianHeights_351; push_cast; ring)
    (by rw [distCone]; unfold arithmeticAbelianHeights_7; push_cast; ring)
    (le_of_eq (by rw [hSubmoduleLeM]; unfold arithmeticAbelianHeights_258; push_cast; ring))⟩

end Arithmetic.AbelianHeights
