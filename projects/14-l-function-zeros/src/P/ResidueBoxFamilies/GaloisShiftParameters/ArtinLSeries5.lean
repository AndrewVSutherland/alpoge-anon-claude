module

public import P.ResidueBoxFamilies.GaloisShiftParameters.IicRexpLeRexp
public import P.ResidueBoxFamilies.GaloisShiftParameters.LabNonneg
public import P.GaloisResidueFamilies.AdmissibleParameters.MeasurableConditionLeOne

@[expose] public section

namespace ArtinLSeries.SubTranscendentalCondition

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.GSuppStartTheory
open scoped NNReal

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem cardBound_251 {G ι : Type} [Fintype G] [Fintype ι] (lab : ι → G) (start : ι → ℕ)
    {η β l : ℝ} (hη : 0 < η) (hβ : 0 < β) (hl : 0 ≤ l) (hw : ∀ i, (start i : ℝ) * η + β ≤ l)
    (hd : ∀ i j, i ≠ j → lab i = lab j →
      (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) :
    (Fintype.card ι : ℝ) ≤ Fintype.card G * (l / β + 1) := by
  classical
  have key : ∀ a b : ι, (start a : ℝ) * η + β < start b * η →
      ⌊(start a : ℝ) * η / β⌋₊ < ⌊(start b : ℝ) * η / β⌋₊ := by
    intro a b hab
    have h0 : 0 ≤ (start a : ℝ) * η / β := by positivity
    have h1 : (start a : ℝ) * η / β + 1 ≤ (start b : ℝ) * η / β := by
      rw [div_add_one hβ.ne', div_le_div_iff_of_pos_right hβ]
      linarith
    calc ⌊(start a : ℝ) * η / β⌋₊ < ⌊(start a : ℝ) * η / β⌋₊ + 1 := Nat.lt_succ_self _
      _ = ⌊(start a : ℝ) * η / β + 1⌋₊ := (Nat.floor_add_one h0).symm
      _ ≤ ⌊(start b : ℝ) * η / β⌋₊ := Nat.floor_le_floor h1
  have honeImpl : ∀ g : G, (((Finset.univ.filter fun i => lab i = g).card : ℕ) : ℝ) ≤ l / β + 1 := by
    intro g
    have hmapImpl : ∀ i ∈ Finset.univ.filter (fun i => lab i = g),
        ⌊(start i : ℝ) * η / β⌋₊ ∈ Finset.range (⌊l / β⌋₊ + 1) := by
      intro i _
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.floor_le_floor
      rw [div_le_div_iff_of_pos_right hβ]
      linarith [hw i]
    have hinj : Set.InjOn (fun i => ⌊(start i : ℝ) * η / β⌋₊)
        (Finset.univ.filter (fun i => lab i = g) : Set ι) := by
      intro i hi j hj hij
      by_contra hNeInProof
      have hi' : lab i = g := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      have hj' : lab j = g := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
      rcases hd i j hNeInProof (hi'.trans hj'.symm) with h | h
      · exact (key i j h).ne hij
      · exact (key j i h).ne hij.symm
    have hc := Finset.card_le_card_of_injOn _ (fun i hi => hmapImpl i hi) hinj
    rw [Finset.card_range] at hc
    have hfl := Nat.floor_le (div_nonneg hl hβ.le)
    calc (((Finset.univ.filter fun i => lab i = g).card : ℕ) : ℝ) ≤ ((⌊l / β⌋₊ + 1 : ℕ) : ℝ) := by
          exact_mod_cast hc
      _ ≤ l / β + 1 := by push_cast; linarith
  have hcard : Fintype.card ι = ∑ g : G, (Finset.univ.filter fun i => lab i = g).card :=
    Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_coe.2 (Finset.mem_univ (lab i)))
  rw [hcard, Nat.cast_sum]
  calc ∑ g : G, (((Finset.univ.filter fun i => lab i = g).card : ℕ) : ℝ) ≤ ∑ _g : G, (l / β + 1) :=
        Finset.sum_le_sum fun g _ => honeImpl g
    _ = Fintype.card G * (l / β + 1) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

open Classical in
theorem artinLSeries_49 (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (q : ℕ) [NeZero q] (D : InjectiveNumData F)
    {naturalInProof_56 K₀ c : ℕ} {B x h η β ε δ a' reprInProof A Cc IsDomainHenselianLocalRingCondition M : ℝ} (hx : 1 < x) (hg : g.β = h) (hEqInProof_45 : g.η = η)
    (hK : (g.K : ℝ) * η = Real.log x) (hok : SubalgebraBoundGSuppLogPosStartData D naturalInProof_56 K₀ η β) (hh : 0 < h)
    (hε : 0 < ε) (hδ : 0 < δ) (hCc : 0 ≤ Cc) (extInProof_5 : 0 ≤ IsDomainHenselianLocalRingCondition)
    (realInProof_158 : ∀ h' : ℝ, h ≤ h' → h' ≤ h * x → IndepConditionNumberFieldIsGalois w c B x sc h')
    (hmjImpl : ∀ a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0, (∀ τ, MeasurableCondition sc.n (a τ)) → (∀ τ, g.LamCondition (a τ)) →
      (∀ τ m μ, a τ m μ ≤ 1) → Nonempty (w.MulSemiringActionCarrier sc q a))
    (naturalInProof_71 : ∀ n : ℕ, x ^ ε ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ h' : ℝ, IndepConditionNumberFieldIsGalois w c B x sc h' →
      ∀ τ : L ≃ₐ[ℚ] L, ∀ J : ∀ ν : Fin (D.CutOutInWeightContainsSpecial n) ⊕ Fin (D.Bc n), w.MulSemiringActionCarrier sc ((fun _ => q) ν)
          fun τ' => MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (inlInr_24 L (D.g n) (D.g' n) τ ν τ')) h' η,
        SubmoduleExpIdentityCondition_2 w J (x ^ a')
          (h' * (∑ ν : Fin (D.CutOutInWeightContainsSpecial n) ⊕ Fin (D.Bc n), ∑ τ' : L ≃ₐ[ℚ] L,
              MatrixInProof.wt (MatrixInProof.matrixInProof_42 (inlInr_24 L (D.g n) (D.g' n) τ ν τ')) η n 0 naturalInProof_56) * Real.log q +
            D.CutOutInWeightContainsSpecial n * h' * n ^ 2 * (Cc * Real.log n + δ / 2 * Real.log x))
          (x ^ (-(A + 2))))
    (carrierInProof_34 : ∀ (ν β' : Type) [Fintype ν] [DecidableEq ν] [Fintype β'] [DecidableEq β'] (detEqFromCols : ν → β'),
      (Fintype.card ν : ℝ) ≤ x ^ reprInProof → (Fintype.card β' : ℝ) ≤ x ^ reprInProof →
      (∀ b, ((Finset.univ.filter fun n => detEqFromCols n = b).card : ℝ) ≤ x) →
      ∀ (start num : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ n τ j, ψ n τ j ≤ num n) → (∀ n, (num n : ℝ) ≤ x) →
      (∀ n τ (j : ℕ), β < ((j : ℝ) + 1) * η → ψ n τ j = 0) →
      (∀ n, (start n : ℝ) * η + β ≤ Real.log x) →
      (∀ n n', n ≠ n' → detEqFromCols n = detEqFromCols n' → ∀ τ, (∃ j, ψ n τ j ≠ 0) → (∃ j, ψ n' τ j ≠ 0) →
        (start n : ℝ) * η + β < start n' * η ∨ (start n' : ℝ) * η + β < start n * η) →
      ∀ D' : ℝ, ∀ J : ∀ n : ν, w.MulSemiringActionCarrier sc ((fun _ => q) n) fun τ' =>
          MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (toNatInProof_2 g.K (start n) (ψ n τ'))) h η,
        SubmoduleExpIdentityCondition_2 w J (x ^ reprInProof) D' (x ^ (-A)) →
        ∑ b, iicRexp (frobeniusWeight L) K₀ (Real.log x) (univFilter_15 L η detEqFromCols start ψ b) ≤
          D' / (h * x) - Real.log q * ∑ b, rexpInProof (Real.log x) (univFilter_15 L η detEqFromCols start ψ b) +
            ∑ b, (rexpInProof (Real.log x) (univFilter_15 L η detEqFromCols start ψ b) *
                eNNRealLeMetric (Real.log x) (univFilter_15 L η detEqFromCols start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
              Real.log x ^ 2 * rexpInProof (Real.log x) (univFilter_15 L η detEqFromCols start ψ b)) +
            IsDomainHenselianLocalRingCondition * ∑ n, (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)) +
            Fintype.card β' / Real.sqrt x)
    (hKc : ∀ n : ℕ, 1 ≤ D.CutOutInWeightContainsSpecial n ∧ 2 * D.CutOutInWeightContainsSpecial n ≤ Fintype.card F)
    (hQ : ∀ n : ℕ, D.Q n = Fintype.card F / D.CutOutInWeightContainsSpecial n)
    (hBc : ∀ n : ℕ, (D.Bc n : ℝ) ≤ Cc * D.CutOutInWeightContainsSpecial n)
    (hgx : ∀ n t k, D.g n t k ≤ n) (depInProof_135 : (naturalInProof_56 : ℝ) * η + η ≤ β)
    (hβ : 0 < β) (hM : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (Real.log x / β + 1) ≤ M) (hAevalEqZero : M ≤ x)
    (conjInProof_2 : M ≤ Fintype.card F)
    (hcountImpl : M * (Fintype.card F : ℝ) ^ 2 * (1 + Cc) * (2 * Real.log x * x ^ a' + 1) ≤ x ^ reprInProof)
    (hT : M * (Fintype.card F : ℝ) ^ 2 * (1 + Cc) * x ^ a' ≤ sc.T)
    (hxa : 1 ≤ x ^ a')
    (hAlgebraMapLeT : w.algebraMapInProof ^ 10 ≤ sc.T) (hAlgebraMapLeLog : w.algebraMapInProof ≤ Real.log x) (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (hErrBound : 4 * Real.log x * (x ^ (-(A + 2)) + 1 / sc.T) ≤ x ^ (-A))
    (naturalInProof_70 : ∀ n : ℕ, x ^ ε ≤ n → (1 + Cc) * (IsDomainHenselianLocalRingCondition + Fintype.card (L ≃ₐ[ℚ] L) ^ 2) ≤ Real.log n)
    (hPowBound_154 : ∀ n : ℕ, x ^ ε ≤ n →
      Fintype.card (L ≃ₐ[ℚ] L) * Cc * Real.log x ^ 2 ≤ δ / 2 * Real.log x * n)
    (hLogLePow_27 : Real.log x ^ 2 ≤ x ^ ε)
    (logInProof_175 : Real.log x * sc.T ^ 3 / (h * x) + (1 + M * Cc) / Real.sqrt x ≤ x ^ ε) :
    ∀ (ι : Type) [Fintype ι] (lab : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ),
      (∀ i, x ^ ε ≤ num i ∧ (num i : ℝ) ≤ x ^ (0.9 : ℝ)) →
      (∀ i, (start i : ℝ) * η + β ≤ Real.log x) →
      (∀ i j, i ≠ j → lab i = lab j →
        (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) →
      iicRexp (frobeniusWeight L) K₀ (Real.log x)
          (belowHsupp η (cardInProof_34 (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ) lab num start) ≤
        rexpInProof (Real.log x)
            (belowHsupp η (cardInProof_34 (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ) lab num start) *
          eNNRealLeMetric (Real.log x)
            (belowHsupp η (cardInProof_34 (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ) lab num start) /
            Fintype.card (L ≃ₐ[ℚ] L) +
        ∑ i, (num i : ℝ) ^ 2 * Real.exp (-((start i : ℝ) * η)) *
          ((Cc + 1) * Real.log (num i) + δ * Real.log x) +
        Real.exp (ε * Real.log x) * (1 + rexpInProof (Real.log x)
          (belowHsupp η (cardInProof_34 (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ) lab num start)) := by
  intro ι _ lab num start hnum hstart hdisj
  classical
  have hx0 : 0 < x := by linarith
  have hLogLeLx : 0 < Real.log x := Real.log_pos hx
  have hη : 0 < η := hok.hValuePos_2
  have hG1Impl : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have hM1 : 1 ≤ M :=
    le_trans (one_le_mul_of_one_le_of_one_le hG1Impl (by linarith [div_pos hLogLeLx hβ])) hM
  have hM0Impl : 0 ≤ M := by linarith
  have hF1Impl : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hF0 : (0 : ℝ) ≤ Fintype.card F := by linarith
  have hMap_2 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := one_le_pow₀ hF1Impl
  have hxe : 1 ≤ x ^ ε := Real.one_le_rpow hx.le hε.le
  have hClosedBallMembership : 0 ≤ x ^ a' := by linarith
  have hT0Impl : 0 ≤ sc.T := le_trans (by positivity) hAlgebraMapLeT
  have hCardEqHbound : (Fintype.card ι : ℝ) ≤ M :=
    (cardBound_251 lab start hη hβ hLogLeLx.le hstart hdisj).trans hM
  have hAlgebraMapIdentity_50 : Fintype.card ι ≤ Fintype.card F := by exact_mod_cast hCardEqHbound.trans conjInProof_2
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hAlgebraMapIdentity_50
  have hNumIdentity : ∀ k, 1 ≤ num k := fun k => by
    have : (1 : ℝ) ≤ num k := hxe.trans (hnum k).1
    exact_mod_cast this
  have hPowEqBy_608 : x ^ (0.9 : ℝ) ≤ x := by
    calc x ^ (0.9 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
      _ = x := Real.rpow_one x
  have hNumIdentity_6 : ∀ k, (num k : ℝ) ≤ x := fun k => (hnum k).2.trans hPowEqBy_608
  have hs : ∀ k, start k + naturalInProof_56 ≤ g.K := by
    intro k
    have h1 : ((start k : ℝ) + naturalInProof_56 + 1) * η ≤ (g.K : ℝ) * η := by
      calc ((start k : ℝ) + naturalInProof_56 + 1) * η = (start k : ℝ) * η + ((naturalInProof_56 : ℝ) * η + η) := by ring
        _ ≤ Real.log x := by linarith [hstart k, depInProof_135]
        _ = (g.K : ℝ) * η := hK.symm
    have h2 : (start k : ℝ) + naturalInProof_56 + 1 ≤ g.K := le_of_mul_le_mul_right h1 hη
    have : start k + naturalInProof_56 + 1 ≤ g.K := by exact_mod_cast h2
    omega
  have hCoeffMembership : ∀ k, D.Q (num k) * D.CutOutInWeightContainsSpecial (num k) ≤ Fintype.card F := fun k => by
    rw [hQ]; exact Nat.div_mul_le_self _ _
  have hInfinitePlaceBound_2 : ∀ (f : ι → ℝ) (c : ℝ), 0 ≤ c → (∀ k, f k ≤ c) → ∑ k, f k ≤ M * c := by
    intro f c hc hf
    calc ∑ k, f k ≤ ∑ _k : ι, c := Finset.sum_le_sum fun k _ => hf k
      _ = Fintype.card ι * c := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ M * c := mul_le_mul_of_nonneg_right hCardEqHbound hc
  have hper : ∀ k, (Fintype.card F : ℝ) * ((D.Q (num k) : ℝ) * ((D.CutOutInWeightContainsSpecial (num k) : ℝ) +
        (D.Bc (num k) : ℝ))) ≤ (Fintype.card F : ℝ) ^ 2 * (1 + Cc) ∧
      (Fintype.card F : ℝ) * ((D.Q (num k) : ℝ) * (D.Bc (num k) : ℝ)) ≤
        (Fintype.card F : ℝ) ^ 2 * Cc ∧
      (Fintype.card F : ℝ) * (D.Q (num k) : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by
    intro k
    have hB := hBc (num k)
    have hq : (D.Q (num k) : ℝ) * D.CutOutInWeightContainsSpecial (num k) ≤ Fintype.card F := by exact_mod_cast hCoeffMembership k
    have hK1 : (1 : ℝ) ≤ D.CutOutInWeightContainsSpecial (num k) := by exact_mod_cast (hKc (num k)).1
    have hAevalGtElim : (0 : ℝ) ≤ D.Q (num k) := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_left hB (mul_nonneg hF0 hAevalGtElim)
    have e2 := mul_le_mul_of_nonneg_left hq hF0
    have e3Impl := mul_le_mul_of_nonneg_left hq (mul_nonneg hF0 hCc)
    have e4 := mul_le_mul_of_nonneg_left hK1 (mul_nonneg hF0 hAevalGtElim)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hFilterIdentity_3 : (Fintype.card (NumCarrier D num) : ℝ) ≤ M * ((Fintype.card F : ℝ) ^ 2 * (1 + Cc)) := by
    rw [cardIdentity_136]; push_cast
    exact hInfinitePlaceBound_2 _ _ (mul_nonneg (sq_nonneg _) (by linarith)) fun k => (hper k).1
  have hcardB : (Fintype.card (NumCarrier_2 D num) : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 * (1 + M * Cc) := by
    rw [cardIdentity_96]; push_cast
    have := hInfinitePlaceBound_2 _ _ (mul_nonneg (sq_nonneg _) hCc) fun k => (hper k).2.1
    linarith
  have hcardS : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) ≤
      M * (Fintype.card F : ℝ) ^ 2 := by
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]; push_cast
    exact hInfinitePlaceBound_2 _ _ (sq_nonneg _) fun k => (hper k).2.2
  have hP0 : 0 ≤ M * (Fintype.card F : ℝ) ^ 2 * (1 + Cc) :=
    mul_nonneg (mul_nonneg hM0Impl (sq_nonneg _)) (by linarith)
  have hbig : M * (Fintype.card F : ℝ) ^ 2 * (1 + Cc) ≤
      M * (Fintype.card F : ℝ) ^ 2 * (1 + Cc) * (2 * Real.log x * x ^ a' + 1) :=
    le_mul_of_one_le_right hP0 (by linarith [mul_nonneg hLogLeLx.le hClosedBallMembership])
  have hCardEqBy_57 : (Fintype.card (NumCarrier D num) : ℝ) ≤ x ^ reprInProof := by linarith
  have hCardEqBy_98 : (Fintype.card (NumCarrier_2 D num) : ℝ) ≤ x ^ reprInProof := by
    have intermediateFieldIndepConditionMap := mul_le_mul_of_nonneg_right hM1 (sq_nonneg (Fintype.card F : ℝ))
    have subNeZero := mul_nonneg (mul_nonneg hM0Impl (sq_nonneg (Fintype.card F : ℝ))) hCc
    linarith
  have hN : (Fintype.card (NumCarrier D num) : ℝ) ≤ sc.T := by
    have := le_mul_of_one_le_right hP0 hxa
    linarith
  have hRT : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a' ≤ sc.T := by
    have e5 := mul_le_mul_of_nonneg_right hcardS hClosedBallMembership
    have e6 := mul_nonneg (mul_nonneg (mul_nonneg hM0Impl (sq_nonneg (Fintype.card F : ℝ))) hClosedBallMembership) hCc
    linarith
  have hlev : ∀ k, h ≤ expInProof_57 h η g.K (start k) naturalInProof_56 ∧
      expInProof_57 h η g.K (start k) naturalInProof_56 ≤ h * x := by
    intro k
    have hz : (0 : ℤ) ≤ (g.K : ℤ) - start k - naturalInProof_56 := by have := hs k; omega
    have hz' : (((g.K : ℤ) - start k - naturalInProof_56 : ℤ) : ℝ) * η ≤ Real.log x := by
      rw [← hK]
      apply mul_le_mul_of_nonneg_right _ hη.le
      push_cast
      linarith [(Nat.cast_nonneg (start k) : (0 : ℝ) ≤ start k),
        (Nat.cast_nonneg naturalInProof_56 : (0 : ℝ) ≤ naturalInProof_56)]
    unfold expInProof_57
    constructor
    · have : 0 ≤ (((g.K : ℤ) - start k - naturalInProof_56 : ℤ) : ℝ) * η :=
        mul_nonneg (by exact_mod_cast hz) hη.le
      exact le_mul_of_one_le_right hh.le (Real.one_le_exp this)
    · have := Real.exp_le_exp.2 hz'
      rw [Real.exp_log hx0] at this
      exact mul_le_mul_of_nonneg_left this hh.le
  have hsn : sc.n = ⌈x⌉₊ := (realInProof_158 h le_rfl (le_mul_of_one_le_right hh.le hx.le)).n_eq
  have hPrimesGt_3 : ∀ (n : NumCarrier D num) (τ' : L ≃ₐ[ℚ] L),
      MeasurableCondition sc.n (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (toNatInProof_2 g.K (start n.1) (numCarrierNum L D num lab naturalInProof_56 n τ'))) h η) ∧
      g.LamCondition (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (toNatInProof_2 g.K (start n.1) (numCarrierNum L D num lab naturalInProof_56 n τ'))) h η) ∧
      ∀ j μ, MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (toNatInProof_2 g.K (start n.1) (numCarrierNum L D num lab naturalInProof_56 n τ'))) h η j μ ≤ 1 := by
    intro n τ'
    have hbound : ∀ i, toNatInProof_2 g.K (start n.1) (numCarrierNum L D num lab naturalInProof_56 n τ') i ≤ num n.1 := by
      intro i
      unfold toNatInProof_2
      split_ifs
      · exact numBoundInProof_4 L D hok num lab n τ' _
      · exact Nat.zero_le _
    have hsupp : ∀ i, toNatInProof_2 g.K (start n.1) (numCarrierNum L D num lab naturalInProof_56 n τ') i ≠ 0 →
        0 ≤ i ∧ i < g.K := by
      intro i hi
      unfold toNatInProof_2 at hi
      split_ifs at hi with hc
      · obtain ⟨hc1, hc2Impl⟩ := hc
        constructor <;> omega
      · exact absurd rfl hi
    obtain ⟨h1, h2, h3⟩ := measurableConditionLeOne_7 g _ hbound hsupp
    rw [hg, hEqInProof_45] at h1 h2 h3
    refine ⟨?_, h2, h3⟩
    obtain ⟨a1, a2, a3, a4Impl⟩ := h1
    refine ⟨a1, a2, a3, fun m hm => a4Impl m ?_⟩
    have : (num n.1 : ℝ) ≤ ⌈x⌉₊ := (hNumIdentity_6 n.1).trans (Nat.le_ceil x)
    have : num n.1 ≤ ⌈x⌉₊ := by exact_mod_cast this
    omega
  obtain ⟨J⟩ : Nonempty (∀ n : NumCarrier D num, w.MulSemiringActionCarrier sc ((fun _ => q) n) fun τ' =>
      MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (toNatInProof_2 g.K (start n.1) (numCarrierNum L D num lab naturalInProof_56 n τ'))) h η) :=
    ⟨fun n => Classical.choice (hmjImpl
      (fun τ' => MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (toNatInProof_2 g.K (start n.1) (numCarrierNum L D num lab naturalInProof_56 n τ'))) h η)
      (fun τ' => (hPrimesGt_3 n τ').1) (fun τ' => (hPrimesGt_3 n τ').2.1) (fun τ' => (hPrimesGt_3 n τ').2.2))⟩
  have scInProof_7 := algebraMapCard_2 L D (⇑e) num start lab hh hη hok.g_supp hok.hValueNonneg_19 hs w sc q
    (R := x ^ a') (ε := x ^ (-(A + 2)))
    (fun k => expInProof_57 h η g.K (start k) naturalInProof_56 *
        (∑ ν : Fin (D.CutOutInWeightContainsSpecial (num k)) ⊕ Fin (D.Bc (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
          MatrixInProof.wt (MatrixInProof.matrixInProof_42 (inlInr_24 L (D.g (num k)) (D.g' (num k)) (lab k) ν τ'))
            η (num k) 0 naturalInProof_56) * Real.log q +
      D.CutOutInWeightContainsSpecial (num k) * expInProof_57 h η g.K (start k) naturalInProof_56 * (num k : ℝ) ^ 2 *
        (Cc * Real.log (num k) + δ / 2 * Real.log x))
    (fun k J' => naturalInProof_71 (num k) (hnum k).1 (hnum k).2 _ (realInProof_158 _ (hlev k).1 (hlev k).2) (lab k) J')
    hxa (Real.rpow_nonneg hx0.le _) hRT hN hAlgebraMapLeT hΛ J
  have factorialInProof_189 : 2 * w.algebraMapInProof * (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a' + 1 ≤
      x ^ reprInProof := by
    have e1 : 2 * w.algebraMapInProof * ((Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a') ≤
        2 * Real.log x * ((Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a') :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Nat.cast_nonneg _) hClosedBallMembership)
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardS hClosedBallMembership)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hLogLeLx.le)
    have e3Impl := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hLogLeLx.le hM0Impl)
      (sq_nonneg (Fintype.card F : ℝ))) hClosedBallMembership) hCc
    have e4 := mul_le_mul_of_nonneg_right hM1 (sq_nonneg (Fintype.card F : ℝ))
    have e5 := mul_nonneg (mul_nonneg hM0Impl (sq_nonneg (Fintype.card F : ℝ))) hCc
    linarith
  have hMulLeOfLeOneLeftIdentity : 4 * w.algebraMapInProof * (x ^ (-(A + 2)) + 1 / sc.T) ≤ x ^ (-A) := by
    have hnn : 0 ≤ x ^ (-(A + 2)) + 1 / sc.T :=
      add_nonneg (Real.rpow_nonneg hx0.le _) (div_nonneg zero_le_one hT0Impl)
    exact (mul_le_mul_of_nonneg_right (by linarith) hnn).trans hErrBound
  have hLeRflIdentity_61 := finMean L scInProof_7 factorialInProof_189 le_rfl hMulLeOfLeOneLeftIdentity
  have hAevalIdentity_16 : ∀ (n : NumCarrier D num) (τ : L ≃ₐ[ℚ] L) (j : ℕ), β < ((j : ℝ) + 1) * η →
      numCarrierNum L D num lab naturalInProof_56 n τ j = 0 := by
    intro n τ j hj
    apply numEqZero L D hok num lab
    by_contra hlt
    push_neg at hlt
    have h1 : j + 1 ≤ naturalInProof_56 := hlt
    have h2 : ((j : ℝ) + 1) ≤ naturalInProof_56 := by exact_mod_cast h1
    have := mul_le_mul_of_nonneg_right h2 hη.le
    linarith [hok.logPos]
  have hAddLePow_3 := carrierInProof_34 (NumCarrier D num) (NumCarrier_2 D num) (numCarrierNum_2 D (⇑e) num) hCardEqBy_57 hCardEqBy_98
    (fun b => le_trans (Nat.cast_le.2 (univLeCard_21 D (⇑e) num b)) (hCardEqHbound.trans hAevalEqZero))
    (fun n => start n.1) (fun n => num n.1) (numCarrierNum L D num lab naturalInProof_56)
    (fun n τ j => numBoundInProof_4 L D hok num lab n τ j) (fun n => hNumIdentity_6 n.1) hAevalIdentity_16
    (fun n => hstart n.1)
    (fun n n' hNeInProof hb τ h1 h2 => by
      obtain ⟨hk, hl1Impl, hl2Impl⟩ := labDistinct_2 L D (⇑e) num lab naturalInProof_56 n n' hNeInProof hb τ h1 h2
      exact hdisj n.1 n'.1 hk (hl1Impl.trans hl2Impl.symm))
    _ J hLeRflIdentity_61
  have polynomialPadicAlgCl_2 := iicRexpLeRexp L D (⇑e) e.injective lab num start (K := g.K) (h := h) (lq := Real.log q)
    (IsDomainHenselianLocalRingCondition := Cc) (CC := IsDomainHenselianLocalRingCondition) (CardBoxCondition := Cc) (δ := δ / 2) (algebraMapInProof := w.algebraMapInProof * sc.T ^ 3)
    hok hx hK hs hh hCc extInProof_5 hCc (by linarith) hNumIdentity hCoeffMembership (fun k => hBc (num k)) hAddLePow_3
  have hE : 0 ≤ rexpInProof (Real.log x) (belowHsuppCard L D naturalInProof_56 η lab num start) := by
    unfold rexpInProof
    exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hLogLeLx.le fun u _ =>
      mul_nonneg (labNonneg L D naturalInProof_56 η lab num start τ u) (Real.exp_pos _).le
  have htermImpl : ∀ k, (num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
        (Cc * Real.log (num k) + δ / 2 * Real.log x +
          (1 + Cc) * (IsDomainHenselianLocalRingCondition + Fintype.card (L ≃ₐ[ℚ] L) ^ 2)) +
      Fintype.card (L ≃ₐ[ℚ] L) * Cc * Real.log x ^ 2 * num k *
        Real.exp (-((start k : ℝ) * η)) ≤
      (num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
        ((Cc + 1) * Real.log (num k) + δ * Real.log x) := by
    intro k
    have h1 := naturalInProof_70 (num k) (hnum k).1
    have h2 := hPowBound_154 (num k) (hnum k).1
    have hex := Real.exp_pos (-((start k : ℝ) * η))
    have hn0Impl : (0 : ℝ) ≤ num k := Nat.cast_nonneg _
    have A1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg (num k : ℝ)) hex.le)
    have A2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hn0Impl hex.le)
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => htermImpl k
  have hMulLeMulOfNonnegRightIdentity_40 := mul_le_mul_of_nonneg_right hLogLePow_27 hE
  have hlast : (w.algebraMapInProof * sc.T ^ 3 / (h * x) + Fintype.card (NumCarrier_2 D num) / Real.sqrt x) /
      (Fintype.card F : ℝ) ^ 2 ≤ x ^ ε := by
    have hMap_2 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := one_le_pow₀ hF1Impl
    have hhx : 0 < h * x := mul_pos hh hx0
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    have coefficientNormMvPolynomial : 0 ≤ sc.T ^ 3 := pow_nonneg hT0Impl 3
    have a1 : w.algebraMapInProof * sc.T ^ 3 / (h * x) ≤ Real.log x * sc.T ^ 3 / (h * x) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAlgebraMapLeLog coefficientNormMvPolynomial) hhx.le
    have a3 : 0 ≤ Real.log x * sc.T ^ 3 / (h * x) := div_nonneg (mul_nonneg hLogLeLx.le coefficientNormMvPolynomial) hhx.le
    have b1Impl : w.algebraMapInProof * sc.T ^ 3 / (h * x) / (Fintype.card F : ℝ) ^ 2 ≤
        Real.log x * sc.T ^ 3 / (h * x) :=
      (div_le_div_of_nonneg_right a1 (by positivity)).trans (div_le_self a3 hMap_2)
    have b2Impl : (Fintype.card (NumCarrier_2 D num) : ℝ) / Real.sqrt x / (Fintype.card F : ℝ) ^ 2 ≤
        (1 + M * Cc) / Real.sqrt x := by
      rw [div_div, div_le_div_iff₀ (by positivity) hsx]
      linarith [mul_le_mul_of_nonneg_right hcardB hsx.le]
    rw [add_div]
    linarith
  have hXBound_4 : Real.exp (ε * Real.log x) = x ^ ε := by rw [Real.rpow_def_of_pos hx0, mul_comm]
  have withTopInProof_7 : belowHsupp η (cardInProof_34 (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ) lab num start =
      belowHsuppCard L D naturalInProof_56 η lab num start := rfl
  rw [hXBound_4, withTopInProof_7]
  linarith

end ArtinLSeries.SubTranscendentalCondition
