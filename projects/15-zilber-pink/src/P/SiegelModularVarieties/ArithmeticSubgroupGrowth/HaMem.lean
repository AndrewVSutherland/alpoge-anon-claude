import P.SiegelModularVarieties.ProductLieSubalgebras.PowBound
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.SubringAffineHeightCondition
import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearLieCondition2
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.CardEqT
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.MvPolynomialIdentity
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.AevalEqSpan
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.FromBlocksIdentity
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.ProveClosedDistanceConstraints
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.SubmonoidClosureMonoidHom
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.HaveIAlgebraMap
set_option autoImplicit false
noncomputable section
section
open Matrix
namespace SiegelModularVarieties.GaloisOrbitLemmas
theorem cardPolynomialIdentity_2 : ContainsSpecialLinearCardCondition_12 := by
  intro p _ R₀ hR hg₀
  refine ⟨2 * Fintype.card p ^ 2 + 4 * Fintype.card p + 1, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hg₀)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun B hB => ?_⟩
  set P := Fintype.card p with hP
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have logHeightInProof_8 : (P : ℝ) + 1 ≤ B ^ P := by
    have h1 : ((P + 1 : ℕ) : ℝ) ≤ ((2 ^ P : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := P)
    push_cast at h1
    exact h1.trans (pow_le_pow_left₀ (by norm_num) hB P)
  have hfac : ∀ n ≤ P, (n.factorial : ℝ) ≤ B ^ (P * P) := fun n hn => by
    have h1 : (n.factorial : ℝ) ≤ (P : ℝ) ^ P := by
      exact_mod_cast (Nat.factorial_le hn).trans (Nat.factorial_le_pow P)
    calc (n.factorial : ℝ) ≤ (P : ℝ) ^ P := h1
      _ ≤ (B ^ P) ^ P := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) P
      _ = B ^ (P * P) := by rw [← pow_mul]
  have hb1 : (1 : ℝ) ≤ (P : ℝ) * B ^ 2 + 1 := by
    have : (0 : ℝ) ≤ (P : ℝ) * B ^ 2 := by positivity
    linarith
  have hpowImpl : ∀ n ≤ P, ((P : ℝ) * B ^ 2 + 1) ^ n ≤ B ^ (P * (P + 2)) := fun n hn => by
    have hB2 : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB1
    have h1 : (P : ℝ) * B ^ 2 + 1 ≤ B ^ (P + 2) := by
      rw [pow_add]; nlinarith
    calc ((P : ℝ) * B ^ 2 + 1) ^ n ≤ ((P : ℝ) * B ^ 2 + 1) ^ P := pow_le_pow_right₀ hb1 hn
      _ ≤ (B ^ (P + 2)) ^ P := pow_le_pow_left₀ (by linarith) h1 P
      _ = B ^ (P * (P + 2)) := by rw [← pow_mul, mul_comm]
  constructor
  · intro n x hx hli t μ ht i
    have hnPImpl : n ≤ P := by
      have := hli.fintype_card_le_finrank
      simpa [Module.finrank_fintype_fun_eq_card] using this
    have hp : Nonempty p := by
      rw [← Fintype.card_pos_iff, ← hP]; have := i.2; omega
    obtain ⟨a⟩ := hp
    have hμ : 0 ≤ μ := (abs_nonneg _).trans (ht a)
    have h := factorialCard_2 B hB1 x hx hli t μ ht i
    have hn' : (n : ℝ) ≤ B ^ P := by
      have : (n : ℝ) ≤ P := by exact_mod_cast hnPImpl
      linarith
    have hP' : (P : ℝ) ≤ B ^ P := by linarith
    refine h.trans ?_
    calc ((n : ℝ) * (n.factorial * ((P : ℝ) * B ^ 2 + 1) ^ n)) * ((P : ℝ) * B * μ)
        ≤ (B ^ P * (B ^ (P * P) * B ^ (P * (P + 2)))) * (B ^ P * B * μ) := by
          gcongr
          · exact hfac n hnPImpl
          · exact hpowImpl n hnPImpl
      _ = B ^ (2 * P ^ 2 + 4 * P + 1) * μ := by
          rw [← pow_succ, ← pow_add, ← pow_add, ← mul_assoc, ← pow_add]
          congr 2
          ring
  · intro s hs
    obtain ⟨Δ, hΔ, boundedDegree_143, integerInProof_26⟩ := submoduleMembership_85 B hB1 s hs
    refine ⟨Δ, hΔ, boundedDegree_143.trans ?_, integerInProof_26⟩
    calc (P.factorial : ℝ) * ((P : ℝ) * B ^ 2 + 1) ^ P ≤ B ^ (P * P) * B ^ (P * (P + 2)) :=
          mul_le_mul (hfac P le_rfl) (hpowImpl P le_rfl) (by positivity) (by positivity)
      _ = B ^ (P * P + P * (P + 2)) := (pow_add _ _ _).symm
      _ ≤ B ^ (2 * P ^ 2 + 4 * P + 1) := pow_le_pow_right₀ hB1 (by nlinarith)
end SiegelModularVarieties.GaloisOrbitLemmas
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
theorem posGramMap : MatrixPosDefCondition_3 → ContainsSpecialLinearCardCondition_12 → ContainsSpecialLinearSubmonoid := by
  classical
  intro pos gram g R₀ hR hg₀
  let p := (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) × (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)
  have b₀ : Fintype.card p ≤ SiegelOptimalBounds.E 1 R₀ := SiegelOptimalBounds.integralBoundEqMin hR (SiegelOptimalBounds.Le.cardInProof_26 (SiegelOptimalBounds.Le.subInProof_2 hg₀))
  obtain ⟨c₀, b₁, hc₀⟩ := gram p _ (hR.E 1) b₀
  rw [SiegelOptimalBounds.addIdentity_3] at b₁
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 2) b₀)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 2) b₁)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 2) hR ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun G _ y A K B hA hy hB hb => ?_⟩
  let u : DerivationConstLinOrdCases g ℤ →+ (p → ℤ) := AddMonoidHom.mk' (fun z x => z x.1 x.2) fun _ _ => rfl
  let u' : (p → ℤ) →+ DerivationConstLinOrdCases g ℤ := AddMonoidHom.mk' (fun z => Matrix.of fun a b => z (a, b)) fun _ _ => rfl
  have hu : ∀ z, u' (u z) = z := fun _ => rfl
  have hy' : SubmonoidCondition_2 fun γ => u (y γ) := by
    intro γ
    obtain ⟨M, hM⟩ := hy γ
    refine ⟨u.comp (M.comp u'), fun δ => ?_⟩
    simp only [AddMonoidHom.comp_apply, hu, hM, map_add, map_nsmul]
  obtain ⟨w, hw, hs⟩ := pos G p _ A K hA hy'
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => u (y (w j))) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    have := hb _ _ (hw j) a.1 a.2
    rwa [Int.norm_eq_abs] at this)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (powBoundInProof_142 K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  by_cases hF : ∀ γ, {j | Dv l (φ (y (γ * w j)))}.ncard ≤ Fintype.card p
  · exact Or.inr ⟨w, fun γ => (hF γ).trans (Nat.le_add_left _ _)⟩
  left
  obtain ⟨γ, hγ⟩ := not_forall.1 hF
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  obtain ⟨M, hM⟩ := hy γ
  intro δ a b
  let ψ : (p → ℤ) →+ ℤ := (AddMonoidHom.mk' (fun z : DerivationConstLinOrdCases g ℤ => z a b) fun _ _ => rfl).comp
    (φ.comp ((AddMonoidHom.id _ + 4 • M).comp u'))
  have hψ : ∀ ε, ψ (u (y ε)) = φ (y (γ * ε)) a b := fun ε => by
    rw [hM]
    rfl
  have h2 := hΔ s (u (y (γ⁻¹ * δ))) (by rw [Set.image_image]; exact hs s hcard.ge _)
  have h3 : ∀ z ∈ Submodule.span ℤ ((fun j => u (y (w j))) '' s), (l : ℤ) ∣ ψ z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      rw [hψ]
      exact (Set.mem_toFinset.1 (hsub hj)) a b
    | zero => simp
    | add _ _ _ _ h h' => rw [map_add]; exact dvd_add h h'
    | smul r _ _ h => rw [map_zsmul]; exact Dvd.dvd.mul_left h r
  have h4 := h3 _ h2
  rw [map_zsmul, hψ, mul_inv_cancel_left, smul_eq_mul] at h4
  refine ((Nat.prime_iff_prime_int.1 hl).dvd_or_dvd h4).resolve_left fun h => hN ?_
  exact (Int.natCast_dvd_natCast.1 h).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩))
end SiegelModularVarieties.GaloisOrbitLemmas
end

section
set_option linter.deprecated false
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
variable {g : ℕ}
theorem finrankCard : CoreConditionSpanInsertCondition → ContainsSpecialLinearCondition_8 := by
  intro evalEqSum g R₀ hR hg₀
  obtain ⟨hmul, honeImpl, -⟩ := evalEqSum g
  set N := Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) with hN
  refine ⟨Module.finrank ℝ (DerivationConstLinOrdCases g ℝ) + 2 * (N + 2), (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hg₀)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR ?_)
    rw [Module.finrank_matrix, Module.finrank_self, hN]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun G _ σ σ' A y B hB hy hA => ⟨?_, ?_⟩⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : Bd 1 (1 : DerivationConstLinOrdCases g ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* submoduleAddSubmonoid g, (∀ a ∈ A, Bd B (τ a).1 ∧ Bd B (τ a)⁻¹.1) → ∀ k γ, SubGenBotBotMemCases A k γ →
        Bd (B ^ ((N + 2) * k)) (kroneckerMapCast_2 (τ γ)) ∧ Bd (B ^ ((N + 2) * k)) (kroneckerMapCast_2 (τ γ)⁻¹) := by
      rintro τ hτ k _ ⟨L, hL, locInProof_63, rfl⟩
      suffices h : Bd (B ^ ((N + 2) * L.length)) (kroneckerMapCast_2 (τ L.prod)) ∧ Bd (B ^ ((N + 2) * L.length)) (kroneckerMapCast_2 (τ L.prod)⁻¹) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨wordInProof h.1 this, wordInProof h.2 this⟩
      clear hL
      induction L with
      | nil => simpa [honeImpl] using h1
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => locInProof_63 x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (locInProof_63 δ List.mem_cons_self)
        have h6Impl : N * (B ^ 2 * B ^ ((N + 2) * L.length)) ≤ B ^ ((N + 2) * (L.length + 1)) :=
          (mul_le_mul_of_nonneg_right hNB (by positivity)).trans_eq (by ring)
        rw [List.prod_cons, map_mul, _root_.mul_inv_rev, hmul, hmul, List.length_cons]
        exact ⟨wordInProof (cardInProof_53 (normMulLeMulLeMul_2 h4 h5) h2) h6Impl,
          wordInProof (cardInProof_53 h3 (normMulLeMulLeMul_2 h5 (by rwa [inv_inv]))) (by rwa [mul_comm _ (B ^ 2)])⟩
    intro k γ hγ
    obtain ⟨h2, h3⟩ := word σ (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩) k γ hγ
    obtain ⟨-, h4⟩ := word σ' (fun a ha => (hA a ha).2.2) k γ hγ
    rw [← pow_mul]
    have h5 : B ^ ((N + 2) * k) ≤ B ^ ((Module.finrank ℝ (DerivationConstLinOrdCases g ℝ) + 2 * (N + 2)) * (k + 1)) :=
      pow_le_pow_right₀ hB1 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨wordInProof (cardInProof_53 (cardInProof_53 h2 hy) h4) ?_, wordInProof h2 h5, wordInProof h3 h5⟩
    calc (N : ℝ) * (N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k))
        ≤ B ^ N * (B ^ N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k)) := by gcongr
      _ = B ^ (2 * (N + 2) * k + 2 * N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hB1 (by nlinarith [Nat.zero_le (Module.finrank ℝ (DerivationConstLinOrdCases g ℝ) * (k + 1))])
  set o : G → DerivationConstLinOrdCases g ℤ := fun γ => kroneckerMapCast_2 (σ γ) * y * kroneckerMapCast_2 (σ' γ)⁻¹ with ho
  have tmul : ∀ a b : DerivationConstLinOrdCases g ℤ, spanInsert (a * b) = spanInsert a * spanInsert b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  let U : ℕ → Submodule ℝ (DerivationConstLinOrdCases g ℝ) := fun k => Submodule.span ℝ (Set.range fun γ : {γ // SubGenBotBotMemCases A k γ} => spanInsert (o γ))
  have weightInProof : ∀ k m γ, k ≤ m → SubGenBotBotMemCases A k γ → SubGenBotBotMemCases A m γ := fun k m γ h ⟨L, h1, h2⟩ => ⟨L, h1.trans h, h2⟩
  obtain ⟨k, hk, hU⟩ := addBound_214 U fun k => Submodule.span_mono (by
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨γ.1, weightInProof _ _ _ (Nat.le_succ k) γ.2⟩, rfl⟩)
  have hstepImpl : ∀ a γ, spanInsert (o (a * γ)) = spanInsert (kroneckerMapCast_2 (σ a)) * spanInsert (o γ) * spanInsert (kroneckerMapCast_2 (σ' a)⁻¹) := fun a γ => by
    simp only [ho, map_mul, _root_.mul_inv_rev, hmul, tmul, Matrix.mul_assoc]
  have hallImpl : ∀ γ ∈ Submonoid.closure A, spanInsert (o γ) ∈ U k := fun γ hγ => by
    induction hγ using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨⟨1, [], Nat.zero_le _, by simp, rfl⟩, rfl⟩
    | mul_left a ha γ _ ih =>
      rw [hstepImpl]
      refine Submodule.span_le (p := (U k).comap ((LinearMap.mulRight ℝ (spanInsert (kroneckerMapCast_2 (σ' a)⁻¹))).comp
        (LinearMap.mulLeft ℝ (spanInsert (kroneckerMapCast_2 (σ a)))))) |>.2 ?_ ih
      rintro _ ⟨⟨_, L, h1, h2, rfl⟩, rfl⟩
      refine hU (Submodule.subset_span ⟨⟨a * L.prod, a :: L, by simpa using h1, ?_, List.prod_cons⟩, hstepImpl _ _⟩)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, h2 x hx]
  obtain ⟨κ, a, -, hspImpl, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // SubGenBotBotMemCases A k γ} => spanInsert (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => weightInProof _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (hspImpl.symm.le (hallImpl γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩
end SiegelModularVarieties.GaloisOrbitLemmas
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas.G
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem coefficientNormInProof_27 : coefficientNormImpl → SubmoduleFinrankCondition → ModelSequenceOfBlowupsCondition → LieSubmoduleCondition → CoreConditionSpanInsertCondition → PosDefTraceEndCondition → ContainsSpecialLinearLieCondition_6 := fun l1 _ logLeMul addBound_3 _ t2 g R₀ hR hg₀ => by
  obtain ⟨-, -, t2⟩ := t2 g
  refine ⟨Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) + 1, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hg₀)
    refine SiegelOptimalBounds.castLeRBound (SiegelOptimalBounds.xLeAdd (k := 0) hR ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), le_add_of_nonneg_left (Nat.cast_nonneg _), fun 𝔩 τ N v hn hp => ?_⟩
  obtain ⟨H, hH, q1Impl, q2Impl, q3Impl⟩ := t2 τ hn.1
  obtain ⟨a1, -, -, -, -, ackBound_3⟩ := addBound_3 g 𝔩 τ hn
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩ := ackBound_3 N v hp
  change ∀ Y, eNNRealIdentity (spanInsert v) Y ∈ _ at b1Impl
  change ∀ Y ∈ _, eNNRealIdentity (spanInsert v) Y = _ at b2Impl
  change ∀ Y Z, (eNNRealIdentity (spanInsert v) Y * Z).trace = (Y * eNNRealIdentity (spanInsert v) Z).trace at b3Impl
  change ∀ Y, eNNRealIdentity (spanInsert v) _ = _ * eNNRealIdentity (spanInsert v) Y - eNNRealIdentity (spanInsert v) Y * _ at b4Impl
  change ∀ A B, comapIffValuation_3 A ⬝ᵥ H *ᵥ comapIffValuation_3 B = _ at q3Impl
  have hN : (0 : ℝ) < N := by exact_mod_cast hp.1
  have hvImpl : spanInsert v * spanInsert v = (N : ℝ) • spanInsert v := vEqW_2 fun Y => by rw [mulMemP, powIdentity_11, b2Impl _ (b1Impl Y)]
  have hJImpl := J_squared (Fin g) ℝ
  have k : ∀ Y ∈ submoduleInProof_2 𝔩, ∀ B, comapIffValuation_3 Y ⬝ᵥ H *ᵥ comapIffValuation_3 B = (ofRealIdentity τ * Y * ofRealIdentity τ * B).trace := fun Y hY B => by
    have s : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left (submoduleInProof_147 logLeMul hn.2.1 hY)
    have e : J (Fin g) ℝ * (-(J (Fin g) ℝ * Y) * ofRealIdentity τ * B * ofRealIdentity τ) = Y * ofRealIdentity τ * B * ofRealIdentity τ := by
      linear_combination (norm := noncomm_ring) -(hJImpl * Y * ofRealIdentity τ * B * ofRealIdentity τ)
    rw [q3Impl, s, trace_mul_comm, e, trace_mul_comm]
    simp only [mul_assoc]
  have s1 : (spanInsert v)ᵀ * H * spanInsert v = (N : ℝ) • ((spanInsert v)ᵀ * H) := by
    refine Matrix.ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    have e1 := k _ (b1Impl (detNeAlgebraMap x)) (detNeAlgebraMap y)
    have e2 := k _ (b1Impl (detNeAlgebraMap x)) (eNNRealIdentity (spanInsert v) (detNeAlgebraMap y))
    rw [← b3Impl, b2Impl _ (a1 _ (b1Impl (detNeAlgebraMap x))), smul_mul_assoc, trace_smul, ← e1] at e2
    change (spanInsert v *ᵥ x) ⬝ᵥ H *ᵥ (spanInsert v *ᵥ y) = _ • ((spanInsert v *ᵥ x) ⬝ᵥ H *ᵥ y) at e2
    rw [smul_mulVec, smul_dotProduct]
    simp only [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    rw [dotProduct_comm, e2, dotProduct_comm]
  have hs : (spanInsert v)ᵀ * H = H * spanInsert v := by
    have := congrArg transpose s1
    simp only [transpose_mul, transpose_smul, transpose_transpose, hIdentity_3 hH.posSemidef, ← mul_assoc] at this
    exact smul_right_injective _ hN.ne' (s1.symm.trans this)
  obtain ⟨f1, f2⟩ := traceCard hH hN hs hvImpl
  refine ⟨vEqW_2 fun Y => ?_, fun y => ?_, fun B hB h => ?_, fun x hx => ((logLeMul g).2.2.1 𝔩 x).2 fun A hA => ?_,
    fun α lieInProof_138 hc => ⟨hp.1, fun A => ?_⟩⟩
  · simp only [mulIdentity_55, subIdentity_52, mulMemP, mulIdentity_125, valueEqZero_271, b4Impl, sub_self]
  · rw [q1Impl, q1Impl]
    have : 0 ≤ (y * H⁻¹ * yᵀ * H).trace := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (tracePos hH.inv hH h0).le
    nlinarith [f1 y, mul_nonneg (sq_nonneg (N : ℝ)) this]
  · refine xLePow (iffCast.1 (f2 _ (q2Impl B h).1 (q2Impl B h).2)) ?_
    have : 0 ≤ N * B ^ 4 := by positivity
    nlinarith
  · have e := congrArg (fun z => eNNRealIdentity z (toR A)) hx
    simp only [mulIdentity_55, subIdentity_52, mulMemP, mulIdentity_125, valueEqZero_271, b2Impl _ (toRMemSubmodule_2 hA), mul_smul_comm, smul_mul_assoc,
      ← smul_sub, sub_eq_zero] at e
    exact ((submoduleInProof_2 𝔩).smul_mem_iff hN.ne').1 (e ▸ b1Impl _)
  · obtain ⟨c1, c2⟩ := hp.2 (eNNRealIdentity (kroneckerMapCast_2 α⁻¹) A)
    have e : ∀ (β : submoduleAddSubmonoid g) X, derivationInProof (eNNRealIdentity (kroneckerMapCast_2 β) X) = castMatrixMatrix ℚ β (derivationInProof X) := fun β X => by
      rw [mulIdentity_252, mulIdentity_12, mulIdentity_12]; rfl
    rw [mulMemP, mulMemP, e]
    refine ⟨(iffDerivationCastMatrix hc _).1 c1, fun Y hY => ?_⟩
    have := c2 (castMatrixMatrix ℚ α⁻¹ Y) ((iffDerivationCastMatrix hc _).2 (by rwa [xIdentity_20]))
    rw [← traceIdentity_51 α, mulIdentity_98, subIdentity_25, xIdentity_20, e] at this
    rw [← this]
    congr 3
    conv_lhs => rw [← xIdentity_20 α (derivationInProof A)]
    simp only [castMatrixMatrix, mul_smul_comm, smul_mul_assoc]
end SiegelModularVarieties.GaloisOrbitLemmas.G
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas.G
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem idealIdentityCardMap : LinearMapBilinFormCondition_2 → PosDefTraceEndCondition → LieSpanInsertCondition → ContainsSpecialLinearLieCondition_9 := fun idealIdentity_2 t2 t3Impl g R₀ hR hg₀ => by
  obtain ⟨-, -, t2⟩ := t2 g
  obtain ⟨_, -, t3Impl⟩ := t3Impl g
  set P : ℕ := Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) with hP
  obtain ⟨c, e₁, hc⟩ := SiegelOptimalBounds.powBoundInProof_26 ((P * P : ℕ) * 4 * ((P * P).factorial * ((P : ℝ) ^ 4 + 1) ^ (P * P))) (2 + 2 * (P * P))
  refine ⟨c, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hg₀)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR ?_)
    rw [e₁, hP]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun 𝔩 τ N v n x B hn hp hB hN hx li st => ?_⟩
  obtain ⟨H, hH, q1Impl, -⟩ := t2 τ hn.1
  obtain ⟨d0, d1, -⟩ := t3Impl 𝔩 τ N v hn hp
  let φ : Module.End ℝ (DerivationConstLinOrdCases g ℝ) := LinearMap.mulRight ℝ (spanInsert v) - LinearMap.mulLeft ℝ (spanInsert v)
  have hφ : ∀ y, φ y = y * spanInsert v - spanInsert v * y := fun _ => rfl
  have hφ' : ∀ y, φ (spanInsert y) = spanInsert (y * v - v * y) := fun y => by rw [spanInsertIdentity_3, spanInsertIdentity, spanInsertIdentity, hφ]
  have cm : Commute (Dd (ofRealIdentity τ) (ofRealIdentity τ)) φ := by
    ext1 y
    rw [mulIdentity_55] at d0
    simp only [Module.End.mul_apply, mulIdentity_55, hφ]
    linear_combination (norm := noncomm_ring) y * d0 - d0 * y
  have hs : submoduleInProof_67 (Set.range x) = Submodule.span ℝ (Set.range fun i => spanInsert (x i)) := by
    rw [submoduleInProof_67, ← Set.range_comp]; rfl
  let ContainsSpecialLinearPrimeCondition : Matrix (Fin n) (Fin n) ℤ := of fun i j => traceEnd (x i) (x j)
  let matrixInProof_960 : Matrix (Fin n) (Fin n) ℤ := of fun i j => traceEnd (x i * v - v * x i) (x j * v - v * x j)
  have := idealIdentity_2 _ (fromBlocksIdentity (kroneckerMapTraceEnd g ℝ) (kroneckerMapTraceEnd g ℝ)) (endInProof_6 (ofRealIdentity τ)) φ n (fun i => spanInsert (x i)) (4 * N ^ 2)
    ((Int.castRingHom ℝ).mapMatrix ContainsSpecialLinearPrimeCondition) ((Int.castRingHom ℝ).mapMatrix matrixInProof_960)
    (fun u w => (q1Impl u w).trans ((traceIdentity_15 (hIdentity_3 hH.inv.posSemidef) (hIdentity_3 hH.posSemidef) _ _).trans (q1Impl w u).symm))
    (fun u hu => (tracePos hH.inv hH hu).trans_eq (q1Impl u u).symm)
    ((Commute.one_left φ).add_left (((cm.pow_left 2).mul_left
      ((cm.pow_left 2).add_left (Commute.ofNat_left 16 φ))).smul_left _)) d1 li
    (fun i => by
      have m := spanInsertMemSubmodule (Set.mem_range_self (f := x) i)
      rw [← hs]
      simp only [endInProof_6, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, pow_two,
        Module.End.ofNat_apply, Module.End.one_apply]
      exact add_mem m (Submodule.smul_mem _ _ (st _ (st _ (add_mem (st _ (st _ m)) (nsmul_mem m _))))))
    (fun i j => ⟨traceEndIdentity _ _, by rw [hφ', hφ']; exact traceEndIdentity _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · refine Or.inl fun y hy => sub_eq_zero.1 ?_
    exact uMembership_2 φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) y hy
  have e : (((Int.castRingHom ℝ).mapMatrix ContainsSpecialLinearPrimeCondition).adjugate * (Int.castRingHom ℝ).mapMatrix matrixInProof_960).trace =
      ((ContainsSpecialLinearPrimeCondition.adjugate * matrixInProof_960).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e] at h1 h2
  refine Or.inr ⟨(ContainsSpecialLinearPrimeCondition.adjugate * matrixInProof_960).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn' : n ≤ P * P := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at this
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix ContainsSpecialLinearPrimeCondition i j| ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := fun i j => by
      have := traceLeCard_2 (cardInProof_3 (cardInProof_3 (cardInProof_3 (iffCast.2 (hx i)) ackBoundLeRfl) (normOneClassMatrix (iffCast.2 (hx j)))) ackBoundLeRfl)
      refine ((congrArg abs (traceEndIdentity (x i) (x j))).trans_le this).trans ?_
      rw [← hP]; nlinarith [sq_nonneg B]
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ 4 := by positivity
      nlinarith [mul_nonneg this (sq_nonneg B)]
    calc _ ≤ ((P * P : ℕ) : ℝ) * (4 * B ^ 2) * ((P * P).factorial * (((P : ℝ) ^ 4 + 1) * B ^ 2) ^ (P * P)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · refine Int.natCast_dvd.1 (Finset.dvd_sum fun i _ => matrixMulApply_2 _ (fun i j => ?_) i i)
    exact Finset.dvd_sum fun p _ => matrixMulApply (matrixMulApply (matrixMulApply (hl i) _) _) _ p p
end SiegelModularVarieties.GaloisOrbitLemmas.G
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas.G
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem lDvdM (aevalEqSpan : ContainsSpecialLinearCondition_8) (cg : ContainsSpecialLinearLieCondition_9) (g R₀ : ℕ) (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hg₀ : g ≤ R₀) : ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 4 R₀ ∧
    ∀ (G : Type) [Group G] (σ σ' : G →* submoduleAddSubmonoid g) (A : Set G)
    (y : DerivationConstLinOrdCases g ℤ) (B : ℝ) (𝔥 : Lie g) τ N v, 2 ≤ B → Bd B y → submoduleInProof_7 σ A B → submoduleInProof_7 σ' A B → SubSubmoduleCondition 𝔥 τ → AddSubmonoidFormIsHomogeneousData 𝔥 N v →
    (N : ℝ) ≤ B → Stab (Dd (ofRealIdentity τ) (ofRealIdentity τ)) (submonoidClosure σ σ' A y) → (∀ z ∈ submoduleInProof_67 (submonoidClosure σ σ' A y), z * spanInsert v = spanInsert v * z) ∨
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ submonoidClosure σ σ' A y, Dv l (z * v - v * z)) → l ∣ m := by
  obtain ⟨c₁, b₁, aevalEqSpan⟩ := aevalEqSpan g R₀ hR hg₀
  obtain ⟨c₂, b₂, cg⟩ := cg g R₀ hR hg₀
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 3) b₁)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 3) b₂)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 3) hR ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun G _ σ σ' A y B 𝔥 τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := aevalEqSpan G σ σ' A y B hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  have sub : (Set.range fun i => kroneckerMapCast_2 (σ (w i)) * y * kroneckerMapCast_2 (σ' (w i))⁻¹) ⊆ submonoidClosure σ σ' A y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  have e : submoduleInProof_67 (Set.range fun i => kroneckerMapCast_2 (σ (w i)) * y * kroneckerMapCast_2 (σ' (w i))⁻¹) = submoduleInProof_67 (submonoidClosure σ σ' A y) :=
    le_antisymm (Submodule.span_mono (Set.image_mono sub))
      (uMembership_2 LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))
  have := cg 𝔥 τ N v n _ (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (bLePow_2 hB _)) (hN.trans (bLePow_2 hB _))
    (fun i => xLePow (b c₁ _ (hw i)).1 (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li
    (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem coefficientNormInProof_34 : coefficientNormImpl → CoreConditionSpanInsertCondition → ContainsSpecialLinearCondition_8 → LieSpanInsertCondition → ContainsSpecialLinearLieCondition_9 → ContainsSpecialLinearFamCondition_3 := fun l1 _ aevalEqSpan t3Impl cg g R₀ hR hg₀ => by
  obtain ⟨c, b₁, rr⟩ := lDvdM aevalEqSpan cg g R₀ hR hg₀
  obtain ⟨_, -, t3Impl⟩ := t3Impl g
  refine ⟨c, b₁, fun G _ ρ 𝒯 A B T 𝔥 N v F gen hB sh hT h1 h2 h3 s hs hn hp hN => ?_⟩
  have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
  set Λ := submonoidClosure (ρ false) (ρ false) A (kroneckerMapCast ((ρ false T).1 - 1))
  have hU : ∀ γ, ∀ x ∈ (submoduleInProof_67 Λ).comap (matrixInProof_14 ℝ), castMatrixMatrix ℝ (ρ false γ) x ∈ (submoduleInProof_67 Λ).comap (matrixInProof_14 ℝ) := fun γ x hx => by
    change kroneckerMapCast (_ : matrixSymplecticGroup g ℝ) ∈ submoduleInProof_67 Λ
    rw [mulIdentity_764]; exact spanInsertMemSubmodule_2 (mulMemSubmonoidClosure (top γ)) _ hx
  refine (rr G _ _ A _ B 𝔥 _ N v hB hT sh sh hn hp hN (uMembership_2 _ _ fun z hz => ?_)).imp
    (fun h => ⟨_, castInProof_28 h3, fun γ => ?_, fun e => h1 ?_⟩) fun ⟨m, m1, prodEqMul, maxLeMaxRightMap⟩ => ⟨m, m1, prodEqMul, fun l hl => maxLeMaxRightMap l ?_⟩
  · obtain ⟨Z, z1Impl, z2Impl⟩ := F.split false
    have m := spanInsertMemSubmodule hz
    obtain ⟨γ, -, rfl⟩ := hz
    simp only [mulIdentity_198, spanInsertCast, castIdentity_4] at m ⊢
    have := z2Impl _ hU s hs _ m
    have e := z1Impl (γ * T * γ⁻¹)
    have e' := castMatrixEqOne_2 (R := ℝ) (ρ false (γ * T * γ⁻¹))
    rw [mulIdentity_55, ← mulIdentity_279]
    change kroneckerMapCast (_ : matrixSymplecticGroup g ℝ) ∈ submoduleInProof_67 Λ at this
    convert this using 2
    unfold castMatrixMatrix at e
    generalize castMatrix ℝ (ρ false (γ * T * γ⁻¹))⁻¹ = b at *
    generalize castMatrix ℝ (ρ false (γ * T * γ⁻¹)) = a at *
    linear_combination (norm := noncomm_ring) a * Z * e' - e * a
  · refine (t3Impl 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ (hU γ _ ?_)))
    change kroneckerMapCast (_ : matrixSymplecticGroup g ℝ) ∈ submoduleInProof_67 Λ
    rw [← spanInsertCast]; exact spanInsertMemSubmodule yMemSubmonoidClosure
  · have a3 := ((l1 g).1 _ hn.1).2.2.1
    have k := castInProof_28 h3
    have h2' := congrArg (Int.castRingHom ℝ).mapMatrix h2
    rw [map_mul, map_zero] at h2'
    have h0 : ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = 0 := by
      change Matrix.map _ (Int.cast : ℤ → ℝ) * Matrix.map _ (Int.cast : ℤ → ℝ) = 0 at h2'
      generalize ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = x at *
      by_contra h0
      have := tracePos a3 PosDef.one (y := xᵀ) (by rwa [Ne, transpose_eq_zero])
      have z : xᵀ * matrixInProof_17 (s false) * xᵀᵀ * 1 = 0 := by
        unfold SubringIsHomogeneousOneData at k
        rw [transpose_transpose, matrixInProof_17]
        linear_combination (norm := noncomm_ring) J (Fin g) ℝ * e * x + J (Fin g) ℝ * ofRealIdentity (s false) * h2'
          - k * ofRealIdentity (s false) * x
      rw [z] at this; simp at this
    refine Subtype.ext (sub_eq_zero.1 ?_)
    ext i j
    exact Int.cast_eq_zero.1 (congrFun (congrFun h0 i) j)
  · rintro _ ⟨γ, -, rfl⟩
    simpa only [mulIdentity_198] using hl γ
theorem coefficientNormInProof_20 : coefficientNormImpl → CoreConditionSpanInsertCondition → ContainsSpecialLinearCondition_8 → LieSpanInsertCondition → ContainsSpecialLinearLieCondition_9 → FamClosureCondition → ContainsSpecialLinearFamCondition := fun l1 _ aevalEqSpan t3Impl cg traceEqZero g R₀ hR hg₀ => by
  obtain ⟨c, b₁, rr⟩ := lDvdM aevalEqSpan cg g R₀ hR hg₀
  obtain ⟨_, -, t3Impl⟩ := t3Impl g
  refine ⟨c, b₁, fun G _ ρ 𝒯 A B b 𝔥 N v F gen hB sh hb s hs hn hp hN ne => ?_⟩
  have st := mulMembership_9 (ρ := ρ) gen
  have constantCoeffEqAdd : Stab (Dd (ofRealIdentity b) (ofRealIdentity b)) (submonoidClosureMonoidHom ρ A) := uMembership_2 _ _ (submonoidClosureInductionLeftMem
    (by rw [spanInsertEqOne, mulIdentity_55, mul_one, one_mul, sub_self]; exact zero_mem _)
    fun j a y hy ih => ((traceEqZero g).2 G ρ 𝒯 F).2 false j _ (st j) _ hb y hy ih a)
  have ssImpl : Stab (Dd (ofRealIdentity (s false)) (ofRealIdentity (s false))) (submonoidClosureMonoidHom ρ A) := fun y hy => by
    have := add_mem (F.key false false _ (st false) s hs _ hb y hy) (constantCoeffEqAdd y hy)
    rwa [subIdentity_12, LinearMap.sub_apply, sub_add_cancel] at this
  have s1 : submoduleInProof_7 (MonoidHom.fst (submoduleAddSubmonoid g) (submoduleAddSubmonoid g)) (aevalIdentity_36 ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_fst] using sh j a ha
  have s2 : submoduleInProof_7 (MonoidHom.snd (submoduleAddSubmonoid g) (submoduleAddSubmonoid g)) (aevalIdentity_36 ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_snd] using sh false a ha
  refine (rr _ _ _ _ 1 B 𝔥 _ N v hB (xLePow matrixInProof_122 (by linarith)) s1 s2 hn hp hN ssImpl).imp
    (fun h => ⟨ofRealIdentity (s true) - ofRealIdentity (s false), transposeSubLinearCombination ((l1 g).1 _ (F.mem s hs _)).2.1 ((l1 g).1 _ hn.1).2.1,
      fun γ => ?_, fun e => ne (subEqZeroIsUnitEq l1 (F.mem s hs _) hn.1 ?_)⟩)
    fun ⟨m, m1, prodEqMul, maxLeMaxRightMap⟩ => ⟨m, m1, prodEqMul, fun l v' hl => maxLeMaxRightMap l (commuteInProof_13 hl)⟩
  · refine (t3Impl 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ ?_))
    rw [mulIdentity_764]
    refine spanInsertMemSubmodule_2 (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (spanInsertMemSubmodule yMemSubmonoidClosure)
    rwa [spanInsertEqOne, mulIdentity_55, mul_one, one_mul, ← subIdentity_36, sub_sub_sub_cancel_right] at this
  · linear_combination (norm := noncomm_ring) e
end SiegelModularVarieties.GaloisOrbitLemmas.G
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas.G
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem haMem (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (expLeNorm : SubmoduleFinrankCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (dimInProof_2 : LieValuationPrimesCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) (colLeSpan : ContainsSpecialLinearLieCondition_2) :
    SubringAffineHeightCondition := fun g R₀ hR hg₀ => by
  obtain ⟨c, b₁, colLeSpan⟩ := colLeSpan g R₀ hR hg₀
  refine ⟨c, SiegelOptimalBounds.up b₁, fun G _ ρ 𝒯 𝔥 lieInProof_140 N F s hs τ hτ ha ⟨x, x1, x2Impl, powBoundInProof_2⟩ ha' hd hn => ?_⟩
  obtain ⟨𝔫, mem, inlEqMvPolynomial⟩ := sMemEval l1 l2Impl expLeNorm logLeMul mulVecLinArithmeticAction F 𝔥.normalizer hs (submoduleBound 𝔥.le_normalizer ha.1.2.2)
  obtain ⟨𝔨, k1Impl, k2Impl, k3, k4⟩ := (dimInProof_2 g 𝔫 _).1 (inlEqMvPolynomial s hs)
  have pf := ((dimInProof_2 g 𝔨 _).2 k2Impl).2.1
  have hJImpl := ((l1 g).1 _ hn.1).1
  have analyticAtGtPolynomial : ∀ Y, Y ∈ normLeSingle (s false) ↔ ofRealIdentity (s false) * Y + Y * ofRealIdentity (s false) = 0 := fun Y => Iff.rfl
  have m1 : 𝔨 ≤ subDep (s false) := k2Impl.2 _ fun Y ⟨y1Impl, y2⟩ => by
    have hRLeY := ((mem Y).1 (submoduleBound k1Impl y1Impl)).2 1
    rw [map_one, xIdentity_13] at hRLeY
    have maxInProof := submoduleMembership_17 (((logLeMul g).2.2.1 𝔥 Y).1 hRLeY) _ ha.1.2.2
    have ofRealInv := submoduleMembership_17 (x := ofRealIdentity (s false)) (U := submoduleInProof_2 (subDep (s false))) (fun A hA => by
      have := submoduleMembership_17 (x := toR A) (U := submoduleInProof_2 (subDep (s false))) (fun B hB => by
        have := toRMemSubmodule_2 (ha.2 A hA B hB)
        rwa [toRIdentity_5, toRIdentity_2, toRIdentity_2] at this) _ ha.1.2.2
      simpa only [neg_sub] using neg_mem this) _ maxInProof
    have hAddEqCastAdd := (analyticAtGtPolynomial Y).1 y2
    refine ((submoduleInProof_2 (subDep (s false))).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert ofRealInv using 1
    linear_combination (norm := noncomm_ring) hJImpl * Y + 3 * Y * hJImpl - 2 * hAddEqCastAdd * ofRealIdentity (s false)
  obtain ⟨-, -, d1, d2, -⟩ := (dimInProof_5 g _).2.1 lieInProof_140 ha'.1
  have prodEqMul : 𝔨 ≤ lieInProof_140 := m1.trans (((logLeMul g).2.2.2.2 _ hn.1).2 _ ((d2 _).1 ((d1 _).2 hn)).2.2)
  have maxLeMaxRightMap : subDep (τ false) ≤ 𝔫.normalizer :=
    ((logLeMul g).2.2.2.2 _ ha'.1.1).2 _ (((logLeMul g).2.2.1 𝔫 _).2 (inlEqMvPolynomial τ hτ).2.2)
  obtain ⟨N', n1, n2Impl⟩ := colLeSpan lieInProof_140 𝔨 _ N hn k2Impl.1 prodEqMul (fun y hy => (LieSubalgebra.mem_normalizer_iff _ _).2
    (arithmeticEqMvPolynomial pf (fun a h => k4 (arithmeticEqMvPolynomial pf (fun a h => maxLeMaxRightMap (ha'.2 y hy a (prodEqMul h))) k1Impl a h)) le_rfl)) pf hd
  refine ⟨𝔨, N', fun h0 => powBoundInProof_2 ?_, k2Impl, m1, n2Impl, by exact_mod_cast n1⟩
  have := (((dimInProof_3 g 𝔫 _ (inlEqMvPolynomial s hs)).2.2.2.1 𝔨 k2Impl.1).1.1 k3.symm.subset)
    ⟨submoduleMembership_17 (inlEqMvPolynomial s hs).2.2 x ((mem x).2 ⟨x1, x2Impl⟩), (analyticAtGtPolynomial _).2 (by linear_combination (norm := noncomm_ring) hJImpl * x - x * hJImpl)⟩
  have z := uMembership_3 (𝔩 := 𝔨) LinearMap.id ⊥ (fun A hA => by
    rw [h0, LieSubalgebra.mem_bot] at hA
    rw [hA, Submodule.mem_bot]; ext; simp [toR]) _ this
  exact (sub_eq_zero.1 z).symm
end SiegelModularVarieties.GaloisOrbitLemmas.G
end
