import P.SiegelThetaBounds.IntegralClosureBounds.Star
import P.IntegralShimuraModels.HeckeFrobenius.IsAlgebraic
import P.SiegelThetaBounds.ThetaNullValues.NatAddPure
import P.SiegelThetaBounds.ThetaNullValues.DotProduct

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.K
open Matrix Complex SiegelModularVarieties
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 mvPolynomialPolynomial_3 relIndexIdentity matrixInProof_49 CardSubalgebraCondition)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof HsImpl submoduleInProof_10 Bd PbImpl powBoundInProof)
open MvPolynomial (aeval)
variable {g r M m : ℕ}

theorem existsSubringValuationSubring {A : Type} [CommRing A] (j φ : A →+* ℂ) (hj : Function.Injective j) (w : A) (h1 : j w ≠ 0)
    (h2 : φ w ≠ 0) : ∃ (A' : Subring ℂ) (ψ : A' →+* ℂ),
      (∀ x, (∀ O : ValuationSubring ℂ, (∀ a, j a ∈ O) → (j w)⁻¹ ∈ O → x ∈ O) → x ∈ A') ∧ ∀ a, val ψ (j a) = φ a := by
  let R := Localization.Away w
  let j' : R →+* ℂ := IsLocalization.Away.lift w (g := j) h1.isUnit
  let φ' : R →+* ℂ := IsLocalization.Away.lift w (g := φ) h2.isUnit
  have e1 : ∀ a, j' (algebraMap A R a) = j a := IsLocalization.Away.lift_eq w _
  have e2 : ∀ a, φ' (algebraMap A R a) = φ a := IsLocalization.Away.lift_eq w _
  let mvPolynomialInProof_56 : R →+* IntegralClosureBounds.IC (Set.range j') := j'.codRestrict _ fun x => IntegralClosureBounds.aMemO_5.2 fun O h => h _ ⟨x, rfl⟩
  obtain ⟨ψ, hψ⟩ := IntegralClosureBounds.submoduleInProof_66.ext _ _ ℂ mvPolynomialInProof_56 φ' (fun b => by
    obtain ⟨Q, hQ, h0⟩ := (IntegralClosureBounds.rangeIffIsIntegralElem j').1 b.2
    exact ⟨Q, hQ, Subtype.ext ((Polynomial.hom_eval₂ Q mvPolynomialInProof_56 (IntegralClosureBounds.IC _).subtype _).trans h0)⟩) fun x hx => by
      obtain ⟨n, a, h⟩ := IsLocalization.Away.surj w x
      have a1 := congrArg j' h
      have a2 := congrArg φ' h
      rw [map_mul, show j' x = 0 from congrArg Subtype.val hx, zero_mul, e1, ← map_zero j] at a1
      rw [map_mul, map_pow, e2, e2, ← hj a1, map_zero] at a2
      exact (mul_eq_zero.1 a2).resolve_right (pow_ne_zero n h2)
  refine ⟨_, ψ, fun x hx => IntegralClosureBounds.aMemO_5.2 fun O h => hx O (fun a => h _ ⟨_, e1 a⟩) (h _ ⟨IsLocalization.Away.invSelf w, ?_⟩),
    fun a => by rw [← e1, ← e2]; exact (IntegralClosureBounds.evalIdentity_13 ψ (mvPolynomialInProof_56 _)).trans (RingHom.congr_fun hψ _)⟩
  have := congrArg j' (IsLocalization.Away.mul_invSelf (S := R) w)
  rw [map_mul, e1, map_one] at this
  exact eq_inv_of_mul_eq_one_right this

theorem addIdentity_21 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h0 : 0 < a) (h1 : a ≤ 1) {k Y : ℕ} (h : k ≤ Y) :
    a ^ Y * a⁻¹ ^ k ≤ 1 :=
  (mul_le_mul' (pow_le_pow_of_le_one zero_le' h1 h) le_rfl).trans_eq (by rw [← mul_pow, mul_inv_cancel₀ h0.ne', one_pow])

theorem matrixMemO_2 {l : ℕ} (hl : 0 < l) (k : ℤ) (O : ValuationSubring ℂ) : matrixInProof_49 (2 * l) k ∈ O :=
  (O.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le' (n := 32 * l ^ 2) (by positivity)).1 (by
    rw [← map_pow, matrixEqM hl, map_one])).le

theorem existsCharZeroSubmodule (subIsSymm : MatrixCoreConditionCondition) (tr : FlipClosedCondition) (r : ℕ) : ∃ E : ℕ, ∀ g M m (c₀ : toLexInProof g M), 4 ∣ M → 0 < M → ∀ T₁ ∈ detEqUniv g r,
    OptimalSubvarieties.co M T₁ (none, c₀) ≠ 0 → ∀ (σ 𝕃 : Type) [Field 𝕃] [CharZero 𝕃] (T : σ → 𝕃) (ξ : Fin m → 𝕃) (j : 𝕃 →+* ℂ)
    (x : elimAddCases g r M → Fin m) (w : 𝕃) (N X D Y : ℕ), (∀ c, j (ξ (x c)) = F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T₁ c) → 0 < N →
    N ≤ 2 ^ X → (∀ i, HsImpl T (N * ξ i) X (2 ^ X)) → w ≠ 0 → HsImpl T w 1 1 → 0 < D →
    (∃ U, ExpConditionInlCondition U ∧ ∀ c ∈ U, ∃ f, submoduleInProof_10 f D (2 ^ D) ∧ ξ (x c) * aeval ξ f = w ^ X) → (D + g + X) * E ≤ Y →
    ∀ (L : ℕ) (a : LtImpl (g + r)) (y : 𝕃), 0 < L → ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r → j y = mulNotMemNonunits L c₀ T₁ a →
    (2 * N) ^ Y * w ^ Y * y ∈ subringInProof_15 T ∧ HsImpl T (w * ((2 * N) ^ Y * w ^ Y * y)) (Y + 1 + X * Y) (2 ^ ((2 * X + 3) * Y)) := by
  obtain ⟨e, inrLeValuation⟩ := inrLeValuation subIsSymm tr
  obtain ⟨e', gb⟩ := addBound_74 subIsSymm tr
  refine ⟨(e + e') * (r ^ 2 + 1), ?_⟩
  rintro g M m c₀ h4 hM T₁ hT n0 σ 𝕃 _ _ T ξ j x w N X D Y hx inlInr_2 hEqInProof_56 hξ finsuppStrictBound hw D0Impl ⟨U, hU, inv⟩ hY L a y hL ha hy
  have mvPowerSeriesDegree : j w ≠ 0 := (map_ne_zero j).2 finsuppStrictBound
  have ja : ∀ f : MvPolynomial (Fin m) ℤ, j (aeval ξ f) = mvPolynomialInProof_8 (fun i => j (ξ i)) f := fun f =>
    MvPolynomial.comp_aeval_apply ξ j.toIntAlgHom f
  have pos : ∀ (O : ValuationSubring ℂ) {z : ℂ}, z ≠ 0 → 0 < O.valuation z := fun O z h =>
    zero_lt_iff.2 (O.valuation.ne_zero_iff.2 h)
  have submoduleMatrix : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 inlInr_2.ne'
  have vb := fun (O : ValuationSubring ℂ) (h1 : ∀ i, j (N * ξ i) ∈ O) (h2 : j w ∈ O) => by
    have b1Impl : 1 ≤ (O.valuation N)⁻¹ := (one_le_inv₀ (pos O submoduleMatrix)).2 (IntegralClosureBounds.oneBound_41 _ N)
    have b2Impl : 1 ≤ (O.valuation (j w))⁻¹ ^ X :=
      one_le_pow₀ ((one_le_inv₀ (pos O mvPowerSeriesDegree)).2 ((O.valuation_le_one_iff _).2 h2))
    have b3Impl : ∀ i, O.valuation (j (ξ i)) ≤ (O.valuation N)⁻¹ := fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ (pos O submoduleMatrix), ← map_mul, ← map_natCast j, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (h1 i)
    exact inrLeValuation g r M c₀ h4 hM T₁ hT n0 L hL O ((O.valuation N)⁻¹ ^ D * (O.valuation (j w))⁻¹ ^ X)
      (one_le_mul (one_le_pow₀ b1Impl) b2Impl) (fun c => hx c ▸ (b3Impl _).trans
        ((le_self_pow₀ b1Impl D0Impl.ne').trans (le_mul_of_one_le_right' b2Impl))) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, efImpl⟩ := inv c hc
      rw [mul_comm (_ ^ D), mul_assoc, inv_pow _ X, le_inv_mul_iff₀ (pow_pos (pos O mvPowerSeriesDegree) X), mul_one, ← map_pow,
        ← map_pow j, ← efImpl, map_mul j, map_mul, hx, mul_comm, ja]
      exact mul_le_mul' (IntegralClosureBounds.valuationLePow_8 b1Impl b3Impl (IntegralClosureBounds.subgroupInProof_6.valuationEqOne_3 _ _ _ _ sf).1) le_rfl⟩
  rw [add_mul e, mul_add, add_mul, add_mul, add_mul, add_mul] at hY
  generalize hE : e * (r ^ 2 + 1) = E at hY
  generalize hEImpl : e' * (r ^ 2 + 1) = E' at hY
  have subringInProof_117 : (2 * N) ^ Y * w ^ Y * y ∈ subringInProof_15 T := IntegralClosureBounds.aMemO.2 fun O hO => by
    obtain ⟨O, rfl⟩ := hPowIdentity_8.comapEqW j O
    have h2 : j w ∈ O := IntegralClosureBounds.aMemO.1 hw.1 _ hO
    have := (vb O (fun i => IntegralClosureBounds.aMemO.1 (hξ i).1 _ hO) h2 _ r (inrLeMul M ha)).1
    rw [mulIdentity_173 hM, hE, ← hy] at this
    rw [ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
    simp only [map_mul, map_pow, mul_pow, map_natCast, map_ofNat j, ← pow_mul] at this ⊢
    refine (mul_le_mul' le_rfl this).trans (le_of_eq_of_le (by ac_rfl) (mul_le_one' (mul_le_one'
      (addIdentity_21 (pos O two_ne_zero) ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) (show g * E ≤ Y by omega))
      (addIdentity_21 (pos O submoduleMatrix) (IntegralClosureBounds.oneBound_41 _ N) (show D * E ≤ Y by omega)))
      (addIdentity_21 (pos O mvPowerSeriesDegree) ((O.valuation_le_one_iff _).2 h2) (show X * E ≤ Y by omega))))
  refine ⟨subringInProof_117, mul_mem hw.1 subringInProof_117, fun φ ρ r1 r2 => ?_⟩
  by_cases pairIdentity : val φ w = 0
  · rw [IntegralClosureBounds.algebraMapInProof_2 φ hw.aMembership (IntegralClosureBounds.aMembership_6 subringInProof_117), pairIdentity, zero_mul, norm_zero]; positivity
  obtain ⟨A, ψ, mem, hψ⟩ := existsSubringValuationSubring (j.comp (subringInProof_12 T).subtype) φ (j.injective.comp Subtype.val_injective) ⟨w, hw.aMembership⟩ mvPowerSeriesDegree
    (by rwa [← IntegralClosureBounds.valInProof])
  replace hψ : ∀ b ∈ subringInProof_12 T, j b ∈ A ∧ val ψ (j b) = val φ b := fun b hb =>
    ⟨mem _ fun O h _ => h ⟨b, hb⟩, (hψ ⟨b, hb⟩).trans (IntegralClosureBounds.valInProof φ hb).symm⟩
  have analyticAtInProof : 0 < M * L := Nat.mul_pos hM hL
  have one : ∀ (O : ValuationSubring ℂ), (∀ b : subringInProof_12 T, j b ∈ O) → (j w)⁻¹ ∈ O → ∀ a : LtImpl (g + r), mulNotMemNonunits (M * L) c₀ T₁ a ∈ O ∧
      ∃ m : LtImpl g, 1 ≤ O.valuation (mulNotMemNonunits (M * L) c₀ T₁ (a + ((M * L : ℕ) : ℤ) • inrGtEqMatrix m)) := fun O h1 h2 a => by
    have u : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1 := fun n hn => IntegralClosureBounds.valuationEqOne_69 (Nat.cast_ne_zero.2 hn) (natCast_mem O n)
      (by simpa using h1 ⟨_, IntegralClosureBounds.subringMembership_4 T (n : ℚ)⁻¹⟩)
    have := vb O (fun i => h1 ⟨_, (hξ i).aMembership⟩) (h1 ⟨w, hw.aMembership⟩) a (∑ j, |a (.inr (Fin.natAdd g j))|).toNat
      ((Int.self_le_toNat _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ 4 * (M * L)))))
    simp only [u N inlInr_2.ne', show O.valuation 2 = 1 by exact_mod_cast u 2 two_ne_zero,
      IntegralClosureBounds.valuationEqOne_69 mvPowerSeriesDegree (h1 ⟨w, hw.aMembership⟩) h2, inv_one, one_pow, one_mul] at this
    exact ⟨(O.valuation_le_one_iff _).1 this.1, this.2⟩
  have powMemMem : ∀ a, mulNotMemNonunits (M * L) c₀ T₁ a ∈ A := fun a => mem _ fun O h1 h2 => (one O h1 h2 a).1
  have subsetAdjoinMemRangeSelf_2 : ∀ i, ξ i ∈ subringInProof_12 T := fun i => IntegralClosureBounds.aMembership_16 inlInr_2 (hξ i).aMembership
  have t0 : 0 < ‖val φ w‖ := norm_pos_iff.2 pairIdentity
  have t1 : ‖val φ w‖ ≤ ρ := by simpa using hw.2 φ ρ r1 r2
  have hAevalEqDFunLike : 1 ≤ 2 ^ X * ρ ^ X := one_le_mul_of_one_le_of_one_le (powBoundInProof X) (one_le_pow₀ r1)
  have hCardEqPolynomialIdentity : ∀ i, ‖val φ (ξ i)‖ ≤ 2 ^ X * ρ ^ X := fun i => (IntegralClosureBounds.valuationLeMul_2 φ inlInr_2 (subsetAdjoinMemRangeSelf_2 i)).trans ((hξ i).2 φ ρ r1 r2)
  obtain ⟨ω, inlEqZero, hω⟩ : ∃ ω, 1 ≤ ω ∧ ω * ‖val φ w‖ = ρ := ⟨_, (one_le_div t0).2 t1, div_mul_cancel₀ _ t0.ne'⟩
  obtain ⟨B, hB⟩ : ∃ B : NNReal, (B : ℝ) = 2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X := ⟨⟨_, by positivity⟩, rfl⟩
  have hCardEqPolynomialIdentity_2 : 2 ^ X * ρ ^ X ≤ B := hB ▸ ((le_self_pow₀ hAevalEqDFunLike D0Impl.ne').trans (le_mul_of_one_le_left (by positivity) (powBoundInProof D))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ inlEqZero))
  have := (gb g r M c₀ h4 hM T₁ hT n0 L hL NNReal (fun z => ‖val ψ z‖₊) A (2 ^ g) B (one_le_pow₀ one_le_two)
    (NNReal.coe_le_coe.1 (hAevalEqDFunLike.trans hCardEqPolynomialIdentity_2)) powMemMem (fun k => by
      have onePointSubfield := mem _ fun O _ _ => matrixMemO_2 analyticAtInProof k O
      exact ⟨onePointSubfield, NNReal.eq (norm_eq_one_of_pow_eq_one (n := 32 * (M * L) ^ 2)
        (by rw [← IntegralClosureBounds.valuationEqUnder ψ onePointSubfield, matrixEqM analyticAtInProof, IntegralClosureBounds.valuationEqOne]) (by positivity))⟩)
    (fun p hp q hq => by simp only [IntegralClosureBounds.algebraMapInProof_2 ψ hp hq, nnnorm_mul]) (fun p hp f hf e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖val ψ (f i)‖₊
      have := congrArg (fun z => ‖val ψ z‖₊) e
      simp only [show (2 : ℂ) ^ g = (2 ^ g : ℕ) by push_cast; rfl, IntegralClosureBounds.algebraMapInProof_2 ψ (natCast_mem A _) hp, IntegralClosureBounds.padicValNatIdentity,
        IntegralClosureBounds.algebraMapEqSum ψ _ fun i _ => hf i, nnnorm_mul, Complex.nnnorm_natCast] at this
      refine ⟨i, le_of_mul_le_mul_left (this.trans_le ((nnnorm_sum_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun k _ => hi k).trans_eq ?_))) (by positivity)⟩
      simp [pow_add, mul_assoc]) (fun a => by
      obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker ψ) (RingHom.ker_ne_top ψ)
      obtain ⟨m, hm⟩ := (one O (fun b => h1 (hψ b b.2).1) (h1 (mem _ fun _ _ h => h)) a).2
      exact ⟨m, fun h => absurd (O.mem_nonunits_iff.1 (h2 ⟨⟨_, powMemMem _⟩,
        (IntegralClosureBounds.valInProof ψ (powMemMem _)).symm.trans (nnnorm_eq_zero.1 h), rfl⟩)) (not_lt.2 hm)⟩)
    (fun c => NNReal.coe_le_coe.1 (by rw [← hx, (hψ _ (subsetAdjoinMemRangeSelf_2 _)).2]; exact (hCardEqPolynomialIdentity _).trans hCardEqPolynomialIdentity_2)) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, efImpl⟩ := inv c hc
      have := congrArg (fun z => ‖val φ z‖) efImpl
      simp only [IntegralClosureBounds.algebraMapInProof_2 φ (subsetAdjoinMemRangeSelf_2 _) (IntegralClosureBounds.aevalMemAdjoin _ subsetAdjoinMemRangeSelf_2 f), IntegralClosureBounds.mvPolynomialIdentity_3 φ subsetAdjoinMemRangeSelf_2, IntegralClosureBounds.valuationEqUnder φ hw.aMembership, norm_mul,
        norm_pow] at this
      rw [← NNReal.coe_le_coe, ← hx, (hψ _ (subsetAdjoinMemRangeSelf_2 _)).2, NNReal.coe_mul, hB, coe_nnnorm, NNReal.coe_one]
      refine (one_le_pow₀ r1 (n := X)).trans ?_
      conv_lhs => rw [← hω, mul_pow, ← this, ← mul_assoc, mul_comm, ← mul_assoc]
      gcongr
      exact sf _ _ hAevalEqDFunLike hCardEqPolynomialIdentity⟩ _ r (inrLeMul M ha)).1
  have submoduleSubfield_4 := powMemMem ((M : ℤ) • a)
  rw [mulIdentity_173 hM, ← hy] at this submoduleSubfield_4
  rw [hEImpl, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow, NNReal.coe_mul, hB, NNReal.coe_pow, NNReal.coe_two] at this
  have isAdicCompleteIdeal_2 : w * (((2 * N) ^ Y : ℕ) * w ^ Y) ∈ subringInProof_12 T := mul_mem hw.aMembership (mul_mem (natCast_mem _ _) (pow_mem hw.aMembership Y))
  rw [← (hψ _ (mul_mem hw.aMembership (IntegralClosureBounds.aMembership_6 subringInProof_117))).2, show w * ((2 * N) ^ Y * w ^ Y * y) = w * (((2 * N) ^ Y : ℕ) * w ^ Y) * y
    by push_cast; ring, map_mul, IntegralClosureBounds.algebraMapInProof_2 ψ (hψ _ isAdicCompleteIdeal_2).1 submoduleSubfield_4, (hψ _ isAdicCompleteIdeal_2).2, IntegralClosureBounds.algebraMapInProof_2 φ hw.aMembership (mul_mem (natCast_mem _ _)
    (pow_mem hw.aMembership Y)), IntegralClosureBounds.algebraMapInProof_2 φ (natCast_mem _ _) (pow_mem hw.aMembership Y), IntegralClosureBounds.valuationEqUnder φ hw.aMembership, IntegralClosureBounds.padicValNatIdentity, norm_mul,
    norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have a1 : (((2 * N) ^ Y : ℕ) : ℝ) ≤ (2 * 2 ^ X) ^ Y := by exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hEqInProof_56) Y
  have a2 : (2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X * 2 ^ g) ^ E' ≤ 2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y := by
    generalize 2 ^ X * ρ ^ X = β at hAevalEqDFunLike
    simp only [mul_pow, ← pow_mul]
    gcongr <;> first | exact one_le_two | omega
  calc _ ≤ ‖val φ w‖ * ((2 * 2 ^ X) ^ Y * ‖val φ w‖ ^ Y) * (2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y) :=
        mul_le_mul (by gcongr) (this.trans a2) (norm_nonneg _) (by positivity)
    _ = 2 ^ ((2 * X + 3) * Y) * ((ω * ‖val φ w‖) ^ (Y + 1) * ρ ^ (X * Y)) := by ring
    _ = _ := by rw [hω, ← pow_add]

end OptimalSubvarieties.ThetaGaloisOrbits.K
