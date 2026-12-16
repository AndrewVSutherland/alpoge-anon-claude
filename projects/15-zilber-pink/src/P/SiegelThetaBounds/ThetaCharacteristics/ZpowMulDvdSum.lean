import P.SiegelThetaBounds.ThetaCharacteristics.Subring
import P.SiegelThetaBounds.ThetaCharacteristics.AddCasesSym
import P.SiegelThetaBounds.ThetaCharacteristics.AnalyticAtPos
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 matrixInProof_49 CardSubalgebraCondition Dv Bd CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialInProof_26 padicIntDistinct CardInrIdentityCondition AnalyticOnNhdSubfieldCondition mvPolynomialEqLam ArithmeticSubmoduleMatrixCondition finrankBound AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition finSuccEquivIdentity aMembership_5)
variable {g r M m n : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas.R (powGt_15 powGt_30)
open OptimalSubvarieties.hPowIdentity_8 (wt pp evalIff_4)

theorem addSubgroupInProof_56 {L : ℕ} (hL : 0 < L) {a : LtImpl (g + r)} {o : Ox r} (h : wt a = evalIff_4 o) : addSubgroupInProof L a :=
  ⟨o, 1, by rw [abs_one]; exact_mod_cast hL, fun j => by rw [Int.cast_one, one_mul, ← OptimalSubvarieties.hPowIdentity_8.evalIffEqInlIdentity, ← h]; rfl⟩
theorem singleEqInr (i : idealMvPowerSeries_2 (g + r)) : wt (Pi.single i 1 : LtImpl (g + r)) = 0 ∨
    ∃ p, i = e3Impl g r (.inr (.inr p)) ∧ wt (Pi.single i 1 : LtImpl (g + r)) = Pi.single p 1 := by
  by_cases h : ∃ p, i = e3Impl g r (.inr (.inr p))
  · obtain ⟨p, rfl⟩ := h
    exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
  · exact .inl (funext fun j => Pi.single_eq_of_ne (fun e => h ⟨j, e.symm⟩) _)
theorem equivPermAevalIdentity {L : ℕ} (hL : 0 < L) (h2 : IsCoprime (2 : ℤ) L) {A : matrixSymplecticGroup (g + r) ℤ}
    (s : Dv L (Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A)) (h : ∀ a, addSubgroupInProof L a → (L : ℤ) ∣ aevalIdentity_2 (A *ᵥ a) a) : Dv L A := by
  have equivPerm : ∀ a b, (L : ℤ) ∣ aevalIdentity_2 (A *ᵥ a) b - aevalIdentity_2 (A *ᵥ b) a := fun a b => by
    have : aevalIdentity_2 (A *ᵥ a) b - aevalIdentity_2 (A *ᵥ b) a = a ⬝ᵥ (Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A) *ᵥ b := by
      rw [SiegelModularVarieties.hPowIdentity_8.aevalIdentityIdentity_26 a, sub_neg_eq_add, aevalIdentity_2, aevalIdentity_2, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec a Aᵀ, vecMul_transpose]
    rw [this]
    exact Finset.dvd_sum (s := Finset.univ) fun i _ =>
      (Finset.dvd_sum (s := Finset.univ) fun j _ => (s i j).mul_right (b j)).mul_left (a i)
  have l1 : ∀ i, addSubgroupInProof L (Pi.single i 1 : LtImpl (g + r)) := fun i => by
    rcases singleEqInr i with e | ⟨p, -, e⟩
    · exact addSubgroupInProof_56 (o := none) hL e
    · obtain ⟨o, ho⟩ := OptimalSubvarieties.hPowIdentity_8.evalIffEqSingle_2 p; exact addSubgroupInProof_56 hL (e.trans ho.symm)
  have l2Impl : ∀ i j, i ≠ j → addSubgroupInProof L (Pi.single i 1 + Pi.single j 1 : LtImpl (g + r)) := fun i j hij => by
    rcases singleEqInr i with e | ⟨p, rfl, e⟩ <;> rcases singleEqInr j with e' | ⟨p', rfl, e'⟩
    · exact addSubgroupInProof_56 (o := none) hL (by rw [map_add, e, e', add_zero]; rfl)
    · obtain ⟨o, ho⟩ := OptimalSubvarieties.hPowIdentity_8.evalIffEqSingle_2 p'; exact addSubgroupInProof_56 hL (by rw [map_add, e, e', zero_add, ho])
    · obtain ⟨o, ho⟩ := OptimalSubvarieties.hPowIdentity_8.evalIffEqSingle_2 p; exact addSubgroupInProof_56 hL (by rw [map_add, e, e', add_zero, ho])
    · obtain ⟨o, ho⟩ := OptimalSubvarieties.hPowIdentity_8.evalIffEqSingle (i := p) (i' := p') fun e => hij (e ▸ rfl)
      exact addSubgroupInProof_56 hL (by rw [map_add, e, e', ho])
  have b : ∀ i j, (L : ℤ) ∣ aevalIdentity_2 (A *ᵥ Pi.single j 1) (Pi.single i 1) := fun i j => by
    by_cases e : j = i
    · rw [e]; exact h _ (l1 i)
    have k := dvd_add (dvd_sub (dvd_sub (h _ (l2Impl j i e)) (h _ (l1 i))) (h _ (l1 j))) (equivPerm (Pi.single j 1) (Pi.single i 1))
    refine h2.symm.dvd_of_dvd_mul_left ?_
    convert k using 1
    simp only [mulVec_add, SiegelModularVarieties.hPowIdentity_8.aevalIdentityIdentity_12, SiegelModularVarieties.hPowIdentity_8.aevalIdentityIdentity_10]
    ring
  intro i j
  have := SiegelModularVarieties.hPowIdentity_8.lDivisibility (l := L) (d := A *ᵥ Pi.single j 1) (fun x => by
    rw [SiegelModularVarieties.hPowIdentity_8.aevalIdentityIdentity_26, dvd_neg, aevalIdentity_2, dotProduct_mulVec]
    refine Finset.dvd_sum (s := Finset.univ) fun i _ => Dvd.dvd.mul_right ?_ _
    have := b i j
    rwa [aevalIdentity_2, dotProduct_mulVec, dotProduct_single, mul_one] at this) i
  simpa using this

theorem mPosDvd (hA : SubgroupCoreConditionCondition_2) (H : MatrixCoreConditionCondition) (lw : Lw g M) {c₀ : toLexInProof g M} {τ : ℂ → Pt (g + r)} {R : submoduleAddSubmonoid (g + r)} {e L : ℕ}
    (hR : mvPolynomialInProof_2 M R) (sq : (R.1 - 1) * (R.1 - 1) = 0) (analyticAtInProof : 0 < L) (countableMvPolynomial : IsCoprime (2 * M : ℤ) L)
    (hu : ∀ u ∈ HsInProof, τ u ∈ detEqUniv g r ∧ OptimalSubvarieties.co M (τ u) (none, c₀) ≠ 0 ∧ τ (u + e) = arithmeticActionImpl R.1 (τ u)) {s₀ ρ : ℚ} {μ k : ℤ} {D : ℕ}
    (hm : s₀ * e = μ) {a : LtImpl (g + r)} {η : LtImpl g} (hGt_34 : TendstoComapCondition (fun u => mulNotMemNonunits L c₀ (τ u) ((4 : ℤ) • a + (2 * L : ℤ) • inrGtEqMatrix η)) ρ)
    (e1 : D * ρ = k * s₀) : AevalIdentitySubmoduleSystem L (R.1 - 1) (-2 * μ) a D k := by
  have M0 := mPos lw
  obtain ⟨q, hq⟩ : 4 ∣ M := Dvd.dvd.trans (by norm_num) lw.1
  obtain ⟨-, pm, κ, hκ⟩ := hA g r M lw c₀ R hR.1 fun a b => dvd_trans (by norm_num) (hR.2 a b)
  have finsuppStrictBound : ∀ x, wt ((R.1 - 1) *ᵥ x) = 0 := fun x => funext fun j => by
    rw [sub_mulVec, one_mulVec]; exact sub_eq_zero.2 (inrIdentity_36 (pm L) x j)
  obtain ⟨ν, hν⟩ : ∃ ν, R.1 = 1 + ν := ⟨R.1 - 1, by abel⟩
  rw [hν, add_sub_cancel_left] at sq finsuppStrictBound ⊢
  have up : ∀ n : ℕ, ∀ u ∈ HsInProof, u + n ∈ HsInProof := fun n u a => by
    change 0 < (u + n).im
    rw [add_im, natCast_im, add_zero]; exact a
  have it : ∀ (n : ℕ) x, ∀ u ∈ HsInProof, mulNotMemNonunits L c₀ (τ u) x =
      (ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ κ) ^ n * mulNotMemNonunits L c₀ (τ (u + (n * e : ℕ))) (x + (n : ℤ) • ν *ᵥ x) := fun n x u a => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨b1Impl, b2Impl, b3Impl⟩ := hu _ (up (n * e) u a)
      rw [ih, (hκ _ b1Impl b2Impl L analyticAtInProof).1, ← b3Impl, ← mul_assoc, ← pow_succ, hν]
      congr 2
      · congr 1; push_cast; ring
      · rw [add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, sq, zero_mulVec]
        push_cast; module
  have z1Impl : ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ (8 * M ^ 2) = 1 := SiegelModularVarieties.GaloisOrbitLemmas.R.subringIdentityEqOne M0
  generalize hx : (4 : ℤ) • a + (2 * L : ℤ) • inrGtEqMatrix η = x at hGt_34
  have l1 : (L : ℂ) ≠ 0 := by exact_mod_cast analyticAtInProof.ne'
  obtain ⟨c, hc⟩ := OfAssociativeAlgebraOfAssociativeTheory.addEqW (w := (4 * q ^ 2 * aevalIdentity_2 (ν *ᵥ x) x : ℤ) / L) (T := 8 * M ^ 2 * L * e) hGt_34 fun u a => by
    obtain ⟨b1Impl, b2Impl, -⟩ := hu _ (up (8 * M ^ 2 * L * e) u a)
    rw [it (8 * M ^ 2 * L) x u a, pow_right_comm, pow_mul, z1Impl, one_pow, one_pow, one_mul,
      (OptimalSubvarieties.hPowIdentity_8.subringMatrix_6 H analyticAtInProof.ne' b1Impl b2Impl).1.centerInvariant x (((M : ℤ) ^ 2) • pp (ν *ᵥ x)) (by rw [map_smul]; push_cast; module)
        (by rw [map_smul, finsuppStrictBound, smul_zero]), SiegelModularVarieties.hPowIdentity_8.aevalIdentityIdentity_9, matrixInProof_49]
    congr 2
    rw [hq]; push_cast; field_simp; ring
  have e3Impl : 8 * M ^ 2 * μ * L ^ 2 * k = D * (L * c - 4 * q ^ 2 * aevalIdentity_2 (ν *ᵥ x) x) := by
    have l1 : (L : ℚ) ≠ 0 := by positivity
    field_simp at hc
    rw [← Int.cast_inj (α := ℚ)]
    push_cast at hc ⊢
    linear_combination D * hc - 8 * M ^ 2 * L ^ 2 * e * e1 - 8 * M ^ 2 * L ^ 2 * k * hm
  refine ⟨4 * q ^ 2 * (8 * aevalIdentity_2 (ν *ᵥ a) (inrGtEqMatrix η) + 8 * aevalIdentity_2 (ν *ᵥ inrGtEqMatrix η) a + 4 * L * aevalIdentity_2 (ν *ᵥ inrGtEqMatrix η) (inrGtEqMatrix η)) - c,
    (2 * M) ^ 2, countableMvPolynomial.pow_left, ?_⟩
  rw [← hx] at e3Impl
  simp only [mulVec_add, mulVec_smul, SiegelModularVarieties.hPowIdentity_8.aevalIdentityIdentity_12, SiegelModularVarieties.hPowIdentity_8.aevalIdentityIdentity_10, SiegelModularVarieties.hPowIdentity_8.aevalIdentityIdentity_9, SiegelModularVarieties.hPowIdentity_8.aevalIdentityIdentity_13, hq] at e3Impl ⊢
  push_cast at e3Impl ⊢
  linear_combination -e3Impl
theorem aevalIdentityDivisibility {L D : ℕ} {N N' : matrixSymplecticGroup (g + r) ℤ} {s s' k : ℤ} {a : LtImpl (g + r)} (D0Impl : 0 < D) (h : AevalIdentitySubmoduleSystem L N s a D k)
    (h' : AevalIdentitySubmoduleSystem L N' s' a D k) : (L : ℤ) ∣ aevalIdentity_2 ((s' • N - s • N') *ᵥ a) a := by
  obtain ⟨b, t, h1, h2⟩ := h
  obtain ⟨b', t', k1Impl, k2Impl⟩ := h'
  refine (h1.mul_left k1Impl).symm.dvd_of_dvd_mul_left ⟨t * s * b' - t' * s' * b, mul_left_cancel₀
    (show (D : ℤ) ≠ 0 by positivity) ?_⟩
  simp only [sub_mulVec, smul_mulVec, SiegelModularVarieties.hPowIdentity_8.aevalIdentityIdentity_20, SiegelModularVarieties.hPowIdentity_8.aevalIdentityIdentity_9]
  linear_combination t * s * k2Impl - t' * s' * h2

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ x z : Γ} {ρ σ : ℚ}
def VoImpl (γ x : Γ) (ρ : ℚ) : Prop := ∃ (d : ℕ) (a : ℤ), 0 < d ∧ d * ρ = a ∧ x ^ d = γ ^ a
theorem powIffMul (h0 : 0 < γ) (h1 : γ ≠ 1) (hx : VoImpl γ x ρ) (hz : VoImpl γ z σ) (D : ℕ) (k : ℤ) :
    x ^ D = z ^ k ↔ D * ρ = k * σ := by
  obtain ⟨d, a, d0, e1, e2⟩ := hx
  obtain ⟨d', a', hslInProof, f1, f2⟩ := hz
  have p1 : (x ^ D) ^ (d * d') = γ ^ (a * (D * d' : ℕ)) := by
    rw [_root_.zpow_mul, ← e2, _root_.zpow_natCast, ← pow_mul, ← pow_mul]; congr 1; ring
  have p2 : (z ^ k) ^ (d * d') = γ ^ (a' * (k * d)) := by
    rw [_root_.zpow_mul, ← f2, ← _root_.zpow_natCast (z ^ k), ← _root_.zpow_natCast z, ← _root_.zpow_mul,
      ← _root_.zpow_mul]
    congr 1; push_cast; ring
  rw [← pow_left_inj₀ zero_le zero_le (mul_pos d0 hslInProof).ne', p1, p2, (zpow_right_injective₀ h0 h1).eq_iff,
    ← Int.cast_inj (α := ℚ)]
  push_cast
  rw [← e1, ← f1, ← mul_right_inj' (show (d : ℚ) * d' ≠ 0 by positivity) (b := D * ρ)]
  constructor <;> intro h <;> linear_combination h
theorem linearCombinationZpowSub (h0 : 0 < γ) {E : ℕ} (h : VoImpl γ (γ ^ E * x) ρ) : VoImpl γ x (ρ - E) := by
  obtain ⟨d, a, d0, e1, e2⟩ := h
  refine ⟨d, a - (E * d : ℕ), d0, by push_cast; linear_combination e1, ?_⟩
  rw [zpow_sub₀ h0.ne', ← e2, mul_pow, ← pow_mul, zpow_natCast, mul_div_cancel_left₀ _ (pow_ne_zero _ h0.ne')]
end
theorem valuationInProof_34 {s : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} (o : ValuationLamCondition s y u₀ O) {f w : ℂ → ℂ} (hw : AnalyticOnNhdPolynomialCondition s y w)
    (subringInProof_25 : TendstoComapCondition w 1) (h : AnalyticOnNhdPolynomialCondition s y f) {ρ : ℚ} (h0 : 0 ≤ ρ) (a : TendstoComapCondition f ρ) : VoImpl (O.valuation (w u₀)) (O.valuation (f u₀)) ρ := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 h0)
  have e : (ρ.den : ℚ) * ρ = k * 1 := by rw [Rat.den_mul_eq_num, hk]; simp
  refine ⟨ρ.den, k, ρ.pos, by simpa using e, ?_⟩
  rw [zpow_natCast, ← map_pow, ← map_pow]
  exact le_antisymm ((o.2.2 _ _ _ _ (powGt_15 h _) (powGt_15 hw _) (powGt_30 a _) (powGt_30 subringInProof_25 _)).2 e.ge)
    ((o.2.2 _ _ _ _ (powGt_15 hw _) (powGt_15 h _) (powGt_30 subringInProof_25 _) (powGt_30 a _)).2 e.le)
theorem powNeZeroOfRealNeZero {s : ℝ} (hs : 0 < s) {f : ℂ → ℂ} {E : ℕ} {ρ : ℚ} (h : TendstoComapCondition (fun u => (s * ex u) ^ E * f u) ρ) :
    TendstoComapCondition f (ρ - E) := by
  obtain ⟨c, c0, h⟩ := h
  have s0 : (s : ℂ) ^ E ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hs.ne')
  refine ⟨c / s ^ E, div_ne_zero c0 s0, (h.div_const _).congr fun u => ?_⟩
  have e : ex (ρ * u) = ex u ^ E * ex ((ρ - E : ℚ) * u) := by
    rw [OfAssociativeAlgebraOfAssociativeTheory.powEqI, ← OfAssociativeAlgebraOfAssociativeTheory.addEqMul]; congr 1; push_cast; ring
  have a := pow_ne_zero E (OfAssociativeAlgebraOfAssociativeTheory.valueNeZero u)
  have b := OfAssociativeAlgebraOfAssociativeTheory.valueNeZero ((ρ - E : ℚ) * u)
  beta_reduce
  rw [e, mul_pow]
  generalize ex ((ρ - E : ℚ) * u) = B at b
  generalize ex u ^ E = A at a
  generalize (s : ℂ) ^ E = C at s0
  field_simp
end OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
