import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.DerivationsAtValuations.SzHF

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial NumberField Module
open SmoothHypersurfaces (DerivationMvPolynomialCondition CardNatAbsCondition)
open SmoothHypersurfaces.EffectiveFormImpl (valuationLePow SmoothHypersurfacesEffectiveForm)
open SmoothHypersurfaces.MatrixNatCastNatAbsTheory (valuationIdentity_30)

namespace SzWellFoundedTheory_2
theorem sNeMass {m u Z : ℝ} (u1 : 1 ≤ u) (SubmoduleMatrixCondition_2 : 1 ≤ Z) (e : u ^ 2 = m + 1) (l : m ≤ Z * u) : u ≤ (2 : ℕ) * Z := by
  have : u ≤ Z + 1 := le_of_mul_le_mul_left (a := u) (by nlinarith) (by linarith)
  push_cast
  linarith

theorem oneLtLog {c r c₀ : ℕ} {X H : ℝ} (l : r ≤ c₀) (xNeZeroIsHomogeneousXNotMem : 0 ≤ X) (H1 : 1 ≤ H) : valuationLePow c r (X * H) ≤ valuationLePow c r X * H ^ (2 * c₀) ^ c := by
  rw [valuationLePow, valuationLePow, ← mul_assoc, mul_pow (2 * X)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H1 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 l) c)) (by positivity)

theorem sMemEval (o : CramerGeneratesSolutionsGlobalData) (fromBlocksIdentity : SmoothHypersurfacesEffectiveForm) {s N n d a b : ℕ} {K : Type} [Field K] [NumberField K] {F : LieSubmoduleSubmoduleCondition_2 s N K} (hF : ArithmeticActionMvPolynomial n d a b F)
    {r σ q c₁ c₂ cm c₆ M c : ℕ} {matrixInProof_11 : ℕ → ℕ} {Δ : ℝ} (r1 : 1 ≤ r) (hRBound_6 : r ≤ σ) (a2 : 1 ≤ Δ) (hM : 0 < M) (q0 : 0 < q)
    (hG : subalgebraMvPolynomial M fun O => SubgroupConditionComapCondition n d a b O F)
    (hq : ∀ F' : LieSubmoduleSubmoduleCondition_2 s N K, ArithmeticActionMvPolynomial n d a b F' → subalgebraMvPolynomial q fun O => SubgroupConditionComapCondition n d a b O F' → MvPolynomialSubtypeCondition (N - (n + 1)) d O F')
    (h6Impl : ∀ F' : LieSubmoduleSubmoduleCondition_2 s N K, ArithmeticActionMvPolynomial n d a b F' → ∀ H : ℝ, 1 ≤ H → (∀ α, CardNatAbsCondition H (F'.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c₆ * H ^ c₆ ∧
      ∀ α, DerivationMvPolynomialCondition (c₆ * H ^ c₆) ((C ((t : K) ^ ((s + 1) * d)) * F').coeff α))
    (h2 : ∀ F' : LieSubmoduleSubmoduleCondition_2 s N K, ArithmeticActionMvPolynomial n d a b F' → ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (subalgebraMvPolynomial M fun O => MvPolynomialSubtypeCondition (N - (n + 1)) d O F') →
      (∀ α, CardNatAbsCondition H (F'.coeff α)) → ∃ c₀ ≤ c₂, σ ≤ c₀ ∧ ∀ H' : ℝ, 1 ≤ H' → H ≤ H' ^ (2 * (2 * c₀) ^ matrixInProof_11 c₀) →
        NumberFieldFinrankCondition_66 (c₀ * r) (valuationLePow c₂ r (M * Δ) * H') F')
    (h1 : ∀ c₀, σ ≤ c₀ → ∀ H : ℝ, 1 ≤ H → NumberFieldFinrankCondition_66 (c₀ * r) H F → ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ valuationLePow c₁ r Δ ∧
      ValuationSubringValuationCondition_6 (M * t) 1 g ∧ ∀ α, CardNatAbsCondition (valuationLePow (matrixInProof_11 c₀) r (M * Δ * H)) ((aevalInProof g.val F).coeff α))
    (hm : ∀ c ≤ c₂, matrixInProof_11 c ≤ cm) (hc : 2 * c₆ + 2 * cm + 2 * c₂ + q + c₁ + 11 ≤ c) :
    ∃ g : GL (Fin N) K, ∀ α, DerivationMvPolynomialCondition (valuationLePow c r (M * Δ)) ((aevalInProof g.val F).coeff α) := by
  have submoduleInProof_8 := o.aevalInProof
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hX : (1 : ℝ) ≤ M * Δ := one_le_mul_of_one_le_of_one_le a1 a2
  have l1 : ∀ c (H : ℝ), 1 ≤ H → H ≤ valuationLePow c r H := fun c H h => (fromBlocksIdentity c 0 r r 0 H H r1 h).1
  have l2Impl : ∀ k : ℕ, (k : ℝ) ≤ valuationLePow k r (M * Δ) := fun k => (fromBlocksIdentity 0 0 r r k _ 1 r1 hX).2.1
  have expLeNorm : ∀ {c c' : ℕ} {H H' : ℝ}, 1 ≤ H → c ≤ c' → H ≤ H' → valuationLePow c r H ≤ valuationLePow c' r H' := fun h l l' => (fromBlocksIdentity _ _ r r 0 _ _ r1 h).2.2.1 l le_rfl l'
  have B1Impl : ∀ c, 1 ≤ valuationLePow c r (M * Δ) := fun c => hX.trans (l1 c _ hX)
  have matrixIdentity_5 : ∀ {c c' : ℕ} {x y : ℝ}, 0 ≤ y → x ≤ valuationLePow c r (M * Δ) → y ≤ valuationLePow c' r (M * Δ) → x * y ≤ valuationLePow (c + c' + 1) r (M * Δ) := fun y0Impl h h' =>
    (mul_le_mul h h' y0Impl (zero_le_one.trans (B1Impl _))).trans (fromBlocksIdentity _ _ r r 0 _ 1 r1 hX).2.2.2.1
  have cp : ∀ {c c' c'' : ℕ} {x : ℝ}, 1 ≤ x → x ≤ valuationLePow c' r (M * Δ) → c ≤ c'' → valuationLePow c r x ≤ valuationLePow (c'' * (1 + 1) + c' + 1) r (M * Δ) := fun x1 h l =>
    (expLeNorm x1 l h).trans ((fromBlocksIdentity _ _ r r 1 _ 1 r1 hX).2.2.2.2.2.2.1 (one_mul r).ge).1
  have finrankEqSubmodule : ∀ (c k : ℕ), valuationLePow c r (M * Δ) ^ k ≤ valuationLePow (c + k) r (M * Δ) := fun c k => (fromBlocksIdentity c 0 r r k _ 1 r1 hX).2.2.2.2.1
  obtain ⟨m, ⟨g, t, t0, t1, integrableGt, sz⟩, aevalEqZero⟩ := WellFounded.has_min wellFounded_lt {m : ℕ | ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧
      (t : ℝ) ≤ valuationLePow c₁ r Δ ∧ ValuationSubringValuationCondition_6 (M * t) 1 g ∧ ∀ α, CardNatAbsCondition (m + 1 : ℕ) ((aevalInProof g.val F).coeff α)} (by
    obtain ⟨m, h⟩ := SzWellFoundedTheory.all (aevalInProof (1 : GL (Fin N) K).val F)
    refine ⟨m, 1, 1, one_pos, Nat.cast_one.trans_le (a2.trans (l1 _ _ a2)), fun O _ i j => ?_, h⟩
    rw [inv_one, and_self, Nat.cast_one, one_mul, Units.val_one, Matrix.one_apply]
    split_ifs
    exacts [O.one_mem, O.zero_mem])
  have hF' : ArithmeticActionMvPolynomial n d a b (aevalInProof g.val F) := (((o.globalInProof s N n d a b K F).1 hF).1 g).1
  have m1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast m.succ_pos
  obtain ⟨c₀, analyticAtInProof, hValueNeZero_32, h2⟩ := h2 _ hF' (q * (M * t)) _ (Nat.mul_pos q0 (Nat.mul_pos hM t0)) m1 (fun O hO => by
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := valuationIdentity_30 O _ _ (natCast_mem O q) (natCast_mem O _) hO
    have i := integrableGt O v2
    rw [Nat.cast_mul] at v2
    have f := ((o.globalInProof_2 s N n d a b K O F hF.valueEqZero_17).2.2 (hG O (valuationIdentity_30 O _ _ (natCast_mem O M) (natCast_mem O t) v2).1)).2.1 1 g
      (map_one _) fun k l => by simpa only [Nat.cast_one, one_mul] using i k l
    rw [C_1, one_mul] at f
    exact hq _ hF' O v1 f) sz
  obtain ⟨H, H1, logInProof_5⟩ : ∃ H : ℝ, 1 ≤ H ∧ H ^ (2 * (2 * c₀) ^ matrixInProof_11 c₀) = (m + 1 : ℕ) :=
    ⟨_, Real.one_le_rpow m1 (by positivity), Real.rpow_inv_natCast_pow (by positivity) (mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega)))⟩
  obtain ⟨L, _, _, _, g₁, hL, hS⟩ := h2 H H1 logInProof_5.ge
  have H0 : 0 ≤ H := zero_le_one.trans H1
  have b1Impl : ((q * (M * t) : ℕ) : ℝ) * Δ ≤ valuationLePow (q + c₁ + 1 + 0 + 1) r (M * Δ) :=
    (show ((q * (M * t) : ℕ) : ℝ) * Δ = q * t * (M * Δ) by push_cast; ring).trans_le (matrixIdentity_5 (c := q + c₁ + 1) (c' := 0) (zero_le_one.trans hX)
      (matrixIdentity_5 t.cast_nonneg (l2Impl q) (t1.trans (expLeNorm a2 le_rfl (le_mul_of_one_le_left (zero_le_one.trans a2) a1)))) (l1 0 _ hX))
  have b2Impl : (1 : ℝ) ≤ ((q * (M * t) : ℕ) : ℝ) * Δ :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos q0 (Nat.mul_pos hM t0)) a2
  obtain ⟨e, he, hMap_6⟩ : ∃ e, e = 2 * c₂ + q + c₁ + 3 ∧ valuationLePow c₂ r (((q * (M * t) : ℕ) : ℝ) * Δ) ≤ valuationLePow e r (M * Δ) :=
    ⟨_, by omega, cp (c'' := c₂) b2Impl b1Impl le_rfl⟩
  obtain ⟨g', t', u0, u1, hIntegrableEqIntegrableGt, sz'⟩ := h1 c₀ hValueNeZero_32 (valuationLePow e r (M * Δ) * H) (one_le_mul_of_one_le_of_one_le (B1Impl e) H1)
    ⟨L, inferInstance, inferInstance, inferInstance, Matrix.GeneralLinearGroup.map (algebraMap K L) g * g₁, hL, fun α => by
      have := hS α
      rw [((submoduleInProof_8 s N K F).2.2.2.2.2.1 L _).1, (submoduleInProof_8 s N L _).2.1] at this
      exact SzWellFoundedTheory.mono this (mul_le_mul_of_nonneg_right hMap_6 H0)⟩
  have hXLeY : 1 ≤ M * Δ * valuationLePow e r (M * Δ) := one_le_mul_of_one_le_of_one_le hX (B1Impl e)
  have primrecGtUnpair : 1 ≤ H ^ (2 * c₀) ^ matrixInProof_11 c₀ := one_le_pow₀ H1
  obtain ⟨z, hz, uniformPointsIffValuationSubring⟩ : ∃ z, z = 2 * cm + e + 2 ∧ valuationLePow (matrixInProof_11 c₀) r (M * Δ * (valuationLePow e r (M * Δ) * H)) ≤ valuationLePow z r (M * Δ) * H ^ (2 * c₀) ^ matrixInProof_11 c₀ := by
    refine ⟨cm * (1 + 1) + (0 + e + 1) + 1, by omega, ?_⟩
    rw [← mul_assoc]
    exact (oneLtLog (hRBound_6.trans hValueNeZero_32) (zero_le_one.trans hXLeY) H1).trans (mul_le_mul_of_nonneg_right
      (cp hXLeY (matrixIdentity_5 (zero_le_one.trans (B1Impl e)) (l1 0 _ hX) le_rfl) (hm _ analyticAtInProof)) (zero_le_one.trans primrecGtUnpair))
  rw [mul_comm 2, pow_mul] at logInProof_5
  generalize H ^ (2 * c₀) ^ matrixInProof_11 c₀ = u at logInProof_5 primrecGtUnpair uniformPointsIffValuationSubring
  have le : (m : ℝ) ≤ valuationLePow z r (M * Δ) * u := (Nat.le_floor_iff (mul_nonneg (zero_le_one.trans (B1Impl z)) (zero_le_one.trans primrecGtUnpair))).1 (not_lt.1 (aevalEqZero _
    ⟨g', t', u0, u1, hIntegrableEqIntegrableGt, fun α => SzWellFoundedTheory.mono (sz' α) (uniformPointsIffValuationSubring.trans (by rw [Nat.cast_succ]; exact (Nat.lt_floor_add_one _).le))⟩))
  have fin : ((m + 1 : ℕ) : ℝ) ≤ valuationLePow (2 + z + 1 + 2) r (M * Δ) := logInProof_5.ge.trans ((pow_le_pow_left₀ (zero_le_one.trans primrecGtUnpair)
    ((sNeMass primrecGtUnpair (B1Impl z) (logInProof_5.trans (Nat.cast_succ m)) le).trans (matrixIdentity_5 (zero_le_one.trans (B1Impl z)) (l2Impl 2) le_rfl)) 2).trans (finrankEqSubmodule _ 2))
  obtain ⟨w, finsuppStrictBound, -, hT⟩ := h6Impl _ hF' _ (B1Impl _) fun α => SzWellFoundedTheory.mono (sz α) fin
  have w1Impl : (w : K) ≠ 0 := Nat.cast_ne_zero.2 finsuppStrictBound.ne'
  rw [← ((submoduleInProof_8 s N K _).2.2.2.1 d hF.valueEqZero_17).2.1] at hT
  exact ⟨⟨(w : K) • g.val, (w : K)⁻¹ • (g⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ w1Impl, one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ w1Impl, one_smul, Units.inv_mul]⟩, fun α => NsmulGeneralLinearGroupTheory.mono (hT α)
      ((matrixIdentity_5 (pow_nonneg (zero_le_one.trans (B1Impl _)) _) (l2Impl c₆) (finrankEqSubmodule _ c₆)).trans (expLeNorm hX (by omega) le_rfl))⟩
end SzWellFoundedTheory_2

theorem matrixComputableLe : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → ComputableMonotoneCondition_2 → ProjectiveVarietiesCondition_17 → MatrixCoeffCondition → ComputableFinrankCondition → ComputableFinrankCondition_2 → FinrankDiscrCondition fun b r σ => 0 < b ∧ r ≤ σ := by
  rintro o e finsuppAntidiagIffDegree ⟨q, isAdicCompleteIdeal, hq⟩ ⟨c₆, dvdRflAlg, h6Impl⟩ ge ⟨c₁, c1, matrixInProof_11, cr, h1⟩
  have ad := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((e.searchInProof f g).2 a b).1
  have mu := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((e.searchInProof f g).2 a b).2.1
  have two : Computable fun _ : ℕ => 2 := Computable.const 2
  obtain ⟨c₂, c2, h2⟩ := ge (fun c => 2 * (2 * c) ^ matrixInProof_11 c) (mu two ((e.searchInProof _ matrixInProof_11).2 (mu two Computable.id) cr).2.2.1)
  obtain ⟨g₁, a1, m1, l1⟩ := finsuppAntidiagIffDegree c₁ c1
  obtain ⟨matrixGeneralLinearGroup_2, constantSizeCInProof, matrixInProof_60, lR⟩ := finsuppAntidiagIffDegree matrixInProof_11 cr
  refine ⟨fun σ => 2 * c₆ σ + 2 * matrixGeneralLinearGroup_2 (c₂ σ) + 2 * c₂ σ + q σ + g₁ σ + 11,
    ad (ad (ad (ad (ad (mu two dvdRflAlg) (mu two (constantSizeCInProof.comp c2))) (mu two c2)) isAdicCompleteIdeal) a1) (Computable.const 11), ?_⟩
  rintro σ s N n d a b K _ _ F l ha hF ⟨hb, hRBound_6⟩ M hM hG
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero K)
    exact_mod_cast this
  have : c₁ N ≤ g₁ σ := (l1 N).trans (m1 (by omega))
  exact SzWellFoundedTheory_2.sMemEval (c₁ := c₁ N) (cm := matrixGeneralLinearGroup_2 (c₂ σ)) o e.searchInProof_2 hF finrank_pos hRBound_6 a2 hM (hq σ s N n d a b K F l ha hF).1 hG (fun F' h => (hq σ s N n d a b K F' l ha h).2)
    (fun F' h H H1 => (h6Impl σ s N n d a b K F' l ha h H H1).2) (fun F' h => h2 σ s N n d a b K F' l ha h hb hRBound_6)
    (fun c₀ l' H H1 => h1 c₀ s N n d a b K F (l.trans l') ha hF hb M H hM H1 hG) (fun c h => (lR c).trans (matrixInProof_60 h))
    (Nat.add_le_add_right (Nat.add_le_add_left this _) 11)

end ProjectiveVarieties.E
