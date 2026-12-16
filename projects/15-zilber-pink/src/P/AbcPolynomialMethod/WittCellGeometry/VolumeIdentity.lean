module

public import P.AbcPolynomialMethod.WittCellGeometry.RealThin
import P.AbcPolynomialMethod.WittCellGeometry.CharpolyIdentity

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {B : Type} [Fintype B]

instance (j : B → ℕ) (κ : ℝ) : IsProbabilityMeasure (existsCastSubmatrix j κ) := by unfold existsCastSubmatrix; infer_instance
theorem measurableInProof_4 (s t : B → ℝ≥0) : Measurable (natDegreeNeEval s t) := by
  unfold natDegreeNeEval; fun_prop
theorem measurableMorGt : Measurable (morGt : subringInProof B → B → ℝ) := by
  unfold morGt; fun_prop
namespace IdealIndRenameBindData
variable (P : IdealIndRenameBindData)
theorem measurableSetSubring : MeasurableSet (P.subringInProof_28 : Set (subringInProof B)) := by
  unfold subringInProof_28 morGt; measurability
theorem measurableSetSubring_3 : MeasurableSet (P.subringInProof_50 : Set (subringInProof B)) := by
  unfold subringInProof_50 morGt
  exact P.measurableSetSubring.inter
    (.union (by measurability) (measurableSet_le measurable_const (by fun_prop)))
theorem measurableSetSubring_4 : MeasurableSet (P.subringInProof_49 : Set (subringInProof B)) := by
  unfold subringInProof_49 morGt; measurability
theorem measurableSetSubring_2 : MeasurableSet (P.subringPadicAlgCl : Set (subringInProof B)) := by
  unfold subringPadicAlgCl subringInProof_49 morGt; measurability
theorem measurableSubring : Measurable (P.y : subringInProof B → B → ℝ) := by
  unfold y; fun_prop
theorem measurableSetSubring_6 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.subringInProof_55 G) :=
  P.measurableSetSubring_4.inter (h.preimage (f := fun ω : subringInProof B => fun β => (ω β).2) (by fun_prop))
theorem measurableSetSubring_5 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.subringInProof_124 G) :=
  P.measurableSetSubring_4.inter (h.preimage P.measurableSubring)

private theorem volumeEqENNReal_10 (hΔ : 0 ≤ P.Δ) {g : ℝ × ℝ → ℝ}
    (hg : MeasurePreserving (fun u : ℝ × ℝ => (u.1 + u.2, g u)) volume volume)
    {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.subringInProof_49 ∩ {ω : subringInProof B | (fun β => g (ω β)) ∈ G}) =
      ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  have hF := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ B).comp
    (measurePreserving_pi _ _ fun _ : B => hg)
  refine Eq.trans ?_ ((hF.measure_preimage (((MeasurableSet.univ_pi fun _ : B =>
    measurableSet_Ico (a := P.A) (b := P.A + P.Δ)).prod h).nullMeasurableSet)).trans ?_)
  · congr 1
    ext ω
    exact ⟨fun h => ⟨fun i _ => h.1 i, h.2⟩, fun h => ⟨fun i => h.1 i trivial, h.2⟩⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_pi_Ico]
    simp [ENNReal.ofReal_pow hΔ]

theorem volumeEqENNReal_2 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.subringInProof_55 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.volumeEqENNReal_10 hΔ (g := fun u => u.2) (measurePreserving_add_prod (volume : Measure ℝ) volume) h
theorem volumeEqENNReal_5 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.subringInProof_124 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.volumeEqENNReal_10 hΔ (g := fun u => P.A + P.Δ - u.1) (((MeasurePreserving.id volume).prod
    (Measure.measurePreserving_sub_left volume _)).comp (Measure.measurePreserving_swap.comp
    (measurePreserving_prod_add (volume : Measure ℝ) volume))) h

private theorem flat (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ)
    (hAN : P.A * P.N = P.ε * κ) (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ)
    (hr : P.r = (IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentity j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (subringInProof B)}
    (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (prodMulDistribHprod : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(existsCastSubmatrix j κ).real S - P.r * volume.real G| ≤
      10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have hsub : G ⊆ Set.univ.pi fun _ => Set.Icc (0 : ℝ) (4 * P.N) := fun x hx =>
    Set.mem_univ_pi.2 fun β => hG x hx β
  have hfin : volume S ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((measure_mono hsub).trans_lt
      (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top).ne
  have hVrEqExp : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    simp only [measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _)]
  have := IntegrableGaussianPDFRealMeasGeLeTheory.depLeCard j hκ hS hfin fun ω hω =>
    IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentityCard j hκ hε hε' hA hAN hN (prodMulDistribHprod ω hω)
  simpa only [hVrEqExp, hr, mul_assoc] using this
end IdealIndRenameBindData

private theorem oneLeExp_6 (b : ℕ) {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ 20 * n ≤ A ∧ Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have ht : Tendsto (fun A : ℝ => Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 4 * n)))).mul_const ((3 : ℝ) ^ b)
  exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop (20 * n)).and
    (ht.eventually (eventually_le_nhds (by positivity))))).exists

private theorem powPos_11 (m a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ρ : ℝ, 0 < ρ ∧ a ≤ ρ ∧ m / ρ ^ 2 ≤ c :=
  ((eventually_gt_atTop 0).and ((eventually_ge_atTop a).and
    ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).eventually
      (eventually_le_nhds hc)))).exists

private theorem charpolyIdentityIdentity (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentity j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B *
        σ ^ Fintype.card B =
      (IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentity j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentity, IntegrableGaussianPDFRealMeasGeLeTheory.powIdentity_89 _ hσ, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]
  field_simp
  ring

theorem volumeIdentity (j : B → ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) :
    ∃ A ρ v₀ σ₀ : ℝ, 0 < A ∧ 0 < v₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ P : IdealIndRenameBindData, P.A = A * σ ∧ P.N = ε / A * σ ∧
      P.R = ρ * σ ∧
      P.ε = ε ∧ P.SubringLamCondition j (σ ^ 2) ∧ v₀ ≤ P.r * volume.real (coeffCondition B P.N) := by
  obtain ⟨n, hn, hjn⟩ : ∃ n : ℝ, 0 < n ∧ ∀ β, (j β : ℝ) + 1 ≤ n :=
    ⟨(Finset.univ.sup j : ℕ) + 1, by positivity, fun β => by
      exact_mod_cast Nat.add_le_add_right (Finset.le_sup (f := j) (Finset.mem_univ β)) 1⟩
  obtain ⟨A, hA1, hMaxSqrtBound, hMatrixNonneg⟩ := oneLeExp_6 (Fintype.card B) hn hε
  have hA : 0 < A := by linarith
  have hSubMemPow : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card B)) hε.le]
  set ν := ε / A
  have realInProof_32 : 0 < ν := by positivity
  have hDivLeSelfIdentity_2 : ν ≤ ε := div_le_self hε.le hA1
  have hMulEqMulDivCancel : A * ν = ε := mul_div_cancel₀ ε hA.ne'
  have hd : ∀ κ : ℝ, 0 < κ → ∀ ω, 0 < IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentity j κ ω := fun κ hκ ω =>
    Finset.prod_pos fun β _ => IntegrableGaussianPDFRealMeasGeLeTheory.valuePos_56 _ hκ _
  set c := (IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentity j 1 fun _ => (A, 0)) * (ε * ν) ^ Fintype.card B
  have hc0 : 0 < c := mul_pos (hd 1 one_pos _) (by positivity)
  obtain ⟨ρ, hρ, htailInProof_3, continuousInProof_99⟩ := powPos_11 (∑ β, ((j β : ℝ) + 1)) (5 * ν)
    (by positivity : 0 < ε ^ 2 * (c * (ε * ν) ^ Fintype.card B))
  have hv0Impl : 0 < (ν / Fintype.card B) ^ Fintype.card B := by
    rcases (Fintype.card B).eq_zero_or_pos with h | h
    · simp [h]
    · exact pow_pos (div_pos realInProof_32 (Nat.cast_pos.2 h)) _
  refine ⟨A, ρ, c * (ν / Fintype.card B) ^ Fintype.card B, max 3 (8 / (ε ^ 2 * ν)), hA,
    mul_pos hc0 hv0Impl, fun σ hσ => ?_⟩
  have hEqInProof_48 : 3 ≤ σ := le_of_max_le_left hσ
  have hDivLeIffIdentity_3 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2 * ν)).1 (le_of_max_le_right hσ)
  have algebraMapInProof_146 : 0 < σ := by linarith
  have hκ : (0 : ℝ) < σ ^ 2 := by positivity
  have hn' := hn.ne'
  have hσ' := algebraMapInProof_146.ne'
  obtain ⟨r, hr⟩ : ∃ r, r = (IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentity j (σ ^ 2) fun _ => (A * σ, 0)) *
      (ε * (ν * σ)) ^ Fintype.card B := ⟨_, rfl⟩
  have hrs : r * σ ^ Fintype.card B = c := by
    rw [hr, ← mul_assoc ε ν σ]; exact charpolyIdentityIdentity j A (ε * ν) algebraMapInProof_146
  have hr0 : 0 < r := by rw [hr]; exact mul_pos (hd _ hκ _) (by positivity)
  obtain ⟨P, absoluteValueInProof_13, hPN, hMulIdentity_93, hPR, hPε, primeInProof_32, hPs⟩ : ∃ P : IdealIndRenameBindData, P.A = A * σ ∧ P.N = ν * σ ∧
      P.Δ = ε * (ν * σ) ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.r = r ∧ P.s = A * σ / (2 * n) :=
    ⟨⟨_, _, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have inlInr : 0 < P.N := by rw [hPN]; positivity
  have hValueNonneg_26 : 0 ≤ P.Δ := by rw [hMulIdentity_93]; positivity
  have hNBound_11 : P.Δ ≤ P.N := by rw [hMulIdentity_93, hPN]; nlinarith [mul_pos realInProof_32 algebraMapInProof_146]
  have hA0Impl : 0 < P.A := by rw [absoluteValueInProof_13]; positivity
  have hAN : P.A * P.N = P.ε * σ ^ 2 := by rw [absoluteValueInProof_13, hPN, hPε]; linear_combination σ ^ 2 * hMulEqMulDivCancel
  have hNN : P.N ^ 2 ≤ P.ε ^ 2 * σ ^ 2 := by rw [hPN, hPε, ← mul_pow]; gcongr
  have hrrImpl : P.r = (IntegrableGaussianPDFRealMeasGeLeTheory.charpolyIdentity j (σ ^ 2) fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B := by
    rw [primeInProof_32, absoluteValueInProof_13, hMulIdentity_93, hr]
  have prodMulDistribHprod : ∀ {G : Set (B → ℝ)}, (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
      (∀ ω ∈ P.subringInProof_55 G, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) ∧
      ∀ ω ∈ P.subringInProof_124 G, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N := by
    intro G hG
    refine ⟨fun ω hω β => ?_, fun ω hω β => ?_⟩
    all_goals
      have h1 := hω.1 β
      have h2 := hG _ hω.2 β
      simp only [morGt, IdealIndRenameBindData.y] at h1 h2
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨P, absoluteValueInProof_13, hPN, hPR, hPε, ⟨hPε ▸ hε, hPε ▸ hε', by rw [hMulIdentity_93, hPε, hPN], ?_, hA0Impl,
    ?_, primeInProof_32 ▸ hr0, fun G hG hBaseMembership => P.flat j hκ (hPε ▸ hε) (hPε ▸ hε') hA0Impl.le hValueNonneg_26 hAN hNN hrrImpl hBaseMembership
      (P.measurableSetSubring_6 hG) (P.volumeEqENNReal_2 hValueNonneg_26 hG) (prodMulDistribHprod hBaseMembership).1,
    fun G hG hBaseMembership => P.flat j hκ (hPε ▸ hε) (hPε ▸ hε') hA0Impl.le hValueNonneg_26 hAN hNN hrrImpl hBaseMembership
      (P.measurableSetSubring_5 hG) (P.volumeEqENNReal_5 hValueNonneg_26 hG) (prodMulDistribHprod hBaseMembership).2, ?_, by rw [hPs]; positivity,
    ?_, ?_⟩, ?_⟩
  · rw [hPε, hMulIdentity_93]; linarith [show ε * (ε * (ν * σ)) = σ * (ε ^ 2 * ν) by ring]
  · rw [hPN, hPR, ← mul_assoc]; exact mul_le_mul_of_nonneg_right htailInProof_3 algebraMapInProof_146.le
  · refine (IntegrableGaussianPDFRealMeasGeLeTheory.realLeSum j hκ (by rw [hPR]; positivity)).trans ?_
    rw [hPR, mul_pow, mul_div_mul_right _ _ (pow_ne_zero 2 hσ'), hPε, primeInProof_32, hMulIdentity_93]
    convert continuousInProof_99 using 2
    rw [← hrs]; ring
  · intro β
    rw [hPs, absoluteValueInProof_13, hMulIdentity_93, hPN]
    have hq : 5 * σ ≤ A * σ / (4 * n) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hMaxSqrtBound, algebraMapInProof_146]
    have h4 := div_le_div₀ (by positivity)
      (le_add_of_nonneg_right (a := A * σ) (by positivity : 0 ≤ ε * (ν * σ))) (by positivity)
      (hjn β)
    have : ν * σ ≤ σ := by nlinarith only [hDivLeSelfIdentity_2, hSubMemPow, algebraMapInProof_146]
    linarith [show A * σ / (2 * n) = 2 * (A * σ / (4 * n)) by ring,
      show A * σ / n = 4 * (A * σ / (4 * n)) by ring]
  · rw [hPs, hPN, hPε, hMulIdentity_93, show -(A * σ / (2 * n)) ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 by
      field_simp; ring]
    have := mul_le_mul_of_nonneg_right hMatrixNonneg
      (pow_nonneg (by positivity : (0 : ℝ) ≤ ν * σ) (Fintype.card B))
    convert this using 1 <;> ring
  · rw [primeInProof_32]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (cardLeVolume inlInr) hr0.le)
    rw [hPN, ← hrs]; ring

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
