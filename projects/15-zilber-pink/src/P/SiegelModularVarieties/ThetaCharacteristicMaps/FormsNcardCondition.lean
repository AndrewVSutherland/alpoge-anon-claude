import P.SiegelModularVarieties.ProductLieSubalgebras.EvalEqZero
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv FamImpl kroneckerMapCast_2 kroneckerMapCast spanInsert submoduleInProof_67 Dd mulAutConj valuationStrictBound ArithmeticSubmoduleMatrixCondition SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {G : ℕ}
theorem integrableGtMeasure (A : matrixSymplecticGroup G ℚ) : ∃ (d : ℚ) (B : matrixSymplecticGroup G ℤ), d ≠ 0 ∧ derivationInProof B = d • A := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : idealMvPowerSeries_2 G × idealMvPowerSeries_2 G => A p.1 p.2
  choose z hz using hb
  refine ⟨(b : ℤ), of fun i j => z (i, j), Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b), ?_⟩
  ext i j
  simpa [derivationInProof] using hz (i, j)
theorem traceIdentity_42 (A : matrixSymplecticGroup G ℤ) : (derivationInProof A).trace = (A.trace : ℤ) := by simp [derivationInProof, trace]
theorem derivationIdentity_5 (A B : matrixSymplecticGroup G ℤ) : derivationInProof (A - B) = derivationInProof A - derivationInProof B := by ext; simp [derivationInProof]
theorem existsDerivationCoreCondition (expLeNorm : SubmoduleFinrankCondition) {𝔥 lieInProof_140 : Lie G} {z : DerivationConstLinOrdCases G ℤ} {A : matrixSymplecticGroup G ℚ} (hA : A ∈ 𝔥)
    (h : eNNRealIdentity (z.map (Int.cast : ℤ → ℚ)) A ∉ lieInProof_140) : ∃ φ : DerivationConstLinOrdCases G ℤ →+ ℤ, φ z ≠ 0 ∧ ∀ (L : ℕ) y,
      (∀ A, derivationInProof A ∈ 𝔥 → ∃ B, derivationInProof B ∈ lieInProof_140 ∧ CoreCondition L (eNNRealIdentity y A) B) → (L : ℤ) ∣ φ y := by
  obtain ⟨T, hT⟩ := ((expLeNorm G).1 lieInProof_140.toSubmodule).2
  have h' := _root_.mt (hT _).2 h
  push Not at h'
  obtain ⟨C, c1, c2⟩ := h'
  obtain ⟨d, A', d0, e⟩ := integrableGtMeasure A
  obtain ⟨d', C', d1, e'⟩ := integrableGtMeasure C
  refine ⟨AddMonoidHom.mk' (fun y => (C' * eNNRealIdentity y A').trace) fun _ _ => by rw [addIdentity_51, mul_add, trace_add],
    fun k => c2 ?_, fun L y k => ?_⟩
  · have k2Impl : eNNRealIdentity (z.map (Int.cast : ℤ → ℚ)) (d • A) = d • eNNRealIdentity (z.map (Int.cast : ℤ → ℚ)) A :=
      congrArg GaloisOrbitLemmas.G.detNeAlgebraMap (Matrix.mulVec_smul _ d (comapIffValuation_3 A))
    have := traceIdentity_42 (C' * eNNRealIdentity z A')
    rw [show (C' * eNNRealIdentity z A').trace = 0 from k, GaloisOrbitLemmas.G.mulIdentity_12, e',
      show derivationInProof (eNNRealIdentity z A') = eNNRealIdentity (z.map (Int.cast : ℤ → ℚ)) (derivationInProof A') from kroneckerMapApplyOneApplyEq (Int.castRingHom ℚ) z A', e, k2Impl] at this
    simpa [d0, d1] using this
  · obtain ⟨B, b1Impl, b2Impl⟩ := k A' (e ▸ 𝔥.smul_mem d hA)
    have := traceIdentity_42 (C' * B)
    rw [GaloisOrbitLemmas.G.mulIdentity_12, e', smul_mul_assoc, trace_smul, (hT _).1 b1Impl C c1, smul_zero] at this
    have z0 : (C' * B).trace = 0 := by exact_mod_cast this.symm
    change _ ∣ (C' * eNNRealIdentity y A').trace
    rw [← sub_zero (trace _), ← z0, ← trace_sub, ← mul_sub]
    exact Finset.dvd_sum fun i _ => matrixMulApply_2 C' b2Impl i i
theorem derivationInProof_53 {u : submoduleAddSubmonoid G} {𝔥 lieInProof_140 : Lie G} (h : ∀ A ∈ 𝔥, castMatrixMatrix ℚ u A ∈ lieInProof_140) (e : Module.finrank ℚ 𝔥 = Module.finrank ℚ lieInProof_140) :
    SiegelModularVarieties.numberFieldHeight (derivationInProof u.1) 𝔥 lieInProof_140 := by
  let f : matrixSymplecticGroup G ℚ →ₗ[ℚ] matrixSymplecticGroup G ℚ := ⟨⟨castMatrixMatrix ℚ u, addIdentity_267 u⟩, subIdentityMulIdentityEq u⟩
  have hf : Function.Injective f := Function.LeftInverse.injective (xIdentity_18 u)
  have : 𝔥.toSubmodule.map f = lieInProof_140.toSubmodule := Submodule.eq_of_le_of_finrank_eq
    (by rintro _ ⟨A, hA, rfl⟩; exact h A hA) ((Submodule.equivMapOfInjective f hf _).finrank_eq.symm.trans e)
  refine factorialMat fun A => ⟨h A, fun k => ?_⟩
  obtain ⟨B, hB, k⟩ : f A ∈ 𝔥.toSubmodule.map f := this ▸ k
  exact hf k ▸ hB
theorem mulRightMulLeft {l : ℕ} {x : matrixSymplecticGroup G ℤ} (h : Dv l x) : Dv l (kroneckerMapCast x) := fun p q =>
  ((h p.1 q.1).mul_right _).sub ((h q.2 p.2).mul_left _)
theorem linearCombinationNorm {l : ℕ} {γ δ : submoduleAddSubmonoid G} (h : CoreCondition l γ.1 δ.1) : Dv l (kroneckerMapCast_2 γ - kroneckerMapCast_2 δ) := fun p q => by
  have k : Dv l ((γ⁻¹).1 - (δ⁻¹).1) := by
    convert negRightCoreCondition (matrixMulApply (matrixMulApply_2 (γ⁻¹).1 h) (δ⁻¹).1) using 1
    linear_combination (norm := noncomm_ring) mulEqOne_33 γ * (δ⁻¹).1 - (γ⁻¹).1 * mulEqOne_28 δ
  convert ((h p.1 q.1).mul_right ((γ⁻¹).1 q.2 p.2)).add ((k q.2 p.2).mul_left (δ.1 p.1 q.1)) using 1
  simp only [kroneckerMapCast_2, Matrix.sub_apply, kroneckerMap_apply, transpose_apply]
  ring
theorem castMatrixLinearCombination {B : ℝ} {γ : submoduleAddSubmonoid G} (h : Bd B γ.1) : Bd B (γ⁻¹).1 := by
  have : castMatrix ℝ γ⁻¹ = -(J (Fin G) ℝ * (castMatrix ℝ γ)ᵀ * J (Fin G) ℝ) := by
    linear_combination (norm := noncomm_ring) J_squared (Fin G) ℝ * castMatrix ℝ γ⁻¹ + J (Fin G) ℝ * castMatrixEqMatrix (R := ℝ) γ * castMatrix ℝ γ⁻¹
      - J (Fin G) ℝ * (castMatrix ℝ γ)ᵀ * J (Fin G) ℝ * castMatrixEqOne_4 (R := ℝ) γ
  exact iffCast.1 (show Bd B (castMatrix ℝ γ⁻¹) from this ▸ matrixNormOneClass (matrixMulApply_6 (matrixMulApply_7 (normOneClassMatrix (iffCast.2 h)))))
theorem coreCondition_12 {γ : submoduleAddSubmonoid G} (α : submoduleAddSubmonoid G) (h : CoreCondition 4 γ.1 1) : CoreCondition 4 (α * γ * α⁻¹).1 1 := by
  have := matrixMulApply (matrixMulApply_2 α.1 h) (α⁻¹).1
  rwa [mul_sub, sub_mul, mul_one, mulEqOne_28] at this
def FormsNcardCondition {Γ : Type} [Group Γ] (K c mulIdentity : ℕ) (y : Γ → DerivationConstLinOrdCases G ℤ) : Prop := ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity →
  ∀ φ : DerivationConstLinOrdCases G ℤ →+ ℤ, (∃ γ, φ (y γ) ≠ 0) → ∃ j : ℕ, ArithmeticSubmoduleMatrixCondition K c fun γ => ∃ γ', ∃ s : ℤ, Dv l (y γ - s • y γ') ∧
    (l : ℤ) ^ (j + 1) ∣ φ (y γ')
theorem mvPolynomialLeFinrank (aevalEqSpan : GaloisOrbitLemmas.SubmonoidCondition) (gp : SubmonoidClosureCondition_2) (G : ℕ) : ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (σ σ' : Γ →* submoduleAddSubmonoid G) (α α' : submoduleAddSubmonoid G) (A : Set Γ)
    (y : DerivationConstLinOrdCases G ℤ) (K : ℕ) (B : ℝ), Submonoid.closure A = ⊤ → (∀ γ, CoreCondition 4 (σ γ).1 1) → (∀ γ, CoreCondition 4 (σ' γ).1 1) → 2 ≤ B →
    Bd B (kroneckerMapCast_2 α * y * kroneckerMapCast_2 α'⁻¹) → GaloisOrbitLemmas.submoduleInProof_7 (mulAutConj α σ) A B → GaloisOrbitLemmas.submoduleInProof_7 (mulAutConj α' σ') A B → ∃ mulIdentity : ℕ, 0 < mulIdentity ∧
      (mulIdentity : ℝ) ≤ B ^ (K + 2) ^ c ∧ FormsNcardCondition K c mulIdentity fun γ => kroneckerMapCast_2 (σ γ) * y * kroneckerMapCast_2 (σ' γ)⁻¹ := by
  obtain ⟨c₃, aevalEqSpan⟩ := aevalEqSpan G
  obtain ⟨c₄, gp⟩ := gp ((idealMvPowerSeries_2 G × idealMvPowerSeries_2 G) × (idealMvPowerSeries_2 G × idealMvPowerSeries_2 G))
  refine ⟨c₃ + 1 + c₄, fun Γ _ σ σ' α α' A y K B gen f f' hB hy s s' => ?_⟩
  obtain ⟨b, -⟩ := aevalEqSpan Γ _ _ A _ _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  let e : DerivationConstLinOrdCases G ℤ →+ ((idealMvPowerSeries_2 G × idealMvPowerSeries_2 G) × (idealMvPowerSeries_2 G × idealMvPowerSeries_2 G) → ℤ) := AddMonoidHom.mk' (fun y q => y q.1 q.2) fun _ _ => rfl
  let e' : ((idealMvPowerSeries_2 G × idealMvPowerSeries_2 G) × (idealMvPowerSeries_2 G × idealMvPowerSeries_2 G) → ℤ) →+ DerivationConstLinOrdCases G ℤ :=
    AddMonoidHom.mk' (fun y => of fun a b => y (a, b)) fun _ _ => rfl
  have z : ∀ γ, kroneckerMapCast_2 (mulAutConj α σ γ) * (kroneckerMapCast_2 α * y * kroneckerMapCast_2 α'⁻¹) * kroneckerMapCast_2 (mulAutConj α' σ' γ)⁻¹ =
      kroneckerMapCast_2 α * (kroneckerMapCast_2 (σ γ) * y * kroneckerMapCast_2 (σ' γ)⁻¹) * kroneckerMapCast_2 α'⁻¹ := fun γ => by
    rw [mulIdentity_186, mulIdentity_186, _root_.conj_inv, mulIdentity_89, mulIdentity_89, mulIdentity_89, mulIdentity_89]
    linear_combination (norm := noncomm_ring) kroneckerMapCast_2 α * kroneckerMapCast_2 (σ γ) * mulEqOne_30 α * y * kroneckerMapCast_2 α'⁻¹ * kroneckerMapCast_2 α' * kroneckerMapCast_2 (σ' γ)⁻¹ * kroneckerMapCast_2 α'⁻¹
      + kroneckerMapCast_2 α * kroneckerMapCast_2 (σ γ) * y * mulEqOne_30 α' * kroneckerMapCast_2 (σ' γ)⁻¹ * kroneckerMapCast_2 α'⁻¹
  obtain ⟨mulIdentity, n1, n2Impl, toNNRealSubmodule⟩ := gp Γ (fun γ => e (kroneckerMapCast_2 (mulAutConj α σ γ) * (kroneckerMapCast_2 α * y * kroneckerMapCast_2 α'⁻¹) * kroneckerMapCast_2 (mulAutConj α' σ' γ)⁻¹)) A K
    (B ^ (c₃ + 1)) gen (fun γ => by
      obtain ⟨M, h⟩ := matrixInProof_174 (mulAutConj α σ) (mulAutConj α' σ') (fun γ => coreCondition_12 α (f γ)) (fun γ => coreCondition_12 α' (f' γ))
        (kroneckerMapCast_2 α * y * kroneckerMapCast_2 α'⁻¹) γ
      exact ⟨e.comp (M.comp e'), fun δ => congrArg e (h δ)⟩) (hB.trans (bLePow_2 hB _)) fun k γ hw i =>
      ((b k γ hw).1 i.1 i.2).trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  have i2Impl : ∀ x, kroneckerMapCast_2 α⁻¹ * (kroneckerMapCast_2 α * x * kroneckerMapCast_2 α'⁻¹) * kroneckerMapCast_2 α' = x := fun x => by
    linear_combination (norm := noncomm_ring) mulEqOne_30 α * x * kroneckerMapCast_2 α'⁻¹ * kroneckerMapCast_2 α' + x * mulEqOne_30 α'
  refine ⟨mulIdentity, n1, n2Impl.trans ?_, fun l hl hd φ ⟨γ, h⟩ => ?_⟩
  · rw [← pow_mul, pow_add (K + 2)]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  · simp only [z] at toNNRealSubmodule
    have := toNNRealSubmodule l hl hd (φ.comp (((AddMonoidHom.mulRight (kroneckerMapCast_2 α')).comp (AddMonoidHom.mulLeft (kroneckerMapCast_2 α⁻¹))).comp e'))
    obtain ⟨j, k⟩ := this.resolve_left fun k => h ((congrArg φ (i2Impl _)).symm.trans (k γ))
    refine ⟨j, ncardLeNcardToFiniteMap (fun γ ⟨γ', s, k1Impl, k2Impl⟩ => ⟨γ', s, fun i => ?_, k2Impl.trans (congrArg φ (i2Impl _)).symm.dvd⟩) (by omega) k⟩
    have := matrixMulApply (matrixMulApply_2 (kroneckerMapCast_2 α) k1Impl) (kroneckerMapCast_2 α'⁻¹) i.1 i.2
    rwa [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at this
theorem powPos_6 {Γ : Type} [Group Γ] {n K c : ℕ} {W : ℝ} (hW : 1 ≤ W) (P : Fin n → Prop) (y : Fin n → Γ → DerivationConstLinOrdCases G ℤ)
    (h : ∀ i, P i → ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ W ∧ FormsNcardCondition K c mulIdentity (y i)) : ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ W ^ n ∧
      ∀ (H : ℕ → DerivationConstLinOrdCases G ℤ → Prop), (∀ i, P i → ∃ φ : DerivationConstLinOrdCases G ℤ →+ ℤ, (∃ γ, φ (y i γ) ≠ 0) ∧ ∀ L z, H L z → (L : ℤ) ∣ φ z) →
        ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i, P i →
          ArithmeticSubmoduleMatrixCondition K c fun γ => ∃ γ', ∃ s : ℤ, Dv l (y i γ - s • y i γ') ∧ H (l ^ n₀) (y i γ') := by
  have h' : ∀ i, ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ W ∧ (P i → FormsNcardCondition K c mulIdentity (y i)) := fun i => by
    by_cases k : P i
    · exact (h i k).imp fun _ a => ⟨a.1, a.2.1, fun _ => a.2.2⟩
    · exact ⟨1, one_pos, by simpa using hW, fun a => (k a).elim⟩
  choose mulIdentity a b d using h'
  refine ⟨∏ i, mulIdentity i, Finset.prod_pos fun i _ => a i, ?_, fun H k l hl hd => ?_⟩
  · rw [Nat.cast_prod]
    calc _ ≤ ∏ _i : Fin n, W := by gcongr with i; exact b i
      _ = _ := by simp
  · choose! φ k1Impl k2Impl using k
    choose! j hj using fun i p => d i p l hl (fun x => hd (x.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))) _ (k1Impl i p)
    refine ⟨Finset.univ.sup j + 1, by omega, fun i p => ncardLeNcardToFiniteMap (fun γ ⟨γ', s, x, z⟩ => ⟨γ', s, x, ?_⟩) le_rfl (hj i p)⟩
    have := k2Impl i p _ _ z
    rw [Nat.cast_pow] at this
    exact (pow_dvd_pow _ (Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ i)))).trans this
end
theorem expIdentity {E : ℝ} (h : 2 ≤ E) : E * E ≤ E ^ 3 ∧ 2 * (E + 1) ≤ E ^ 3 := by
  have h1 : 2 * E ≤ E * E := by nlinarith
  have h2 : 2 * (E * E) ≤ E ^ 3 := by nlinarith
  exact ⟨by linarith, by linarith⟩
theorem baseVarInProof_8 {M : ℕ} {γ : submoduleAddSubmonoid (g + r)} (h : γ ∈ subgroupInProof_5 g r M) : baseVarInProof γ := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx.1
  | one => exact baseVarInProof_6
  | mul x y _ _ a b => exact baseVarInProof_5 a b
  | inv x _ a => exact baseVarInProof_3 a

theorem powBoundInProof_878 (F : frameInProof) (expLeNorm : SubmoduleFinrankCondition) : SubmonoidConditionLieCondition := fun _ aevalEqSpan _ _ gp e1 e2 evalEqSuccAbove g r M c₀ d _ => by
  obtain ⟨c₁, evalEqSuccAbove⟩ := evalEqSuccAbove g r c₀ d
  obtain ⟨c₂, mvPolynomialLeFinrank⟩ := mvPolynomialLeFinrank aevalEqSpan gp (g + r)
  obtain ⟨c₃, e2⟩ := e2 g r
  obtain ⟨c₄, pb⟩ := powBoundInProof_26 3 (c₁ + c₂ + 1)
  refine ⟨c₁ + c₂ + (c₁ + 2) * c₃ + c₄, fun X hX => ?_⟩
  obtain ⟨B, e1⟩ := e1 g r M (2 ^ X ^ c₁)
  refine ⟨B, fun e _ h S Γ ρ hd comapIffValuation => ?_⟩
  obtain ⟨s, y, n, β, mapsToIdentity, T, π, A, α, existsIsUnitFactorial_2, D, gen, b1Impl, b2Impl, a, ha, s1, s2, ad⟩ := evalEqSuccAbove X e h S Γ ρ hX hd comapIffValuation
  refine ⟨s, y, n, β, mapsToIdentity, T, existsIsUnitFactorial_2, fun K κ t => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hE : (2 : ℝ) ≤ 2 ^ X ^ c₁ := le_self_pow₀ (by norm_num) (by positivity)
  have hMap_3 : (2 : ℝ) ^ X ^ c₁ ≤ (2 ^ X ^ c₁) ^ 3 := bLePow_2 hE 2
  have f4 : ∀ j γ, CoreCondition 4 (ρ j γ).1 1 := fun j γ p q => by
    have := (comapIffValuation.grp γ).2.1 (condInr j p) (condInr j q)
    rw [(comapIffValuation.grp γ).1, ← addEqOne_5] at this
    change _ ∣ (constantCoeffEqAdd j j (mvPolynomialIdentity_20 fun j => (ρ j γ).1) - constantCoeffEqAdd j j (mvPolynomialIdentity_20 fun _ => 1) : matrixSymplecticGroup (g + r) ℤ) p q at this
    rwa [mulIdentitySubmatrixApplyEq, mulIdentitySubmatrixApplyEq, if_pos rfl, if_pos rfl] at this
  have sh : ∀ j, GaloisOrbitLemmas.submoduleInProof_7 (mulAutConj (α j) (ρ j)) A ((2 ^ X ^ c₁) ^ 3) := fun j γ k =>
    ⟨xLePow ((b1Impl j).2 γ (.inl k)).1 hMap_3, xLePow (castMatrixLinearCombination ((b1Impl j).2 γ (.inl k)).1) hMap_3⟩
  have hW : (1 : ℝ) ≤ ((2 ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have logHeightBound : ((((2 : ℝ) ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂) ^ n ≤ Real.exp ((X + K) ^ (c₁ + c₂ + (c₁ + 2) * c₃ + c₄)) := by
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have := existsIsUnitFactorial_2.card
    simp only [← pow_mul]
    refine (pow_le_pow_left₀ (by norm_num) (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans ?_
    rw [← Real.exp_nat_mul, mul_one]
    refine Real.exp_le_exp.2 (le_trans ?_ ((pb _ (by linarith)).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c₄ _))))
    push_cast
    calc _ ≤ ((X : ℝ) + K) ^ c₁ * 3 * (X + K) ^ c₂ * (X + K) := by
          have h1 : (X : ℝ) ≤ X + K := by linarith
          have h2 : (K : ℝ) + 2 ≤ X + K := by linarith
          have h3 : (n : ℝ) ≤ X + K := by linarith
          gcongr
      _ = _ := by ring
  have hα := fun j => (b1Impl j).1
  rcases t with t | t
  · obtain ⟨mulIdentity, n1, n2Impl, toNNRealSubmodule⟩ := powPos_6 hW (fun i => endInProof ρ (fun u => (β i u).1) (κ i) (T i) (.inl t : ExpCondition_3 g r M)) _
      fun i ⟨st, b, l1, l2Impl⟩ => mvPolynomialLeFinrank Γ (ρ true) (ρ false) (α true) (α false) A (kroneckerMapCast_2 (κ i)) K _ gen (f4 _) (f4 _)
        (hE.trans hMap_3) (by
          have := b2Impl i _ b (baseVarInProof_8 st.1) l1 l2Impl
          rw [← mulIdentity_89, ← mulIdentity_89]
          exact xLePow (normMulLeMulLeMul this (normOneClassMatrix (castMatrixLinearCombination this))) (expIdentity hE).1) (sh _) (sh _)
    refine ⟨mulIdentity, n1, n2Impl.trans logHeightBound, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    refine (toNNRealSubmodule (fun L z => ∀ A, derivationInProof A ∈ closedBallMembership 𝔲 (tj false p.2.1) → ∃ B, derivationInProof B ∈ closedBallMembership 𝔲 (tj true p.2.1) ∧ CoreCondition L (eNNRealIdentity z A) B)
      (fun i ⟨st, b, l1, l2Impl⟩ => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i colIdentity => ncardLeNcardToFiniteMap
        (fun γ ⟨γ', ⟨s, _, s1, s2⟩, hh⟩ => ⟨γ', 1, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i colIdentity)⟩
    · by_contra ne
      have cjImpl : ∀ γ, SiegelModularVarieties.numberFieldHeight (derivationInProof (ρ true γ * κ i * (ρ false γ)⁻¹).1) (closedBallMembership 𝔲 (tj false p.2.1)) (closedBallMembership 𝔲 (tj true p.2.1)) :=
        fun γ => derivationInProof_53 (fun A hA => by_contra fun k => ne ((existsDerivationCoreCondition expLeNorm hA (by rwa [castInProof_16])).imp fun φ k =>
          ⟨⟨γ, by rw [← mulIdentity_89, ← mulIdentity_89]; exact k.1⟩, k.2⟩)) rk
      obtain ⟨π', D'⟩ := F.idealEqK D hα
      obtain ⟨δ, d1, -, -, mulLePow⟩ := F.symDistinct hα
      have hκ := baseVarInProof_8 st.1
      have m := D.mem _ ⟨p, hp, rfl⟩
      have c := F.derivationArithmeticAction (𝔲 := ⊥) (F.fromRowsEq (D.mem a ha)).1 d1
      rw [mulLePow a (D.mem a ha)] at c
      have cl : (fun j => cond j (arithmeticActionImpl (κ i).1 b) b) ∈ closure (adjoinMembership_2 S) :=
        mem_closure_of_tendsto (f := fun x : ℝ => fun j => tj j (β i (x * I)).1) (b := atTop)
          (tendsto_pi_nhds.2 (by rintro (_ | _); exacts [l1.2, l2Impl.2]))
          ((eventually_gt_atTop 0).mono fun x hx => ⟨_, (existsIsUnitFactorial_2.colIdentity i).2 _ (by simpa [SequenceOfBlowupsCondition.HsInProof] using hx), rfl⟩)
      have := e1 Γ _ π' _ 𝔲 (arithmeticActionImpl (α false).1 b) (α true * κ i * (α false)⁻¹) (X ^ c₁) t D' u
        (baseVarInProof_5 (baseVarInProof_5 (hα _) hκ) (baseVarInProof_3 (hα _))) (by exact_mod_cast b2Impl i _ b hκ l1 l2Impl) (F.arithmeticActionIdentity_24 l1.1 (hα _)).1
        (by
          convert F.closureMembership_3 hα D.mem (by rintro (_ | _); exacts [l1.1, l2Impl.1]) cl using 1
          funext j; cases j
          · rfl
          · change arithmeticActionImpl _ (arithmeticActionImpl _ _) = arithmeticActionImpl _ (arithmeticActionImpl _ _)
            rw [← F.arithmeticActionIdentity_54 l1.1 (baseVarInProof_5 (baseVarInProof_5 (hα _) hκ) (baseVarInProof_3 (hα _))) (hα _), inv_mul_cancel_right,
              F.arithmeticActionIdentity_54 l1.1 (hα _) hκ]) _ ⟨a, ha, rfl⟩ ((F.algebraicIndependentEqZero d1 c).1 _ s1) s2
        (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (OptimalSubvarieties.IntegralIdentityLogCondition _) (mulLePow P (D.mem P hP))).mp (((F.algebraicIndependentEqZero d1 c).2 _).2 (ad P hP))) _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        (fun γ => by
          refine ofRealIdentity_8 (mulIdentity_51 (mulIdentity_51 (F.derivationArithmeticAction (m true) (hα true)) (cjImpl γ)) (starEqAeval (F.derivationArithmeticAction (m false) (hα false)))) ?_
          simp only [mulIdentity_186]; group) α hα
        (by rw [show (α true)⁻¹ * (α true * κ i * (α false)⁻¹) * α false = κ i by group]; exact st.1)
      simp only [valuationStrictBound, F.arithmeticActionEqX (m _) (hα _)] at this
      obtain ⟨⟨𝔮, N, q1Impl, q2Impl⟩, q3Impl⟩ := this
      exact no ⟨⟨𝔮, N, q1Impl.trans (by rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by linarith) (by omega)), q2Impl⟩, q3Impl⟩
    · rw [s1 rfl, one_smul] at s2
      simp only [one_smul, ← mulIdentity_89]
      exact linearCombinationNorm s2
    · have := matrixMulApply k.2 ((ρ true γ' * κ i * (ρ false γ')⁻¹)⁻¹).1
      simp only [avImpl] at this
      rw [sub_mul, mul_assoc B, mulEqOne_28, mul_one] at this
      simp only [← mulIdentity_89, mulIdentity_252]
      exact this
  · obtain ⟨mulIdentity, n1, n2Impl, toNNRealSubmodule⟩ := powPos_6 hW (fun i => endInProof ρ (fun u => (β i u).1) (κ i) (T i) (.inr t : ExpCondition_3 g r M)) _
      fun i _ => mvPolynomialLeFinrank Γ (ρ true) (ρ true) (α true) (α true) A (kroneckerMapCast ((ρ true (T i)).1 - 1)) K _ gen (f4 _) (f4 _)
        (hE.trans hMap_3) (by
          rw [mulIdentity_179, mul_sub, sub_mul, mul_one, mulEqOne_28]
          exact xLePow (matrixPowBound (normSubLeAddLeAdd ((b1Impl true).2 _ (.inr ⟨i, rfl⟩)).1 matrixInProof_122)) (expIdentity hE).2) (sh _) (sh _)
    refine ⟨mulIdentity, n1, n2Impl.trans logHeightBound, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    simp only [mulIdentity_198] at toNNRealSubmodule
    refine (toNNRealSubmodule (fun L z => ∀ A, derivationInProof A ∈ closedBallMembership (subInProof_28 r) (tj true p.2.1) → ∃ B, derivationInProof B ∈ closedBallMembership (subInProof_28 r) (tj true p.2.1) ∧
      CoreCondition L (eNNRealIdentity z A) B) (fun i colIdentity => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i colIdentity => ncardLeNcardToFiniteMap
        (fun γ ⟨γ', ⟨s, _, _, s2⟩, hh⟩ => ⟨γ', s, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i colIdentity)⟩
    · by_contra ne
      obtain ⟨γ, N, q1Impl, q2Impl, q3Impl⟩ := e2 Γ ρ π _ (T i) _ D (existsIsUnitFactorial_2.aevalIdentity i true).1 (existsIsUnitFactorial_2.aevalIdentity i true).2 colIdentity a ha s1 ad _ ⟨p, hp, rfl⟩
        fun γ => normalizerIffMul_2.2 fun A hA => by_contra fun k => ne ((existsDerivationCoreCondition expLeNorm (z := kroneckerMapCast ((ρ true (γ * T i * γ⁻¹)).1 - 1)) hA (by
          rwa [show Matrix.map _ (Int.cast : ℤ → ℚ) = _ from kroneckerMapApplyOneApplyEq_2 (Int.castRingHom ℚ) _, mulIdentity_125])).imp
            fun φ k => ⟨⟨γ, k.1⟩, k.2⟩)
      refine no ⟨γ, N, q1Impl, q2Impl.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith)
        (show (c₁ + 2) * c₃ ≤ _ by omega))), q3Impl⟩
      have h5 : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
      have h6Impl : (4 : ℝ) ≤ X ^ 2 := by nlinarith
      rw [pow_mul, pow_add, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    · rw [← matrixMapSmulEq_2, ← subIdentity_36]; exact mulRightMulLeft s2
    · rw [mulIdentity_125]; exact k.2

end OptimalSubvarieties.ThetaGaloisOrbits.G
