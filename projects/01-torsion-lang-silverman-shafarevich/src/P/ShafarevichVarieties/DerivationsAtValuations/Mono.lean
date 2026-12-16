import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.DerivationsAtValuations.HFNatCastMem

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties
open MvPolynomial NumberField Module
open SmoothHypersurfaces (DerivationMvPolynomialCondition CardNatAbsCondition)
open SmoothHypersurfaces.MatrixNatCastNatAbsTheory (HFCondition comapEqOne_2 valuationIdentity_30)

namespace NsmulGeneralLinearGroupTheory
variable {L : Type} [Field L] {H H' : ℝ} {x : L}

theorem mono (h : DerivationMvPolynomialCondition H x) (l : H ≤ H') : DerivationMvPolynomialCondition H' x := ⟨h.1, fun ι => (h.2 ι).trans l⟩
theorem conj (h : DerivationMvPolynomialCondition H x) (f : L →+* L) : DerivationMvPolynomialCondition H (f x) := ⟨h.1.map f.toIntAlgHom, fun ι => h.2 (ι.comp f)⟩
theorem size (h : DerivationMvPolynomialCondition H x) (l : 1 ≤ H) : CardNatAbsCondition H x := ⟨⟨1, one_pos, by simpa using l, by simpa using h.1⟩, h.2⟩

theorem den {ι : Type} [Fintype ι] {y : ι → L} {n : ℕ} (c : Fintype.card ι ≤ n) (h0 : 0 ≤ H) (h : ∀ i, CardNatAbsCondition H (y i)) :
    ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ ((1 : ℕ) + H) ^ n ∧ ∀ i, IsIntegral ℤ ((b : L) * y i) := by
  choose b b0Impl b1Impl b2Impl using fun i => (h i).1
  refine ⟨∏ i, b i, Finset.prod_pos fun i _ => b0Impl i, ?_, fun i => ?_⟩
  · rw [Nat.cast_prod, Nat.cast_one]
    calc ∏ i, (b i : ℝ) ≤ ∏ _i : ι, (1 + H) := Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => by linarith [b1Impl i]
      _ = (1 + H) ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) c
  · obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
    have q := (b2Impl i).nsmul e
    rwa [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, mul_comm e, ← he] at q

theorem aevalIdentity_201 (submoduleInProof_8 : AevalCondition_4) {s N : ℕ} (h : GL (Fin N) L) (w : Matrix (Fin N) (Fin N) L) (F : LieSubmoduleSubmoduleCondition_2 s N L) :
    aevalInProof ((h⁻¹).val * w) (aevalInProof h.val F) = aevalInProof w F := by
  rw [(submoduleInProof_8 s N L F).2.1, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

theorem sMemEval (submoduleInProof_8 : AevalCondition_4) (sh : SmoothHypersurfaces.NumberFieldExpCondition) (de : SmoothHypersurfaces.PrimeCharPCondition) (existsCastSubmatrix : CharZeroAevalCondition) (fl : ValuationSubringSubgroupCondition) (sf : ValuationSubringPerfectField) (cardIdentityEqZero : NumberFieldFinrankCondition_108)
    (ta : lamInProof) (sl : AddSubmonoidCoeffCondition) {a : ℕ} (ha : 0 < a) (b s N n d r : ℕ) : ∃ c₂ c₃ c₄ diagonalInProof_6 : ℕ, ∀ (K L : Type) [Field K] [NumberField K]
      [Field L] [NumberField L] [Algebra K L] [IsGalois ℚ L] (M : ℕ) (H : ℝ) (F : LieSubmoduleSubmoduleCondition_2 s N K) (h : GL (Fin N) L), finrank ℚ L ≤ r →
      0 < M → 1 ≤ H → ArithmeticActionMvPolynomial n d a b F → (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → SubgroupConditionComapCondition n d a b O F) →
      (∀ α, DerivationMvPolynomialCondition H ((aevalInProof h.val (map (algebraMap K L) F)).coeff α)) → ∃ g : GL (Fin N) K, ∀ α, DerivationMvPolynomialCondition (c₂ * (H + diagonalInProof_6 *
        ((1 : ℕ) + c₃ * H ^ c₃) ^ (r * (N * N)) * (c₄ * H ^ c₄) * ((M : ℝ) * |(discr K : ℝ)|) * (c₃ * H ^ c₃)) ^ c₂)
          ((aevalInProof g.val F).coeff α) := by
  obtain ⟨c₂, h2⟩ := sl.2 s N d
  obtain ⟨c₃, h3⟩ := cardIdentityEqZero s N d r
  obtain ⟨c₄, h4⟩ := ta s N n d a b r
  obtain ⟨diagonalInProof_6, h5⟩ := de N r
  refine ⟨c₂, c₃, c₄, diagonalInProof_6, ?_⟩
  intro K L _ _ _ _ _ _ M H F h hr hM hH hF hG hT
  have hH0 : (0 : ℝ) ≤ H := by linarith
  have hF' : ArithmeticActionMvPolynomial n d a b (map (algebraMap K L) F) := ((existsCastSubmatrix s N n d a b K F).2 L _).2 hF
  have hF0 : ArithmeticActionMvPolynomial n d a b (aevalInProof h.val (map (algebraMap K L) F)) := (((existsCastSubmatrix s N n d a b L _).1 hF').1 h).1
  have z : ∀ p : (L ≃ₐ[K] L) × Fin N × Fin N, CardNatAbsCondition (c₃ * H ^ c₃) (((h⁻¹).val * h.val.map p.1) p.2.1 p.2.2) := by
    rintro ⟨σ, i, j⟩
    let f : L →+* L := (σ : L →+* L)
    have e0 : map f (map (algebraMap K L) F) = map (algebraMap K L) F := by
      rw [map_map]
      congr 2
      ext x
      exact σ.commutes x
    let u : GL (Fin N) L := h⁻¹ * Matrix.GeneralLinearGroup.map f h
    have euImpl : u.val = (h⁻¹).val * h.val.map f := rfl
    have e1 : aevalInProof u.val (aevalInProof h.val (map (algebraMap K L) F)) = map f (aevalInProof h.val (map (algebraMap K L) F)) := by
      rw [euImpl, aevalIdentity_201 submoduleInProof_8, ((submoduleInProof_8 s N L _).2.2.2.2.2.1 L f).1, e0]
    exact h3 L _ u H hr hH hF0.valueEqZero_17 hF0.trans (fun α => ⟨size (hT α) hH, by
      rw [e1, coeff_map]
      exact size (conj (hT α) f) hH⟩) i j
  have : Module.Finite K L := Module.Finite.right ℚ K L
  obtain ⟨t, t0, t1, t2⟩ := den (n := r * (N * N)) (by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    refine Nat.mul_le_mul_right _ (AlgEquiv.card_le.trans (le_trans ?_ hr))
    rw [← finrank_mul_finrank ℚ K L]
    exact Nat.le_mul_of_pos_left _ finrank_pos) (by positivity) z
  obtain ⟨D, hD, realInProof_52, hW⟩ := h4 L _ H hr hH hF0 hT
  obtain ⟨γ, hγ⟩ := h5 K L h t (M * D) (c₃ * H ^ c₃) hr t0 (Nat.mul_pos hM hD) (fun σ i j => ⟨t2 (σ, i, j), (z (σ, i, j)).2⟩) (by
    intro O hO
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := valuationIdentity_30 O _ _ (natCast_mem O M) (natCast_mem O D) hO
    have := sl.1 L O
    exact (sf s N n d a b L O _ 1 h ha hF.pos hF'.valueEqZero_17 (((fl s N n d a b K _ F hF.valueEqZero_17).2.2
      (hG _ (comapEqOne_2 O _ _ (by rw [map_natCast]; exact v1)))).2.2 L O rfl)
      (by rw [Units.val_one, C_1, one_mul]; exact hW O v2)).2 rfl)
  refine ⟨γ, fun α => ((sh K _).2.2 L _).2.1 ?_⟩
  rw [← coeff_map, ((submoduleInProof_8 s N K F).2.2.2.2.2.1 L (algebraMap K L)).1, ← aevalIdentity_201 submoduleInProof_8 h]
  refine (h2 L _ _ hF0.valueEqZero_17 (hH.trans (le_add_of_nonneg_right (by positivity)))).1 _
    (fun α => mono (hT α) (le_add_of_nonneg_right (by positivity))) (fun i j => mono (hγ i j) ?_) α
  have h7 := mul_le_mul t1 realInProof_52 (Nat.cast_nonneg D) (by positivity)
  have h8Impl := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ diagonalInProof_6 * ((M : ℝ) * |(discr K : ℝ)|) * (c₃ * H ^ c₃) by positivity)
  rw [Nat.cast_mul]
  generalize (((1 : ℕ) : ℝ) + c₃ * H ^ c₃) ^ (r * (N * N)) = A at h8Impl ⊢
  linarith

end NsmulGeneralLinearGroupTheory

theorem submoduleHFConditionMap : InrGtFlowData → SmoothHypersurfaces.CharZeroValuationSubringCondition → SmoothHypersurfaces.NumberFieldExpCondition → SmoothHypersurfaces.PrimeCharPCondition → SmoothHypersurfaces.NumberFieldFinrankCondition_60 → CharZeroAevalCondition → ValuationSubringSubgroupCondition → ValuationSubringPerfectField → CharZeroValuationSubringCondition_16 →
    NumberFieldFinrankCondition_108 → lamInProof → AddSubmonoidCoeffCondition → ∀ a b, 0 < a → NumberFieldFinrankCondition_208 a b → NumberFieldFinrankCondition_6 a b := by
  intro k _ sh de submoduleInProof_71 existsCastSubmatrix fl sf fg cardIdentityEqZero ta sl a b ha ge s N n d r
  have submoduleInProof_8 := k.aevalInProof
  obtain ⟨q, q0, hq⟩ := fg s N d
  obtain ⟨c₀, h0⟩ := ge s N n d r
  obtain ⟨c₁, h1⟩ := submoduleInProof_71 c₀
  obtain ⟨c₆, h6Impl⟩ := sl.2 s N d
  obtain ⟨c₂, c₃, c₄, diagonalInProof_6, h3⟩ := NsmulGeneralLinearGroupTheory.sMemEval submoduleInProof_8 sh de existsCastSubmatrix fl sf cardIdentityEqZero ta sl ha b s N n d c₁
  have powerSeriesCoeff_14 : HFCondition fun X => (c₆ : ℝ) * ((c₀ : ℝ) * ((q : ℝ) * X) ^ c₀) ^ c₆ :=
    (HFCondition.const c₆).mul (((HFCondition.const c₀).mul (((HFCondition.const q).mul HFCondition.idImpl).pow c₀)).pow c₆)
  have p3Impl := (HFCondition.const c₃).mul (powerSeriesCoeff_14.pow c₃)
  obtain ⟨c, hc⟩ := (HFCondition.const c₂).mul ((powerSeriesCoeff_14.add (((((HFCondition.const diagonalInProof_6).mul (((HFCondition.const 1).add p3Impl).pow (c₁ * (N * N)))).mul
    ((HFCondition.const c₄).mul (powerSeriesCoeff_14.pow c₄))).mul HFCondition.idImpl).mul p3Impl)).pow c₂)
  refine ⟨c, ?_⟩
  intro K _ _ hr M F hM hF hG
  obtain ⟨L, _, _, _, g, hL, hS⟩ := h0 K hr (q * M) F (Nat.mul_pos q0 hM) hF fun O hO => by
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := valuationIdentity_30 O _ _ (natCast_mem O q) (natCast_mem O M) hO
    exact hq n a b K O F ha v1 hF (hG O v2)
  rw [Nat.cast_mul, mul_assoc] at hS
  obtain ⟨L', _, _, _, schemeInProof_20, hL'⟩ := h1 L hL
  letI : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have eK : algebraMap K L' = (algebraMap L L').comp (algebraMap K L) := rfl
  have hX : (1 : ℝ) ≤ (M : ℝ) * |(discr K : ℝ)| := by
    have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
      have := Int.one_le_abs (discr_ne_zero K)
      exact_mod_cast this
    exact one_le_mul_of_one_le_of_one_le a1 a2
  have hc0 : (1 : ℝ) ≤ c₀ := by
    have := (finrank_pos (R := ℚ) (M := L)).trans_le hL
    exact_mod_cast this
  have hH : (1 : ℝ) ≤ c₀ * ((q : ℝ) * ((M : ℝ) * |(discr K : ℝ)|)) ^ c₀ :=
    one_le_mul_of_one_le_of_one_le hc0 (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast q0) hX))
  have hF' : SupportElimInrCondition d (map (algebraMap K L') F) := ((submoduleInProof_8 s N K F).2.2.2.2.2.1 L' _).2.2.2.2 d hF.valueEqZero_17
  let g' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (algebraMap L L') g
  have e1 : aevalInProof g'.val (map (algebraMap K L') F) = map (algebraMap L L') (aevalInProof g.val (map (algebraMap K L) F)) := by
    rw [((submoduleInProof_8 s N L _).2.2.2.2.2.1 L' _).1, map_map, eK]
    rfl
  obtain ⟨t, ht, hBB, hT⟩ := (h6Impl L' (aevalInProof g'.val (map (algebraMap K L') F)) _ (((submoduleInProof_8 s N L' _).2.2.2.1 d hF').1 _) hH).2 hF.pos (by
    intro α
    rw [e1, coeff_map]
    exact ((sh L _).2.2 L' _).1.2 (hS α))
  have hb' : (t : L') ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  let h : GL (Fin N) L' := ⟨(t : L') • g'.val, (t : L')⁻¹ • (g'⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩
  rw [← ((submoduleInProof_8 s N L' _).2.2.2.1 d hF').2.1] at hT
  obtain ⟨γ, hγ⟩ := h3 K L' M _ F h hL' hM (le_trans (by exact_mod_cast ht) hBB) hF hG hT
  exact ⟨γ, fun α => NsmulGeneralLinearGroupTheory.mono (hγ α) (hc _ hX).2⟩

end ProjectiveVarieties
