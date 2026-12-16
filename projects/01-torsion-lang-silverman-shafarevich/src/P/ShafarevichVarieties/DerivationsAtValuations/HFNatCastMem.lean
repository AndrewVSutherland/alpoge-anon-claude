import P.ShafarevichVarieties.SmallHeightTwists.Szpiro

set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module

namespace SmoothHypersurfaces

namespace MatrixNatCastNatAbsTheory

def HFCondition (f : ℝ → ℝ) : Prop := ∃ c : ℕ, ∀ M : ℝ, 1 ≤ M → 0 ≤ f M ∧ f M ≤ c * M ^ c

theorem HFCondition.const (a : ℕ) : HFCondition fun _ => (a : ℝ) :=
  ⟨a, fun _ hM => ⟨Nat.cast_nonneg a, le_mul_of_one_le_right (Nat.cast_nonneg a) (one_le_pow₀ hM)⟩⟩

theorem HFCondition.idImpl : HFCondition fun M => M := ⟨1, fun M hM => ⟨by linarith, by simp⟩⟩

theorem HFCondition.add {f g : ℝ → ℝ} (hf : HFCondition f) (hg : HFCondition g) : HFCondition fun M => f M + g M := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, fun M hM => ⟨add_nonneg (ha M hM).1 (hb M hM).1, ?_⟩⟩
  have h1 : M ^ a ≤ M ^ (a + b) := pow_le_pow_right₀ hM (by omega)
  have h2 : M ^ b ≤ M ^ (a + b) := pow_le_pow_right₀ hM (by omega)
  have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) a)
  have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) b)
  have h5 := (ha M hM).2
  have h6Impl := (hb M hM).2
  push_cast
  linarith

theorem HFCondition.mul {f g : ℝ → ℝ} (hf : HFCondition f) (hg : HFCondition g) : HFCondition fun M => f M * g M := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a * b + (a + b), fun M hM => ⟨mul_nonneg (ha M hM).1 (hb M hM).1, ?_⟩⟩
  have h0 : (0 : ℝ) ≤ M := by linarith
  have h1 : M ^ (a + b) ≤ M ^ (a * b + (a + b)) := pow_le_pow_right₀ hM (by omega)
  have h2 : ((a * b : ℕ) : ℝ) ≤ ((a * b + (a + b) : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
  calc f M * g M ≤ (a * M ^ a) * (b * M ^ b) :=
        mul_le_mul (ha M hM).2 (hb M hM).2 (hb M hM).1 (by positivity)
    _ = ((a * b : ℕ) : ℝ) * M ^ (a + b) := by push_cast; ring
    _ ≤ _ := mul_le_mul h2 h1 (by positivity) (by positivity)

theorem HFCondition.pow {f : ℝ → ℝ} (hf : HFCondition f) (k : ℕ) : HFCondition fun M => f M ^ k := by
  induction k with
  | zero => simpa using HFCondition.const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem valuationIff_15 {L : Type} [Field L] (O : ValuationSubring L) (x : L) :
    O.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      simp at h
    refine ⟨hx, (O.valuation_le_one_iff x).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]
  · rintro ⟨hx, h1, h2⟩
    rw [← O.valuation_le_one_iff] at h1 h2
    rw [map_inv₀] at h2
    have h3 : O.valuation x ≠ 0 := by simpa using hx
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h3)).1 h2)

theorem comapEqOne_2 {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L) (x : K)
    (h : O.valuation (f x) = 1) : (O.comap f).valuation x = 1 := by
  rw [valuationIff_15] at h ⊢
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, h1, ?_⟩
  · rintro rfl
    exact h0 (map_zero f)
  · rw [ValuationSubring.mem_comap, map_inv₀]
    exact h2

theorem valuationIdentity_30 {L : Type} [Field L] (O : ValuationSubring L) (x y : L) (hx : x ∈ O) (hy : y ∈ O)
    (h : O.valuation (x * y) = 1) : O.valuation x = 1 ∧ O.valuation y = 1 := by
  rw [valuationIff_15] at h
  obtain ⟨h0, -, h2⟩ := h
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h0
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
  rw [valuationIff_15, valuationIff_15]
  refine ⟨⟨hx0, hx, ?_⟩, hy0, hy, ?_⟩
  · have e : x⁻¹ = y * (x * y)⁻¹ := by field_simp
    rw [e]
    exact mul_mem hy h2
  · have e : y⁻¹ = x * (x * y)⁻¹ := by field_simp
    rw [e]
    exact mul_mem hx h2

theorem xMemO_3 {L : Type} [Field L] (O : ValuationSubring L) (a x : L) (h : O.valuation a = 1)
    (hx : a * x ∈ O) : x ∈ O := by
  rw [valuationIff_15] at h
  have e : x = a⁻¹ * (a * x) := by rw [← mul_assoc, inv_mul_cancel₀ h.1, one_mul]
  rw [e]
  exact mul_mem h.2.2 hx

theorem comapRingHomInProof (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) {n : ℕ} {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L)
    (F : MvPolynomial (Fin n) K) (h : MvPolynomialSubtypeCondition (O.comap f) F) : MvPolynomialSubtypeCondition O (map f F) := by
  obtain ⟨F₀, e, hs⟩ := h
  let φ : O.comap f →+* O := RingHom.codRestrict (f.comp (O.comap f).subtype) O (fun x => x.2)
  refine ⟨map φ F₀, ?_, ((constantCoeffEqAdd n _ F₀).2.2.2.2.2.1 _ φ).2.2.2.2 hs⟩
  rw [← e, map_map, map_map]
  rfl

theorem coeffMemO_3 {n : ℕ} {L : Type} [Field L] (O : ValuationSubring L) (F : MvPolynomial (Fin n) L)
    (h : MvPolynomialSubtypeCondition O F) (α : Fin n →₀ ℕ) : F.coeff α ∈ O := by
  obtain ⟨F₀, e, -⟩ := h
  rw [← e, coeff_map]
  exact (F₀.coeff α).2

theorem valuationSubringMemComap_2 {n : ℕ} {L : Type} [Field L] (O : ValuationSubring L) (f : L →+* L) (hf : Function.Surjective f)
    (a : L) (F : MvPolynomial (Fin n) L) (h : NumberFieldAddSubmonoidCondition (O.comap f) a F) : NumberFieldAddSubmonoidCondition O (f a) (map f F) := by
  intro x hx hi
  obtain ⟨i, hi⟩ := hi
  choose y hy using fun i => hf (x i)
  have hxy : x = f ∘ y := funext fun i => (hy i).symm
  obtain ⟨j, hj⟩ := h y (fun i => by rw [ValuationSubring.mem_comap, hy]; exact hx i)
    ⟨i, comapEqOne_2 O f _ (by rw [hy]; exact hi)⟩
  refine ⟨j, ?_⟩
  rw [pderiv_map, hxy, ← MvPolynomial.map_eval]
  obtain ⟨u, hu⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 hj
  refine (ValuationSubring.valuation_le_iff _ _ _).2 ⟨⟨f u, u.2⟩, ?_⟩
  rw [← hu, map_mul]

theorem coeffMapToIntAlgHom {n d D : ℕ} {H : ℝ} {L : Type} [Field L] (f : L →+* L) (hf : Function.Surjective f)
    (F : MvPolynomial (Fin n) L) (h : lamInProof d D H F) : lamInProof d D H (map f F) := by
  refine ⟨fun α => ?_, fun O => ?_, fun ι => ?_⟩
  · rw [coeff_map]
    exact (h.1 α).map f.toIntAlgHom
  · have h1 := valuationSubringMemComap_2 O f hf D F (h.2.1 _)
    rwa [map_natCast] at h1
  · rw [map_map]
    exact h.2.2 _

theorem isIntegralIffPolynomial (ilImpl : CharZeroValuationSubringCondition) {L : Type} [Field L] [CharZero L] (y : L) :
    (∀ O : ValuationSubring L, y ∈ O) ↔ IsIntegral ℤ y := by
  have h := ilImpl.1 L 1 y one_pos
  simpa using h

theorem mulIdentity_305 (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) {n : ℕ} {L : Type} [Field L] (h : GL (Fin n) L) (w : Matrix (Fin n) (Fin n) L)
    (F : MvPolynomial (Fin n) L) : subst ((h⁻¹).val * w) (subst h.val F) = subst w F := by
  rw [(constantCoeffEqAdd n L F).2.1, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

theorem sMemEval (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) (ilImpl : CharZeroValuationSubringCondition) (sh : NumberFieldExpCondition) (normedFieldEqNorm : ValuationSubringMvPolynomial_5) (sumLeMul : AddSubmonoidIsHomogeneousCondition_4) (de : PrimeCharPCondition)
    (n d r : ℕ) (hd : 3 ≤ d) : ∃ c₃ c₄ : ℕ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [IsGalois ℚ L] (N D : ℕ) (H : ℝ) (F : MvPolynomial (Fin n) K) (h : GL (Fin n) L),
      finrank ℚ L ≤ r → 0 < N → 0 < D → (D : ℝ) ≤ H → F.IsHomogeneous d → AlgebraicNumbersFixedClassesPadic N F →
      lamInProof d D H (subst h.val (map (algebraMap K L) F)) → ∃ g : GL (Fin n) K, ∀ α,
        DerivationMvPolynomialCondition (c₃ * H * ((1 : ℕ) + c₄ * H * (d * H) * ((N : ℝ) * |(discr K : ℝ)|) * (c₃ * H ^ 2)) ^ d)
          ((subst g.val F).coeff α) := by
  obtain ⟨c₃, h3⟩ := sumLeMul n d
  obtain ⟨c₄, h4⟩ := de n r
  refine ⟨c₃, c₄, ?_⟩
  intro K L _ _ _ _ _ _ N D H F h hr hN hD realInProof_52 hF hG hT
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hH : (1 : ℝ) ≤ H := hD1.trans realInProof_52
  have hF' : (map (algebraMap K L) F).IsHomogeneous d := hF.map _
  have hF0 : (subst h.val (map (algebraMap K L) F)).IsHomogeneous d := (constantCoeffEqAdd n L _).2.2.1 _ _ hF'
  obtain ⟨γ, hγ⟩ := h4 K L h D (N * (d * D)) (c₃ * H ^ 2) hr hD (by positivity) (by
    intro σ i j
    let f : L →+* L := (σ : L →+* L)
    have hf : Function.Surjective f := σ.surjective
    have e0 : map f (map (algebraMap K L) F) = map (algebraMap K L) F := by
      rw [map_map]
      congr 2
      ext x
      exact σ.commutes x
    let u : GL (Fin n) L := h⁻¹ * Matrix.GeneralLinearGroup.map f h
    have euImpl : u.val = (h⁻¹).val * h.val.map f := rfl
    have e1 : subst u.val (subst h.val (map (algebraMap K L) F)) = map f (subst h.val (map (algebraMap K L) F)) := by
      rw [euImpl, mulIdentity_305 constantCoeffEqAdd, ((constantCoeffEqAdd n L _).2.2.2.2.2.1 L f).1, e0]
    have hT' := coeffMapToIntAlgHom f hf _ hT
    rw [← e1] at hT'
    constructor
    · refine (isIntegralIffPolynomial ilImpl _).1 fun O => ?_
      exact ((normedFieldEqNorm n d L O _ hF0).2.2 u D hd (natCast_mem O D)
        (fun α => ⟨(isIntegralIffPolynomial ilImpl _).2 (hT.1 α) O, (isIntegralIffPolynomial ilImpl _).2 (hT'.1 α) O⟩) (hT.2.1 O) (hT'.2.1 O) i j).1
    · intro ι
      have h5 := hT'.2.2 ι
      rw [((constantCoeffEqAdd n L _).2.2.2.2.2.1 ℂ ι).1] at h5
      exact (h3 _ H (hF0.map ι) hH).1 (Matrix.GeneralLinearGroup.map ι u) hd (hT.2.2 ι) h5 i j) (by
    intro O hO i j
    push_cast at hO
    obtain ⟨hN1, ha⟩ := valuationIdentity_30 O _ _ (natCast_mem O N) (mul_mem (natCast_mem O d) (natCast_mem O D)) hO
    have hg : MvPolynomialSubtypeCondition O (map (algebraMap K L) F) :=
      comapRingHomInProof constantCoeffEqAdd O _ F (hG _ (comapEqOne_2 O _ _ (by rw [map_natCast]; exact hN1)))
    have l1 := (normedFieldEqNorm n d L O _ hF').2.1 _ _ (natCast_mem O D) ((normedFieldEqNorm n d L O _ hF').1 hg)
    have l2Impl := (normedFieldEqNorm n d L O _ hF0).2.1 _ _ (natCast_mem O d) (hT.2.1 O)
    rw [mul_comm] at l2Impl
    have h6Impl := (normedFieldEqNorm n d L O _ hF').2.2 h _ hd (mul_mem (natCast_mem O d) (natCast_mem O D))
      (fun α => ⟨coeffMemO_3 O _ hg α, (isIntegralIffPolynomial ilImpl _).2 (hT.1 α) O⟩) l1 l2Impl i j
    exact ⟨xMemO_3 O _ _ ha h6Impl.1, xMemO_3 O _ _ ha h6Impl.2⟩)
  refine ⟨γ, fun α => ((sh K _).2.2 L _).2.1 ?_⟩
  rw [← coeff_map, ((constantCoeffEqAdd n K F).2.2.2.2.2.1 L (algebraMap K L)).1, ← mulIdentity_305 constantCoeffEqAdd h]
  constructor
  · exact (constantCoeffEqAdd n L _).2.2.2.2.2.2.2.2.1 (integralClosure ℤ L).toSubring _ hT.1 (fun i j => (hγ i j).1) α
  · intro ι
    rw [← coeff_map, ((constantCoeffEqAdd n L _).2.2.2.2.2.1 ℂ ι).1]
    have hH0 : (0 : ℝ) ≤ H := by linarith
    refine (h3 _ H (hF0.map ι) hH).2 _ _ (hT.2.2 ι).1 ?_ (fun i j => ?_) α
    · rw [Nat.cast_one]
      exact le_add_of_nonneg_right (by positivity)
    · refine ((hγ i j).2 ι).trans ?_
      have h7 : (D : ℝ) * D ≤ H * H := mul_le_mul realInProof_52 realInProof_52 (by positivity) hH0
      have h8Impl := mul_le_mul_of_nonneg_left h7
        (show (0 : ℝ) ≤ c₄ * d * ((N : ℝ) * |(discr K : ℝ)|) * (c₃ * H ^ 2) by positivity)
      push_cast
      linarith

end MatrixNatCastNatAbsTheory

open MatrixNatCastNatAbsTheory in
theorem submoduleHFConditionMap : MvPolynomialIsHomogeneousCondition_3 → CharZeroValuationSubringCondition → NumberFieldExpCondition → NumberFieldMvPolynomialCondition_11 → ValuationSubringMvPolynomial_5 → AddSubmonoidIsHomogeneousCondition_4 → PrimeCharPCondition → NumberFieldFinrankCondition_60 →
    MatrixMvPolynomialMatrixZeroLocus → NumberFieldFinrankCondition_6 := by
  intro constantCoeffEqAdd ilImpl sh ta normedFieldEqNorm sumLeMul de submoduleInProof_71 ge n d r hd
  obtain ⟨c₀, h0⟩ := ge n d r hd
  obtain ⟨c₁, h1⟩ := submoduleInProof_71 c₀
  obtain ⟨c₂, h2⟩ := ta n d c₁ (by omega)
  obtain ⟨c₃, c₄, h3⟩ := sMemEval constantCoeffEqAdd ilImpl sh normedFieldEqNorm sumLeMul de n d c₁ hd
  have powerSeriesCoeff_14 : HFCondition fun M => (c₂ : ℝ) * ((c₀ : ℝ) * M ^ c₀) ^ c₂ :=
    (HFCondition.const c₂).mul (((HFCondition.const c₀).mul (HFCondition.idImpl.pow c₀)).pow c₂)
  obtain ⟨c, hc⟩ := ((HFCondition.const c₃).mul powerSeriesCoeff_14).mul (((HFCondition.const 1).add (((((HFCondition.const c₄).mul powerSeriesCoeff_14).mul
    ((HFCondition.const d).mul powerSeriesCoeff_14)).mul HFCondition.idImpl).mul ((HFCondition.const c₃).mul (powerSeriesCoeff_14.pow 2)))).pow d)
  refine ⟨c, ?_⟩
  intro K _ _ hr N F hN hF hG
  obtain ⟨L, _, _, _, g, hL, hS⟩ := h0 K hr N F hN hF hG
  obtain ⟨L', _, _, _, schemeInProof_20, hL'⟩ := h1 L hL
  letI : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have eK : algebraMap K L' = (algebraMap L L').comp (algebraMap K L) := rfl
  have hM : (1 : ℝ) ≤ (N : ℝ) * |(discr K : ℝ)| := by
    have a1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
      have := Int.one_le_abs (discr_ne_zero K)
      exact_mod_cast this
    exact one_le_mul_of_one_le_of_one_le a1 a2
  have hc0 : (1 : ℝ) ≤ c₀ := by
    have := (finrank_pos (R := ℚ) (M := L)).trans_le hL
    exact_mod_cast this
  have hH : (1 : ℝ) ≤ c₀ * ((N : ℝ) * |(discr K : ℝ)|) ^ c₀ := one_le_mul_of_one_le_of_one_le hc0 (one_le_pow₀ hM)
  have hFs : IsSmoothForm F := by
    obtain ⟨F₀, e, hs⟩ := hG ⊤ ((valuationIff_15 _ _).2 ⟨Nat.cast_ne_zero.2 hN.ne', ValuationSubring.mem_top _,
      ValuationSubring.mem_top _⟩)
    rw [← e]
    exact ((constantCoeffEqAdd n _ F₀).2.2.2.2.2.1 K _).2.2.2.2 hs
  have hF' : (map (algebraMap K L') F).IsHomogeneous d := hF.map _
  let g' : GL (Fin n) L' := Matrix.GeneralLinearGroup.map (algebraMap L L') g
  have e1 : subst g'.val (map (algebraMap K L') F) = map (algebraMap L L') (subst g.val (map (algebraMap K L) F)) := by
    rw [((constantCoeffEqAdd n L _).2.2.2.2.2.1 L' _).1, map_map, eK]
    rfl
  obtain ⟨b, D, hb, hD, realInProof_52, hT⟩ := h2 L' (subst g'.val (map (algebraMap K L') F)) _ hL' hH
    ((constantCoeffEqAdd n L' _).2.2.1 _ _ hF') ((constantCoeffEqAdd n L' _).2.2.2.2.1 g' (((constantCoeffEqAdd n K F).2.2.2.2.2.1 L' _).2.2.2.2 hFs)) (by
      intro α
      rw [e1, coeff_map]
      exact ((sh L _).2.2 L' _).1.2 (hS α))
  have hb' : (b : L') ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  let h : GL (Fin n) L' := ⟨(b : L') • g'.val, (b : L')⁻¹ • (g'⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩
  rw [← (constantCoeffEqAdd n L' _).2.2.2.1 _ _ _ hF'] at hT
  obtain ⟨γ, hγ⟩ := h3 K L' N D _ F h hL' hN hD realInProof_52 hF hG hT
  exact ⟨γ, fun α => ⟨(hγ α).1, fun ι => ((hγ α).2 ι).trans (hc _ hM).2⟩⟩

end SmoothHypersurfaces
