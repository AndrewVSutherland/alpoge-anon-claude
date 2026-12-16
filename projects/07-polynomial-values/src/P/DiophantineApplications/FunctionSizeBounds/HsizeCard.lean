module
public import P.DiophantineApplications.CurveFunctionFields.Smooth

@[expose] public section

noncomputable section

namespace Corollaries.Curves

open Finset

namespace ArithmeticConditionCondition_62

section PairFilterLogUpdateCommData

variable {R M : Type} [CommRing R] [Algebra ℚ R] (S : SubmoduleMonoOneMemPowerSeriesData R M)

theorem sMemSubmodule {a : R} {α α' : M → ℤ} {ρ ρ' : ℝ} (h : a ∈ S.V α ρ) (hα : α = α') (hρ : ρ ≤ ρ') :
    a ∈ S.V α' ρ' :=
  hα ▸ S.mono α ρ ρ' hρ h

theorem powMembership_3 {a : R} (h : a ∈ S.V 0 0) (m : ℕ) : a ^ m ∈ S.V 0 0 := by
  induction m with
  | zero => simpa using S.one_mem
  | succ m ih => simpa [pow_succ] using S.mul_mem 0 0 0 0 _ _ ih h

end PairFilterLogUpdateCommData

section Poly

variable {A M J : Type} [CommRing A] [Algebra ℚ A] {S : SubmoduleMonoOneMemPowerSeriesData A M} {wt : J → M → ℤ}
  {S' : SubmoduleMonoOneMemPowerSeriesData (MvPolynomial J A) M}

theorem ratFuncMembership_2 (hS' : ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ) {x : A} {α : M → ℤ} {ρ : ℝ}
    (h : x ∈ S.V α ρ) : MvPolynomial.C x ∈ S'.V α ρ := by
  classical
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_C]
  split_ifs with hβ
  · subst hβ
    simpa using h
  · exact zero_mem _

theorem idealMembership_3 (hS' : ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ) (j : J) :
    MvPolynomial.X j ∈ S'.V (-wt j) 0 := by
  classical
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_X]
  split_ifs with hβ
  · subst hβ
    simpa using S.one_mem
  · exact zero_mem _

end Poly

section Series

variable {A M : Type} [CommRing A] [Algebra ℚ A] {S : SubmoduleMonoOneMemPowerSeriesData A M} {s : ℕ}
  {S' : SubmoduleMonoOneMemPowerSeriesData (PowerSeries A) M}

theorem powerSeriesMembership_14 (hS' : ∀ α ρ f, f ∈ S'.V α ρ ↔ S.NormedAddCommGroupInnerProduct_4 s f α ρ) {x : A} {α : M → ℤ} {ρ : ℝ}
    (h : x ∈ S.V α ρ) : PowerSeries.C x ∈ S'.V α ρ := by
  rw [hS']
  intro m
  rw [PowerSeries.coeff_C]
  split_ifs with hm
  · subst hm
    simpa using h
  · exact zero_mem _

theorem powerSeriesMembership_7 (hS' : ∀ α ρ f, f ∈ S'.V α ρ ↔ S.NormedAddCommGroupInnerProduct_4 s f α ρ) {a : A} (h : a ∈ S.V 0 0) :
    powerSeries_9 a ∈ S'.V 0 0 := by
  rw [hS']
  intro m
  rw [powerSeries_9, PowerSeries.coeff_mk]
  exact S.mono _ _ _ (by positivity) (Submodule.smul_mem _ _ (powMembership_3 S h m))

theorem powerSeriesEqOne_2 (a : A) : PowerSeries.constantCoeff (powerSeries_9 a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeries_9, PowerSeries.coeff_mk]
  simp

end Series

section ImpCongrRightData

variable {B ι J : Type} [CommRing B] [Fintype ι] [DecidableEq ι] [Fintype J]

theorem xDvdDet (x : B) (Z Z' : Matrix ι ι B) (h : ∀ a b, x ∣ Z a b - Z' a b) : x ∣ Z.det - Z'.det := by
  have e : ∀ y z : B, x ∣ y - z ↔
      Ideal.Quotient.mk (Ideal.span {x}) y = Ideal.Quotient.mk (Ideal.span {x}) z := fun y z => by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [e, RingHom.map_det, RingHom.map_det]
  congr 1
  ext a b
  exact (e _ _).1 (h a b)

theorem xDvdCard (x θ κ : B) (γ δ : J → ℕ → B) (W : J → ℕ → Matrix ι ι B) (n : ℕ)
    (h : ∀ l, ∀ j < n, x ∣ θ * γ l j - κ * δ l j) :
    x ∣ θ ^ Fintype.card ι * (κ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, γ l j • W l j).det -
      κ ^ Fintype.card ι * (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j).det := by
  rw [← Matrix.det_smul, ← Matrix.det_smul]
  apply xDvdDet
  intro a b
  have hsum : ∑ l, ∑ j ∈ range n, (θ * γ l j - κ * δ l j) * W l j a b =
      θ * ∑ l, ∑ j ∈ range n, γ l j * W l j a b - κ * ∑ l, ∑ j ∈ range n, δ l j * W l j a b := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, sub_mul, mul_assoc]
  have hNormLeX : (θ • (κ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, γ l j • W l j)) a b -
      (κ • (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j)) a b =
      ∑ l, ∑ j ∈ range n, (θ * γ l j - κ * δ l j) * W l j a b := by
    rw [hsum]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul]
    ring
  rw [hNormLeX]
  exact Finset.dvd_sum fun l _ => Finset.dvd_sum fun j hj =>
    dvd_mul_of_dvd_left (h l j (Finset.mem_range.1 hj)) _

theorem wittVectorIdentity_22 (θ : PowerSeries B) (δ : J → ℕ → PowerSeries B)
    (W : J → ℕ → Matrix ι ι (PowerSeries B)) (n : ℕ) (hθ : PowerSeries.constantCoeff θ = 1)
    (hδ : ∀ l, ∀ j < n, PowerSeries.constantCoeff (δ l j) = 0) :
    PowerSeries.constantCoeff (θ • (1 : Matrix ι ι _) + ∑ l, ∑ j ∈ range n, δ l j • W l j).det = 1 := by
  have hmapImpl : (PowerSeries.constantCoeff (R := B)).mapMatrix
      (θ • (1 : Matrix ι ι _) + ∑ l, ∑ j ∈ range n, δ l j • W l j) = 1 := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, map_add, map_mul, map_sum, hθ, one_mul]
    rw [Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun j hj => by
      rw [hδ l j (Finset.mem_range.1 hj), zero_mul], add_zero]
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [RingHom.map_det, hmapImpl, Matrix.det_one]

end ImpCongrRightData

section Quotient

variable {B : Type} [CommRing B]

theorem xDvdMul (x : B) {K Θ N₀ isUnitInProof_128 c E₀ isUnitInProof_129 T₀ isUnitInProof_132 f isUnitInProof_130 wittVectorSubfield_16 isUnitInProof_131 isUnitInProof_127 : B} (hK : IsUnit K) (hN : IsUnit N₀)
    (h₁ : x ∣ isUnitInProof_128 * isUnitInProof_130 - isUnitInProof_129 * isUnitInProof_132) (h₂ : x ∣ N₀ * wittVectorSubfield_16 - E₀ * T₀) (h₃ : x ∣ Θ * isUnitInProof_130 - K * isUnitInProof_131)
    (h₄ : x ∣ Θ * wittVectorSubfield_16 - K * isUnitInProof_127) (h₅ : isUnitInProof_132 = f * T₀) (h₆ : isUnitInProof_128 = c * N₀) :
    x ∣ isUnitInProof_129 * isUnitInProof_127 * f - c * isUnitInProof_131 * E₀ := by
  set π := Ideal.Quotient.mk (Ideal.span {x})
  have e : ∀ y z : B, x ∣ y - z ↔ π y = π z := fun y z => by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [e] at h₁ h₂ h₃ h₄ ⊢
  have hu : IsUnit (π K * π N₀) := (hK.map π).mul (hN.map π)
  apply_fun π at h₅ h₆
  simp only [map_mul] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  apply hu.mul_left_cancel
  linear_combination (-(π isUnitInProof_129 * π f * π N₀)) * h₄ + (π Θ * π isUnitInProof_129 * π f) * h₂ - (π Θ * π isUnitInProof_129 * π E₀) * h₅ -
    (π Θ * π E₀) * h₁ + (π E₀ * π isUnitInProof_128) * h₃ + (π E₀ * π K * π isUnitInProof_131) * h₆

end Quotient

theorem univMembership (skelInProof_2 : MatrixDetCondition_14) {B M ι J : Type} [CommRing B] [Algebra ℚ B] [Fintype ι] [DecidableEq ι]
    [Fintype J] (S : SubmoduleMonoOneMemPowerSeriesData B M) (θ : B) (δ : J → ℕ → B) (W : J → ℕ → Matrix ι ι B) (n : ℕ) (r : ℝ)
    (wt : J → ℕ → M → ℤ) (hθ : θ ∈ S.V 0 r) (hδ : ∀ l, ∀ j < n, δ l j ∈ S.V (-wt l j) r)
    (hW : ∀ l j a b, W l j a b ∈ S.V (wt l j) 3) :
    (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j).det ∈ S.V 0 (Fintype.card ι * (r + 3)) := by
  have hNormLeX : ∀ a b, (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j) a b ∈ S.V 0 (r + 3) := by
    intro a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine add_mem ?_ (sum_mem fun l _ => sum_mem fun j hj => ?_)
    · have h₁ : (1 : Matrix ι ι B) a b ∈ S.V 0 0 := by
        rw [Matrix.one_apply]
        split_ifs
        · exact S.one_mem
        · exact zero_mem _
      exact sMemSubmodule S (S.mul_mem _ _ _ _ _ _ hθ h₁) (by simp) (by norm_num)
    · exact sMemSubmodule S (S.mul_mem _ _ _ _ _ _ (hδ l j (mem_range.1 hj)) (hW l j a b)) (by simp) le_rfl
  have h := skelInProof_2 B M S ι _ 0 0 (fun _ => r + 3) 0 fun a b => sMemSubmodule S (hNormLeX a b) (by simp) (by simp)
  exact sMemSubmodule S h (by simp) (le_of_eq (by simp; ring))

end ArithmeticConditionCondition_62

open ArithmeticConditionCondition_62 in
theorem hsizeCard_3 : ArithmeticConditionCondition_62 := by
  classical
  intro hSInProof computableInProof_172 skelInProof_2 finrankInProof_27 weierstrassPInProof_13 hSInProof_4 hErr_2 k K _ _ _ _ hK 𝓑 ι M _ _ _ P p
  obtain ⟨Γ, A, W, κ, γ, χ, hB, hdivImpl, hsize⟩ := hSInProof k K hK 𝓑 ι M P p (Fintype.card 𝓑.CardCarrier)
  obtain ⟨⟨T, hT, -⟩, -⟩ := computableInProof_172 k K 𝓑 ι P
  have hmul : ∀ x y : P.L, powerSeriesMvPolynomial_2 P p (x * y) = powerSeriesMvPolynomial_2 P p x * powerSeriesMvPolynomial_2 P p y := by
    have sumCondition_5 : ∀ x, powerSeriesMvPolynomial_2 P p x = PowerSeries.map (MvPolynomial.aeval fun a =>
        ∑ j, MvPolynomial.C (inlIdentity P (.inr (p j)) a) * MvPolynomial.X j).toRingHom (T x) := by
      intro x
      ext m
      simp [powerSeriesMvPolynomial_2, filterInProof_3, PowerSeries.coeff_map, hT]
    intro x y
    rw [sumCondition_5, sumCondition_5, sumCondition_5, map_mul, map_mul]
  have ht : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have hN₀ : formallyUnramifiedIdeal P 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
    rw [Nat.cast_zero, zero_sub, neg_ne_zero, map_ne_zero]
    exact ht
  have hκ : IsUnit κ := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hB.const]; exact isUnit_one)
  have linkInProof_2 : ∀ l j, PowerSeries.constantCoeff (γ l j) = 0 := by
    intro l j
    obtain ⟨q, hq⟩ := hB.principal 1 l j
    have hT₀ : PowerSeries.constantCoeff
        (powerSeries_19 (MvPolynomial.X l : MvPolynomial M P.L) (j + 1 + 0)) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeries_19, PowerSeries.coeff_monomial]
      simp
    have h := congrArg PowerSeries.constantCoeff hq
    rw [Finset.sum_range_one, map_sub, map_mul, hT₀, mul_zero, sub_zero, map_mul, map_pow,
      PowerSeries.constantCoeff_X, zero_pow one_ne_zero, zero_mul] at h
    exact h
  refine ⟨Γ ∪ (range (Fintype.card 𝓑.CardCarrier + 1)).image fun e => formallyUnramifiedIdeal P e / formallyUnramifiedIdeal P 0, fun η hη => ?_⟩
  set s : ℕ := ⌈8 / η⌉₊ + 1 with hs
  set c : ℝ := 1 + (𝓑.m + 1) * (Fintype.card M * 9 * s + 3) with hc
  refine ⟨⌈4 * c / η⌉₊, fun e he D hD S hS => ?_⟩
  have hRangeEqBy_7 : DimCoeffIdentityInsertPowerSeries P p Γ S :=
    ⟨fun g hg => hS.dimInProof g (Finset.mem_union_left _ hg), hS.coeffIdentity_2, hS.diff⟩
  obtain ⟨hA, hW⟩ := hsize S hRangeEqBy_7
  obtain ⟨S', hS'⟩ := finrankInProof_27 P.L M S M fun i => Pi.single i 1
  obtain ⟨S'', hS''⟩ := weierstrassPInProof_13 (MvPolynomial M P.L) M S' s
  have hX : ∀ i, MvPolynomial.X i ∈ S'.V (Pi.single i (-1)) 0 := fun i => by
    simpa [Pi.single_neg] using idealMembership_3 hS' i
  obtain ⟨θ, δ, hθ₀, hθs, hδ⟩ := hSInProof_4 (MvPolynomial M P.L) M S' MvPolynomial.X
    (fun l j i j' => MvPolynomial.C (A l j i j')) κ γ χ 3 s (2 * D) (Nat.succ_pos _) hB hX
    (fun l k i j => ratFuncMembership_2 hS' (sMemSubmodule S (hA l k i j) rfl (by norm_num)))
  have hθ : θ ∈ S''.V 0 (Fintype.card M * 9 * s) :=
    (hS'' _ _ _).2 fun m => sMemSubmodule S' (hθs m) rfl (le_of_eq (by push_cast; ring))
  have hTotalDegreeLeS : ∀ l, ∀ j < 2 * D, δ l j ∈ S''.V (-Pi.single l ((j : ℤ) + 1)) (Fintype.card M * 9 * s) :=
    fun l j hj => (hS'' _ _ _).2 fun m =>
      sMemSubmodule S' ((hδ l j hj).1 m) (by rw [← Pi.single_neg]) (le_of_eq (by push_cast; ring))
  have hδ₀ : ∀ l, ∀ j < 2 * D, PowerSeries.constantCoeff (δ l j) = 0 := by
    intro l j hj
    obtain ⟨q, hq⟩ := (hδ l j hj).2
    have h := congrArg PowerSeries.constantCoeff hq
    rw [map_sub, map_mul, map_mul, hθ₀, linkInProof_2, hB.const, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega), zero_mul] at h
    linear_combination -h
  have hdetImpl : ∀ e' ≤ Fintype.card 𝓑.CardCarrier, (θ • (1 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) _) +
      ∑ l, ∑ j ∈ range (2 * D), δ l j • (W e' l j).map fun a => PowerSeries.C (MvPolynomial.C a)).det ∈
      S''.V 0 ((𝓑.m + 1) * (Fintype.card M * 9 * s + 3)) := fun e' heImpl =>
    sMemSubmodule S'' (univMembership skelInProof_2 S'' θ δ _ (2 * D) _ (fun l j => Pi.single l ((j : ℤ) + 1)) hθ hTotalDegreeLeS
      fun l j a b => by simpa using powerSeriesMembership_14 hS'' (ratFuncMembership_2 hS' (hW e' heImpl l j a b))) rfl
      (le_of_eq (by simp))
  have hexpImpl : ∀ e' : ℕ, powerSeries_9 (∑ i, MvPolynomial.C (((e' : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹) *
      MvPolynomial.X i) ∈ S''.V 0 0 := by
    intro e'
    refine powerSeriesMembership_7 hS'' (sum_mem fun i _ => ?_)
    have hinv : ((e' : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ ∈ S.V (Pi.single i 1) 0 := by
      have hmem : (e' : P.L) - P.x (.inr (p i)) 𝓑.t ∈ P.intermediateFieldGt (insert (.inr (p i)) (Set.range Sum.inl)) :=
        sub_mem (natCast_mem _ e') (IntermediateField.subset_adjoin _ _
          (Set.mem_biUnion (Set.mem_insert _ _) ⟨𝓑.t, rfl⟩))
      have h := neg_mem (hS.coeffIdentity_2 i _ hmem)
      rw [map_sub, Derivation.map_natCast, P.hEqInProof] at h
      simp only [↓reduceIte, 𝓑.hOneIdentity, map_one] at h
      convert h using 1
      ring
    exact sMemSubmodule S' (S'.mul_mem _ _ _ _ _ _ (ratFuncMembership_2 hS' hinv) (hX i))
      (by rw [← Pi.single_add, add_neg_cancel, Pi.single_zero]) (by norm_num)
  have hφ : formallyUnramifiedIdeal P e / formallyUnramifiedIdeal P 0 ∈ S.V 0 1 :=
    hS.dimInProof _ (mem_union_right _ (mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_of_le he))))
  have hP := S''.mul_mem _ _ _ _ _ _ (S''.mul_mem _ _ _ _ _ _ (powerSeriesMembership_14 hS'' (ratFuncMembership_2 hS' hφ))
    (hdetImpl e he)) (hexpImpl 0)
  have hQ := S''.mul_mem _ _ _ _ _ _ (hexpImpl e) (hdetImpl 0 (Nat.zero_le _))
  have hNu : IsUnit (PowerSeries.C (MvPolynomial.C (formallyUnramifiedIdeal P 0)) : PowerSeries (MvPolynomial M P.L)) :=
    ((isUnit_iff_ne_zero.2 hN₀).map _).map _
  have key := xDvdMul _ (hκ.pow _) hNu (hdivImpl e (2 * D)) (hdivImpl 0 (2 * D))
    (xDvdCard _ θ κ γ δ _ (2 * D) fun l j hj => (hδ l j hj).2)
    (xDvdCard _ θ κ γ δ _ (2 * D) fun l j hj => (hδ l j hj).2)
    (by rw [← hmul, div_mul_cancel₀ _ hN₀])
    (by rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hN₀])
  have H := hErr_2 (MvPolynomial M P.L) M S' s D c _ _ _
    (by rw [map_mul, powerSeriesEqOne_2, wittVectorIdentity_22 _ _ _ _ hθ₀ hδ₀, one_mul]) key
    ((hS'' _ _ _).1 (sMemSubmodule S'' hP (by simp) (le_of_eq (by simp [hc]))))
    ((hS'' _ _ _).1 (sMemSubmodule S'' hQ (by simp) (by simp [hc])))
  rw [← hS']
  have hH : filterInProof_3 (fun i => inlIdentity P (.inr (p i))) (mvPolynomialCardCarrier P e D) =
      matrixDet_7 (fun m => PowerSeries.coeff m (powerSeriesMvPolynomial_2 P p (formallyUnramifiedIdeal P e / formallyUnramifiedIdeal P 0))) D := by
    rw [mvPolynomialCardCarrier, matrixDet_7, matrixDet_7, filterInProof_3, AlgHom.map_det]
    congr 1
    ext i j
    simp [powerSeriesMvPolynomial_2, filterInProof_3]
  rw [hH]
  refine sMemSubmodule S' H rfl ?_
  have hPowEqInvAnti_2 : 8 / η < s := by
    rw [hs]
    push_cast
    linarith [Nat.le_ceil (8 / η)]
  have hSubalgebraEqMulNonneg : 8 < η * s := by rwa [div_lt_iff₀ hη, mul_comm] at hPowEqInvAnti_2
  have valuationInProof_96 : 4 * c ≤ η * D := by rw [← div_le_iff₀' hη]; exact Nat.ceil_le.1 hD
  have hSqrtPosIdentity : (0 : ℝ) < s := by positivity
  have hFactorialIdentity : (0 : ℝ) ≤ D := by positivity
  have h₁ : 2 * D * c ≤ η * D ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_left valuationInProof_96 hFactorialIdentity]
  have h₂ : 2 * D * (2 * D / s) ≤ η * D ^ 2 / 2 := by
    rw [show (2 : ℝ) * D * (2 * D / s) = 4 * D ^ 2 / s by ring, div_le_iff₀ hSqrtPosIdentity]
    nlinarith [mul_le_mul_of_nonneg_right hSubalgebraEqMulNonneg.le (sq_nonneg (D : ℝ))]
  rw [mul_add]
  linarith

end Corollaries.Curves
