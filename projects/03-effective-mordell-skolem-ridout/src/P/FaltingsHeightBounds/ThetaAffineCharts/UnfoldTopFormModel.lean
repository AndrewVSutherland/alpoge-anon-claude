module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain Module

section FiniteDimensionalSubalgebraCondition

variable {L : Type} [Field L] [NumberField L]

private theorem placeOrderIdentity (w : HeightOneSpectrum (𝓞 L)) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    placeOrder w (x * y) = placeOrder w x + placeOrder w y := by
  unfold placeOrder
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem placeOrderIdentity_3 (w : HeightOneSpectrum (𝓞 L)) (x : L) (n : ℤ) :
    placeOrder w (x ^ n) = n * placeOrder w x := by
  unfold placeOrder
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem placeOrderIdentity_2 (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    placeOrder w x⁻¹ = -placeOrder w x := by
  unfold placeOrder
  rw [map_inv₀, WithZero.log_inv]

private theorem placeOrderIffValuation (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    0 < placeOrder w x ↔ w.valuation L x < 1 := by
  unfold placeOrder
  rw [neg_pos, WithZero.log_lt_iff_lt_exp ((Valuation.ne_zero_iff _).2 hx), WithZero.exp_zero]

private theorem idealNeZero_7 (w : HeightOneSpectrum (𝓞 L)) :
    (Ideal.absNorm w.asIdeal : L) ≠ 0 :=
  Nat.cast_ne_zero.2 fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

private theorem placeOrderPos (w : HeightOneSpectrum (𝓞 L)) :
    0 < placeOrder w (Ideal.absNorm w.asIdeal : L) := by
  rw [placeOrderIffValuation w (idealNeZero_7 w), ← map_natCast (algebraMap (𝓞 L) L)]
  exact (w.valuation_lt_one_iff_mem (K := L) _).2 (Ideal.absNorm_mem w.asIdeal)

variable {L' : Type} [Field L'] [NumberField L'] [Algebra L L']
  {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}

private theorem placeOrderIff (h : IsAbovePlace w w') {x : L} (hx : x ≠ 0) :
    0 < placeOrder w' (algebraMap L L' x) ↔ 0 < placeOrder w x := by
  rw [placeOrderIffValuation _ ((map_ne_zero _).2 hx), placeOrderIffValuation _ hx, h]

private theorem placeOrderEqZero (h : IsAbovePlace w w') {x : L} (hx : x ≠ 0)
    (h0 : placeOrder w x = 0) : placeOrder w' (algebraMap L L' x) = 0 := by
  rcases lt_trichotomy (placeOrder w' (algebraMap L L' x)) 0 with hlt | heq | hgt
  · have hinv : 0 < placeOrder w' (algebraMap L L' x⁻¹) := by
      rw [map_inv₀, placeOrderIdentity_2]
      omega
    rw [placeOrderIff h (inv_ne_zero hx), placeOrderIdentity_2] at hinv
    omega
  · exact heq
  · rw [placeOrderIff h hx] at hgt
    omega

private theorem placeOrderIdentity_9 (h : IsAbovePlace w w') {x N : L} (hx : x ≠ 0)
    (hN : N ≠ 0) :
    placeOrder w' (algebraMap L L' x) * placeOrder w N =
      placeOrder w x * placeOrder w' (algebraMap L L' N) := by
  have hx' : algebraMap L L' x ≠ 0 := (map_ne_zero _).2 hx
  have hN' : algebraMap L L' N ≠ 0 := (map_ne_zero _).2 hN
  have hy : x ^ placeOrder w N * N ^ (-placeOrder w x) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hN)
  have h0 : placeOrder w (x ^ placeOrder w N * N ^ (-placeOrder w x)) = 0 := by
    rw [placeOrderIdentity w (zpow_ne_zero _ hx) (zpow_ne_zero _ hN), placeOrderIdentity_3, placeOrderIdentity_3]
    ring
  have h1 := placeOrderEqZero (L' := L') h hy h0
  rw [map_mul, map_zpow₀, map_zpow₀, placeOrderIdentity w' (zpow_ne_zero _ hx') (zpow_ne_zero _ hN'),
    placeOrderIdentity_3, placeOrderIdentity_3] at h1
  linear_combination h1

private theorem normalizedLogAbsIdentity {x y : L'} (hx : x ≠ 0) (hy : y ≠ 0) :
    normalizedLogAbs w w' (x * y) = normalizedLogAbs w w' x + normalizedLogAbs w w' y := by
  unfold normalizedLogAbs
  rw [placeOrderIdentity w' hx hy]
  push_cast
  ring

private theorem normalizedLogAbsEqPlaceOrder (h : IsAbovePlace w w') {c : L} (hc : c ≠ 0) :
    normalizedLogAbs w w' (algebraMap L L' c) =
      -((placeOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) := by
  have hN := idealNeZero_7 w
  have injectivePos_2 : 0 < placeOrder w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) :=
    (placeOrderIff h hN).2 (placeOrderPos w)
  have key : (placeOrder w' (algebraMap L L' c) : ℝ) * placeOrder w (Ideal.absNorm w.asIdeal : L) =
      placeOrder w c * placeOrder w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) := by
    exact_mod_cast placeOrderIdentity_9 h hc hN
  have hNeInProof : (placeOrder w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) : ℝ) ≠ 0 := by
    exact_mod_cast injectivePos_2.ne'
  unfold normalizedLogAbs
  rw [key, mul_div_assoc, div_self hNeInProof, mul_one, neg_mul]

end FiniteDimensionalSubalgebraCondition

private theorem inLogLatticeIff {g : ℕ} {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') {b : K'} (hb : b ≠ 0) (x : K') (ω : ⋀[K']^g Ω[K'⁄L']) :
    InLogLattice O x (b • ω) ↔ InLogLattice O (x * b⁻¹) ω := by
  constructor
  · rintro ⟨n, a, u, ha, hω⟩
    refine ⟨n, a, u, ha, ?_⟩
    calc ω = b⁻¹ • (b • ω) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
      _ = _ := by rw [hω, smul_smul, mul_comm]
  · rintro ⟨n, a, u, ha, hω⟩
    refine ⟨n, a, u, ha, ?_⟩
    rw [hω, smul_smul, mul_comm x, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]

private theorem smulEqNormalizedLogAbs (hF : NumberFieldTopFormModelCondition_19) {g : ℕ} {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (m : TopFormModel L K g) {c : L} (hc : c ≠ 0)
    (w : HeightOneSpectrum (𝓞 L)) {L' K' : Type} [Field L'] [NumberField L'] [Algebra L L']
    [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
    [IsScalarTower L K K'] (w' : HeightOneSpectrum (𝓞 L')) (O : ValuationSubring K') :
    (m.smul c hc).inLogLatticeAlgebraMap w w' O =
      (fun t => t + normalizedLogAbs w w' (algebraMap L L' c)) '' m.inLogLatticeAlgebraMap w w' O := by
  have hform := hF g L K m c hc L' K'
  have ha : algebraMap L L' c ≠ 0 := (map_ne_zero _).2 hc
  have hb : algebraMap L K' c = algebraMap L' K' (algebraMap L L' c) :=
    IsScalarTower.algebraMap_apply L L' K' c
  have hb0Impl : algebraMap L' K' (algebraMap L L' c) ≠ 0 := (map_ne_zero _).2 ha
  ext t
  simp only [TopFormModel.inLogLatticeAlgebraMap, Set.mem_ofPred_eq, Set.mem_image]
  rw [hform, hb]
  constructor
  · rintro ⟨c', hc', submoduleSpanInProof_52, rfl⟩
    have hcImpl : c' * (algebraMap L L' c)⁻¹ ≠ 0 := mul_ne_zero hc' (inv_ne_zero ha)
    refine ⟨normalizedLogAbs w w' (c' * (algebraMap L L' c)⁻¹), ⟨_, hcImpl, ?_, rfl⟩, ?_⟩
    · rw [inLogLatticeIff O hb0Impl] at submoduleSpanInProof_52
      rwa [map_mul, map_inv₀]
    · rw [← normalizedLogAbsIdentity hcImpl ha, inv_mul_cancel_right₀ ha]
  · rintro ⟨s, ⟨c'', hcImpl, submoduleSpanInProof_52, rfl⟩, rfl⟩
    refine ⟨c'' * algebraMap L L' c, mul_ne_zero hcImpl ha, ?_, (normalizedLogAbsIdentity hcImpl ha).symm⟩
    rw [inLogLatticeIff O hb0Impl, map_mul, mul_inv_cancel_right₀ hb0Impl]
    exact submoduleSpanInProof_52

private def eReal_9 (r : ℝ) : EReal ≃o EReal where
  toFun x := x + r
  invFun x := x - r
  left_inv _ := EReal.add_sub_cancel_right
  right_inv _ := EReal.sub_add_cancel
  map_rel_iff' := (EReal.addLECancellable_coe r).add_le_add_iff_right

private theorem eRealEqAdd (r : ℝ) (x : EReal) : eReal_9 r x = x + r := rfl

theorem unfoldTopFormModel_2 : ArithmeticAbelianHeightsCondition_72 := by
  intro hF g L K _ _ _ _ m c hc w
  rw [← eRealEqAdd]
  unfold TopFormModel.eReal_2
  simp only [OrderIso.map_iInf, OrderIso.map_iSup]
  refine iInf_congr fun L' => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun K' => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun w' =>
    iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun hw => iSup_congr fun O =>
    iSup_congr fun _ => iSup_congr fun _ => ?_
  rw [smulEqNormalizedLogAbs hF m hc w w' O, normalizedLogAbsEqPlaceOrder hw hc, OrderIso.map_sInf,
    ← sInf_image, Set.image_image, Set.image_image]
  congr 1

end Arithmetic.AbelianHeights
