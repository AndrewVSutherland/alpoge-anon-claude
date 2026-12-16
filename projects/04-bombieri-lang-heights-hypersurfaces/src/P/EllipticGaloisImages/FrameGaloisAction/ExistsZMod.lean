module
public import P.EllipticGaloisImages.FrameGaloisAction.ElimCexpIdentity
public import P.EllipticGaloisImages.FrameGaloisAction.XIdentity
public import P.EllipticGaloisImages.FrameGaloisAction.ZModEqElimCexp
public import P.EllipticGaloisImages.LatticeIsogenies.LatticeIdentity2
public import P.EllipticGaloisImages.LatticeIsogenies.ExistsToAlgebraFaithfulSMul
public import P.EllipticGaloisImages.IsogenyMultipliers.MulIdentity
public import P.SerreUniformityBounds.WeierstrassPFunction.DerivWeierstrassPDerivWeierstrass

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private lemma addIdentityAddZeroEq {W' : WeierstrassCurve ℂ} {Λ : PeriodPair}
    (hΛ : CorollariesCondition_2 W' Λ) {u w : ℂ} (h : u - w ∈ Λ.lattice) :
    toAffinePoint_3 W' Λ u = toAffinePoint_3 W' Λ w := by
  have e := addIdentity_42 derivWeierstrassPDerivWeierstrass hΛ (u - w) w
  rwa [sub_add_cancel, (latticeIff_2 derivWeierstrassPDerivWeierstrass hΛ _).2 h, zero_add] at e

private lemma zMod_268 {τ₁ τ₂ : ℍ} {X : Matrix (Fin 2) (Fin 2) ℤ}
    (hX : NullCondition X τ₁ τ₂) {W₁ W₂ : WeierstrassCurve ℂ} {Λ₁ Λ₂ : PeriodPair} {c₁ c₂ γ : ℂ}
    (cardInProof_135 : CorollariesCondition_2 W₂ Λ₂) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hLatticeIff_3 : ∀ z, z ∈ Λ₂.lattice ↔ ∃ ω ∈ (periodPair_3 τ₂).lattice, z = c₂ * ω)
    (hγ : γ = c₂ * detInProof_2 X τ₁ / c₁) {Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (toAffinePoint_3 W₁ Λ₁ z) = toAffinePoint_3 W₂ Λ₂ (γ * z))
    {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}
    (he₁ : ∀ v, e₁ v = toAffinePoint_3 W₁ Λ₁ (c₁ * elimCexp p v τ₁))
    (he₂ : ∀ v, e₂ v = toAffinePoint_3 W₂ Λ₂ (c₂ * elimCexp p v τ₂)) (v : Fin 2 → ZMod p) :
    Ψ (e₁ v) = e₂ (X.map ((↑) : ℤ → ZMod p) *ᵥ v) := by
  rw [he₁, hΨ, he₂]
  refine addIdentityAddZeroEq cardInProof_135 ((hLatticeIff_3 _).2 ⟨_, zModMemPeriodPair hX p v, ?_⟩)
  rw [hγ]
  field_simp

omit [NumberField F] in
theorem existsZMod_4 (f : Frame W p L) (hΔ : W.Δ ≠ 0) (hj : jInv W ≠ 0)
    (hj' : jInv W ≠ 1728) (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a b : F →+* L)
    {X X' : Matrix (Fin 2) (Fin 2) ℤ} (hX : NullCondition X (f.τ a) (f.τ b))
    (hgen : ∀ Z, NullCondition Z (f.τ ((s : L →+* L).comp a)) (f.τ ((s : L →+* L).comp b)) → ∃ k : ℤ, Z = k • X') :
    ∃ k : ℤ, f.S s b * X.map ((↑) : ℤ → ZMod p) =
      (k : ZMod p) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
  have hF := derivWeierstrassPDerivWeierstrass
  obtain ⟨τ, hτ⟩ := existsToAlgebraFaithfulSMul f.ι (f.ι.comp (s : L →+* L))
  have hτ' : ∀ x, τ (f.ι x) = f.ι (s x) := hτ
  have hmapImpl : ∀ c : F →+* L, (W.map (f.ι.comp c)).map (τ : ℂ →+* ℂ) =
      W.map (f.ι.comp ((s : L →+* L).comp c)) := by
    intro c
    rw [WeierstrassCurve.map_map]
    congr 1
    ext x
    simp [hτ']
  obtain ⟨hLatticeIff_6, caImpl, hAnalyticAtEqBy, hca, hLatticeIff_10⟩ := latticeIff_5 f hΔ a
  obtain ⟨hMulEqMulLeMulLeft, cbImpl, hPairConditionIdentity, hcb, hLatticeIff_9⟩ := latticeIff_5 f hΔ b
  obtain ⟨hCaLatticeIff_2, ca', hLatticeIff_8, hCoeffDistinct, hCaLatticeIff⟩ := latticeIff_5 f hΔ ((s : L →+* L).comp a)
  obtain ⟨hAddGtLatticeIff, addGt_14, hLatticeIff_7, hCoeffDistinct_2, hAddGtLatticeIff_2⟩ := latticeIff_5 f hΔ ((s : L →+* L).comp b)
  obtain ⟨singleIdentity, -, hSingleIdentityDivisibility⟩ := zModEqElimCexp (f.τ a) p hAnalyticAtEqBy hca hLatticeIff_10
  obtain ⟨evalIdentity, -, getDInProof_2⟩ := zModEqElimCexp (f.τ b) p hPairConditionIdentity hcb hLatticeIff_9
  obtain ⟨ea', -, hPointIdentity_3⟩ := zModEqElimCexp (f.τ ((s : L →+* L).comp a)) p hLatticeIff_8 hCoeffDistinct hCaLatticeIff
  obtain ⟨eb', hbb', hPointIdentity_2⟩ := zModEqElimCexp (f.τ ((s : L →+* L).comp b)) p hLatticeIff_7 hCoeffDistinct_2 hAddGtLatticeIff_2
  obtain ⟨hHj, hABound_6, hIsRatBound⟩ := elimCexpIdentity_2 f hj hj' hp s a τ hτ' hAnalyticAtEqBy hca hLatticeIff_10 hLatticeIff_8 hCoeffDistinct
    hCaLatticeIff (hmapImpl a)
  obtain ⟨comapAlgebraMap_12, hExpEqBy_3, hSb⟩ := elimCexpIdentity_2 f hj hj' hp s b τ hτ' hPairConditionIdentity hcb hLatticeIff_9 hLatticeIff_7 hCoeffDistinct_2
    hAddGtLatticeIff_2 (hmapImpl b)
  have hμ : ∀ ω ∈ (periodPair_3 (f.τ a)).lattice, detInProof_2 X (f.τ a) * ω ∈
      (periodPair_3 (f.τ b)).lattice := multipliersMembership hX
  have filterInProof_54 : cbImpl * detInProof_2 X (f.τ a) / caImpl ≠ 0 :=
    div_ne_zero (mul_ne_zero hcb (valueNeZero_58 hX)) hca
  have hβ : ∀ ω ∈ hLatticeIff_6.lattice, cbImpl * detInProof_2 X (f.τ a) / caImpl * ω ∈ hMulEqMulLeMulLeft.lattice := by
    intro ω hω
    obtain ⟨dimInProof_29, hSubalgebraIdentity_6, rfl⟩ := (hLatticeIff_10 ω).1 hω
    refine (hLatticeIff_9 _).2 ⟨_, hμ dimInProof_29 hSubalgebraIdentity_6, ?_⟩
    field_simp
  obtain ⟨Ψ, hΨ⟩ := mulIdentity_203 hF hAnalyticAtEqBy hPairConditionIdentity hβ
  obtain ⟨hAlgebraMapIdentity_9, hcomm⟩ :=
    latticeIdentity_8 hF τ (hmapImpl a) (hmapImpl b) hAnalyticAtEqBy hPairConditionIdentity hLatticeIff_8 hLatticeIff_7 filterInProof_54 hβ
  obtain ⟨toAffinePoint_50, hMulLeLam⟩ := mulIdentity_203 hF hLatticeIff_8 hLatticeIff_7 hAlgebraMapIdentity_9
  have hRenameInjectiveDistinct : ca' * τ (cbImpl * detInProof_2 X (f.τ a) / caImpl) / addGt_14 ≠ 0 :=
    div_ne_zero (mul_ne_zero hCoeffDistinct ((map_ne_zero τ).2 filterInProof_54)) hCoeffDistinct_2
  have hμ' : ca' * τ (cbImpl * detInProof_2 X (f.τ a) / caImpl) / addGt_14 ∈
      multipliersInProof (periodPair_3 (f.τ ((s : L →+* L).comp a))) (periodPair_3 (f.τ ((s : L →+* L).comp b))) := by
    change ∀ ω ∈ (periodPair_3 (f.τ ((s : L →+* L).comp a))).lattice, _ * ω ∈
      (periodPair_3 (f.τ ((s : L →+* L).comp b))).lattice
    intro dimInProof_29 hSubalgebraIdentity_6
    obtain ⟨ω₁, hω₁, h1⟩ := (hAddGtLatticeIff_2 _).1 (hAlgebraMapIdentity_9 _ ((hCaLatticeIff _).2 ⟨dimInProof_29, hSubalgebraIdentity_6, rfl⟩))
    convert hω₁ using 1
    rw [div_mul_eq_mul_div, div_eq_iff hCoeffDistinct_2]
    linear_combination h1
  obtain ⟨Z, hZImpl, hEb_2⟩ := nullConditionIdentity_2 hμ' hRenameInjectiveDistinct
  obtain ⟨k, rfl⟩ := hgen Z hZImpl
  have hSubmoduleMatrixIdentity_7 := zMod_268 hX hPairConditionIdentity hca hcb hLatticeIff_9 rfl hΨ hSingleIdentityDivisibility getDInProof_2
  have hγ : τ (cbImpl * detInProof_2 X (f.τ a) / caImpl) =
      addGt_14 * detInProof_2 (k • X') (f.τ ((s : L →+* L).comp a)) / ca' := by
    rw [hEb_2]
    field_simp
  have hZModIdentity_68 := zMod_268 hZImpl hLatticeIff_7 hCoeffDistinct hCoeffDistinct_2 hAddGtLatticeIff_2 hγ hMulLeLam hPointIdentity_3 hPointIdentity_2
  have key : ∀ v, eb' ((comapAlgebraMap_12 • f.S s b) *ᵥ (X.map ((↑) : ℤ → ZMod p) *ᵥ v)) =
      eb' ((k • X').map ((↑) : ℤ → ZMod p) *ᵥ ((hHj • f.S s a) *ᵥ v)) := by
    intro v
    calc eb' ((comapAlgebraMap_12 • f.S s b) *ᵥ (X.map ((↑) : ℤ → ZMod p) *ᵥ v))
        = toAffinePoint_11 (τ : ℂ →+* ℂ) (hmapImpl b) (evalIdentity (X.map ((↑) : ℤ → ZMod p) *ᵥ v)) := by
          rw [hPointIdentity_2, getDInProof_2, hSb]
      _ = toAffinePoint_11 (τ : ℂ →+* ℂ) (hmapImpl b) (Ψ (singleIdentity v)) := by rw [hSubmoduleMatrixIdentity_7]
      _ = toAffinePoint_50 (toAffinePoint_11 (τ : ℂ →+* ℂ) (hmapImpl a) (singleIdentity v)) := hcomm Ψ toAffinePoint_50 hΨ hMulLeLam _
      _ = toAffinePoint_50 (ea' ((hHj • f.S s a) *ᵥ v)) := by rw [hPointIdentity_3, hSingleIdentityDivisibility, hIsRatBound]
      _ = eb' ((k • X').map ((↑) : ℤ → ZMod p) *ᵥ ((hHj • f.S s a) *ᵥ v)) := hZModIdentity_68 _
  have hmat : (comapAlgebraMap_12 • f.S s b) * X.map ((↑) : ℤ → ZMod p) =
      (k • X').map ((↑) : ℤ → ZMod p) * (hHj • f.S s a) := by
    ext i j
    have h := hbb'.1 (key (Pi.single j 1))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
    exact congrFun h i
  have hZModEqBy_12 : (k • X').map ((↑) : ℤ → ZMod p) = (k : ZMod p) • X'.map ((↑) : ℤ → ZMod p) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  have hMulIdentity_411 : comapAlgebraMap_12 * comapAlgebraMap_12 = 1 := by rcases hExpEqBy_3 with rfl | rfl <;> simp
  have hZModIdentity_70 : f.S s b * X.map ((↑) : ℤ → ZMod p) =
      (comapAlgebraMap_12 * hHj * k) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
    calc f.S s b * X.map ((↑) : ℤ → ZMod p)
        = (comapAlgebraMap_12 * comapAlgebraMap_12) • (f.S s b * X.map ((↑) : ℤ → ZMod p)) := by rw [hMulIdentity_411, one_smul]
      _ = comapAlgebraMap_12 • ((comapAlgebraMap_12 • f.S s b) * X.map ((↑) : ℤ → ZMod p)) := by rw [smul_mul_assoc, smul_smul]
      _ = comapAlgebraMap_12 • ((k • X').map ((↑) : ℤ → ZMod p) * (hHj • f.S s a)) := by rw [hmat]
      _ = (comapAlgebraMap_12 * hHj * k) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
          rw [hZModEqBy_12, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul]
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, (k₀ : ZMod p) = comapAlgebraMap_12 * hHj * k := by
    rcases hABound_6 with rfl | rfl <;> rcases hExpEqBy_3 with rfl | rfl
    exacts [⟨k, by ring⟩, ⟨-k, by push_cast; ring⟩, ⟨-k, by push_cast; ring⟩, ⟨k, by ring⟩]
  exact ⟨k₀, by rw [hk₀]; exact hZModIdentity_70⟩

end Corollaries.LargeModPImage
