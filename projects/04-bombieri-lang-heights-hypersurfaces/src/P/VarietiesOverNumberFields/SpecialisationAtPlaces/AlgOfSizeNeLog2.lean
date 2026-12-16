module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.SupportOneDim
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.AlgOfSize
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.ValuationBound
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.ArithmeticLiftCondition
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.AlgebraicIndependentGtSucc

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.LiftCondition_4
open AbcStatement NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
  Arithmetic.V.SchemeSetting Variety

variable {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ}

private theorem divEqMulInvMulMemMem_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G) {n : ℕ}
    {K F : Type} [Field K] [CharZero K] [Field F] {y : Fin n → K} (hy : AlgebraicIndependent ℚ y)
    {z : PointImpl K F} {g : ℕ} (hz : AlgOfSizeCondition (G g) y z) {a b : K} (ha : AlgOfSize g y a)
    (hb : AlgOfSize g y b) (ha0 : a ≠ 0) (hb0Impl : b ≠ 0) :
    a / b ∈ z.A ∧ z.val (a / b) = z.val a / z.val b := by
  obtain ⟨haAImpl, -, -, -⟩ := valuationNeZero hG hS hy hz ha ha0
  obtain ⟨-, hMem_21, hbv, -⟩ := valuationNeZero hG hS hy hz hb hb0Impl
  rw [div_eq_mul_inv]
  exact ⟨z.A.mul_mem haAImpl hMem_21, by rw [algebraMapInProof_2 z haAImpl hMem_21, hbv, div_eq_mul_inv]⟩

private theorem gBound_8 {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) :
    g ≤ arithmeticLiftCondition_2 G g ∧ G (G g) ≤ arithmeticLiftCondition_2 G g ∧ G (G (G g)) ≤ arithmeticLiftCondition_2 G g ∧
      G g ≤ G (arithmeticLiftCondition_2 G g) := by
  obtain ⟨h1, h2, -⟩ := powLeLog hG (fun _ _ => 0) g 0
  have h3 := mulLePow_3 hG (G (G g))
  exact ⟨by omega, by omega, h2, hG.1 (by omega)⟩

theorem algOfSizeNeLog (hMulDistinct_2 : RankDimCondition) (hFE : NumberFieldCharZeroCondition) (hCF : NumberFieldAffineOpensCondition_2)
    {G : ℕ → ℕ} (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G) (independentInProof_3 : PairAlgOfSizeCondition G) {g : ℕ}
    (𝒜 : V.Atlas q s) (h𝒜 : 𝒜.CardNatAbsCondition g) (aevalEqPolynomial : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (hderImpl : ∀ a b, aevalEqPolynomial b (𝒜.τ a) = if a = b then 1 else 0) {K : V.Divisor} {φ κ : V.K}
    {i : Fin (q + 1)} (hK : K.RegAtEqnCondition (φ • dimInProof_4 𝒜.τ)) (hφ : AlgOfSize g 𝒜.τ φ)
    (hκ : 𝒜.GroundMvPolynomialMonicDownData g K i κ) (hU : ∃ x, x ∈ (𝒜.U i).1) {F : Type} [Field F] [NumberField F]
    (z : PointImpl V.K F) (hz : AlgOfSizeCondition (G (arithmeticLiftCondition_2 G g)) 𝒜.τ z) (w : Place F)
    (hb : ∀ j, w.norm (z.val (𝒜.t i j)) ≤ w.bound (factorial (arithmeticLiftCondition_2 G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, AlgOfSize (G (arithmeticLiftCondition_2 G g)) 𝒜.τ (u l)) ∧
      (pairInProof_4 𝒜 aevalEqPolynomial).matrixDet u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ)) ≤
        Real.log (w.norm (z.val ((pairInProof_4 𝒜 aevalEqPolynomial).matrixDet u))) - normNormFinrank w (z.val ∘ u) +
          Real.log (w.bound (factorial (G (arithmeticLiftCondition_2 G g)))) := by
  obtain ⟨hg1, liftInProof_38, -, hFInProof⟩ := gBound_8 hG g
  have hConstantCoeffEqZero : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have hValueNonneg_22 : κ ≠ 0 := fNeZero hU hκ.1
  have hsize : AlgOfSize (G (G g)) 𝒜.τ (κ / φ) :=
    (algOfSize_43 hG hS 𝒜.independent hκ.2 hφ hφ).1
  have hvalImpl :=
    (divEqMulInvMulMemMem_2 hG hS 𝒜.independent (liftCondition_20 hFInProof hz) hκ.2 hφ hValueNonneg_22 hConstantCoeffEqZero).2
  obtain ⟨u, hu, hJImpl, hle⟩ :=
    independentInProof_3 (arithmeticLiftCondition_2 G g) (pairInProof_4 𝒜 aevalEqPolynomial) (dimInProof_9 𝒜) s (𝒜.t i) (κ / φ)
    (pairDim_2 h𝒜 (powLeLog hG (fun _ _ => 0) g 0).1 aevalEqPolynomial)
    (pairDim 𝒜 aevalEqPolynomial hderImpl)
    (le_trans (by have := h𝒜.1; omega) hg1) (fun j => algOfSize hg1 (h𝒜.2 i j))
    (algOfSize liftInProof_38 hsize)
    (fun O hO => valuationBound_77 hFE hMulDistinct_2 hCF 𝒜 aevalEqPolynomial hderImpl hK hκ.1 hU O hO) F z w
    hz hb
  refine ⟨u, hu, hJImpl, ?_⟩
  rw [← hvalImpl]
  exact hle

theorem algOfSizeNeLog_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G) (hCr : NumberFieldBasisCondition_9 G)
    (analyticAtInProof_74 : NumberFieldGermCondition_4 G) {g : ℕ} (𝒜 : V.Atlas q s) (h𝒜 : 𝒜.CardNatAbsCondition g)
    (aevalEqPolynomial : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (hderImpl : ∀ a b, aevalEqPolynomial b (𝒜.τ a) = if a = b then 1 else 0)
    {K D : V.Divisor} {φ κ h : V.K} {i : Fin (q + 1)} (hK : K.RegAtEqnCondition (φ • dimInProof_4 𝒜.τ))
    (hφ : AlgOfSize g 𝒜.τ φ) (hκ : 𝒜.GroundMvPolynomialMonicDownData g K i κ) (hU : ∃ x, x ∈ (𝒜.U i).1)
    (hD : D.IsClosedPresheafCondition)
    (hh : 𝒜.GroundMvPolynomialMonicDownData g D i h) {F : Type} [Field F] [NumberField F] (z : PointImpl V.K F)
    (hz : AlgOfSizeCondition (G (arithmeticLiftCondition_2 G g)) 𝒜.τ z) (w : Place F)
    (hb : ∀ j, w.norm (z.val (𝒜.t i j)) ≤ w.bound (factorial (arithmeticLiftCondition_2 G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, AlgOfSize (arithmeticLiftCondition_2 G g) 𝒜.τ (u l)) ∧
      (pairInProof_4 𝒜 aevalEqPolynomial).matrixDet u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ * z.val h)) ≤
        Real.log (w.norm (z.val ((pairInProof_4 𝒜 aevalEqPolynomial).matrixDet u))) +
          Real.log (w.bound (factorial (G (arithmeticLiftCondition_2 G g)))) := by
  obtain ⟨hg1, liftInProof_38, hFinrank_4, hFInProof⟩ := gBound_8 hG g
  have hConstantCoeffEqZero : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have hValueNonneg_22 : κ ≠ 0 := fNeZero hU hκ.1
  have listHeightLog : h ≠ 0 := fNeZero hU hh.1
  have hMulIdentity_13 := liftCondition_20 hFInProof hz
  have hsize : AlgOfSize (G (G (G g))) 𝒜.τ (κ / φ * h) :=
    (algOfSize_43 hG hS 𝒜.independent hκ.2 hφ hh.2).2
  obtain ⟨hqA, hq⟩ := divEqMulInvMulMemMem_2 hG hS 𝒜.independent hMulIdentity_13 hκ.2 hφ hValueNonneg_22 hConstantCoeffEqZero
  obtain ⟨submoduleSubfield_5, -, -, -⟩ := valuationNeZero hG hS 𝒜.independent hMulIdentity_13 hh.2 listHeightLog
  have hvalImpl : z.val (κ / φ * h) = z.val κ / z.val φ * z.val h := by
    rw [algebraMapInProof_2 z hqA submoduleSubfield_5, hq]
  have hfr : KaehlerDifferentialCondition_2 (arithmeticLiftCondition_2 G g) 𝒜.τ aevalEqPolynomial (𝒜.t i) (κ / φ * h) :=
    arithmeticLiftCondition_5 (by have := mulLePow_3 hG (G g); omega)
      (hCr g k V q s 𝒜 aevalEqPolynomial K D φ κ h i h𝒜 hderImpl hU hK hκ.1 hD hh)
  obtain ⟨u, hu, hJImpl, hle⟩ :=
    analyticAtInProof_74 (arithmeticLiftCondition_2 G g) (pairInProof_4 𝒜 aevalEqPolynomial) (dimInProof_9 𝒜) s (𝒜.t i) (κ / φ * h)
    (pairDim_2 h𝒜 (powLeLog hG (fun _ _ => 0) g 0).1 aevalEqPolynomial)
    (pairDim 𝒜 aevalEqPolynomial hderImpl)
    (le_trans (by have := h𝒜.1; omega) hg1) (fun j => algOfSize hg1 (h𝒜.2 i j))
    (algOfSize hFinrank_4 hsize) hfr F z w hz hb
  refine ⟨u, hu, hJImpl, ?_⟩
  rw [← hvalImpl]
  exact hle

end Arithmetic.CompleteVarieties.LiftCondition_4
