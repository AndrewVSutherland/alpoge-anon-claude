module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.AlgOfSizeNeLog2
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.AlgebraicIndependentGtSucc
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LogElim

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.LiftCondition_4
open AbcStatement NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl Arithmetic.V.SchemeSetting Variety

private theorem subLeAdd_29 {X J B B' c N : ℝ} (h : X ≤ J + B) (hc : c ≤ N) (hB : 0 ≤ B') :
    X - N - B ≤ J - c + B' := by
  linarith

private theorem subLeAdd_24 {X J B B' c : ℝ} (h : X ≤ J - c + B) (hB : 0 ≤ B') :
    X - B ≤ J - c + B' := by
  linarith

private theorem addBound_269 {S A B C Y E₀ D PadEtaleLamMvPolynomialMvPowerData : ℝ} (hS : S = A + B - C) (hSYImpl : S ≤ Y + (E₀ + D))
    (hE : E₀ + (D + C) ≤ PadEtaleLamMvPolynomialMvPowerData) : A + B ≤ Y + PadEtaleLamMvPolynomialMvPowerData := by
  linarith

theorem hgoodFinrank (hPL : NumberFieldPlaceCondition) (hbal : NumberFieldDimCondition) (hMulDistinct_2 : RankDimCondition)
    (hFE : NumberFieldCharZeroCondition) (hCF : NumberFieldAffineOpensCondition_2) {G : ℕ → ℕ} (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G)
    (errInProof_16 : PrimeWittVectorCondition G) (hBC : NumberFieldPointCondition G) (hCr : NumberFieldBasisCondition_9 G) (analyticAtInProof_74 : NumberFieldGermCondition_4 G)
    (independentInProof_3 : PairAlgOfSizeCondition G) (independentInProof_2 : NumberFieldGermCondition_2 G) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ} (flatAlgebraMap : PairNumberFieldCondition_3 e err)
    {E : ℕ → ℕ → ℕ} {NormedFieldValuationMaxPadicAlgCl : ℕ → ℕ → ℝ → ℝ} (hE : ∀ g d, G (arithmeticLiftCondition_4 G e g d) ≤ E g d)
    (realInProof_64 : ∀ g d (L : ℝ), 0 ≤ L → err (arithmeticLiftCondition_3 G g) d L +
      (d * G (arithmeticLiftCondition_2 G g) + 2 * d * Real.log (G (arithmeticLiftCondition_2 G g)).factorial) ≤ NormedFieldValuationMaxPadicAlgCl g d L) :
    NumberFieldDimCondition_4 E NormedFieldValuationMaxPadicAlgCl := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  have hgood := mulLePow_3 hG
  obtain ⟨h1, hFinrank_4, hpos, hPowEqLeRfl_3, hab, he2Impl, hFinrank_6⟩ := powLeLog hG e g (finrank ℚ F)
  have hgzImpl := hgood (arithmeticLiftCondition_4 G e g (finrank ℚ F))
  have naturalInProof_39 := hE g (finrank ℚ F)
  have hG1Impl := hgood (arithmeticLiftCondition_2 G g)
  have hgg := hgood g
  have hLeAddLeftIdentity_3 : G g ≤ arithmeticLiftCondition_2 G g :=
    (hG.1 (Nat.le_of_succ_le hgg)).trans ((hG.1 (hG.1 (Nat.le_of_succ_le hgg))).trans hFinrank_4)
  have hqs : q + s ≤ g := h𝒜.1
  have hU : ∀ i, ∃ x, x ∈ (𝒜.U i).1 := fun i => ⟨P.pt, hP i⟩
  obtain ⟨z, hzPImpl, hgen⟩ := errInProof_16 k V q s 𝒜 F P (hP 0)
  rcases hgen (arithmeticLiftCondition_4 G e g (finrank ℚ F)) (sizeBound_2 (by omega) h𝒜) with hx | hz
  · exact Or.inl (exceptionalInProof naturalInProof_39 hx)
  have hMulIdentity_13 : ∀ b ≤ arithmeticLiftCondition_4 G e g (finrank ℚ F), AlgOfSizeCondition b 𝒜.τ z := fun b hb =>
    liftCondition_20 hb hz
  rcases hBC g k V q s 𝒜 h𝒜 F P hP with hx | hbest
  · exact Or.inl (exceptionalInProof (by omega) hx)
  obtain ⟨aevalEqPolynomial, hderImpl⟩ := (hbal k V 𝒜.τ 𝒜.independent).2
  have hxc := pairIdentity_5 𝒜 aevalEqPolynomial
  have hLeTransIdentity_46 : ∀ b f, AlgOfSize b 𝒜.τ f → AlgOfSize b ((pairInProof_4 𝒜 aevalEqPolynomial).x ∘ dimInProof_9 𝒜) f := by
    intro b f hf
    rw [hxc]
    exact hf
  have hxg : ∀ b, AlgOfSizeCondition b 𝒜.τ z → AlgOfSizeCondition b ((pairInProof_4 𝒜 aevalEqPolynomial).x ∘ dimInProof_9 𝒜) z := by
    intro b hb
    rw [hxc]
    exact hb
  have hcomp : z.val ∘ (pairInProof_4 𝒜 aevalEqPolynomial).x ∘ dimInProof_9 𝒜 = P.value ∘ 𝒜.τ := by
    funext i
    rw [← hzPImpl]
    exact congrArg z.val (congrFun hxc i)
  have hxe : ∀ b, Exceptional b (z.val ∘ (pairInProof_4 𝒜 aevalEqPolynomial).x ∘ dimInProof_9 𝒜) →
      Exceptional b (P.value ∘ 𝒜.τ) := by
    intro b hb
    rw [hcomp] at hb
    exact hb
  rcases independentInProof_2 (arithmeticLiftCondition_2 G g) (pairInProof_4 𝒜 aevalEqPolynomial) (dimInProof_9 𝒜) (q + 1) s m 𝒜.t a σ
      (pairDim_2 h𝒜 h1 aevalEqPolynomial) (by omega) hA.1 (by omega)
      (fun i j => hLeTransIdentity_46 _ _ <| algOfSize (by omega) (h𝒜.2 i j))
      (fun i => ⟨fNeZero (hU i) (ha i).1,
        hLeTransIdentity_46 _ _ <| algOfSize (by omega) (ha i).2⟩)
      (fun l => hLeTransIdentity_46 _ _ <| algOfSize (by omega) (hσ l)) hA.2.1
      (algebraicIndependentGtSucc_2 hA)
      (fun i O hO l => powMemO_3 hA 𝒜 (ha i).1 O hO l) F z
      (hxg _ (hMulIdentity_13 _ hFinrank_6)) with hx | carrierInProof_15
  · exact Or.inl (exceptionalInProof (by omega) (hxe _ hx))
  rcases flatAlgebraMap (arithmeticLiftCondition_3 G g) (pairInProof_4 𝒜 aevalEqPolynomial) (dimInProof_9 𝒜)
      (pairDim_2 h𝒜 (by omega) aevalEqPolynomial) (pairDim 𝒜 aevalEqPolynomial hderImpl) F z
      (hxg _ (hMulIdentity_13 _ he2Impl))
      with hx | hsum
  · exact Or.inl (exceptionalInProof (by omega) (hxe _ hx))
  right
  intro c T D h hc hD
  rw [← hzPImpl]
  have hb : ∀ (w : Place F) j, w.norm (z.val (𝒜.t (c w) j)) ≤
      w.bound (factorial (arithmeticLiftCondition_2 G g)) := by
    intro w j
    rw [hzPImpl]
    exact (hbest w (c w) (hc w) j).trans (boundBound_4 hPL w hLeAddLeftIdentity_3)
  have hzG : AlgOfSizeCondition (G g) 𝒜.τ z := hMulIdentity_13 _ (by omega)
  have hValueNonneg_22 : ∀ i, z.val (κ i) ≠ 0 := fun i =>
    (valuationNeZero hG hS 𝒜.independent hzG (hκ i).2 (fNeZero (hU i) (hκ i).1)).2.2.2
  have hConstantCoeffEqZero : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have expInProof_152 : z.val φ ≠ 0 := (valuationNeZero hG hS 𝒜.independent hzG hφ hConstantCoeffEqZero).2.2.2
  have listHeightLog : ∀ w : T, z.val (h w) ≠ 0 := fun w =>
    (valuationNeZero hG hS 𝒜.independent hzG (hD w).2.2
      (fNeZero (hU _) (hD w).2.1)).2.2.2
  obtain ⟨hfin, hSupportIdentity⟩ := logElimEqPlace hPL (fun i => z.val (κ i)) hValueNonneg_22 (z.val φ) expInProof_152 c T
    (fun w => z.val (h w)) listHeightLog (factorial (G (arithmeticLiftCondition_2 G g)))
  have hframesInProof := hPL F
  have hLogNonneg : ∀ (w : Place F) N, 0 ≤ Real.log (w.bound N) := fun w N =>
    Real.log_nonneg (hframesInProof.2.1 w N 1).1
  have hPlaceEqBy : ∀ (w : Place F) {ι : Type} (u : ι → F), normNormFinrank w u ≤ w.logNorm := by
    intro w ι u
    unfold normNormFinrank
    split
    · exact le_rfl
    · exact (hframesInProof.2.1 w 1 1).2.2.1
  have key := hsum (logElim (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w))
    (factorial (G (arithmeticLiftCondition_2 G g)))) hfin (fun w => by
      by_cases hw : w ∈ T
      · obtain ⟨u, hu, hJImpl, hle⟩ := algOfSizeNeLog_2 hG hS hCr analyticAtInProof_74 𝒜 h𝒜 aevalEqPolynomial hderImpl hK hφ (hκ (c w))
          (hU (c w)) (hD ⟨w, hw⟩).1 (hD ⟨w, hw⟩).2 z (hMulIdentity_13 _ hFinrank_6) w (hb w)
        refine ⟨u, fun i => hLeTransIdentity_46 _ _ <| algOfSize (by omega) (hu i), hJImpl, ?_⟩
        simp only [logElim, hw, ↓reduceDIte, ↓reduceIte]
        exact subLeAdd_29 hle (hPlaceEqBy w _) (hLogNonneg w _)
      · obtain ⟨u, hu, hJImpl, hle⟩ := algOfSizeNeLog hMulDistinct_2 hFE hCF hG hS independentInProof_3 𝒜 h𝒜 aevalEqPolynomial hderImpl hK hφ
          (hκ (c w)) (hU (c w)) z (hMulIdentity_13 _ hFinrank_6) w (hb w)
        refine ⟨u, fun i => hLeTransIdentity_46 _ _ <| algOfSize (by omega) (hu i), hJImpl, ?_⟩
        simp only [logElim, hw, ↓reduceDIte, ↓reduceIte, mul_one, sub_zero]
        exact subLeAdd_24 hle (hLogNonneg w _))
  have hH0 : 0 ≤ logHeight (z.val ∘ (pairInProof_4 𝒜 aevalEqPolynomial).x) := by
    refine logHeightNonneg hPL _ 0 ?_
    change z.val ((pairInProof_4 𝒜 aevalEqPolynomial).x 0) = 1
    rw [(pairInProof_4 𝒜 aevalEqPolynomial).x_zero]
    simp only [Arithmetic.V.PointImpl.val]
    split
    · exact map_one z.φ
    · exact absurd (one_mem _) ‹_›
  have hfin2 := sLeAdd_2 hH0 hpos hab (carrierInProof_15 c hb) key
  have hL : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hFinrankIdentity_30 := realInProof_64 g (finrank ℚ F) _ hL
  have hR : (((factorial (G (arithmeticLiftCondition_2 G g)) : ℕ+) : ℕ) : ℝ) = ((G (arithmeticLiftCondition_2 G g)).factorial : ℝ) :=
    rfl
  rw [hR] at hSupportIdentity
  exact addBound_269 hSupportIdentity hfin2 hFinrankIdentity_30

end Arithmetic.CompleteVarieties.LiftCondition_4
