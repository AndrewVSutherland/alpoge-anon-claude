module
public import P.ThetaIntegralModels.JacobianMinorPatches.FractionRingRedCondition
public import P.ThetaIntegralModels.JacobianMinorPatches.AlgebraMapMapNeZeroIff

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.IsNoetherianRingCharZeroCondition

open MvPolynomial PDerivationLifts Matrix Arithmetic.CharZeroOpensCondition MinorPatches

def coordInProof_16 {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : OpenFrameMemberRedData R K g}
    {k : Type} [Field k] {ρ : F.NumberFieldFinrankCondition k} {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T]
    (P : RedAlgebraAlgebraMapEqData ρ h T) (b : Fin g) (c : F.carrierInProof_3) : submoduleLeSum (localizationAwayMap K h) F.coord :=
  letI := P.algebra
  P.subgroupGtArithmeticAction.derivationInProof_7 b (valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin c) *
    ((valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin c)⁻¹ : (submoduleLeSum (localizationAwayMap K h) F.coord)ˣ)

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : OpenFrameMemberRedData R K g}

private theorem updateRowIdentity_2 {L : Type} [CommRing L] (M : Matrix (Fin g) (Fin g) L) (a : Fin g)
    (x : Fin g → L) : (M.updateRow a x).det = ∑ j, x j * (M.updateRow a (Pi.single j 1)).det := by
  rw [det_eq_sum_mul_adjugate_row _ a]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [adjugate_apply, updateRow_idem, updateRow_self]

private theorem isUnitExpBound {B : Type} [CommRing B] [Algebra R B] [Algebra B K] (π : GenData F B)
    (a : Fin g) : IsUnit (π.expBound a) := by
  unfold GenData.expBound arithmeticAbelianHeights_10
  split_ifs
  exacts [isUnit_one, π.isUnitDenCoord]

def matrixInProof_856 {B : Type} [CommRing B] [Algebra R B] [Algebra B K] (π : GenData F B) :
    Matrix (Fin g) (Fin g) K :=
  fun a j => π.denCoord.polynomialMvPolynomial_7 π.base a j / algebraMap B K (π.expBound a)

private theorem algebraMapEqMatrix_4 {B E : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : GenData F B) (ι : E → F.carrierInProof_4) (e : E) (a : Fin g) :
    algebraMap B K (algebraMapMinor π ι e a) = ∑ j, matrixInProof_856 π a j * F.carrierInProof_2 (ι e) j := by
  obtain ⟨u, hu⟩ := isUnitExpBound π a
  have hw : algebraMap B K (Ring.inverse (π.expBound a)) = (algebraMap B K (π.expBound a))⁻¹ := by
    rw [← hu, Ring.inverse_unit]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  have hm : algebraMap R K (F.minor (Function.update π.base a (ι e))) = π.denCoord.volume *
      ((Matrix.of fun i j => F.carrierInProof_2 (π.base i) j).updateRow a (F.carrierInProof_2 (ι e))).det := by
    rw [IsScalarTower.algebraMap_apply R B K, ← π.evalIdentity_15, π.denCoord.hAlgebraMapEqVolume, π.hDenCoordIdentity_2]
    congr 2
    ext i j
    by_cases hi : i = a
    · subst hi
      simp
    · simp [hi]
  rw [algebraMapMinor, map_mul, hw, ← IsScalarTower.algebraMap_apply, hm, updateRowIdentity_2,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [matrixInProof_856, DerivDerivationVolumeMinorData.polynomialMvPolynomial_7, π.hDenCoordIdentity_2]
  ring

private theorem finset_sum_derivation_apply {B S ι : Type} [CommRing B] [CommRing S] [Algebra B S]
    (s : Finset ι) (f : ι → Derivation B S S) (z : S) : (∑ j ∈ s, f j) z = ∑ j ∈ s, f j z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

private theorem letIInProof_64 {k : Type} [Field k] {ρ : F.NumberFieldFinrankCondition k} {h : R} {T : Type} [CommRing T]
    [Algebra ρ.Red T] (P : RedAlgebraAlgebraMapEqData ρ h T) (a : Fin g) (z : submoduleLeSum (localizationAwayMap K h) F.coord) :
    (letI := P.algebra; (P.subgroupGtArithmeticAction.derivationInProof_7 a z : K)) = ∑ j, matrixInProof_856 P.patch a j * F.deriv j z := by
  letI := P.algebra
  have h1 := P.standard.2.2.2.2.2.2 a z
  have hw : algebraMap (localizationAwayMap K h) K (P.patch.expBound a) ≠ 0 := ((isUnitExpBound P.patch a).map _).ne_zero
  simp only [DerivDerivationVolumeMinorData.field, finset_sum_derivation_apply, Derivation.smul_apply,
    P.patch.deriv_eq, smul_eq_mul] at h1
  simp only [matrixInProof_856, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff hw, mul_comm, h1]

private theorem intermediateFieldMembership {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
    (D : Derivation ℤ S S) (s : Set S) (hb : ∀ b, D (algebraMap B S b) ∈ Algebra.adjoin B s)
    (hs : ∀ x ∈ s, D x ∈ Algebra.adjoin B s) : ∀ z ∈ Algebra.adjoin B s, D z ∈ Algebra.adjoin B s := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap b => exact hb b
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private def derivationInProof_37 {B : Type} [CommRing B] [Algebra B K] (A : Subalgebra B K)
    (D : Derivation ℤ K K) (hA : ∀ z ∈ A, D z ∈ A) : Derivation ℤ A A where
  toFun z := ⟨D (z : K), hA _ z.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' n x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' x y := Subtype.ext (by simp [D.leibniz])

private theorem mulEqV {L : Type} [Field L] (A M N v : Matrix (Fin g) (Fin g) L)
    (hN : N = M * Aᵀ) (hdetImpl : IsUnit N.det) : Aᵀ * (N⁻¹ * (M * v * Mᵀ) * (N⁻¹)ᵀ) * A = v := by
  have h1 : Aᵀ * (N⁻¹ * M) = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_assoc, ← hN, nonsing_inv_mul _ hdetImpl]
  calc Aᵀ * (N⁻¹ * (M * v * Mᵀ) * (N⁻¹)ᵀ) * A = (Aᵀ * (N⁻¹ * M)) * v * (Aᵀ * (N⁻¹ * M))ᵀ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = v := by rw [h1]; simp

private theorem mulIdentity_1344 {L : Type} [CommRing L] (A v : Matrix (Fin g) (Fin g) L)
    (x y : Fin g → L) : (A *ᵥ y) ⬝ᵥ (v *ᵥ (A *ᵥ x)) = y ⬝ᵥ ((Aᵀ * v * A) *ᵥ x) := by
  rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, mulVec_mulVec,
    mulVec_mulVec, Matrix.mul_assoc]

private theorem sumIdentity_469 {L : Type} [CommRing L] (A v : Matrix (Fin g) (Fin g) L)
    (x y : Fin g → L) : ∑ a, ∑ b, v a b * ((∑ l, A b l * x l) * (∑ j, A a j * y j)) =
      ∑ j, ∑ l, (Aᵀ * v * A) j l * (x l * y j) := by
  have h1 : ∑ a, ∑ b, v a b * ((∑ l, A b l * x l) * (∑ j, A a j * y j)) =
      (A *ᵥ y) ⬝ᵥ (v *ᵥ (A *ᵥ x)) := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ j, ∑ l, (Aᵀ * v * A) j l * (x l * y j) = y ⬝ᵥ ((Aᵀ * v * A) *ᵥ x) := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h1, h2, mulIdentity_1344]

private theorem mulIdentity_1350 {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
    (D : Derivation B S S) (u u' : Sˣ) :
    D u * ↑u⁻¹ - D u' * ↑u'⁻¹ = D (↑u * ↑u'⁻¹) * (↑u' * ↑u⁻¹) := by
  have h1 : D (↑u'⁻¹ : S) = -(↑u'⁻¹ : S) ^ 2 * D u' := by
    have := D.leibniz_of_mul_eq_one (a := (↑u'⁻¹ : S)) (b := ↑u') (by simp)
    simpa [smul_eq_mul] using this
  rw [D.leibniz, h1, smul_eq_mul, smul_eq_mul]
  have hu : (u : S) * ↑u⁻¹ = 1 := u.mul_inv
  have hu' : (u' : S) * ↑u'⁻¹ = 1 := u'.mul_inv
  linear_combination (D u' * ↑u'⁻¹ * (↑u * ↑u⁻¹) - D u * ↑u⁻¹) * hu' + (D u' * ↑u'⁻¹) * hu

private theorem coordEqMatrix {k : Type} [Field k] {ρ : F.NumberFieldFinrankCondition k} {h : R} {T : Type} [CommRing T]
    [Algebra ρ.Red T] (P : RedAlgebraAlgebraMapEqData ρ h T) (b : Fin g) (c : F.carrierInProof_3) :
    (coordInProof_16 P b c : K) = ∑ l, matrixInProof_856 P.patch b l *
      (F.deriv l (F.coord c / F.coord F.origin) / (F.coord c / F.coord F.origin)) := by
  letI := P.algebra
  show (P.subgroupGtArithmeticAction.derivationInProof_7 b (valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin c) : K) *
    (F.coord F.origin / F.coord c) = _
  rw [letIInProof_64, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  show matrixInProof_856 P.patch b l * F.deriv l (F.coord c / F.coord F.origin) * (F.coord F.origin / F.coord c) = _
  rw [div_eq_mul_inv _ (F.coord c / F.coord F.origin), inv_div]
  ring

theorem letIAlgebra (h₁ : MatrixDetCondition_20) (h₂ : FrameMemberCondition) : RedDenCondition := by
  intro R K E Θ _ _ _ _ g F ι Λ k _ ρ h T _ _ _ _ P hg hh ⟨o, ho⟩ hHrankHform
  letI := P.algebra
  refine ⟨{ η := algebraMapMinor P.patch ι, det_eq := ?_, ℓ := coordInProof_16 P, sub_mem := ?_, matrixDim_3 := ?_ }, rfl⟩
  · intro I
    rw [hHrankHform.2.1 I]
    exact h₁ R K g F (localizationAwayMap K h) P.patch hg (ι ∘ I)
  · intro b c c'
    have hlc := P.standard.2.2.1
    have key := mulIdentity_1350 (P.subgroupGtArithmeticAction.derivationInProof_7 b) (valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin c)
      (valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin c')
    change P.subgroupGtArithmeticAction.red (coordInProof_16 P b c) - P.subgroupGtArithmeticAction.red (coordInProof_16 P b c') ∈ P.subgroupGtArithmeticAction.overlap c c'
    rw [← map_sub, show coordInProof_16 P b c - coordInProof_16 P b c' = _ from key, map_mul]
    refine Subalgebra.mul_mem _ ?_ ?_
    · have hx : ((valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin c : submoduleLeSum (localizationAwayMap K h) F.coord) *
          ↑(valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin c')⁻¹) ∈ P.subgroupGtArithmeticAction.liftedAlgebraHsurj c' := by
        rw [hlc]
        exact Algebra.subset_adjoin ⟨c, by simp⟩
      convert P.subgroupGtArithmeticAction.hChartLeOverlap_2 c c' (P.subgroupGtArithmeticAction.hChartMembership_2 b c' _ (P.subgroupGtArithmeticAction.hRedMemGrade c' _ hx)) using 1
      exact (P.subgroupGtArithmeticAction.hFieldEqRed b _).symm
    · have hy : ((valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin c' : submoduleLeSum (localizationAwayMap K h) F.coord) *
          ↑(valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin c)⁻¹) ∈ P.subgroupGtArithmeticAction.liftedAlgebraHsurj c := by
        rw [hlc]
        exact Algebra.subset_adjoin ⟨c', by simp⟩
      exact P.subgroupGtArithmeticAction.hChartLeOverlap c c' (P.subgroupGtArithmeticAction.hRedMemGrade c _ hy)
  · intro f i
    obtain ⟨v, d, hd₁, hd₂, hd₃, hPowEqHstep, hPatch⟩ := hHrankHform.2.2 f i
    have hle : localizationAwayMap K (F.den o) ≤ localizationAwayMap K h := (algebraMapMapNeZeroIff R K F.injective h hh).2 _ ho
    have hjacImpl : algebraMap R K (F.jacobian f) ≠ 0 := fun e =>
      ρ.hRedNeZero f (by rw [F.injective (e.trans (map_zero _).symm), map_zero])
    have hbase : ∀ c (b : localizationAwayMap K h), d c (algebraMap (localizationAwayMap K h) K b) =
        algebraMap (localizationAwayMap K h) K ((P.patch.partDerivative f).part i b) :=
      fun c => h₂ R K g F (localizationAwayMap K h) P.patch f i (d c) hjacImpl (hd₁ c)
    have hsub : ∀ c, ∀ w ∈ chartImpl (localizationAwayMap K (F.den o)) F.coord c, w ∈ chartImpl (localizationAwayMap K h) F.coord c := by
      intro c w hw
      induction hw using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨a', rfl⟩ := hx
        exact chartMembership F.coord a' c
      | algebraMap b => exact Subalgebra.algebraMap_mem (chartImpl (localizationAwayMap K h) F.coord c) (⟨b, hle b.2⟩ : localizationAwayMap K h)
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    have hchart : ∀ c a, d c (F.coord a / F.coord c) ∈ chartImpl (localizationAwayMap K h) F.coord c :=
      fun c a => hsub c _ (hd₂ o c a)
    have hdescInProof : ∀ c, ∀ z ∈ submoduleLeSum (localizationAwayMap K h) F.coord, d c z ∈ submoduleLeSum (localizationAwayMap K h) F.coord := by
      intro c
      refine intermediateFieldMembership (B := localizationAwayMap K h) (d c) _ (fun b => ?_) ?_
      · rw [hbase]
        exact Subalgebra.algebraMap_mem _ _
      · rintro _ ⟨⟨a, b⟩, rfl⟩
        have e : F.coord a / F.coord b = F.coord a / F.coord c * (F.coord b / F.coord c)⁻¹ := by
          rw [inv_div, div_mul_div_cancel₀ (F.valueNeZero_16 c)]
        have hT : ∀ x y, F.coord x / F.coord y ∈ submoduleLeSum (localizationAwayMap K h) F.coord := subsetAdjoinMem_2 _ _
        have hD : ∀ x, d c (F.coord x / F.coord c) ∈ submoduleLeSum (localizationAwayMap K h) F.coord :=
          fun x => chartBound _ _ c (hchart c x)
        have hI : (F.coord b / F.coord c)⁻¹ ∈ submoduleLeSum (localizationAwayMap K h) F.coord := by
          rw [inv_div]
          exact hT c b
        show d c (F.coord a / F.coord b) ∈ submoduleLeSum (localizationAwayMap K h) F.coord
        rw [e, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem (hT a c) (mul_mem (neg_mem (pow_mem hI 2)) (hD b))) (mul_mem hI (hD a))
    have hcoe : ∀ a c, (((valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin a *
        (valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin c)⁻¹ : (submoduleLeSum (localizationAwayMap K h) F.coord)ˣ) :
          submoduleLeSum (localizationAwayMap K h) F.coord) : K) = F.coord a / F.coord c := fun a c => by
      show F.coord a / F.coord F.origin * (F.coord F.origin / F.coord c) = _
      exact div_mul_div_cancel₀ (F.valueNeZero_16 _)
    have infinitePlaceInProof_41 : ∀ c, ∀ x ∈ chartImpl (localizationAwayMap K h) F.coord c, ∃ w ∈ subalgebraInProof_24 (localizationAwayMap K h)
        (valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin) c, (w : K) = x := by
      intro c x hx
      have hmapImpl : chartImpl (localizationAwayMap K h) F.coord c ≤ (subalgebraInProof_24 (localizationAwayMap K h)
          (valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin) c).map (submoduleLeSum (localizationAwayMap K h) F.coord).val := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨a, rfl⟩
        exact ⟨_, Algebra.subset_adjoin ⟨a, rfl⟩, hcoe a c⟩
      obtain ⟨w, hw, rfl⟩ := Subalgebra.mem_map.1 (hmapImpl hx)
      exact ⟨w, hw, rfl⟩
    let d' : F.carrierInProof_3 → Derivation ℤ (submoduleLeSum (localizationAwayMap K h) F.coord) (submoduleLeSum (localizationAwayMap K h) F.coord) :=
      fun c => derivationInProof_37 (submoduleLeSum (localizationAwayMap K h) F.coord) (d c) (hdescInProof c)
    let ArithmeticActionDenCondition : Matrix (Fin g) (Fin g) K := Matrix.of fun i j => F.carrierInProof_2 (P.patch.base i) j
    let mulIdentityEqMatrix : Matrix (Fin g) (Fin g) (localizationAwayMap K h) :=
      Matrix.of fun i a => algebraMapMinor P.patch id (P.patch.base i) a
    have hEvalEqMatrix : IsUnit mulIdentityEqMatrix.det := by
      rw [h₁ R K g F (localizationAwayMap K h) P.patch hg P.patch.base, ← P.patch.evalIdentity_15]
      exact P.patch.isUnitDenCoord
    have extInProof_15 : mulIdentityEqMatrix.map (algebraMap (localizationAwayMap K h) K) = ArithmeticActionDenCondition * (matrixInProof_856 P.patch)ᵀ := by
      ext i a
      simp only [Matrix.map_apply, Matrix.of_apply, mulIdentityEqMatrix, ArithmeticActionDenCondition, Matrix.mul_apply, transpose_apply]
      rw [algebraMapEqMatrix_4]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hinv : (mulIdentityEqMatrix⁻¹).map (algebraMap (localizationAwayMap K h) K) = (mulIdentityEqMatrix.map (algebraMap (localizationAwayMap K h) K))⁻¹ := by
      refine (inv_eq_right_inv ?_).symm
      rw [← Matrix.map_mul, mul_nonsing_inv _ hEvalEqMatrix, Matrix.map_one _ (map_zero _) (map_one _)]
    let XB : Matrix (Fin g) (Fin g) (localizationAwayMap K h) := fun i i' =>
      ⟨F.carrierInProof_2 (P.patch.base i) ⬝ᵥ v *ᵥ F.carrierInProof_2 (P.patch.base i'), hle (hPowEqHstep o _ _)⟩
    have hX : XB.map (algebraMap (localizationAwayMap K h) K) = ArithmeticActionDenCondition * v * ArithmeticActionDenConditionᵀ := by
      ext i i'
      show F.carrierInProof_2 (P.patch.base i) ⬝ᵥ v *ᵥ F.carrierInProof_2 (P.patch.base i') = _
      simp only [ArithmeticActionDenCondition, Matrix.mul_apply, transpose_apply, Matrix.of_apply, dotProduct, mulVec,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    let v' : Matrix (Fin g) (Fin g) (localizationAwayMap K h) := mulIdentityEqMatrix⁻¹ * XB * (mulIdentityEqMatrix⁻¹)ᵀ
    have hv' : (matrixInProof_856 P.patch)ᵀ * v'.map (algebraMap (localizationAwayMap K h) K) * matrixInProof_856 P.patch = v := by
      have hMapMatrixNeMatrix : IsUnit (mulIdentityEqMatrix.map (algebraMap (localizationAwayMap K h) K)).det := by
        have := hEvalEqMatrix.map (algebraMap (localizationAwayMap K h) K)
        rw [RingHom.map_det] at this
        exact this
      rw [show v'.map (algebraMap (localizationAwayMap K h) K) = (mulIdentityEqMatrix.map (algebraMap (localizationAwayMap K h) K))⁻¹ *
          (ArithmeticActionDenCondition * v * ArithmeticActionDenConditionᵀ) * ((mulIdentityEqMatrix.map (algebraMap (localizationAwayMap K h) K))⁻¹)ᵀ by
        simp only [v', Matrix.map_mul, transpose_map, hinv, hX]]
      rw [extInProof_15] at hMapMatrixNeMatrix ⊢
      exact mulEqV _ ArithmeticActionDenCondition _ v rfl hMapMatrixNeMatrix
    have hℓ := coordEqMatrix P
    refine ⟨v', d', fun c b => Subtype.ext (hbase c b), fun c z hz => ?_, fun c z => ?_, fun a e e' => ?_⟩
    · change z ∈ P.subgroupGtArithmeticAction.liftedAlgebraHsurj c at hz
      change d' c z ∈ P.subgroupGtArithmeticAction.liftedAlgebraHsurj c
      rw [P.standard.2.2.1] at hz ⊢
      refine intermediateFieldMembership (d' c) _ (fun b => ?_) ?_ z hz
      · rw [show d' c (algebraMap _ _ b) = algebraMap _ _ ((P.patch.partDerivative f).part i b) from
          Subtype.ext (hbase c b)]
        exact Subalgebra.algebraMap_mem _ _
      · rintro _ ⟨a, rfl⟩
        obtain ⟨w, hw, hwz⟩ := infinitePlaceInProof_41 c _ (hchart c a)
        have hDistBound_9 : d' c ((valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin a *
            (valInvSubtype (localizationAwayMap K h) F.valueNeZero_16 F.origin c)⁻¹ : (submoduleLeSum (localizationAwayMap K h) F.coord)ˣ) :
              submoduleLeSum (localizationAwayMap K h) F.coord) = w := by
          refine Subtype.ext ?_
          show d c _ = _
          rw [hwz]
          exact congrArg (d c) (hcoe a c)
        rw [hDistBound_9]
        exact hw
    · apply Subtype.ext
      have hOriginIdentity : P.subgroupGtArithmeticAction.origin = F.origin := P.standard.2.2.2.2.2.1
      show d c (z : K) = ((d' P.subgroupGtArithmeticAction.origin z - ∑ a, ∑ b,
        v' a b • (coordInProof_16 P b c * P.subgroupGtArithmeticAction.derivationInProof_7 a z) : submoduleLeSum (localizationAwayMap K h) F.coord) : K)
      rw [hOriginIdentity, hd₃ c z]
      push_cast
      congr 1
      rw [← hv', ← sumIdentity_469]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      show _ = algebraMap (localizationAwayMap K h) K (v' a b) * ((coordInProof_16 P b c : K) * (P.subgroupGtArithmeticAction.derivationInProof_7 a z : K))
      rw [hℓ b c, letIInProof_64]
      rfl
    · have hη : ∀ e, (algebraMap (localizationAwayMap K h) K) ∘ algebraMapMinor P.patch ι e =
          matrixInProof_856 P.patch *ᵥ F.carrierInProof_2 (ι e) :=
        fun e => funext fun a => algebraMapEqMatrix_4 P.patch ι e a
      have algebraMapInProof_147 : ∀ w : Fin g → localizationAwayMap K h, (algebraMap (localizationAwayMap K h) K) ∘ (v' *ᵥ w) =
          v'.map (algebraMap (localizationAwayMap K h) K) *ᵥ ((algebraMap (localizationAwayMap K h) K) ∘ w) :=
        fun w => funext fun a => RingHom.map_mulVec _ _ _ _
      apply P.patch.injective
      show algebraMap (localizationAwayMap K h) K (2 ^ g * algebraMap R (localizationAwayMap K h) (Λ.t a) ^ 2 *
          (algebraMapMinor P.patch ι e ⬝ᵥ v' *ᵥ algebraMapMinor P.patch ι e')) =
        algebraMap (localizationAwayMap K h) K (∑ c, algebraMap R (localizationAwayMap K h) (Λ.R a e e' c) *
          (P.patch.partDerivative f).part i (algebraMap R (localizationAwayMap K h) (Λ.t c)))
      rw [map_mul, map_mul, map_pow, map_pow, map_ofNat, RingHom.map_dotProduct, algebraMapInProof_147, hη, hη,
        mulIdentity_1344, hv', ← IsScalarTower.algebraMap_apply, hPatch a e e', map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← hbase F.origin, ← IsScalarTower.algebraMap_apply]

end Arithmetic.AbelianHeights.ThetaNullHeight.IsNoetherianRingCharZeroCondition
