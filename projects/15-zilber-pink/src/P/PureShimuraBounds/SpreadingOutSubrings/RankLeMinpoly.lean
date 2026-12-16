import P.PureShimuraBounds.SpreadingOutSubrings.NRow

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections.P
open Matrix Finset Complex Filter Topology PureShimura.L
open GaloisActionOnPoints (HasDerivAtCondition)
open matrixInProof_3 (idealEqFinrank DepTauCardDepData)
open GradedRingModels (AlgebraicNumbersImpl subgroupInProof SubgroupMatRangeMatData)
variable {D : Dt} {K : HasDerivAtCondition D} {μ : IdealMembershipIsOpenIsCompactData K} {n N : ℕ} {c c' : LstSubgroupCondition μ n} {A A' F : Type} [CommRing A] [CommRing A'] [CommRing F]
  {P : RangeIsAlgClosedCondition A N n} {P' : RangeIsAlgClosedCondition A' N n} {𝓔 matrixInProof_988 : Matrix (Fin N) (Fin D.n) μ.M}

theorem pullAlgebraMap {φ : A →+* μ.M} (re : Real c P φ 𝓔) {α : FlipCondition D.n ℚ} (h : D.Hom D α) (u : IsUnit (idealEqFinrank α).det) {π} (p : μ.SubalgebraAbsoluteValueCondition α π) :
    Real (pull c u p) P ((π : μ.M →+* μ.M).comp φ) (𝓔.map π * (idealEqFinrank α).map (algebraMap ℂ μ.M)) := by
  obtain ⟨Y, e⟩ := mulEqOne_19 re.lie.1
  have l : ∀ x, (idealEqFinrank α).map (algebraMap ℂ μ.M) * ad D.L μ.M x = ad D.L μ.M ((idealEqFinrank α).map (algebraMap ℂ μ.M) *ᵥ x) *
      (idealEqFinrank α).map (algebraMap ℂ μ.M) := by
    have := continuousIdentity_2 h.1 ((algebraMap ℂ μ.M).comp (Rat.castHom ℂ))
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    exact this
  refine ⟨fun b => ⟨congrArg π (re.co b).1, fun a => (congrArg π ((re.co b).2.1 a)).trans (derivationIdentity_11 _ _).symm, ?_, ?_⟩,
    rankEqN (X := (idealEqFinrank α)⁻¹.map (algebraMap ℂ μ.M) * Y.map π) ?_, fun x => ?_⟩
  · rw [pullEqRow, ← (re.co b).2.2.1, ← vecMul_vecMul]
    exact congrArg (· ᵥ* _) (funext fun k => ((π : μ.M →+* μ.M).map_vecMul _ _ k).symm)
  · refine (mulEqAdd_9 (((pull c u p).δ b).restrictScalars ℤ) _ _).trans ?_
    rw [show ((idealEqFinrank α).map (algebraMap ℂ μ.M)).map (((pull c u p).δ b).restrictScalars ℤ) = 0 from Matrix.ext fun _ _ =>
      ((pull c u p).δ b).map_algebraMap _, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc]
    exact congrArg (· * _) ((Matrix.ext fun _ _ => derivationIdentity_11 _ _ : _ = (𝓔.map (c.δ b)).map π).trans
      ((congrArg (·.map π) (re.co b).2.2.2).trans Matrix.map_mul))
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (Y.map π), ← Matrix.map_mul, mul_nonsing_inv _ u,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  · have := continuousIdentity_2 re.lie.2 (π : μ.M →+* μ.M) ((idealEqFinrank α).map (algebraMap ℂ μ.M) *ᵥ x)
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    rw [Matrix.mul_assoc, l, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mulVec_mulVec]
    exact congrArg (· * _) this

theorem sumIdentity_398 (j : Fin n) (r : MatrixMvPolynomialCondition D.n μ.M) : c'.δ j ∘ r = ∑ i, c'.δ j (c.t i) • c.δ i ∘ r :=
  funext fun k => by rw [Finset.sum_apply]; exact sumIdentity_47 c c' j _
theorem addEqSum_6 (b : Fin n) : c'.row [] b = ∑ i, c.δ i (c'.t b) • c.row [] i :=
  funext fun k => by rw [Finset.sum_apply]; exact (c.ch _ _).trans (sum_congr rfl fun _ _ => mul_comm _ _)
variable {ψ : F →+* μ.M} {φ : A →+* F} {φ' : A' →+* F}
theorem mulIdentity_1286 (amInProof : P'.SubringLamCondition) (re : Real c P (ψ.comp φ) 𝓔) (instValuationSubring : Real c' P' (ψ.comp φ') matrixInProof_988)
    (s : ∀ i f, c.δ i (ψ f) ∈ ψ.range) (s' : ∀ i f, c'.δ i (ψ f) ∈ ψ.range) : ∃ e : FlipCondition N F, matrixInProof_988 = e.map ψ * 𝓔 := by
  let U : AddSubmonoid (MatrixMvPolynomialCondition D.n μ.M) := ⟨⟨{r | ∃ e : MatrixMvPolynomialCondition N F, r = (ψ ∘ e) ᵥ* 𝓔}, by
    rintro _ _ ⟨e, rfl⟩ ⟨e', rfl⟩
    exact ⟨e + e', (add_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_add ψ _ _).symm))⟩⟩,
    0, (zero_vecMul _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_zero ψ).symm))⟩
  have smImpl : ∀ a ∈ ψ.range, ∀ r ∈ U, a • r ∈ U := by
    rintro _ ⟨a, rfl⟩ _ ⟨e, rfl⟩
    exact ⟨a • e, (smul_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_mul ψ _ _).symm))⟩
  choose e he using uMembership_10 amInProof instValuationSubring U (fun a => smImpl _ ⟨_, rfl⟩) fun w b => by
    induction w with
    | nil => exact addEqSum_6 (c := c) b ▸ U.sum_mem fun i _ => smImpl _ ((instValuationSubring.co b).1 ▸ s i _) _ ⟨φ ∘ P.l i, (re.co i).2.2.1.symm⟩
    | cons j w ih =>
      refine (congrArg (· ∈ U) (sumIdentity_398 (c := c) j _)).mpr (U.sum_mem fun i _ => smImpl _ ((re.co i).1 ▸ s' j _) _ ?_)
      obtain ⟨e, he⟩ := ih
      choose f hf using fun k => s i (e k)
      refine (congrArg (· ∈ U) ((congrArg (c.δ i ∘ ·) he).trans (addIdentity_342 ((c.δ i).restrictScalars ℤ) _ 𝓔))).mpr
        (U.add_mem ⟨f, congrArg (· ᵥ* 𝓔) (funext hf).symm⟩ ⟨e ᵥ* (P.Γ i).map φ, (congrArg _ (re.co i).2.2.2).trans ?_⟩)
      exact (vecMul_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun k => (ψ.map_vecMul _ _ k).symm))
  exact ⟨of e, Matrix.ext fun i => congrFun (he i)⟩

theorem xIdentity_2 (auImpl : PureShimura.N.SubfieldCountableCondition) (jt : MvPolynomialSpanBoundCondition) (inj : Function.Injective ψ) (ok : P.SubringLamCondition) (amInProof : P'.SubringLamCondition) (re : Real c P (ψ.comp φ) 𝓔)
    (instValuationSubring : Real c' P' (ψ.comp φ') matrixInProof_988) {d : Fin n → Derivation ℤ F F} (s : ∀ i f, ψ (d i f) = c.δ i (ψ f))
    (s' : ∀ i f, c'.δ i (ψ f) ∈ ψ.range) : ∃ e, P.EncPrimrecCondition φ P' φ' d e ∧ matrixInProof_988 = e.map ψ * 𝓔 := by
  obtain ⟨e, he⟩ := mulIdentity_1286 amInProof re instValuationSubring (fun i f => ⟨_, s i f⟩) s'
  obtain ⟨e', heImpl⟩ := mulIdentity_1286 ok instValuationSubring re s' fun i f => ⟨_, s i f⟩
  obtain ⟨Y, hY⟩ := mulEqOne_19 re.lie.1
  obtain ⟨Y', hY'⟩ := mulEqOne_19 instValuationSubring.lie.1
  have t : ∀ i b, ψ (d i (φ' (P'.t b))) = c.δ i (c'.t b) := fun i b => (s i _).trans (congrArg _ (instValuationSubring.co b).1)
  have am : ∀ x, (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := continuousIdentity ψ _
  have am' : ∀ x, (P'.ad φ' x).map ψ = P'.ad (ψ.comp φ') (ψ ∘ x) := continuousIdentity ψ _
  have eyImpl : ∀ x, matrixInProof_988 *ᵥ Y *ᵥ (ψ ∘ x) = ψ ∘ (e *ᵥ x) := fun x => by
    rw [mulVec_mulVec, he, Matrix.mul_assoc, hY, mul_one, mapMatrixIdentity]
  have auxTerm : ∀ {ι κ : Type} {S T : Matrix ι κ F}, S.map ψ = T.map ψ → S = T := fun h => map_injective inj h
  refine ⟨e, ⟨fun i => ⟨fun a => inj ((s i _).trans ((re.co i).2.1 a).symm), fun a => inj ?_⟩, ⟨.of_mul_eq_one e'
    (auxTerm (overEqLift hY' ?_)), fun x => auxTerm (overEqLift hY ?_)⟩, inj.comp_left ?_, fun i => auxTerm (overEqLift hY ?_),
    auxTerm (overEqLift hY (Matrix.ext fun b => congrFun ?_))⟩, he⟩
  · rw [s, sumIdentity_47 c' c, map_sum]
    exact sum_congr rfl fun j _ => ((map_mul _ _ _).trans (congrArg₂ _ (t i j) ((instValuationSubring.co j).2.1 a))).symm
  · rw [Matrix.map_mul, Matrix.mul_assoc, ← heImpl, ← he, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  · have := re.lie.2 (Y *ᵥ (ψ ∘ x))
    rw [mulVec_mulVec, hY, one_mulVec] at this
    rw [Matrix.map_mul, Matrix.map_mul, am, am', Matrix.mul_assoc, Matrix.mul_assoc, ← this, ← Matrix.mul_assoc, ← he, instValuationSubring.lie.2, eyImpl]
  · obtain ⟨a0, a1⟩ := rowIdentity_11 ok re hY
    obtain ⟨b0Impl, b1Impl⟩ := rowIdentity_11 amInProof instValuationSubring hY'
    have := uMembershipMemSetOfEqEq amInProof instValuationSubring ((rowIdentity c' auImpl jt b0Impl b1Impl).2.2 (Y *ᵥ (ψ.comp φ ∘ P.h) - Y' *ᵥ (ψ.comp φ' ∘ P'.h)) fun u b l => by
      rw [dotProduct_sub]
      match u, l with
      | [], _ =>
        rw [b0Impl, addEqSum_6 (c := c) b]
        simp only [sum_dotProduct, smul_dotProduct, a0, smul_zero, sum_const_zero, sub_zero]
      | [i], _ =>
        have q : ∀ j, c.δ j ∘ c'.row [] b = ∑ a, (c.δ a (c'.t b) • c.row [j] a + c.δ j (c.δ a (c'.t b)) • c.row [] a) := fun j =>
          funext fun k => by
            rw [addEqSum_6 (c := c) b, Function.comp_apply, Finset.sum_apply, Finset.sum_apply, map_sum]
            exact sum_congr rfl fun a _ => ((c.δ j).leibniz _ _).trans (congrArg _ (mul_comm _ _))
        rw [b1Impl, show c'.row [i] b = _ from sumIdentity_398 (c := c) i (c'.row [] b)]
        simp only [q, sum_dotProduct, smul_dotProduct, add_dotProduct, a0, a1, smul_eq_mul, mul_zero, add_zero, mul_ite, mul_neg,
          mul_one, sum_ite_eq, mem_univ, if_true, sum_neg_distrib, ← sumIdentity_47 c c', c'.dt]
        split_ifs <;> simp)
    rw [mulVec_mulVec, instValuationSubring.lie.2, ← mulVec_mulVec, mulVec_sub matrixInProof_988, mulVec_mulVec _ matrixInProof_988 Y', hY', one_mulVec,
      show matrixInProof_988 *ᵥ Y *ᵥ (ψ.comp φ ∘ P.h) = ψ ∘ (e *ᵥ (φ ∘ P.h)) from eyImpl (φ ∘ P.h)] at this
    have q : ψ ∘ (e *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) = ψ ∘ (e *ᵥ (φ ∘ P.h)) - ψ.comp φ' ∘ P'.h := funext fun i => map_sub ψ _ _
    beta_reduce
    rw [mapMatrixIdentity, am', q]
    exact this
  · have a := mulEqAdd_9 ((c.δ i).restrictScalars ℤ) (e.map ψ) 𝓔
    rw [← he, show 𝓔.map ((c.δ i).restrictScalars ℤ) = _ from (re.co i).2.2.2] at a
    rw [Matrix.map_add _ (map_add ψ), Matrix.map_mul, Matrix.map_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← he,
      show (e.map (d i)).map ψ = (e.map ψ).map ((c.δ i).restrictScalars ℤ) from Matrix.ext fun _ _ => s i _,
      show (P'.isIntegralToSubring φ' (d i)).map ψ = ∑ j, c.δ i (c'.t j) • (P'.Γ j).map (ψ.comp φ') from Matrix.ext fun _ _ => by
        simp [RangeIsAlgClosedCondition.isIntegralToSubring, Matrix.sum_apply, t], Matrix.sum_mul]
    simp only [Matrix.smul_mul, fun j => (instValuationSubring.co j).2.2.2.symm]
    exact a.symm.trans (Matrix.ext fun p q => by rw [Matrix.sum_apply]; exact sumIdentity_47 c' c i _)
  · rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← he]
    exact (instValuationSubring.co b).2.2.1.trans ((addEqSum_6 (c := c) b).trans ((sum_congr rfl fun i _ =>
      congrArg₂ _ (t i b).symm (re.co i).2.2.1.symm).trans (vecMul_eq_sum _ _).symm))

theorem surjectiveInProof_8 {T : subgroupInProof} (va : FiniteDimensionalFinrankCondition_2) {g : T.G} {π} (p : PbImpl g π) : Function.Surjective π := fun f =>
  let ⟨π', q, _⟩ := (va T).2.1 g⁻¹
  ⟨π' f, T.φ.injective (by
    obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective T.R (T.φ f)
    rw [p, q, ← e, map_div₀, map_div₀, isFractionRingRingEquivOfRingEquivEq, isFractionRingRingEquivOfRingEquivEq, isFractionRingRingEquivOfRingEquivEq, isFractionRingRingEquivOfRingEquivEq]
    simp [← AlgEquiv.mul_apply, ← map_mul])⟩

theorem injRingHom (auImpl : PureShimura.N.SubfieldCountableCondition) (va : FiniteDimensionalFinrankCondition_2) (jt : MvPolynomialSpanBoundCondition) : SubalgebraSubringCondition_2 :=
    fun T D o m K μ ψ N n a a' c c' A A' P P' 𝓔 matrixInProof_988 g π π' _ ok amInProof _ _ s re instValuationSubring p p' e => by
  obtain ⟨_, -, h, -⟩ := (o.inj.2 _).1 ⟨g, rfl⟩
  have := pullAlgebraMap instValuationSubring h (isUnitMat g) p'
  rw [show RingHom.comp _ _ = ψ.comp (π.comp A'.subtype) from RingHom.ext fun f => (e f).symm] at this
  exact xIdentity_2 auImpl jt ψ.injective ok amInProof re this (fun i f => (s i f).1) fun i => (surjectiveInProof_8 va p).forall.2 fun f =>
    ⟨π (a'.d i f), by rw [e, e, (s i f).2]; exact (derivationIdentity_11 _ _).symm⟩

theorem rLePow {φ : A' →+* μ.M} {ι : A →+* A'} {𝒬} (up : P.mvPolynomialInProof_6 ι 𝒬 P') (re : Real c P' φ 𝓔) : Real c P (φ.comp ι) 𝓔 :=
  let ⟨_, primrecGtUnpair, wittVector, _, hNLeT_2⟩ := up
  ⟨fun b => ⟨(congrArg φ (hNLeT_2 b).1).symm.trans (re.co b).1, fun a => (congrArg φ ((hNLeT_2 b).2.2 a)).symm.trans ((re.co b).2.1 _),
    (primrecGtUnpair ▸ (re.co b).2.2.1 :), ((hNLeT_2 b).2.1 ▸ (re.co b).2.2.2 :)⟩, re.lie.1, fun x => (re.lie.2 x).trans (by
      simp only [RangeIsAlgClosedCondition.ad, wittVector]; rfl)⟩
theorem mulIdentity_912 {φ : A →+* μ.M} (ok : P.SubringLamCondition) (re : Real c P φ 𝓔) {π : μ.M →+* μ.M} {G : FlipCondition D.n μ.M} (fx : ∀ f, π (φ f) = φ f)
    (h : ∀ w b, (π ∘ c.row w b) ᵥ* G = c.row w b) : 𝓔.map π * G = 𝓔 := Matrix.ext fun i => congrFun (uMembership_10 ok re
  ⟨⟨{r | (π ∘ r) ᵥ* G = r}, fun {r r'} (a : _ = _) (b : _ = _) => show _ = _ by
    rw [show π ∘ (r + r') = π ∘ r + π ∘ r' from funext fun _ => map_add π _ _, add_vecMul, a, b]⟩, show _ = _ by
      rw [show π ∘ (0 : MatrixMvPolynomialCondition D.n μ.M) = 0 from funext fun _ => map_zero π, zero_vecMul]⟩ (fun f r (a : _ = _) => show _ = _ by
        rw [show π ∘ (φ f • r) = φ f • π ∘ r from funext fun _ => by simp [fx], smul_vecMul, a]) h i)
theorem mapMatrixMulIdentity {s : DepTauCardDepData} {P : RangeIsAlgClosedCondition A s.N n} {ε : A →+* A'} {g} (h : matrixSubmoduleZMod P ε g) (σ : A' →+* F) : matrixSubmoduleZMod P (σ.comp ε) (g.map σ) :=
  ⟨h.1.map σ.mapMatrix, fun x => by
    have := continuousIdentity_2 h.2.1 σ x
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    exact this, by
    have := congrArg (·.map σ) h.2.2
    simp only [Matrix.map_mul, RangeIsAlgClosedCondition.ad, continuousIdentity, matrixMembershipIdentity] at this
    exact this⟩

theorem rankLeMinpoly (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (lieClosure : PureShimura.F.LieClosureCondition) (va : FiniteDimensionalFinrankCondition_2) (morSubalgebraEndGt : ModelSequenceOfBlowupsCondition_2) (jt : MvPolynomialSpanBoundCondition) (nn : SubsemiringDepCoprimeCondition) (fr : SubringAddSubgroupCondition) : ContinuousUncurryCondition :=
    fun D s l H ν 𝒬 E₀ sh coeffEqSign T o m K μ ψ a c x L P 𝓔 prodEqZero coeffIffRange axImpl hL ok re => by
  have r := coeffIffRange x axImpl
  have hy := r.1
  obtain ⟨⟨computableInProof_147, lieLeNorm⟩, ⟨𝒟, i2Impl⟩, -⟩ := sh.inv
  replace lieLeNorm := fun g => (lieLeNorm ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 computableInProof_147.factorial_ne_zero)⟩ g).1
  obtain ⟨X, hX⟩ := mulEqOne_19 coeffEqSign.2.1.1
  obtain ⟨S, hS⟩ := morSubalgebraEndGt _ _ L P ∅ ok
  have pt : ∀ y, c.CoeffEvalCondition y → (∀ f : S, ψ f.1 ∈ μ.O y) → IsUnit (𝓔 * X.map (algebraMap ℂ μ.M)).det ∧ ∀ Q ∈ 𝒬, ∀ j, ∃ z,
      subringInProof_10 μ y ((constantCoeffEqAdd (Int.castRingHom _) (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ Q).coeff j) z ∧ (D.FiniteDimensionalStarCondition y → IsAlgebraic ℚ z) := fun y r h => by
    obtain ⟨η, e⟩ := (μ.hom y r.1).1
    let B := (μ.O y).toSubring.comap (ψ.comp L.subtype)
    obtain ⟨P₁, hSubtypeSubtype, up⟩ := hS B B.subtype Subtype.val_injective (fun f p => ⟨⟨f, h ⟨f, p⟩⟩, rfl⟩) fun i f =>
      ⟨⟨_, (congrArg (· ∈ μ.O y) ((re.co i).2.1 f)).mpr ((r.2 i).2 _ f.2)⟩, rfl⟩
    obtain ⟨ε, hε⟩ : ∃ ε : B →+* ℂ, ∀ f, μ.val y (ψ f.1) = ε f :=
      ⟨η.toRingHom.comp (((ψ.comp L.subtype).comp B.subtype).codRestrict (μ.O y) fun f => f.2), fun f => (e ⟨_, f.2⟩).symm⟩
    obtain ⟨p, ⟨g, k, m, gi, q⟩, -⟩ := fr D s l H ν 𝒬 E₀ sh coeffEqSign K μ c B P₁ _ 𝓔 y ε hSubtypeSubtype (rLePow up re) r fun f => ⟨f.2, hε f⟩
    have q' : g * (𝓔.map (μ.val y) * X) = k := by rw [← Matrix.mul_assoc, q, Matrix.mul_assoc, hX, mul_one]
    have d := right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne (q' ▸ ((isUnit_iff_isUnit_det _).1 ((lieLeNorm k).1 m).1.1).ne_zero))
    obtain ⟨u, w⟩ := (SubringMatrixCondition_7.mul r.1 (S' := 𝓔.map (μ.val y)) (fun i j => ⟨p i j, rfl⟩) (.const r.1 X)).fderivIdentity r.1 d
    obtain ⟨W, w1Impl, w2Impl⟩ := lift r.1 w e
    refine ⟨u, fun Q a j => ⟨(constantCoeffEqAdd (Int.castRingHom ℂ) g Q).coeff j, ?_, fun cm => ?_⟩⟩
    · rw [← mul_nonsing_inv_cancel_right _ g d.isUnit, q', mulIdentity_71, ((lieLeNorm k).1 m).2 Q a, mvPolynomialIdentity_43, ← w1Impl, ← w2Impl,
        RingHom.ext_int (Int.castRingHom μ.M) ((μ.O y).val.toRingHom.comp (Int.castRingHom _)),
        RingHom.ext_int (Int.castRingHom ℂ) (η.toRingHom.comp (Int.castRingHom _)), ← mvPolynomialIdentity_50, ← mvPolynomialIdentity_50, MvPolynomial.coeff_map,
        MvPolynomial.coeff_map]
      exact ⟨Subtype.property _, (e _).symm⟩
    obtain ⟨x, rfl⟩ := o.im.1.ge r.1
    have addBound_2 : Countable AlgebraicNumbersImpl.toSubfield :=
      ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ AlgebraicNumbersImpl) => mem_algebraicClosure_iff.1 a).to_subtype
    have b : _ ∈ algebraicClosure AlgebraicNumbersImpl ℂ := mem_algebraicClosure_iff.2 ((a2 _ addBound_2).2.1 ((constantCoeffEqAdd (Int.castRingHom ℂ) g Q).coeff j)
      ((𝒟.finite_toSet.image fun δ => (constantCoeffEqAdd (Int.castRingHom ℂ) (idealEqFinrank δ * g) Q).coeff j).countable.mono (by
        rintro _ ⟨σ, f, rfl⟩
        have g' := mapMatrixMulIdentity gi σ.toRingHom
        rw [show σ.toRingHom.comp ε = ε from RingHom.ext fun b => f _ (mem_algebraicClosure_iff.2
          (prodEqZero.cm x cm _ _ ((prodEqZero.val _ _ _).2 ⟨b.2, hε b⟩)))] at g'
        have u := (isUnit_iff_isUnit_det _).1 gi.1
        obtain ⟨δ, p, k, m, t⟩ := i2Impl (g.map σ.toRingHom * g⁻¹) ⟨g'.1.mul (isUnit_nonsing_inv_iff.2 gi.1), fun z => by
          obtain ⟨z, rfl⟩ := mulVec_surjective_iff_isUnit.2 gi.1 z
          refine gi.1.mul_right_cancel ?_
          rw [← sh.hasFDerivAtIdentity.1, mul_assoc _ _ g, ← gi.2.1, mulVec_mulVec, mul_assoc _ _ g, ← mul_assoc, nonsing_inv_mul_cancel_right _ _ u,
            g'.2.1]⟩
        refine ⟨δ, p, Eq.trans (congrArg (fun x : MvPolynomial (Fin s.N) ℂ => x.coeff j) ?_)
          (MvPolynomial.coeff_map σ.toRingHom (constantCoeffEqAdd (Int.castRingHom ℂ) g Q) j)⟩
        rw [mvPolynomialIdentity_50, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom ℂ), ← nonsing_inv_mul_cancel_right _ (g.map _) u, t,
          mul_assoc, mulIdentity_71 _ k, ((lieLeNorm k).1 m).2 Q a, mvPolynomialIdentity_43])))
    rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at b
    obtain ⟨z, b⟩ := b
    exact b ▸ mem_algebraicClosure_iff.1 z.2
  have lm := fMembership_12 prodEqZero hL
  obtain ⟨u, p0⟩ := pt _ r fun f => lm f
  have nb := ((filterUpwardsSelfMemNhdsWithin r).and (eventuallyAllSubringMem hy fun f : S => lm f)).mono fun y h => (pt y h.1 h.2).2
  have y1Impl := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ u)
  have w : (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * 𝓔 = E₀.map (algebraMap ℂ μ.M) := by
    refine (congrArg _ (ext_of_mulVec_single fun j => ?_)).trans (Matrix.nonsing_inv_mul_cancel_left _ _ u)
    rw [Matrix.mul_assoc, ← Matrix.map_mul, ← mulVec_mulVec]
    refine uMembershipMemSetOfEqEq ok re fun w b => sub_eq_zero.1 ((dotProduct_sub _ _ _).symm.trans (Eq.trans (congrArg _ (funext fun i => ?_))
      ((jt D K μ _ c).1 (Pi.single j 1 - (X * E₀) *ᵥ Pi.single j 1) ((coeffEqSign.2.1.2.2.1 _).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hX, Matrix.one_mul, sub_self])) w b)))
    simp only [mulVec_single_one, Function.comp_apply, Pi.sub_apply, map_sub, Pi.single_apply, apply_ite (algebraMap ℂ μ.M),
      map_one, map_zero]
    rfl
  generalize (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ = W at p0 nb y1Impl w
  suffices ∀ Q ∈ 𝒬, ∃ τ, MvPolynomial.map (ψ.comp L.subtype) τ = constantCoeffEqAdd (Int.castRingHom _) W Q by
    choose! τ h using this
    exact ⟨τ, fun Q a => by rw [← mvPolynomialIdentity_43, h Q a, ← mulIdentity_71, w]⟩
  refine fun Q q => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => ?_
  obtain ⟨j, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
  obtain ⟨k, z, g, f, li, ⟨i, g0Impl⟩, h⟩ := powerSeriesExpand prodEqZero hL (fun _ : Unit => (constantCoeffEqAdd (Int.castRingHom _) W Q).coeff j) fun _ =>
    ⟨(p0 Q q j).choose_spec.1.1, fun γ p π t => (MvPolynomial.coeff_map (π : μ.M →+* μ.M) (constantCoeffEqAdd (Int.castRingHom _) W Q) j).symm.trans
      (congrArg (fun x : MvPolynomial (Fin s.N) μ.M => x.coeff j) (by
      have fx := fun f : L => pullSubringEq prodEqZero va p t ((hL _).1 f.2).choose_spec
      obtain ⟨β, b1Impl, b2Impl⟩ := prodEqZero.subMembership γ p
      have e : 𝓔.map (π : μ.M →+* μ.M) * (idealEqFinrank (o.mat γ)).map (algebraMap ℂ μ.M) = 𝓔 := mulIdentity_912 ok re fx
        (rowIdentity_5 (isUnitMat γ) t fun b => (re.co b).1 ▸ fx _)
      have e' : W.map (π : μ.M →+* μ.M) * 𝓔 = (E₀ * AutomorphicForms.adjoinEqA D β).map (algebraMap ℂ μ.M) := by
        rw [← e, ← Matrix.mul_assoc, ← Matrix.map_mul, w, b2Impl, Matrix.map_mul]
        exact congrArg₂ _ (Matrix.ext fun _ _ => π.commutes _) (Matrix.ext fun _ _ => congrArg (algebraMap ℂ μ.M) (Rat.cast_intCast _))
      have n := congrArg (MvPolynomial.map (algebraMap ℂ μ.M)) (nn D s l H ν 𝒬 E₀ sh coeffEqSign β b1Impl Q q)
      rw [mvPolynomialIdentity_50, mvPolynomialIdentity_50, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _), ← e', ← w] at n
      rw [mvPolynomialIdentity_50, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _), ← mul_one (W.map _), ← y1Impl, ← Matrix.mul_assoc, mulIdentity_71, n,
        ← mulIdentity_71, Matrix.mul_assoc, y1Impl, mul_one]))⟩
  replace nb := nb.mono fun y h => h Q q j
  generalize (constantCoeffEqAdd (Int.castRingHom _) W Q).coeff j = t at h nb
  have e : t * ψ (g i) + -ψ (f i ()) = 0 := ((μ.hom _ hy).2.2.2 _ (add_mem (mul_mem (nb.self_of_nhdsWithin hy).choose_spec.1.1
    (lm _)) (neg_mem (lm _)))).2.2.2.2.1 (charpolyIdentity lieClosure (by
      filter_upwards [nb, eventuallyAllSubringMem hy fun i => lm (g i), eventuallyAllSubringMem hy fun i => lm (f i ()), self_mem_nhdsWithin] with y ⟨v, t1, t2⟩ p p' m
      have ev := fun i => (t1.mul m ⟨p i, rfl⟩).add m (subringInProof_10.existsCharZeroIsAlgClosed m ⟨p' i, rfl⟩)
      refine ⟨padicIntDistinct K.toMatrixIsOpenConvexIsConnectedData m ((μ.hom y m).2.2.2 _ (ev i).1).2.2.2.1, fun cm => (ev i).2.trans ?_⟩
      obtain ⟨x, rfl⟩ := o.im.1.ge m
      have al := fun g (p : ψ g ∈ μ.O (o.pr x)) => mem_algebraicClosure_iff.2 (prodEqZero.cm x cm g _ ((prodEqZero.val _ _ _).2 ⟨p, rfl⟩))
      refine congrArg Subtype.val (Fintype.linearIndependent_iff.1 li (fun i => ⟨_, add_mem (mul_mem
        (mem_algebraicClosure_iff.2 (t2 cm)) (al _ (p i))) (neg_mem (al _ (p' i)))⟩) ((sum_congr rfl fun i _ => mul_comm _ _).trans
          ((subringInProof_10.mprInProof m (fun i => (ev i).smul m (z i)) univ).2.symm.trans ?_)) i)
      simp only [smul_add, smul_neg, sum_add_distrib, sum_neg_distrib, ← mul_smul_comm, ← mul_sum, h (), add_neg_cancel]
      exact (subringInProof_10.aevalIff m).2))
  exact ⟨f i () * ⟨_, mulEqOne_42 prodEqZero hL va _ g0Impl⟩, ((map_mul ψ _ _).trans (congrArg _ (map_inv₀ ψ _))).trans
    (by rw [← add_neg_eq_zero.1 e, mul_inv_cancel_right₀ fun z : ψ (g i) = 0 => g0Impl (by rw [z]; exact (subringInProof_10.aevalIff hy).2)])⟩

end PureShimura.IntegralLieConnections.P
