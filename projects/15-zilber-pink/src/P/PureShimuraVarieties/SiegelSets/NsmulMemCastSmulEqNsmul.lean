import P.SiegelModularVarieties.AnalyticZeroLoci.SubmoduleFieldHscalarCondition
import P.PureShimuraVarieties.HermitianSymmetricDomains.OneSymmTransSelf
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.Z.subringInProof
open Matrix PureShimura.Dt PureShimura.H PureShimura.L PureShimura.AdelicGaloisAction
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (totalDegreeEqAeval)
variable {n M q : ℕ} {D : Dt} {α β δ S : FlipCondition D.n ℚ} {γ : memPts D.n} {x y : MatrixMvPolynomialCondition D.n ℝ}

abbrev idealEqTop (n : ℕ) : FlipCondition n ℤ →+* FlipCondition n ℚ := (Int.castRingHom ℚ).mapMatrix
abbrev subringInProof_33 (n : ℕ) : Subring (FlipCondition n ℚ) := (idealEqTop n).range
theorem injectiveMatrix_6 : Function.Injective (idealEqTop n) := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective
theorem expSymIffSubring {A B : FlipCondition n ℤ} : expSym M A B ↔ ∃ S ∈ subringInProof_33 n, idealEqTop n A = idealEqTop n B + M • S := by
  refine ⟨fun h => ?_, fun ⟨_, ⟨S, s⟩, e⟩ i j => ?_⟩
  · choose S hS using h
    have : A = B + M • of S := Matrix.ext fun i j => (eq_add_of_sub_eq' (hS i j)).trans (congrArg _ (nsmul_eq_mul _ _).symm)
    exact ⟨_, ⟨of S, rfl⟩, by rw [this, map_add, map_nsmul]⟩
  · obtain rfl : A = B + M • S := injectiveMatrix_6 (by rw [e, map_add, map_nsmul, s])
    exact ⟨S i j, by rw [add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩
theorem subringMembership_19 {A : FlipCondition n ℚ} (h : ∀ i j, (A i j).den ∣ q) : q • A ∈ subringInProof_33 n := by
  choose c hc using h
  refine ⟨of fun i j => (A i j).num * c i j, Matrix.ext fun i j => ?_⟩
  change (((A i j).num * c i j : ℤ) : ℚ) = q • A i j
  rw [nsmul_eq_mul, hc i j]
  push_cast
  rw [← Rat.den_mul_eq_num]; ring
theorem denDvdQ_2 {A : FlipCondition n ℚ} (p : 0 < q) (h : q • A ∈ subringInProof_33 n) (i j) : (A i j).den ∣ q := by
  obtain ⟨B, e⟩ := h
  have : A i j = Rat.divInt (B i j) q := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (Nat.cast_ne_zero.2 p.ne'), mul_comm, ← nsmul_eq_mul]
    exact (congrFun₂ e i j).symm
  rw [this]
  exact Int.natCast_dvd_natCast.1 (Rat.den_dvd _ _)
theorem xEqY_4 {A B : FlipCondition n ℚ} (p : 0 < q) (h : q • A = q • B) : A = B :=
  (overEqLift p).1 (by rwa [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul])
theorem isUnitDet_4 (h : D.subsemiringDep D α) : IsUnit α.det := Ne.isUnit fun z =>
  ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (bijectiveSubsetMatrix h).1.2)).ne_zero
    (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))
theorem subsemiringDep_7 (u : IsUnit α.det) (h : MvPolynomialIsHomogeneousCondition D.L α) (m : ∀ y ∈ D.X, matrixInProof_4 α *ᵥ y ∈ D.X) : D.subsemiringDep D α :=
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 u)).trans (Fintype.card_fin _), rfl, h, m⟩
theorem mulIdentity_18 (α β : FlipCondition D.n ℚ) (y : MatrixMvPolynomialCondition D.n ℝ) : valuationStrictBound D (α * β) y = valuationStrictBound D α (valuationStrictBound D β y) :=
  (congrArg (· *ᵥ y) (mulIdentity_4 α β)).trans (mulVec_mulVec _ _ _).symm
theorem nIdentity_2 (y : MatrixMvPolynomialCondition D.n ℝ) : valuationStrictBound D 1 y = y := (congrArg (· *ᵥ y) matrixEqOne).trans (one_mulVec y)
theorem matrixEqArithmeticAction (γ : memPts D.n) : matrixInProof_4 (algebraMapIffMul γ) = idealIdentity ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem arithmeticActionIdentity_13 (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : valuationStrictBound D (algebraMapIffMul γ) y = arithmeticAction γ y := congrArg (· *ᵥ y) (matrixEqArithmeticAction γ)
theorem subsemiringDepMemOfEqOfMemMem (h : D.subsemiringDep D α) (m : y ∈ D.X) : valuationStrictBound D α y ∈ D.X := h.2.2.2 y m
theorem subsemiringDep_6 : D.subsemiringDep D 1 := subsemiringDep_7 (by simp) (fun x => by simp) fun y m => Set.mem_of_eq_of_mem (nIdentity_2 y) m
theorem subsemiringDep_2 (h : D.subsemiringDep D α) (h' : D.subsemiringDep D β) : D.subsemiringDep D (α * β) :=
  subsemiringDep_7 (by rw [det_mul]; exact (isUnitDet_4 h).mul (isUnitDet_4 h')) (MvPolynomialIsHomogeneousCondition.mul h.2.2.1 h'.2.2.1) fun y m => by
    change valuationStrictBound D _ y ∈ _
    rw [mulIdentity_18]; exact subsemiringDepMemOfEqOfMemMem h (subsemiringDepMemOfEqOfMemMem h' m)
theorem subsemiringDep_3 (h : D.subsemiringDep D α) : D.subsemiringDep D α⁻¹ :=
  subsemiringDep_7 (isUnit_nonsing_inv_det _ (isUnitDet_4 h)) (MvPolynomialIsHomogeneousCondition.fderivIdentity h.2.2.1 (mul_nonsing_inv _ (isUnitDet_4 h))) fun y m => by
    obtain ⟨z, a, rfl⟩ := (bijectiveSubsetMatrix h).2 m
    change valuationStrictBound D _ (valuationStrictBound D α z) ∈ _
    rwa [← mulIdentity_18, nonsing_inv_mul _ (isUnitDet_4 h), nIdentity_2]
theorem mulIdentity_509 (h : D.subsemiringDep D α) : αᵀ * isKillingDistinct D.L ℚ * α = isKillingDistinct D.L ℚ := MvPolynomialIsHomogeneousCondition.isKillingDistinct h.2.2.1 (mul_nonsing_inv _ (isUnitDet_4 h))
theorem ratLog (h : D.subsemiringDep D δ) (s : S ∈ subringInProof_33 D.n) (e : δ = 1 + M • S) : ∃ γ ∈ D.subMembership M, algebraMapIffMul γ = δ := by
  obtain ⟨B, rfl⟩ : δ ∈ subringInProof_33 D.n := by rw [e]; exact add_mem (one_mem _) (nsmul_mem s _)
  have k := congrArg det (mulIdentity_509 h)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (detNeZero D.mem), ← RingHom.map_det, ← map_mul] at k
  have k' : B.det * B.det = 1 := Int.cast_injective (α := ℚ) (k.trans Int.cast_one.symm)
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det B).2 ⟨⟨_, _, k', k'⟩, rfl⟩
  have mp : ∀ y : MatrixMvPolynomialCondition D.n ℤ, idealEqTop _ (ad D.L ℤ y) = ad D.L ℚ (zeroLocusGt y) := fun y =>
    Matrix.ext fun _ _ => by simp [ad, zeroLocusGt, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => injectiveMatrix_6 ?_, ?_⟩, expSymIffSubring.2 ⟨S, s, by rwa [map_one]⟩⟩, rfl⟩
  · rw [map_mul, map_mul, mp, mp, castInProof]
    exact h.2.2.1 _
  · rw [← funext (arithmeticActionIdentity_13 γ)]
    exact (Set.image_subset_iff.2 h.2.2.2).antisymm (bijectiveSubsetMatrix h).2
theorem subsemiringDep_4 (h : γ ∈ D.subMembership M) : D.subsemiringDep D (algebraMapIffMul γ) := (canonicalHeights D M).2 γ (((canonicalHeights D M).1 γ).1 h).1
theorem zModEqOne (h : γ ∈ D.subMembership M) : expSym M γ.1 1 := (((canonicalHeights D M).1 γ).1 h).2
theorem subMembershipMembership_2 {N : ℕ} (h : γ ∈ D.subMembership N) (c : expSym M γ.1 1) : γ ∈ D.subMembership M :=
  Subgroup.subset_closure ⟨(((canonicalHeights D N).1 γ).1 h).1, c⟩
theorem addSubgroupMembership (h : γ ∈ D.subMembership M) (m : y ∈ D.X) : arithmeticAction γ y ∈ D.X := arithmeticActionIdentity_13 γ y ▸ subsemiringDepMemOfEqOfMemMem (subsemiringDep_4 h) m
theorem addIdentity_85 {A : FlipCondition n ℤ} (h : expSym M A 1) : ∃ S ∈ subringInProof_33 n, idealEqTop n A = 1 + M • S := by simpa only [map_one] using expSymIffSubring.1 h
theorem valuationIdentity_10 (h : D.subsemiringDep D α) (a : q • α ∈ subringInProof_33 D.n) (a' : q • α⁻¹ ∈ subringInProof_33 D.n) (d : 3 * q ^ 2 ∣ M) {A : FlipCondition D.n ℤ} (c : expSym M A 1) :
    ∃ S ∈ subringInProof_33 D.n, α * idealEqTop _ A * α⁻¹ = 1 + 3 • S := by
  obtain ⟨S, s, e⟩ := addIdentity_85 c
  obtain ⟨k, rfl⟩ := d
  refine ⟨_, nsmul_mem (mul_mem (mul_mem a s) a') k, ?_⟩
  rw [e, mul_add, add_mul, mul_one, mul_nonsing_inv _ (isUnitDet_4 h)]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 2
  ring

theorem conclusionInProof : IsDomainIsIntegrallyClosedCondition := fun D q q0 => by
  obtain ⟨d, A, -, d0, hA, -⟩ := existsElimInl_2 (isKillingDistinct D.L ℚ)⁻¹ (isKillingDistinct D.L ℚ)⁻¹
  have LatticeSubmoduleCondition := Nat.mul_pos d0 q0
  have k1Impl : ∀ α, SubalgebraEndFilterRelData D q α → (d * q) • α ∈ subringInProof_33 D.n ∧ (d * q) • α⁻¹ ∈ subringInProof_33 D.n := fun α h => by
    obtain ⟨B, e⟩ := subringMembership_19 h.2
    refine ⟨by rw [mul_smul]; exact nsmul_mem (subringMembership_19 h.2) d, A * Bᵀ * isKillingDistinct D.L ℤ, ?_⟩
    rw [map_mul, map_mul, show idealEqTop _ A = d • (isKillingDistinct D.L ℚ)⁻¹ from hA.trans (Nat.cast_smul_eq_nsmul _ _ _),
      show idealEqTop _ Bᵀ = (q • α)ᵀ from congrArg transpose e, show idealEqTop _ (isKillingDistinct D.L ℤ) = isKillingDistinct D.L ℚ from rfl,
      inv_eq_left_inv (A := α) (B := (isKillingDistinct D.L ℚ)⁻¹ * αᵀ * isKillingDistinct D.L ℚ) (by
        rw [mul_assoc _ αᵀ, mul_assoc, mulIdentity_509 h.1, nonsing_inv_mul _ (detNeZero D.mem).isUnit])]
    simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm q]
  have o : SubalgebraEndFilterRelData D q 1 := ⟨subsemiringDep_6, denDvdQ_2 q0 (nsmul_mem (one_mem _) _)⟩
  generalize d * q = Q at LatticeSubmoduleCondition k1Impl
  haveI : NeZero (3 * Q ^ 2) := ⟨by positivity⟩
  choose! B hB using fun α h => (k1Impl α h).1
  choose r r1 r2 using fun t : FlipCondition D.n (ZMod (3 * Q ^ 2)) => show ∃ β, SubalgebraEndFilterRelData D q β ∧ ∀ α, SubalgebraEndFilterRelData D q α →
      (B α).map (Int.castRingHom _) = t → (B β).map (Int.castRingHom _) = t from
    (em (∃ α, SubalgebraEndFilterRelData D q α ∧ (B α).map (Int.castRingHom _) = t)).elim (fun ⟨α, a, b⟩ => ⟨α, a, fun _ _ _ => b⟩)
      fun z => ⟨1, o, fun α a b => absurd ⟨α, a, b⟩ z⟩
  obtain ⟨a, ⟨e⟩⟩ := Finite.exists_equiv_fin (FlipCondition D.n (ZMod (3 * Q ^ 2)))
  have k2Impl : ∀ i, SubalgebraEndFilterRelData D q ((Fin.cons 1 (r ∘ e.symm) : Fin (a + 1) → FlipCondition D.n ℚ) i) := Fin.cases o fun i => r1 _
  refine ⟨a, 3 * Q ^ 2, Fin.cons 1 (r ∘ e.symm), by positivity, rfl, fun M M0 m => ⟨M0, ⟨Q, m, fun i =>
    ⟨⟨(k2Impl i).1, denDvdQ_2 LatticeSubmoduleCondition (k1Impl _ (k2Impl i)).1⟩, subsemiringDep_3 (k2Impl i).1, denDvdQ_2 LatticeSubmoduleCondition (k1Impl _ (k2Impl i)).2⟩⟩, fun i γ g => ?_⟩, fun α h => ?_⟩
  · obtain ⟨S, s, c⟩ := valuationIdentity_10 (k2Impl i).1 (k1Impl _ (k2Impl i)).1 (k1Impl _ (k2Impl i)).2 m (zModEqOne g)
    obtain ⟨δ, b1Impl, b2Impl⟩ := ratLog (subsemiringDep_2 (subsemiringDep_2 (k2Impl i).1 (subsemiringDep_4 g)) (subsemiringDep_3 (k2Impl i).1)) s c
    exact ⟨δ, b1Impl, by rw [b2Impl, nonsing_inv_mul_cancel_right _ _ (isUnitDet_4 (k2Impl i).1)]⟩
  · obtain ⟨S, s, c⟩ := expSymIffSubring.1 (expSymIffCastRingHom.2 (r2 _ α h rfl).symm)
    refine ⟨(e ((B α).map (Int.castRingHom _))).succ, ?_⟩
    rw [Fin.cons_succ, Function.comp_apply, e.symm_apply_apply]
    have b := r1 ((B α).map (Int.castRingHom _))
    generalize r _ = β at b c
    rw [hB α h, hB β b] at c
    have c' : α = β + (3 * Q) • S := xEqY_4 LatticeSubmoduleCondition (by rw [c, smul_add, smul_smul]; congr 2; ring)
    obtain ⟨δ, b1Impl, b2Impl⟩ := ratLog (M := 3) (subsemiringDep_2 h.1 (subsemiringDep_3 b.1)) (mul_mem s (k1Impl β b).2) (by
      rw [c', add_mul, mul_nonsing_inv _ (isUnitDet_4 b.1), smul_mul_assoc, mul_smul_comm, smul_smul])
    exact ⟨δ, b1Impl, by rw [b2Impl, nonsing_inv_mul_cancel_right _ _ (isUnitDet_4 b.1)]⟩

theorem mulDivMulLeftMulNeZeroIffLeftEq {κ : Type} {u v : κ → ℂ} (h : IdealIndRenameBindData u v) (a b : κ) : v b / v a = u b / u a := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0
theorem parNeZero {κ : Type} {u v : κ → ℂ} (h : IdealIndRenameBindData u v) (a : κ) : v a ≠ 0 ↔ u a ≠ 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_ne_zero_iff_left s0
theorem lamInProof_9 {κ : Type} {u v : κ → ℂ} {a : κ} (u0 : u a ≠ 0) (v0 : v a ≠ 0) (h : ∀ b, v b / v a = u b / u a) : IdealIndRenameBindData u v :=
  ⟨v a / u a, div_ne_zero v0 u0, funext fun b => ((div_eq_iff v0).1 (h b)).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)⟩
theorem arithmeticActionInProof_2 {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯} (h : D.Base M θ 𝒯) (g : γ ∈ D.subMembership M) (m : y ∈ D.X) :
    IdealIndRenameBindData (θ y) (θ (arithmeticAction γ y)) := (h.sep _ m _ (addSubgroupMembership g m)).2 ⟨γ, g, rfl⟩
theorem aevalIdentity_8 {a : ℕ} {𝒜 : Fin a → FlipCondition D.n ℚ} (h : MatrixZModCondition M 𝒜) : 3 ∣ M := h.2.1.elim fun _ k => (dvd_mul_right _ _).trans k.1
theorem b3Impl (C : D.BaseBaseIsAlgebraicYData) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1

theorem overSpec (hk : YPairCondition) (pc : submoduleInProof_14) : FiniteDimensionalFinrankCondition := by
  rintro D C M a 𝒜 σ x x' u L powMemAddSubmonoid wittVectorLow m c c₀ (j | ⟨i, s, t⟩)
  · exact (map_div₀ σ _ _).trans (mulDivMulLeftMulNeZeroIffLeftEq ((C.ex M σ L.1 (aevalIdentity_8 L) wittVectorLow).2 _ _ _ m c).2.2 c₀ j).symm
  obtain ⟨M0, ⟨q, ⟨k, hM⟩, hq⟩, -⟩ := L
  obtain ⟨⟨I, a1⟩, I', a2⟩ := hq i
  change σ (C.θ 3 (valuationStrictBound D (𝒜 i) x) t / C.θ 3 (valuationStrictBound D (𝒜 i) x) s) = C.θ 3 (valuationStrictBound D (𝒜 i) x') t / C.θ 3 (valuationStrictBound D (𝒜 i) x') s
  generalize 𝒜 i = α at I I' a1 a2
  have w := C.wf _ _ _ _ m
  obtain ⟨z, v, m', c'⟩ := (C.ex 3 σ three_pos dvd_rfl powMemAddSubmonoid).1 _ (subsemiringDepMemOfEqOfMemMem I w.1)
  obtain ⟨β, J, ⟨d, A, B, d0, hA, hB, l⟩, rfl, -⟩ := hk D D (linExpSym C) (linExpSym C) σ α x x' z u v (pc D D C C) I m m'
  obtain ⟨u', -, e⟩ := C.inv _ _ _ _ m
  have inlInr_2 := Nat.mul_pos d0 M0
  have c1 : expSym M (u' (d * M)) 1 := by
    have := expSym_5 (expSym_3 (A := u' (d * M))) (expSym_2 (isSymmInProof (w.2.2.2.1 _ _ inlInr_2 (dvd_mul_left M d))) c)
    rw [mul_one] at this
    exact expSym_2 (isSymmInProof this) (expSym_4 (dvd_mul_left _ _) (e _ inlInr_2))
  obtain ⟨S, s1, e1⟩ := valuationIdentity_10 I (subringMembership_19 a1) (subringMembership_19 a2) ⟨k, hM⟩ c1
  obtain ⟨V, s2, e2⟩ := addIdentity_85 (expSym_2 (isSymmInProof ((C.wf _ _ _ _ m').2.2.2.1 3 _ inlInr_2
    (((dvd_mul_right _ _).trans ⟨k, hM⟩).mul_left d))) c')
  obtain ⟨R', s3Impl, e3Impl⟩ := addIdentity_85 (expSym_9 (e _ inlInr_2))
  obtain ⟨R, s4Impl, e4⟩ := expSymIffSubring.1 (l _ inlInr_2)
  have hB' : idealEqTop _ B = d • β := hB.trans (Nat.cast_smul_eq_nsmul _ _ _)
  rw [map_mul] at e3Impl
  rw [map_mul, map_mul, show idealEqTop _ A = d • α from hA.trans (Nat.cast_smul_eq_nsmul _ _ _), hB', mul_smul_comm,
    smul_mul_assoc, mul_smul, ← smul_add] at e4
  have e5 : β = idealEqTop _ (v (d * M)) * α * idealEqTop _ (u' (d * M)) - M • (R * idealEqTop _ (u' (d * M)) + idealEqTop _ B * R') := by
    rw [xEqY_4 d0 e4, add_mul, mul_assoc β, e3Impl, hB', mul_add, mul_one]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨δ, b1Impl, b2Impl⟩ := ratLog (M := 3) (subsemiringDep_2 J I') (sub_mem (add_mem s2 (mul_mem ⟨v (d * M), rfl⟩ s1)) (nsmul_mem (mul_mem
      (add_mem (mul_mem s4Impl ⟨u' (d * M), rfl⟩) (mul_mem ⟨B, rfl⟩ s3Impl)) (subringMembership_19 a2)) (q * k))) (by
    refine (congrArg (· * α⁻¹) e5).trans ?_
    generalize R * idealEqTop _ (u' (d * M)) + idealEqTop _ B * R' = W
    beta_reduce
    rw [sub_mul, mul_assoc _ α, mul_assoc _ (α * _), e1, mul_add, mul_one]
    simp only [smul_mul_assoc, mul_smul_comm]
    generalize idealEqTop _ (v (d * M)) * S = W'
    rw [e2, hM]
    module)
  have p := arithmeticActionInProof_2 (b3Impl C) b1Impl (subsemiringDepMemOfEqOfMemMem I w.2.1)
  rw [← arithmeticActionIdentity_13, b2Impl, ← mulIdentity_18, nonsing_inv_mul_cancel_right _ _ (isUnitDet_4 I)] at p
  exact (map_div₀ σ _ _).trans ((mulDivMulLeftMulNeZeroIffLeftEq ((C.ex 3 σ three_pos dvd_rfl powMemAddSubmonoid).2 _ _ _ m' c').2.2 s t).symm.trans (mulDivMulLeftMulNeZeroIffLeftEq p s t))

end PureShimura.Z.subringInProof
