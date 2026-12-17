import P.SiegelModularVarieties.ThetaValueFields.PowMemSubring
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 matrixInProof_49 CardSubalgebraCondition Dv Bd CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialInProof_26 padicIntDistinct CardInrIdentityCondition AnalyticOnNhdSubfieldCondition mvPolynomialEqLam ArithmeticSubmoduleMatrixCondition finrankBound AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition finSuccEquivIdentity aMembership_5)
variable {g r M m n : ℕ}
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem inrEqZero_21 (η : LtImpl g) (j : Fin r) : inrGtEqMatrix η (.inr (Fin.natAdd g j)) = 0 := by simp [inrGtEqMatrix, e3Impl]
theorem submoduleInProof_503 {L : ℕ} {a : LtImpl (g + r)} (h : addSubgroupInProof L a) (k : ℤ) (η : LtImpl g) : submoduleInProof_39 L ((4 : ℤ) • a + k • inrGtEqMatrix η) :=
  ⟨a, h, fun j => by simp [inrEqZero_21]⟩
theorem inrIdentity_36 {L : ℕ} {a : matrixSymplecticGroup (g + r) ℤ} (h : matrixInProof_40 L a) (x : LtImpl (g + r)) (j : Fin r) :
    (a *ᵥ x) (.inr (Fin.natAdd g j)) = x (.inr (Fin.natAdd g j)) := by
  change a _ ⬝ᵥ x = _
  rw [(h.2.2 j).1, single_dotProduct, one_mul]
theorem submoduleIff_41 (hA : SubgroupCoreConditionCondition_2) (lw : Lw g M) {γ : submoduleAddSubmonoid (g + r)} (h : mvPolynomialInProof_2 M γ) {L : ℕ} {x : LtImpl (g + r)} :
    submoduleInProof_39 L (γ.1 *ᵥ x) ↔ submoduleInProof_39 L x := by
  have := (hA g r M lw (fun _ => ⟨0, mPos lw⟩) γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)).2.1 L
  simp only [submoduleInProof_39, inrIdentity_36 this]
theorem mulMemSubmodule_22 {l : ℕ} (q : ℕ) {a : LtImpl (g + r)} (h : submoduleInProof_39 l a) : submoduleInProof_39 (l * q) ((q : ℤ) • a) := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  refine ⟨(q : ℤ) • b, ⟨o, q * μ, ?_, fun j => ?_⟩, fun j => ?_⟩
  · rw [abs_mul, Nat.abs_cast, Nat.cast_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_mul, h2, mul_assoc]
  · simp only [Pi.smul_apply, smul_eq_mul, h3]; ring
theorem mulIdentity_1138 (l : ℕ) {q : ℕ} (hq : 0 < q) (c₀ : toLexInProof g M) (T : Pt (g + r)) (a : LtImpl (g + r)) :
    mulNotMemNonunits (l * q) c₀ T ((q : ℤ) • a) = mulNotMemNonunits l c₀ T a := by
  have : (q : ℚ) ≠ 0 := by positivity
  rw [mulNotMemNonunits, mulNotMemNonunits]; congr 2; ext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [← mul_assoc, mul_comm (q : ℚ), mul_div_mul_right _ _ this]

section
variable {E F F' : Type} [Field E] [Field F] [Field F'] (ι : E →+* F) (ι' : E →+* F') {O : ValuationSubring F}
  {O' : ValuationSubring F'} (h : ∀ a, ι a ∈ O ↔ ι' a ∈ O')
include h
theorem valuationComap : (O.valuation.comap ι).IsEquiv (O'.valuation.comap ι') :=
  Valuation.isEquiv_iff_val_le_one.2 fun {a} => by
    simp only [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, h]
theorem submoduleSystem_27 (hA : SubgroupCoreConditionCondition_2) (lw : Lw g M) {L : ℕ} {𝓗 : matrixSymplecticGroup (g + r) ℤ → Prop} (ω z : E) {U U' : LtImpl (g + r) → F}
    {V V' : LtImpl (g + r) → F'} (hU : ∀ x, submoduleInProof_39 L x → (∃ e, ι e = U x ∧ ι' e = V x) ∧ ∃ e, ι e = U' x ∧ ι' e = V' x)
    {t : ExpCondition_3 g r M} (p : ThetaSymplecticWitness L 𝓗 (ι ω) (ι z) U U' O t) : ThetaSymplecticWitness L 𝓗 (ι' ω) (ι' z) V V' O' t := by
  have q := valuationComap ι ι' h
  rcases t with t | t
  · obtain ⟨γ, h1, ⟨k, h2⟩, h3⟩ := p
    refine ⟨γ, h1, ⟨k, fun x hx => ?_⟩, h3⟩
    obtain ⟨a, a1, a2⟩ := (hU x hx).1
    obtain ⟨b, b1Impl, b2Impl⟩ := (hU _ ((submoduleIff_41 hA lw h1).2 hx)).2
    have := h2 x hx
    rw [← a1, ← b1Impl, ← map_pow, ← map_mul, ← map_sub] at this
    rw [← a2, ← b2Impl, ← map_pow, ← map_mul, ← map_sub]
    exact q.lt_one_iff_lt_one.1 this
  · obtain ⟨N, s, h1, h2, h3, h4⟩ := p
    refine ⟨N, s, h1, h2, h3, fun a ha => ?_⟩
    obtain ⟨η, D, k, ⟨d0, d1⟩, d2⟩ := h4 a ha
    obtain ⟨b, b1Impl, b2Impl⟩ := (hU _ (submoduleInProof_503 ha (2 * L) η)).2
    refine ⟨η, D, k, ⟨d0, ?_⟩, d2⟩
    rw [← b1Impl, ← map_pow, ← map_pow, ← map_zpow₀, ← map_zpow₀] at d1
    rw [← b2Impl, ← map_pow, ← map_pow, ← map_zpow₀, ← map_zpow₀]
    exact q.eq_iff.1 d1
end

section
variable {G l : ℕ} {b : Bool} {x y z : matrixSymplecticGroup G ℤ}
theorem sEqMatrixZMod : AtTopCondition l b x y ↔ ∃ s : ℤ, IsCoprime s l ∧ (b = true → s = 1) ∧ ThetaGaloisAction.matrixZMod l x = (s : ZMod l) • ThetaGaloisAction.matrixZMod l y :=
  exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => ThetaGaloisAction.subalgebraIffIdeal.trans (by rw [ThetaGaloisAction.matrixZModEqZMod])
theorem isCoprimeOneLeftMulLeft : AtTopCondition l b x x := sEqMatrixZMod.2 ⟨1, isCoprime_one_left, fun _ => rfl, by simp⟩
theorem mulLeftMulOne (h : AtTopCondition l b x y) (h' : AtTopCondition l b y z) : AtTopCondition l b x z := by
  obtain ⟨s, a1, a2, a3⟩ := sEqMatrixZMod.1 h
  obtain ⟨s', b1Impl, b2Impl, b3Impl⟩ := sEqMatrixZMod.1 h'
  exact sEqMatrixZMod.2 ⟨s * s', a1.mul_left b1Impl, fun e => by rw [a2 e, b2Impl e, mul_one], by rw [a3, b3Impl, smul_smul, Int.cast_mul]⟩
theorem mulCommCast (h : AtTopCondition l b x y) : AtTopCondition l b y x := by
  obtain ⟨s, ⟨u, v, a1⟩, a2, a3⟩ := sEqMatrixZMod.1 h
  cases b
  · refine sEqMatrixZMod.2 ⟨u, ⟨s, v, by rw [mul_comm s, a1]⟩, by simp, ?_⟩
    have := congrArg (Int.cast : ℤ → ZMod l) a1
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero, Int.cast_one] at this
    rw [a3, smul_smul, this, one_smul]
  · exact sEqMatrixZMod.2 ⟨1, isCoprime_one_left, fun _ => rfl, by rw [a3, a2 rfl]; simp⟩
theorem mapMulMulSmulComm (h : AtTopCondition l b x y) (A B : matrixSymplecticGroup G ℤ) : AtTopCondition l b (A * x * B) (A * y * B) := by
  obtain ⟨s, a1, a2, a3⟩ := sEqMatrixZMod.1 h
  exact sEqMatrixZMod.2 ⟨s, a1, a2, by simp only [map_mul, a3, mul_smul_comm, smul_mul_assoc]⟩
end
theorem submoduleInProof_340 {L : ℕ} {𝔲 : Sub r} {T T' : Pt (g + r)} {t : ExpCondition_3 g r M} (a b : matrixSymplecticGroup (g + r) ℤ) (h : AtTopCondition L t.isLeft a b)
    (p : submoduleInProof_44 L 𝔲 T T' t b) : submoduleInProof_44 L 𝔲 T T' t a := by
  obtain ⟨s, -, a2, a3⟩ := sEqMatrixZMod.1 h
  rcases t with t | t <;> intro A hA <;> obtain ⟨B, b1Impl, b2Impl⟩ := p A hA <;> replace b2Impl := ThetaGaloisAction.subalgebraIffIdeal.1 b2Impl
  · rw [a2 rfl, Int.cast_one, one_smul] at a3
    exact ⟨B, b1Impl, ThetaGaloisAction.subalgebraIffIdeal.2 (by rwa [map_mul, map_mul, a3, ← map_mul, ← map_mul])⟩
  · refine ⟨s • B, ?_, ThetaGaloisAction.subalgebraIffIdeal.2 ?_⟩
    · rw [show derivationInProof (s • B) = (s : ℚ) • derivationInProof B by
        ext i j; simp only [derivationInProof, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]]
      exact SMulMemClass.smul_mem _ b1Impl
    · rw [ThetaGaloisAction.matrixZModEqZMod, ← b2Impl]
      simp only [map_sub, map_mul, a3, smul_sub, mul_smul_comm, smul_mul_assoc]
theorem mulIdentity_463 {Γ : Type} [Group Γ] (ρ : Bool → Γ →* submoduleAddSubmonoid (g + r)) (t : ExpCondition_3 g r M) (x : Γ) : ∃ A B, ∀ κ R γ,
    avImpl ρ κ R (x * γ) t = A * avImpl ρ κ R γ t * B := by
  rcases t with t | t
  · refine ⟨(ρ true x).1, (ρ false x)⁻¹.1, fun κ R γ => ?_⟩
    simp only [avImpl, ← Submonoid.coe_mul, map_mul, _root_.mul_inv_rev, mul_assoc]
  · refine ⟨(ρ true x).1, (ρ true x)⁻¹.1, fun κ R γ => ?_⟩
    simp only [avImpl, mul_sub, sub_mul, mul_one, ← Submonoid.coe_mul, map_mul, map_inv, _root_.mul_inv_rev, mul_assoc,
      mul_inv_cancel, Submonoid.coe_one]
theorem mulEqPolynomial {Γ : Type} [Group Γ] {K c : ℕ} {lam mvPolynomialInProof_1020 : Γ → Prop} (h : ArithmeticSubmoduleMatrixCondition K c lam) (d : Γ)
    (e : ∀ γ, mvPolynomialInProof_1020 γ → lam (γ * d)) : ArithmeticSubmoduleMatrixCondition K c mvPolynomialInProof_1020 := by
  obtain ⟨w, hw⟩ := h
  exact ⟨fun j => w j * d⁻¹, fun γ => (Set.ncard_le_ncard fun j hj => by simpa [mul_assoc] using e _ hj).trans (hw γ)⟩
theorem totalDegreeLeMvPolynomial {MatrixCenDecData : MvPolynomial (Fin (n + 1)) ℤ} (h : ¬ MvPolynomial.X 0 ∣ MatrixCenDecData) : MatrixCenDecData.totalDegree ≤ (mvPolynomialInProof_26 MatrixCenDecData).totalDegree := by
  have : MvPolynomial.X 0 * MatrixCenDecData = MvPolynomial.rename (finSuccEquiv n).symm (mvPolynomialInProof_26 MatrixCenDecData) := by
    rw [mvPolynomialInProof_26, MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id_apply]
  refine (MvPolynomial.totalDegree_le_of_dvd_of_isDomain (dvd_mul_left MatrixCenDecData (MvPolynomial.X 0))
    (mul_ne_zero (MvPolynomial.X_ne_zero _) fun e => h (e ▸ dvd_zero _))).trans ?_
  rw [this]; exact MvPolynomial.totalDegree_rename_le _ _
theorem postCarrier {𝔲 : Sub r} {Y Y' : ℝ} {B : ℕ} {T T' : Pt (g + r)} {t : ExpCondition_3 g r M} (h : PostCarrier 𝔲 Y B T T' t) (hY : Y ≤ Y') :
    PostCarrier 𝔲 Y' B T T' t := by
  rcases t with t | t
  · obtain ⟨⟨q, N, h1, h2⟩, h3⟩ := h
    exact ⟨⟨q, N, h1.trans hY, h2⟩, h3⟩
  · obtain ⟨γ, N, h1, h2, h3⟩ := h
    exact ⟨γ, N, h1, h2.trans hY, h3⟩

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : submoduleSubmoduleZMod g r M m} {c₀ : toLexInProof g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
theorem sizeExpLeExp {c Y Y' : ℕ} {MatrixCenDecData : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (submoduleAddSubmonoid (subgroupEquiv g r))}
    {ρ : Bool → Γ →* submoduleAddSubmonoid (g + r)} (h : CastCharZeroIntegerData I c₀ T ξ c Y MatrixCenDecData 𝒮 Γ ρ) (hY : Y ≤ Y') : CastCharZeroIntegerData I c₀ T ξ c Y' MatrixCenDecData 𝒮 Γ ρ := by
  have hR : (Y : ℝ) ≤ Y' := by exact_mod_cast hY
  refine { h with comapIffValuation := { h.comapIffValuation with
    size := ⟨h.comapIffValuation.size.1.trans hR, h.comapIffValuation.size.2.trans (Real.exp_le_exp.2 hR)⟩
    valuationInProof_11 := fun w => let ⟨A, a, b⟩ := h.comapIffValuation.valuationInProof_11 w; ⟨A, a.trans hR, b⟩
    low := fun p hp R h1 h2 j => ?_
    isIntegralDistinct := fun Z hZImpl p hp hr => ?_ } }
  · rw [show (Y' : ℝ) * R = Y * R + (Y' - Y) * R by ring, add_smul, ← add_assoc]
    exact (h.comapIffValuation.low p hp R h1 h2 j).add_posSemidef (PosSemidef.one.smul (mul_nonneg (sub_nonneg.2 hR) (by linarith)))
  · have e : ((Y : ℝ) + Z) ^ c ≤ (Y' + Z) ^ c := pow_le_pow_left₀ (by positivity) (by linarith) c
    obtain ⟨⟨N, a1, a2⟩, a3⟩ := h.comapIffValuation.isIntegralDistinct Z hZImpl p hp hr
    exact ⟨⟨N, a1, a2.trans e⟩, fun j => let ⟨α, b1Impl, b2Impl⟩ := a3 j
      ⟨α, b1Impl, fun x y => (b2Impl x y).trans (Real.exp_le_exp.2 e)⟩⟩

variable (G : subgroupInProof_3 g r 𝕃)
def subringInProof_34 (c₀ : toLexInProof g M) (ξ : Fin m → 𝕃) (l : ℕ) (σ : 𝕃 ≃ₐ[submoduleMatrix_5 T] 𝕃) (q : ZModTailDistSigData (subgroupEquiv g r) (Fin m)) : Prop :=
  (∀ i, G.j (σ (ξ i)) = q.2 i) ∧ (∀ k, G.j (σ (G.ζ l k)) = matrixInProof_49 (2 * l) k) ∧
    ∀ j a, submoduleInProof_39 l a → G.j (σ (cond j (G.U' l a) (G.U l a))) = mulNotMemNonunits l c₀ (tj j q.1) a
variable {G} {σ σ' : 𝕃 ≃ₐ[submoduleMatrix_5 T] 𝕃} {l : ℕ} {q q' : ZModTailDistSigData (subgroupEquiv g r) (Fin m)}
theorem subringInProof_190 {e : ℕ} {p : TM g r n m} (h0 : T 0 ≠ 0) (h : subfieldInProof_2 G c₀ e l T ξ (fun a => G.j (σ a)) p) : subringInProof_34 G c₀ ξ l σ p.2 := by
  refine ⟨fun i => (h.2.1 i).symm, h.2.2.1, fun j a ha => ?_⟩
  have := h.2.2.2 a ha
  simp only [map_mul, map_pow] at this
  have n0 : G.j (σ (T 0)) ^ e ≠ 0 := pow_ne_zero _ (by simpa using h0)
  cases j
  exacts [mul_left_cancel₀ n0 this.1, mul_left_cancel₀ n0 this.2]
theorem subringInProof_191 {k : ℕ} (ok : G.SubringLamCondition I c₀ ξ) (hl : Odd l) (hk : Odd k) (h : subringInProof_34 G c₀ ξ (l * k) σ q) : subringInProof_34 G c₀ ξ l σ q := by
  obtain ⟨a1, a2⟩ := ok.2 l hl
  obtain ⟨b1Impl, b2Impl⟩ := ok.2 _ (hl.mul hk)
  refine ⟨h.1, fun i => ?_, fun j a ha => ?_⟩
  · have mvPolynomialInProof : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.pos.ne'
    have e : matrixInProof_49 (2 * (l * k)) (k ^ 2 * i) = matrixInProof_49 (2 * l) i := by
      rw [matrixInProof_49, matrixInProof_49]; congr 1; push_cast
      rw [show (8 : ℂ) * (2 * (l * k)) ^ 2 = k ^ 2 * (8 * (2 * l) ^ 2) by ring, mul_div_mul_left _ _ (pow_ne_zero _ mvPolynomialInProof)]
    rw [G.j.injective ((a1 i).trans ((b1Impl _).trans e).symm), h.2.1, e]
  · rw [← mulIdentity_1138 l hk.pos, ← h.2.2 j _ (mulMemSubmodule_22 k ha)]
    congr 2
    cases j
    exacts [G.j.injective ((a2 a).1.trans ((b2Impl _).1.trans (mulIdentity_1138 l hk.pos _ _ a)).symm),
      G.j.injective ((a2 a).2.trans ((b2Impl _).2.trans (mulIdentity_1138 l hk.pos _ _ a)).symm)]
theorem intermediateFieldSubsetAdjoinMem_2 (i : Fin m) : ξ i ∈ G.K l T ξ := IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
theorem condMembership (j : Bool) {a : LtImpl (g + r)} (h : submoduleInProof_39 l a) : cond j (G.U' l a) (G.U l a) ∈ G.K l T ξ := by
  cases j
  exacts [IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, h, rfl⟩)), IntermediateField.subset_adjoin _ _ (.inr ⟨a, h, rfl⟩)]
theorem valuationEqOne_14 (h : subringInProof_34 G c₀ ξ l σ q) (h' : subringInProof_34 G c₀ ξ l σ' q') : finrankBound (G.K l T ξ) σ = finrankBound (G.K l T ξ) σ' ↔
    q.2 = q'.2 ∧ ∀ j a, submoduleInProof_39 l a → mulNotMemNonunits l c₀ (tj j q.1) a = mulNotMemNonunits l c₀ (tj j q'.1) a := by
  constructor
  · intro e
    have e' : ∀ x ∈ G.K l T ξ, G.j (σ x) = G.j (σ' x) := fun x hx => congrArg G.j (DFunLike.congr_fun e ⟨x, hx⟩)
    exact ⟨funext fun i => (h.1 i).symm.trans ((e' _ (intermediateFieldSubsetAdjoinMem_2 i)).trans (h'.1 i)),
      fun j a ha => (h.2.2 j a ha).symm.trans ((e' _ (condMembership j ha)).trans (h'.2.2 j a ha))⟩
  · intro e
    refine IntermediateField.adjoin_algHom_ext (submoduleMatrix_5 T) fun x hx => G.j.injective ?_
    change G.j (σ x) = G.j (σ' x)
    rcases hx with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · rw [h.1, h'.1, e.1]
    · rw [h.2.1, h'.2.1]
    · exact (h.2.2 false a ha).trans ((e.2 false a ha).trans (h'.2.2 false a ha).symm)
    · exact (h.2.2 true a ha).trans ((e.2 true a ha).trans (h'.2.2 true a ha).symm)
theorem comapIffSubmoduleSystem (hA : SubgroupCoreConditionCondition_2) (lw : Lw g M) (I : submoduleSubmoduleZMod g r M m) {O : ValuationSubring ℂ} (h : subringInProof_34 G c₀ ξ l σ q)
    (e : ∀ a : G.K l T ξ, σ' a ∈ O.comap G.j ↔ σ a ∈ O.comap G.j) :
    ((O.comap G.j).valuation (σ' (ξ I.z)) < 1 ↔ O.valuation (q.2 I.z) < 1) ∧ ∀ 𝓗 (t : ExpCondition_3 g r M),
      ThetaSymplecticWitness l 𝓗 (ξ I.ζ) (ξ I.z) (G.U l) (G.U' l) (SiegelModularVarieties.GaloisOrbitLemmas.natDegreeNeEval_2 (O.comap G.j) σ') t ↔
        ThetaSymplecticWitness l 𝓗 (q.2 I.ζ) (q.2 I.z) (mulNotMemNonunits l c₀ (tj false q.1)) (mulNotMemNonunits l c₀ (tj true q.1)) O t := by
  let ι := G.j.comp (finrankBound (G.K l T ξ) σ : G.K l T ξ →+* 𝕃)
  rw [← h.1, ← h.1]
  refine ⟨(valuationComap (finrankBound (G.K l T ξ) σ' : G.K l T ξ →+* 𝕃) ι e).lt_one_iff_lt_one (x := ⟨_, intermediateFieldSubsetAdjoinMem_2 I.z⟩), fun 𝓗 t =>
    ⟨submoduleSystem_27 (algebraMap (G.K l T ξ) 𝕃) ι e hA lw ⟨_, intermediateFieldSubsetAdjoinMem_2 I.ζ⟩ ⟨_, intermediateFieldSubsetAdjoinMem_2 I.z⟩ fun x hx =>
      ⟨⟨⟨_, condMembership false hx⟩, rfl, h.2.2 false x hx⟩, ⟨_, condMembership true hx⟩, rfl, h.2.2 true x hx⟩,
    submoduleSystem_27 ι (algebraMap (G.K l T ξ) 𝕃) (fun a => (e a).symm) hA lw ⟨_, intermediateFieldSubsetAdjoinMem_2 I.ζ⟩ ⟨_, intermediateFieldSubsetAdjoinMem_2 I.z⟩ fun x hx =>
      ⟨⟨⟨_, condMembership false hx⟩, h.2.2 false x hx, rfl⟩, ⟨_, condMembership true hx⟩, h.2.2 true x hx, rfl⟩⟩⟩
end
end OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
