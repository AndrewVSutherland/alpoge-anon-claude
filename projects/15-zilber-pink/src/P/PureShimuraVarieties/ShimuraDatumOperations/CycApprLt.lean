import P.PadicFrobeniusMethod.WeightSupportedMatrices.InvLeOneSubLeAdd
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul
import P.SiegelThetaBounds.ThetaMapImages.ValuationValuationSubring

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicPlaces.A
open Matrix Complex PadicInt
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction)
variable {p n : ℕ} [hp : Fact p.Prime]

omit hp in
theorem aIdentity_6 (v : MatrixSubmoduleArithmeticAction p) {σ : valuationSubringArithmeticAction} (h : ∀ a, v.ν (σ a) = v.ν a) {a : ℂ} (ha : ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε) : σ a = a := by
  rw [← sub_eq_zero, ← v.ν.eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (v.ν.nonneg _)
  obtain ⟨q, hq⟩ := ha _ (half_pos e)
  have : σ a - a = σ (a - q) - (a - q) := by simp
  have t := v.ν.sub_le_add (σ (a - q)) (a - q)
  rw [h] at t; rw [this]; linarith
theorem mulMemLinearMap (ballLtDim : PrimeMvPolynomialCondition_5) (u : mvPolynomialInProof_6 p) (h2 : 2 < p) {a : ℂ} (ha : ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, u.v.ν (a - q) < ε) : a ∈ u.j.range :=
  (ballLtDim p u a h2).2 ((ballLtDim p u a h2).1 fun _ s => aIdentity_6 u.v s.1 ha) (aIdentity_6 u.v (fun a => (u.v.fr a).1) ha)
theorem evalEqZero_7 {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {u : mvPolynomialInProof_6 p} {w : matrixInProof_3.valuationSubringInProof p} (e : submoduleInProof_12 u w) {y : MatrixMvPolynomialCondition D.n ℝ} (g : MulFinTwoEtaFinTwoTheory.ValuationCondition C u.v y) : matrixInProof_3.MvPolynomialIsHomogeneousCondition_4 w C y := by
  classical
  obtain ⟨hy, ⟨T, hT, pr⟩, -⟩ := g
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y hy)
  haveI : Nonempty (Fin (C.r 3)) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => u.v.ν (C.θ 3 y i)
  have m : 0 < u.v.ν (C.θ 3 y i) := (u.v.ν.pos h₀).trans_le (hi i₀)
  have nm : SubgroupZModCondition.dNotMemAdjoin C u.v y = u.v.ν (C.θ 3 y i) := le_antisymm (ciSup_le hi) (Finite.le_ciSup (fun i => u.v.ν (C.θ 3 y i)) i)
  have le : ∀ j, u.v.ν (C.θ 3 y j / C.θ 3 y i) ≤ 1 := fun j => by rw [map_div₀]; exact (div_le_one m).2 (hi j)
  refine ⟨i, hy, u.v.ν.pos_iff.1 m, fun j => (e _).2 (le j), T, hT, fun j hj => le_antisymm
    ((w.V.valuation_le_one_iff _).2 ((e _).2 (le j))) (not_lt.1 fun h => ?_)⟩
  have one : ∏ j ∈ T, u.v.ν (C.θ 3 y j / C.θ 3 y i) = 1 := by
    simp only [map_div₀, Finset.prod_div_distrib, Finset.prod_const]
    rw [← map_prod, pr, nm, div_self (pow_pos m _).ne']
  rw [← Finset.mul_prod_erase T _ hj] at one
  have a : ∏ j ∈ T.erase j, u.v.ν (C.θ 3 y j / C.θ 3 y i) ≤ 1 := (Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
    (fun _ _ a b => ⟨mul_nonneg a.1 b.1, mul_le_one₀ a.2 b.1 b.2⟩) ⟨zero_le_one, le_rfl⟩ fun j _ => ⟨u.v.ν.nonneg _, le j⟩).2
  have b := (valuationStrictBound_2 e).1 h
  nlinarith [u.v.ν.nonneg (C.θ 3 y j / C.θ 3 y i)]
abbrev aevalIdentity_3 (p : ℕ) [Fact p.Prime] : valuationSubringArithmeticAction →* ℤ_[p]ˣ := cyclotomicCharacter ℂ p
theorem aevalIdentity_207 (σ : valuationSubringArithmeticAction) : ApprSubringCondition σ (aevalIdentity_3 p σ) := fun i ζ h => by
  haveI : ∀ i, NeZero ((p ^ i : ℕ) : ℂ) := fun i => ⟨Nat.cast_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero)⟩
  rw [cyclotomicCharacter.spec p σ ζ h]
  exact congrArg _ (ZMod.val_cast_of_lt (appr_lt _ _))
theorem aevalIdentityEqCard {σ : valuationSubringArithmeticAction} {z : ℤ_[p]ˣ} (h : ApprSubringCondition σ z) : z = aevalIdentity_3 p σ := Units.ext (ext_of_toZModPow.1 fun i => by
  have r := isPrimitiveRoot_exp (p ^ i) (pow_ne_zero _ hp.out.ne_zero)
  exact congrArg (Nat.cast : ℕ → ZMod (p ^ i)) (r.pow_inj (appr_lt _ _) (appr_lt _ _)
    ((h i _ r.pow_eq_one).symm.trans (aevalIdentity_207 σ i _ r.pow_eq_one))))
def submoduleMemSubring (p n : ℕ) [Fact p.Prime] (w : ℤ) (σ : valuationSubringArithmeticAction) : FlipCondition n ℤ_[p] := diagonal fun _ => (aevalIdentity_3 p σ ^ w).1
theorem vanishingIdealIff (u : mvPolynomialInProof_6 p) {a : ℂ} (h : IsAlgebraic ℚ a) : u.IsAlgebraicSubringCondition {a} := fun b hb => by
  rw [Finset.mem_singleton.1 hb]; exact h.tower_top u.K
theorem inlCondition_31 (u : mvPolynomialInProof_6 p) (w : ℤ) : u.InlCondition ∅ (submoduleMemSubring p n w) := by
  refine ⟨fun _ h => absurd h (Finset.notMem_empty _), by simp [submoduleMemSubring], fun σ _ τ _ => by
    simp [submoduleMemSubring, diagonal_mul_diagonal, mul_zpow], fun ε e => ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_neg_lt p e
  have r := isPrimitiveRoot_exp (p ^ (k + 1)) (pow_ne_zero _ hp.out.ne_zero)
  refine ⟨_, vanishingIdealIff u ((r.isIntegral (pow_pos hp.out.pos _)).tower_top (A := ℚ)).isAlgebraic, fun σ _ f i i' => ?_⟩
  have a : (aevalIdentity_3 p σ).1.appr (k + 1) = 1 := r.pow_inj (appr_lt _ _) (Nat.one_lt_pow k.succ_ne_zero hp.out.one_lt)
    (by rw [← aevalIdentity_207 σ _ _ r.pow_eq_one, f _ (Finset.mem_singleton_self _), pow_one])
  have b : Units.map (toZModPow (k + 1) : ℤ_[p] →+* _).toMonoidHom (aevalIdentity_3 p σ) = 1 :=
    Units.ext ((congrArg (Nat.cast : ℕ → ZMod (p ^ (k + 1))) a).trans Nat.cast_one)
  have c₀ : Units.map (toZModPow (k + 1) : ℤ_[p] →+* _).toMonoidHom (aevalIdentity_3 p σ ^ w) = 1 := by rw [map_zpow, b, _root_.one_zpow]
  have c : toZModPow (k + 1) (aevalIdentity_3 p σ ^ w).1 = 1 := by have := congrArg Units.val c₀; exact this
  have d : (aevalIdentity_3 p σ ^ w).1 - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ (k + 1)} := by
    rw [← ker_toZModPow, RingHom.mem_ker, map_sub, c, map_one, sub_self]
  have := (norm_le_pow_iff_mem_span_pow _ k).2 (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ k.le_succ) d)
  rw [Matrix.sub_apply, submoduleMemSubring, diagonal_apply, one_apply]
  split_ifs
  · exact this.trans_lt hk
  · simpa using e
theorem wt {S : mvPolynomialInProof_6 p → (valuationSubringArithmeticAction → FlipCondition n ℤ_[p]) → FlipCondition n ℂ} (s : MatrixMatrixCondition_2 S) (u : mvPolynomialInProof_6 p) {ρ : valuationSubringArithmeticAction → FlipCondition n ℤ_[p]} (r : u.InlCondition ∅ ρ) (P : FlipCondition n ℂ) (w : ℤ)
    (m : ∀ i j, P i j ∈ u.j.range) (h : ∀ σ ∈ u.G ∅, P * (evalEqFderivGt (ρ σ)).map u.j = u.j (aevalIdentity_3 p σ).1.1 ^ w • P) :
    P * S u ρ = (w : ℂ) • P := by
  choose h₀ e using m
  obtain rfl : P = (Matrix.of h₀).map u.j := Matrix.ext fun i j => (e i j).symm
  rw [s.valuationIdentity_10 u ∅ ρ _ _ r (inlCondition_31 u w) fun σ g => Matrix.map_injective u.j.injective (by
    show Matrix.map _ _ = Matrix.map _ _
    rw [Matrix.map_mul, h σ g, evalEqFderivGt, submoduleMemSubring, diagonal_map PadicInt.coe_zero, Matrix.map_mul, diagonal_map (map_zero _),
      smul_eq_diagonal_mul]
    congr 2; funext _
    exact ((map_zpow (Units.map (u.j.comp Coe.ringHom).toMonoidHom) (aevalIdentity_3 p σ) w) ▸ Units.val_zpow_eq_zpow_val
      (Units.map (u.j.comp Coe.ringHom).toMonoidHom (aevalIdentity_3 p σ)) w).symm),
    s.cyc u ∅ _ (fun _ => w) (inlCondition_31 u w) fun σ _ z c => by rw [aevalIdentityEqCard c]; rfl, smul_eq_diagonal_mul]
theorem continuousLinearMapProj {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ D.X) : D.natDegreeNeEval_2 y * D.natDegreeNeEval_2 y = D.natDegreeNeEval_2 y ∧ D.natDegreeNeEval_2 y * D.pm y = 0 ∧ D.pm y * D.natDegreeNeEval_2 y = 0 ∧
    D.pm y * D.pm y = D.pm y ∧ D.pm y - D.natDegreeNeEval_2 y = I • D.ofRealIdentity_2 y := by
  have c : D.ofRealIdentity_2 y ^ 3 = -D.ofRealIdentity_2 y := L.comapIdentityIdentity (connectedComponentIn_subset _ _ h)
  have a : D.ofRealIdentity_2 y ^ 2 = -(I • D.ofRealIdentity_2 y * I • D.ofRealIdentity_2 y) := by simp [pow_two, smul_smul]
  have b : I • D.ofRealIdentity_2 y * (I • D.ofRealIdentity_2 y * I • D.ofRealIdentity_2 y) = I • D.ofRealIdentity_2 y := by
    rw [← neg_neg (I • D.ofRealIdentity_2 y * I • D.ofRealIdentity_2 y), ← a, mul_neg, smul_mul_assoc, ← pow_succ', c, smul_neg, neg_neg]
  rw [Dt.natDegreeNeEval_2, Dt.pm, a]
  generalize I • D.ofRealIdentity_2 y = B at b
  refine ⟨?_, ?_, ?_, ?_, by module⟩ <;>
    simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, mul_assoc, b] <;> module
theorem cardLeOfAddLeRight (ballLtDim : PrimeMvPolynomialCondition_5) (tor : H.TorsionPointsIsOfFinAddOrder) (charPIsLocalRing_2 : SpecialPointFrobenius.FiniteDimensionalSubmoduleMatrix) (good : SpecialPointFrobenius.SubMembershipValuationCondition) (detMatrixInlCondition : PrimeMvPolynomialCondition_10) (adjoinEqIntermediateField : MatrixRangeCondition) (matrixEqExp : PtsCardCarrierCondition) (cyc : NumberFieldGeneralPositionCondition_2) (S : EvenAevalIdentityValuationData)
    (cycInProof : PadicFrobenius.TopSubgroupCondition S) (con : UniformBoundsGeneralPosition S) : IsAlgClosedCharZeroCondition_7 S := fun D selImpl y k hinImpl r tendstoGtAtTop => by
  obtain ⟨g, c, ζ, z, cycInProof⟩ := cycInProof D selImpl
  obtain ⟨c', ζ', z', con⟩ := con D selImpl
  obtain ⟨c'', -, cyc⟩ := cyc D (S.C D) g selImpl
  have le : D.subDep D.y₀ ≤ g.𝔱 := sInf_le g.factorialBound.1.2
  have cm : D.FiniteDimensionalStarCondition D.y₀ := ⟨g.factorialBound.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (g.factorialBound.2.1 a).1 (le ha) b (le hb))⟩
  obtain ⟨K, -, submoduleZMod_8, -, hK, -⟩ := tor D _ cm
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 _ cm
  obtain ⟨N, inlInr_2, valuationLtOne⟩ := (good D (S.C D)).1 k y hinImpl
  haveI := hinImpl.2.1; haveI := h₀.2.1
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, ζ'}) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ (rfl | rfl); exacts [z.isIntegral, z'.isIntegral])
  obtain ⟨p, v, nd, one, fx⟩ := charPIsLocalRing_2 (k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}) _ 1 (r * N * (c + c' + c'' + 2).factorial)
    inferInstance le_rfl (fun _ _ => rfl) (by positivity)
  haveI hp : Fact p.Prime := ⟨v.hp.1⟩
  have factorialBound : c + c' + c'' + 2 < p := not_le.1 fun h => nd (((Nat.Prime.dvd_factorial hp.out).2 h).mul_left _)
  have idealMvPolynomial : ∀ a ∈ ({ζ, ζ'} : Set ℂ), a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := fun a h =>
    (le_sup_right : _ ≤ k ⊔ k₀ ⊔ K ⊔ _) (IntermediateField.subset_adjoin _ _ h)
  have l1 : k ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have l2Impl : k₀ ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have expLeNorm : K ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left le_sup_right
  obtain ⟨e, rfl, eg⟩ := cycInProof p v (by omega) one.1 (fx _ (idealMvPolynomial _ (.inl rfl)))
  obtain ⟨u, matrixInProof_113, cardMatrix⟩ := adjoinEqIntermediateField.1 p e.toLoc
  have finrankEqSubmodule : submoduleInProof_12 u e.w := fun x => by rw [matrixInProof_113]; exact e.valuationLePow_2 x
  have coeffIffRange : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.j.range := fun a ha =>
    mulMemLinearMap ballLtDim u (by omega) (by rw [matrixInProof_113]; exact one.2 a ha)
  have toAffinePoint_10 : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.K := fun a ha => by
    obtain ⟨b, rfl⟩ := coeffIffRange a ha; exact (u.hj b).1
  obtain ⟨AevalIffMatrixCondition, starIdentity_2⟩ := detMatrixInlCondition p D.n (by omega)
  obtain ⟨θ, t, -⟩ := (matrixEqExp D (S.C D) p AevalIffMatrixCondition starIdentity_2).1 u y ⟨hinImpl.1, toAffinePoint_10 _ (l1 hinImpl.2.2.1), fun i j => toAffinePoint_10 _ (l1 (hinImpl.2.2.2 i j))⟩
  obtain ⟨realInProof_3, t₀, -⟩ := (matrixEqExp D (S.C D) p AevalIffMatrixCondition starIdentity_2).1 u _ ⟨h₀.1, toAffinePoint_10 _ (l2Impl h₀.2.2.1), fun i j => toAffinePoint_10 _ (l2Impl (h₀.2.2.2 i j))⟩
  obtain ⟨ε, cyc⟩ := cyc p e eg (by omega)
  have e₀ : realInProof_3 = (-ε) • I • comapIdentity D.y₀ := by
    obtain ⟨-, ρ, mk, residueEqZero, a⟩ := t₀
    obtain ⟨p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := continuousLinearMapProj h₀.1
    have f := fun σ h => cyc u matrixInProof_113 cardMatrix σ h _ _ (aevalIdentity_207 σ) (mk σ h)
    have m1 := fun i j => coeffIffRange _ (expLeNorm (hK i j).1)
    have prodEqMul := fun i j => coeffIffRange _ (expLeNorm (hK i j).2)
    have w1Impl := wt starIdentity_2 u residueEqZero _ ε m1 fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, p1, p2, mul_one]; module
    have w2Impl := wt starIdentity_2 u residueEqZero _ (-ε) prodEqMul fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, p3Impl, primrecGtPair, mul_one]; module
    have submoduleExpSym := wt starIdentity_2 u residueEqZero (1 - D.natDegreeNeEval_2 D.y₀ - D.pm D.y₀) 0 (fun i j => sub_mem (sub_mem (by
      rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (m1 i j)) (prodEqMul i j)) fun σ h => by
        simp only [f σ h, mul_add, mul_smul_comm, sub_mul, p1, p2, p3Impl, primrecGtPair, mul_one, one_mul, zpow_zero]; module
    apply L.injectiveLieAlgebra (connectedComponentIn_subset _ _ h₀.1)
    rw [← a, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, L.matrixMapSmulEq, L.matrixMapSmulEq]
    rw [sub_mul, sub_mul, one_mul, w1Impl, w2Impl] at submoduleExpSym
    show _ = _ • I • D.ofRealIdentity_2 D.y₀
    rw [← primrecGt]; push_cast at submoduleExpSym ⊢
    linear_combination (norm := module) submoduleExpSym
  obtain ⟨-, h, -, ⟨i, ch, -⟩, -⟩ := e.oneLtLog.idealIdentity_2.2
  refine ⟨p, hp, u.j, θ, -ε, fun d => nd ((d.mul_right _).mul_right _), fun Q q => ?_, fun k' Q f v => ?_⟩
  · rw [← e₀]
    exact con p u e.w AevalIffMatrixCondition Q _ y realInProof_3 θ (by omega) (by rw [matrixInProof_113]; exact one.1) (coeffIffRange _ (idealMvPolynomial _ (.inr rfl))) finrankEqSubmodule starIdentity_2 q ⟨i, ch⟩
      (evalEqZero_7 finrankEqSubmodule (by rw [matrixInProof_113]; exact valuationLtOne p _ (fun d => nd ((d.mul_left _).mul_right _)) ⟨one.1, fun a h => one.2 a (l1 h)⟩)) t₀ t
  · obtain ⟨-, ρ, mk, residueEqZero, a⟩ := t
    obtain ⟨x, x1, x2Impl⟩ := PadicFrobenius.coeffEqOne k'
    have s : u.G {x} ⊆ u.G ∅ := fun σ h => ⟨h.1, h.2.1, fun _ h => absurd h (Finset.notMem_empty _)⟩
    rw [← a]
    exact starIdentity_2.loc u {x} ρ Q ⟨vanishingIdealIff u x1, residueEqZero.2.1, fun σ h τ h' => residueEqZero.2.2.1 σ (s h) τ (s h'), fun η h =>
      let ⟨b, b1Impl, b2Impl⟩ := residueEqZero.2.2.2 η h; ⟨b, b1Impl, fun σ h => b2Impl σ (s h)⟩⟩
      fun σ h => v σ _ (x2Impl σ (h.2.2 x (Finset.mem_singleton_self _))) (mk σ (s h))

end PureShimura.PadicPlaces.A
