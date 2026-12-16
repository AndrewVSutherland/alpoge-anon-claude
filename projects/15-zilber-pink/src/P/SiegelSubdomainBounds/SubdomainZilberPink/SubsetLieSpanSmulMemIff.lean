import P.SiegelSubdomainBounds.SubdomainZilberPink.VanishingIdealLie
import P.SiegelSubdomainBounds.SubdomainZilberPink.TraceTraceSmul
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.ToRW

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.LinearCombinationApplySingleCastTheory
open Matrix Finset SymplecticEmbeddingZilberPink SymplecticEmbeddingZilberPink.B SymplecticEmbeddingZilberPink.FiniteIndexOfFiniteQuotientZeroTheory
open SiegelModularVarieties (Pt matrixSymplecticGroup submoduleAddSubmonoid Lie idealMvPowerSeries_2 DerivationConstLinOrdCases existsSurjectiveMapRingHom pNeEval toR derivationInProof IntegralIdentityLogCondition coefficientNormImpl TendstoFilterCondition SubmoduleFinrankCondition ModelSequenceOfBlowupsCondition LieSubmoduleCondition LieSubmoduleSubmoduleCondition_3 SymplecticGroupSubDepCondition SubSubmoduleCondition CoreCondition MatrixSubmoduleCondition eNNRealIdentity MatrixIsSymmHermiteHermiteData)
open SubdomainZilberPink (matrixInProof_2 matrixInProof_65)
open SubdomainZilberPink.LieCoreConditionCondition (mulMemAdd_4 eqOrNeRoot coreCondition_12 coreCondition_10)
open SiegelOptimalBounds (ContainsSpecialLinearImpl E Le polynomialIdentity_2 up cardLeMinpoly)
open PureShimura (LieLattice pts expSym)
open scoped Nat
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m N B M : ℕ}

theorem valuationEqAeval {ι : Type} {f : ι → ℚ} (h : ∀ i, matrixInProof_38 B (f i)) : ∃ k : ι → ℤ, ∀ i, (k i : ℚ) = B ! * f i ∧ |k i| ≤ (B ! * B : ℕ) := by
  choose s hs using fun i => Nat.dvd_factorial (f i).den_pos (h i).2
  refine ⟨fun i => s i * (f i).num, fun i => ⟨?_, ?_⟩⟩
  · rw [hs i, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.cast_le.2 (Nat.mul_le_mul (Nat.le_of_dvd B.factorial_pos ⟨_, (hs i).trans (mul_comm _ _)⟩) (h i).1)

theorem den (l1 : coefficientNormImpl) (logLeMul : ModelSequenceOfBlowupsCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (liftExistsNatGe : SiegelModularVarieties.MumfordTateBounds.ContainsSpecialLinearLieCondition_3) : IsAlgClosedMvPolynomialCondition_2 := fun D g m c R ⟨b, _⟩ ⟨matrixGeneralLinearGroup_2, _, h1, h2⟩ => by
  obtain ⟨κ, k1Impl, k2Impl⟩ := liftExistsNatGe g 1 one_pos R b matrixGeneralLinearGroup_2 (by rw [inv_one]; exact Nat.one_le_cast.2 (le_trans (by norm_num) b))
  obtain ⟨N, n1, n2Impl⟩ := (k2Impl c.prodMemF c.τ₀ ((dimInProof_5 g _).2.1 _ (subIff_2 logLeMul (memMatrixMembership c l1))).1).2 (R ! * R : ℕ) (Nat.cast_nonneg _) fun A a => by
    have s : ∀ Y ∈ c.prodMemF, (∀ i j, matrixInProof_38 R (Y i j)) → Y ∈ Submodule.span ℚ {x | x ∈ (c.prodMemF : Set (matrixSymplecticGroup g ℚ)) ∧ ∃ z : matrixSymplecticGroup g ℤ, x = ThetaFunctions.isAlgebraicIff z ∧
        ∀ i j, (|z i j| : ℝ) ≤ (R ! * R : ℕ)} := fun Y y h => by
      obtain ⟨k, e⟩ := valuationEqAeval (f := fun p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => Y p.1 p.2) fun p => h _ _
      exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 R.factorial_ne_zero : (R ! : ℚ) ≠ 0)).1 (Submodule.subset_span
        ⟨c.prodMemF.smul_mem _ y, of fun i j => k (i, j), Matrix.ext fun i j => (e (i, j)).1.symm, fun i j => by exact_mod_cast (e (i, j)).2⟩)
    obtain ⟨x, w, rfl⟩ := (addIff_7 c A).1 a
    rw [SetLike.mem_coe, castInProof_3, castInProof_10]
    exact add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (s (c.ρ i) (LieSubalgebra.subset_lieSpan (.inl ⟨i, rfl⟩)) (h1 i)))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (s (c.z i) (LieSubalgebra.subset_lieSpan (.inr ⟨i, rfl⟩)) (h2 i)))
  have r := SiegelOptimalBounds.rBound 13 R
  refine ⟨N, (show N ≤ (R ! * R + 2) ^ κ by exact_mod_cast n2Impl).trans (up (polynomialIdentity_2 (k := 13) b ?_)), n1⟩
  repeat' first | exact Le.subInProof_2 r | exact Le.subInProof_2 k1Impl | (apply Le.mvPolynomialOfNat; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial

def diagonalFMembership (𝔨 : Lie g) (N B : ℕ) : Prop := ∃ v : DerivationConstLinOrdCases g ℤ, (∀ a b, |v a b| ≤ B) ∧ ∀ A, derivationInProof (eNNRealIdentity v A) ∈ 𝔨 ∧ (derivationInProof A ∈ 𝔨 → eNNRealIdentity v A = (N : ℤ) • A)
theorem logBound_4 (s : ℤ) (A : matrixSymplecticGroup g ℤ) : derivationInProof (s • A) = (s : ℚ) • derivationInProof A := Matrix.ext fun _ _ => Int.cast_mul _ _
theorem jIdentity {𝔨 lieComap : Lie g} (inlInr_2 : 0 < N) (p : diagonalFMembership 𝔨 N B) (p' : diagonalFMembership lieComap N B) (l : (g + g) * (g + g) * (B * B) + N * B < M) {ε ε' : matrixSymplecticGroup g ℤ}
    (h1 : CoreCondition M ε 1) (h2 : CoreCondition M ε' 1) (h : ∀ A ∈ lieComap, derivationInProof ε * A * derivationInProof ε' ∈ 𝔨) : lieComap ≤ 𝔨 := fun X hX => by
  obtain ⟨v, b, p⟩ := p
  obtain ⟨v', b', p'⟩ := p'
  obtain ⟨C, rfl⟩ := SiegelModularVarieties.hPowIdentity_8.matrixIff.1 h1
  obtain ⟨C', rfl⟩ := SiegelModularVarieties.hPowIdentity_8.matrixIff.1 h2
  have n0 : ((N : ℤ) : ℚ) ≠ 0 := by exact_mod_cast inlInr_2.ne'
  have k : ∀ A : matrixSymplecticGroup g ℤ, derivationInProof A ∈ lieComap → (∀ i j, |A i j| ≤ B) → derivationInProof A ∈ 𝔨 := fun A a s => by
    obtain ⟨W, e⟩ : ∃ W, (1 + (M : ℤ) • C) * A * (1 + (M : ℤ) • C') = A + (M : ℤ) • W := ⟨C * A * (1 + (M : ℤ) • C') + A * C', by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module⟩
    have u := (p ((1 + (M : ℤ) • C) * A * (1 + (M : ℤ) • C'))).2 (by rw [mulMemAdd_4, mulMemAdd_4]; exact h _ a)
    rw [e] at u
    refine (𝔨.toSubmodule.smul_mem_iff n0).1 (logBound_4 N A ▸ (?_ : eNNRealIdentity v A = (N : ℤ) • A) ▸ (p A).1)
    ext i j
    refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (m := M) ⟨N * W i j - eNNRealIdentity v W i j, ?_⟩ ((abs_sub _ _).trans_lt ((add_le_add
      ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ (B * B : ℤ) fun q _ => (abs_mul _ _).trans_le
        (mul_le_mul (b _ _) (s _ _) (abs_nonneg _) (Nat.cast_nonneg _)))) ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (s i j) (abs_nonneg _)))).trans_lt ?_)))
    · have := congrFun₂ u i j
      simp only [eNNRealIdentity, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_left_comm (v _ _),
        ← mul_sum] at this ⊢
      linear_combination this
    simp only [card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, Nat.abs_cast]
    exact_mod_cast l
  obtain ⟨d, d0, A, e⟩ := SubdomainZilberPink.LieCoreConditionCondition.cardIdentityEqSingle X
  refine (𝔨.toSubmodule.smul_mem_iff d0).1 (e ▸ (𝔨.toSubmodule.smul_mem_iff n0).1 ?_)
  rw [← logBound_4, ← (p' A).2 (e ▸ lieComap.smul_mem d hX), show derivationInProof (eNNRealIdentity v' A) = ∑ q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, (A q.1 q.2 : ℚ) • derivationInProof (of fun i j => v' (i, j) q) from
    Matrix.ext fun i j => by simp [derivationInProof, eNNRealIdentity, Matrix.sum_apply, mul_comm]]
  refine sum_mem fun q _ => Submodule.smul_mem _ _ (k _ ?_ fun _ _ => b' _ _)
  rw [show (of fun i j => v' (i, j) q) = eNNRealIdentity v' (of fun i j => if (i, j) = q then 1 else 0) from Matrix.ext fun i j => by simp [eNNRealIdentity]]
  exact (p' _).1
theorem matrixInProof_583 (l2Impl : TendstoFilterCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) {c : ℝ} {C : ℕ} (leCiSupBddAboveRangeLe : SiegelOptimalBounds.FlipConditionCondition g c C)
    (red : ∀ σ ∈ pNeEval g, ∃ γ : submoduleAddSubmonoid g, MatrixIsSymmHermiteHermiteData c (SiegelModularVarieties.arithmeticActionImpl γ.1 σ)) {𝔥 : Lie g} {τ₀ : Pt g} (a₀ : IntegralIdentityLogCondition 𝔥 τ₀) (hN : MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N)
    (l : (g + g) * (g + g) * (C * N ^ 2 * (C * N ^ 2)) + N * (C * N ^ 2) < M) {δ : submoduleAddSubmonoid g} (coreCondition_55 : CoreCondition M δ.1 1) {τ : Pt g} (hτ : τ ∈ existsSurjectiveMapRingHom 𝔥)
    (hτ' : SiegelModularVarieties.arithmeticActionImpl δ.1 τ ∈ existsSurjectiveMapRingHom 𝔥) : matrixInProof_2 𝔥 (matrixInProof_65 δ) := fun A hA => by
  obtain ⟨-, -, inlEqMvPolynomial, -⟩ := (dimInProof_5 g τ₀).2.1 𝔥 a₀
  obtain ⟨a1, a2, -, a4Impl⟩ := l2Impl g
  obtain ⟨γ, hγ⟩ := red _ hτ'.1
  have k : ∀ (α : submoduleAddSubmonoid g), ∀ σ ∈ existsSurjectiveMapRingHom 𝔥, MatrixIsSymmHermiteHermiteData c (SiegelModularVarieties.arithmeticActionImpl α.1 σ) → ∃ 𝔨, diagonalFMembership 𝔨 N (C * N ^ 2) ∧ ∀ X,
      X ∈ 𝔥 ↔ derivationInProof α.1 * X * derivationInProof α⁻¹.1 ∈ 𝔨 := fun α σ hσ r => by
    obtain ⟨e, -, f⟩ := mulVecLinArithmeticAction g _ (a2 α).1
    obtain ⟨𝔨, cjImpl⟩ := e 𝔥
    obtain ⟨-, f1, f2⟩ := f _ _ cjImpl
    have o := (f2 σ hσ.1).1 ((inlEqMvPolynomial σ).1 hσ)
    obtain ⟨v, b, p⟩ := leCiSupBddAboveRangeLe 𝔨 _ N r (a1 _ _ ▸ o) (f1 α rfl N hN)
    refine ⟨𝔨, ⟨v, fun i j => by exact_mod_cast b i j, fun Y => ⟨(p Y).1, fun y => Matrix.ext fun i j => Int.cast_injective (α := ℝ) ?_⟩⟩,
      by rw [← Matrix.inv_eq_left_inv (eqOrNeRoot α)]; exact cjImpl⟩
    simpa [eNNRealIdentity, derivationInProof, -zsmul_eq_mul] using congrFun₂ (((addBound_3 g 𝔨 _ o).2.2.2.2.2 N v ⟨hN.1, p⟩).2.1 _ (Submodule.subset_span ⟨_, y, rfl⟩)) i j
  obtain ⟨𝔨, k1Impl, k2Impl⟩ := k γ _ hτ' hγ
  obtain ⟨lieComap, k3, k4⟩ := k (γ * δ) τ hτ (by
    rwa [a1, Submonoid.coe_mul, mulMemAdd_4, ((a4Impl _ (a2 δ).1).2 τ hτ.1).2.2 _ (a2 γ).1, ← a1, ← a1])
  have idealSpan_2 : ∀ α β : submoduleAddSubmonoid g, derivationInProof (α * β).1 = derivationInProof α.1 * derivationInProof β.1 := fun α β => mulMemAdd_4 _ _
  have le := jIdentity hN.1 k1Impl k3 l (coreCondition_12 γ (coreCondition_10 coreCondition_55)) (coreCondition_12 γ coreCondition_55) fun X hX => by
    have i := eqOrNeRoot (γ * δ)⁻¹
    rw [inv_inv] at i
    have := (k2Impl _).1 ((k4 (derivationInProof (γ * δ)⁻¹.1 * X * derivationInProof (γ * δ).1)).2 (by
      rwa [← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one]))
    simpa only [_root_.mul_inv_rev, idealSpan_2, mul_assoc] using this
  refine ⟨derivationInProof δ.1 * A * derivationInProof δ⁻¹.1, (k2Impl _).2 (by
    simpa only [_root_.mul_inv_rev, idealSpan_2, mul_assoc] using le ((k4 A).1 hA)), ?_⟩
  have : matrixInProof_65 δ = (derivationInProof δ.1).map (Rat.castHom ℝ) := by ext i j; simp [matrixInProof_65, derivationInProof]
  rw [this]
  refine (Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (Eq.trans ?_ (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [mul_assoc, eqOrNeRoot, mul_one]

theorem existsMatrixExpSym_2 (expLeNorm : SubmoduleFinrankCondition) (lin : CardCondition_2) {L : LieLattice n} {J₀ : Fin n → ℝ} {c : UniformlyEncardCondition L J₀ g m} (h₀ : J₀ ∈ pts L) {R : ℕ} (b : ContainsSpecialLinearImpl R)
    (s1 : (g + g) * (g + g) ≤ R) (s2 : n + m ≤ R) (h1 : ∀ i a b, matrixInProof_38 R (c.ρ i a b)) (h2 : ∀ i a b, matrixInProof_38 R (c.z i a b)) {a : submoduleAddSubmonoid g}
    (z : a ∈ subgroupInProof_19 c.prodMemF) (h : CoreCondition (3 * ((E 1 R)! * R !)) a.1 1) :
    ∃ X : Matrix (Fin n) (Fin n) ℤ, expSym 3 X 1 ∧ subalgebraInProof_9 c a (X.map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) (Fin n ⊕ Fin m) ℚ, A = of fun p k => k.elim c.ρ c.z p.1 p.2 := ⟨_, rfl⟩
  obtain ⟨G, g1, g2⟩ := lin _ _ R A b (by simpa using s1) (by simpa using s2) fun p k => by
    subst hA; cases k; exacts [h1 _ _ _, h2 _ _ _]
  have avImpl : ∀ u p, (A *ᵥ u) p = (continuousLinearMapProj_2 ℚ c (u ∘ .inl) + lowOnePoint ℚ c (u ∘ .inr)) p.1 p.2 := fun u p => by
    simp [hA, mulVec, dotProduct, castInProof_3, castInProof_10, Matrix.sum_apply, mul_comm]
  have pi : ∀ x w i, ∑ p, G (.inl i) p * (continuousLinearMapProj_2 ℚ c x + lowOnePoint ℚ c w) p.1 p.2 = x i := fun x w i => by
    have := xEqY_11 c h₀ (commuteInProof_5 c _) (commuteInProof_5 c _) (Matrix.ext fun i j => (avImpl (G *ᵥ A *ᵥ Sum.elim x w) (i, j)).symm.trans
      ((by rw [mulVec_mulVec, mulVec_mulVec, g1] : _ = (A *ᵥ Sum.elim x w) (i, j)).trans (avImpl _ _)))
    exact (sum_congr rfl fun p _ => congrArg _ (avImpl (Sum.elim x w) p).symm).trans (congrFun this i)
  obtain ⟨k, hk⟩ := valuationEqAeval (f := fun p : Fin n × idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => c.ρ p.1 p.2.1 p.2.2) fun _ => h1 _ _ _
  obtain ⟨l, hl⟩ := valuationEqAeval (f := fun p : Fin n × idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => G (.inl p.1) p.2) fun _ => g2 _ _
  obtain ⟨V, hV⟩ := SiegelModularVarieties.hPowIdentity_8.matrixIff.1 h
  have r : ∀ j, c.ρ j = continuousLinearMapProj_2 ℚ c (Pi.single j 1) + lowOnePoint ℚ c 0 := fun j => by
    rw [map_zero, add_zero, continuousLinearMapProj_2, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h3 : ∀ j, ∃ (s : Fin n → ℤ) (w : Fin m → ℝ), cjImpl ℝ a (toR (c.ρ j)) =
      continuousLinearMapProj_2 ℝ c (fun i => ((1 : Matrix _ _ ℤ) i j + 3 * s i : ℤ)) + lowOnePoint ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (addIff_7 c _).1 ((((expLeNorm g).2.2 c.prodMemF).2.1 (cjImpl ℚ a (c.ρ j))).1 (by
      rw [toRIdentity_10]
      exact nz z _ (Submodule.subset_span ⟨_, (addIff_7 c _).2 ⟨_, _, r j⟩, rfl⟩)))
    let q : matrixSymplecticGroup g ℤ →+* matrixSymplecticGroup g ℚ := (Int.castRingHom ℚ).mapMatrix
    obtain ⟨W, hW⟩ : ∃ W, cjImpl ℚ a (c.ρ j) = c.ρ j + (3 * (E 1 R)! : ℚ) • q W := by
      obtain ⟨K, e1⟩ : ∃ K, q K = (R ! : ℚ) • c.ρ j := ⟨of fun u v => k (j, u, v), Matrix.ext fun u v => (hk (j, u, v)).1⟩
      have e2 : idealEqTop ℚ a = 1 + (3 * ((E 1 R)! * R !) : ℚ) • q V := (congrArg q hV).trans (by
        rw [map_add, map_one, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]; push_cast; rfl)
      have e3Impl : cjImpl ℚ a (c.ρ j) = c.ρ j + (idealEqTop ℚ a * c.ρ j - c.ρ j * idealEqTop ℚ a) * idealEqTop ℚ a⁻¹ := by
        rw [sub_mul, mul_assoc (c.ρ j), mulEqOne_50, mul_one, add_sub_cancel, starRingEndIdentity_2]
      refine ⟨(V * K - K * V) * a⁻¹.1, ?_⟩
      rw [e3Impl, map_mul, map_sub, map_mul, map_mul, e1, show q a⁻¹.1 = idealEqTop ℚ a⁻¹ from rfl]
      generalize idealEqTop ℚ a⁻¹ = b
      rw [e2]
      simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    refine ⟨fun i => ∑ p, l (i, p) * W p.1 p.2, fun i => w i, ?_⟩
    rw [← toRIdentity_10, e, toRIdentity_4, toRIdentity_6, toRIdentity_8]
    refine congrArg (continuousLinearMapProj_2 ℝ c · + _) (funext fun i => (congrArg _ ?_).trans (Rat.cast_intCast _))
    have u := pi (Pi.single j 1) 0 i
    rw [← r] at u
    rw [← pi y w i, ← e, hW]
    simp only [Matrix.add_apply, Matrix.smul_apply, mul_add, sum_add_distrib, u, Int.cast_add, Int.cast_mul, Int.cast_sum, (hl _).1, mul_sum]
    exact congrArg₂ _ (by simp [Pi.single_apply, one_apply]) (sum_congr rfl fun p _ => by simp [q]; ring)
  choose s w hX using h3
  refine ⟨of fun i j => (1 : Matrix _ _ ℤ) i j + 3 * s j i, fun i j => ⟨s j i, add_sub_cancel_left _ _⟩, fun x v => ?_⟩
  obtain ⟨v', e⟩ := existsMapZeroZeroAdd h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : ∀ X : Fin n → Fin n → ℤ, (of X).map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X i j : ℝ) := fun X => funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show continuousLinearMapProj_2 ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]

theorem valuationLePow {T w x y : ℕ} (u1 : y ≤ T) (primrecGtUnpair : x ≤ T) (wittVector : w ≤ T) (u4 : g ≤ T) (hNLeT_2 : N ≤ T) :
    Le 99 T (((g + g) * (g + g) * (w * N ^ 2 * (w * N ^ 2)) + N * (w * N ^ 2) + 1) * (3 * (x ! * y !))) :=
  have a : Le 3 T (g + g) := (Le.subInProof_2 u4).add (.subInProof_2 u4)
  have b : Le 3 T (w * N ^ 2) := (Le.subInProof_2 wittVector).mul (Le.pow (j := 0) (.subInProof_2 hNLeT_2) .ackBound)
  have c : Le 5 T (N * (w * N ^ 2)) := (Le.subInProof_2 hNLeT_2).mul b.mono
  have d : Le 7 T (3 * (x ! * y !)) := Le.mul .ackBound ((Le.primrecGtFactorial (j := 3) (.subInProof_2 primrecGtUnpair)).mul (Le.primrecGtFactorial (j := 3) (.subInProof_2 u1)))
  (((((a.mul a).mul (b.mul b)).add c).add .ackBound).mul d).mono
theorem totalDegreeEqAeval_2 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (expLeNorm : SubmoduleFinrankCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) (p : FamIsAlgClosedCondition) (o : ForAllDataFrameCondition_2) : CardConditionSubmonoidEndCondition_3 := by
  rintro lin totalDegreeIffEval leCiSupBddAboveRangeLe D g m c R finrankEqProd sz ⟨t, t0, t1, red⟩ τ natDegreeEqQ
  obtain ⟨N, n1, n2Impl⟩ := totalDegreeIffEval D g m c R finrankEqProd sz
  obtain ⟨b, ⟨nR, -⟩, -⟩ := finrankEqProd
  obtain ⟨matrixGeneralLinearGroup_2, matrixInProof_60, h1, h2⟩ := sz
  have finsuppAntidiagIffDegree : ∀ {q}, matrixInProof_38 R q → matrixInProof_38 (E 1 R) q := fun h => ⟨cardLeMinpoly 1 h.1, cardLeMinpoly 1 h.2⟩
  have addBound := fun a => existsMatrixExpSym_2 expLeNorm lin D.mem (b.E 1) (SiegelOptimalBounds.integralBoundEqMin b ((((Le.subInProof_2 matrixGeneralLinearGroup_2).add (.subInProof_2 matrixGeneralLinearGroup_2)).mul ((Le.subInProof_2 matrixGeneralLinearGroup_2).add (.subInProof_2 matrixGeneralLinearGroup_2)) :
    Le 2 R _).mono)) (SiegelOptimalBounds.integralBoundEqMin b (((Le.subInProof_2 nR).add (.subInProof_2 matrixInProof_60) : Le 1 R _).mono)) (fun _ _ _ => finsuppAntidiagIffDegree (h1 _ _ _))
    (fun _ _ _ => finsuppAntidiagIffDegree (h2 _ _ _)) (a := a)
  have dl := fun δ τ => matrixInProof_583 l2Impl addBound_3 dimInProof_5 mulVecLinArithmeticAction (leCiSupBddAboveRangeLe g t R b matrixGeneralLinearGroup_2 t0 t1) red (subIff_2 logLeMul (memMatrixMembership c l1)) n2Impl (Nat.lt_succ_self _) (δ := δ) (τ := τ)
  have u1 : E 1 R ≤ E 16 R := up le_rfl
  have primrecGtUnpair : E 1 (E 1 R) ≤ E 16 R := up (SiegelOptimalBounds.addIdentity_3 1 1 R).le
  have wittVector : E 12 R ≤ E 16 R := up le_rfl
  have u4 := cardLeMinpoly 16 matrixGeneralLinearGroup_2
  generalize E 1 (E 1 R) = x at addBound primrecGtUnpair
  generalize E 1 R = y, E 12 R = w at addBound dl u1 wittVector
  refine ⟨((g + g) * (g + g) * (w * N ^ 2 * (w * N ^ 2)) + N * (w * N ^ 2) + 1) * (3 * (x ! * y !)),
    mul_pos (Nat.succ_pos _) (mul_pos three_pos (mul_pos x.factorial_pos y.factorial_pos)),
    up (polynomialIdentity_2 (k := 16) b (valuationLePow u1 primrecGtUnpair wittVector u4 n1)), fun δ h x hx x' hx' e => ?_⟩
  have z : δ ∈ subgroupInProof_19 c.prodMemF := Subgroup.subset_closure (dl δ (τ x) (fun i j => (Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)).trans (h i j))
    (natDegreeEqQ x hx).1 (e ▸ (natDegreeEqQ x' hx').1))
  replace h : CoreCondition _ δ.1 1 := fun i j => (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)).trans (h i j)
  obtain ⟨X, cg, hX⟩ := addBound δ z h
  obtain ⟨X', -, hX'⟩ := addBound δ⁻¹ (inv_mem z) (coreCondition_10 h)
  have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans
    ((jIdentity_2 D.mem (matEqMul_2 hX hX') (by rw [mul_inv_cancel]; exact subalgebraIffAlgebraicIndependent)).trans idealIdentityEqOne.symm))
  have auImpl := subalgebraElim D.mem l1 l2Impl p o z (γ := ⟨X, X', i, mul_eq_one_comm.1 i⟩) hX
  refine ⟨_, Subgroup.subset_closure ⟨auImpl, cg⟩, fun y hy => ?_⟩
  have v1 := natDegreeEqQ _ (auImpl.2.subset ⟨y, hy, rfl⟩)
  have v2 := arithmeticActionInProof_9 D.mem l1 l2Impl p hX (natDegreeEqQ y hy)
  exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)

end PureShimuraBounds.B.LinearCombinationApplySingleCastTheory
