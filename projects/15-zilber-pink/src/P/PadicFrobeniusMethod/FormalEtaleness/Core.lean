import P.PadicFrobeniusMethod.FormalEtaleness.MvPowerSeriesIsRegular
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.MapMatrixPeel

set_option autoImplicit false
noncomputable section
namespace PureShimura.sourceInProof_2
open Matrix PureShimura.L PureShimura.ChevalleyGroups
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
open Decompositions (StdIsUnitSepKaData MemToSubringFacToSubringData)
open PadicFrobenius (IsRegularIsAdicCompleteCondition Lift derivationSubmodule)
open PadicEtaleCharts (idealValuationSubring affineHeightIdeal PeriodPairMatrixPrimData EvalCondition_2 sumSubDistribSubEqAddNegGt)
variable {n l p N : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {μ : Fin l → ℤ} {σ : W →+* W}
theorem mapMatrixIdentity_36 (f : O →+* R) (a : O) (M : FlipCondition n O) : f.mapMatrix (a • M) = f a • f.mapMatrix M := by ext; simp
theorem mapMatrixEqDerivationSubmodule (f : O →+* R) : f.mapMatrix (derivationSubmodule p H μ O) = derivationSubmodule p H μ R := by simp [derivationSubmodule]
theorem mapMatrixIdentity_34 (f : O →+* R) (ν) : f.mapMatrix (sumSubDistribSubEqAddNegGt p H μ N ν O) = sumSubDistribSubEqAddNegGt p H μ N ν R := by simp [sumSubDistribSubEqAddNegGt]
theorem spanIff_2 {k : ℕ} {a b : FlipCondition n R} : affineHeightIdeal p k a b ↔ ∃ E, a = b + (p : R) ^ k • E :=
  ⟨fun h => by
    choose E hE using fun i j => Ideal.mem_span_singleton.1 (h i j)
    exact ⟨of E, eq_add_of_sub_eq' (Matrix.ext hE)⟩,
  by rintro ⟨E, rfl⟩ i j; rw [add_sub_cancel_left]; exact Ideal.mem_span_singleton.2 ⟨_, rfl⟩⟩
theorem addNonneg_7 {ν} (hμ : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) (i) :
    0 ≤ 2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ∧ 2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ≤ 4 * N := by
  have := abs_le.1 (hμ i); have := abs_le.1 (hν i)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  constructor <;> nlinarith [Int.natCast_nonneg N]
variable (p H μ σ) in
def Core : Prop := ∀ (O : Type) [CommRing O] (j : W →+* O) (φ : O →+* O) N (Γ w : FlipCondition n O), IsRegularIsAdicCompleteCondition p O → (idealValuationSubring p O).IsMaximal → Lift p φ →
  PadicFrobenius.mvPolynomialInProof_6 p H (evalGt ⊤ μ) N Γ → affineHeightIdeal p (2 * N) (Γ.map φ) (w * Γ) → ∃ x ∈ PeriodPairMatrixPrimData p H μ σ N, ∃ g, IsUnitCondition H.L g ∧ Γ * derivationSubmodule p H μ O ^ N = g * x.map j
variable (H) in
def valuationSubringArithmeticAction (c : ℕ) : Prop := ∃ 𝒟 : Finset (FlipCondition n ℤ), ∀ (R : Type) [CommRing R] [IsLocalRing R], SubringLamCondition c (⊤ : Subring R) → ∀ g : FlipCondition _ R,
  IsUnitCondition H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k

theorem sMemEval {V₀ : ValuationSubring ℚ} {ϖ : ℚˣ} (hϖ : ϖ.1 = p) (U : MemToSubringFacToSubringData V₀ ϖ) (ι : V₀.toSubring →+* W) (hι : ∀ a, σ (ι a) = ι a)
    (γ : StdIsUnitSepKaData H V₀.toSubring) {c₀ : ℕ} (hc : IsUnit (c₀.factorial : V₀.toSubring)) (auImpl : valuationSubringArithmeticAction H c₀) (hμ : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1)
    (hp : p.Prime) : Core p H μ σ := by
  rintro O _ j φ N Γ w P M L ⟨h1, ⟨Γ', h2⟩, h3⟩ e
  obtain ⟨F, _, _, f, ψ, V, formsInProof_11, singleMembership, hψ, hV, valuationAlgebraMap_7, traceEqZero, as⟩ := mvPolynomialEqEval P M hp L
  let c := Rat.castHom F
  obtain rfl : Units.map c ϖ = formsInProof_11 := Units.ext (by rw [valuationAlgebraMap_7, ← map_natCast c, ← hϖ]; rfl)
  have hMapMatrix := γ.map (j.comp ι)
  have δ := (hMapMatrix.map f).toTwoFamGenSymData
  have γ₀ := (γ.map V₀.toSubring.subtype).toTwoFamGenSymData
  have p0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have filterIdentity := pow_ne_zero N p0
  obtain ⟨g, eg⟩ : ∃ g, f.mapMatrix Γ = (p : F) ^ N • g := ⟨_, (smul_inv_smul₀ filterIdentity _).symm⟩
  obtain ⟨g', hSubEqGam⟩ : ∃ g, f.mapMatrix Γ' = (p : F) ^ N • g := ⟨_, (smul_inv_smul₀ filterIdentity _).symm⟩
  have cn : ∀ {a b : FlipCondition n F}, (p : F) ^ N • a = (p : F) ^ N • b → a = b := fun h => smul_right_injective _ filterIdentity h
  have gg : g * g' = 1 := cn (cn (by
    have := congrArg f.mapMatrix h2
    rwa [map_mul, eg, hSubEqGam, mapMatrixIdentity_36, map_one, map_pow, map_natCast, smul_mul_assoc, mul_smul_comm, two_mul, pow_add, mul_smul] at this))
  have hg : IsUnitCondition H.L g := ⟨.of_mul_eq_one g' gg, aevalInProof_4 fun i => cn (cn (by
    have := congrArg f.mapMatrix (h1 (Pi.single i 1))
    rwa [mapMatrixIdentity_36, map_mul, map_mul, mapMatrixIdentity_8, mapMatrixIdentity_8, show f ∘ (Γ *ᵥ Pi.single i 1) = f.mapMatrix Γ *ᵥ Pi.single i 1 by ext; simp,
      show f ∘ Pi.single i 1 = Pi.single i 1 by ext; simp [Pi.single_apply], eg, map_pow, map_natCast, smul_mul_assoc, smul_mulVec,
      matrixMapSmulEq, smul_mul_assoc, mul_smul_comm] at this))⟩
  have hs : g ∈ submoduleInProof_7 H F (evalGt ⊤ μ) := by
    rw [← inv_smul_smul₀ filterIdentity g, ← eg]
    exact Submodule.smul_mem _ _ (mapMatrixMemSubmodule f fun a b h => not_not.1 (mt (h3 a b) h))
  obtain ⟨E, hE⟩ := spanIff_2.1 e
  have vAddRingChar : ψ.mapMatrix g = f.mapMatrix (w + E * Γ') * g := cn (by
    have := congrArg f.mapMatrix hE
    rw [show f.mapMatrix (Γ.map φ) = ψ.mapMatrix (f.mapMatrix Γ) from Matrix.ext fun _ _ => (hψ _).symm, map_add, map_mul, eg, mapMatrixIdentity_36,
      mapMatrixIdentity_36, map_pow, map_pow, map_natCast, map_natCast] at this
    rw [this, map_add, map_mul, hSubEqGam, add_mul, mul_assoc, smul_mul_assoc, mul_eq_one_comm.1 gg, smul_add, mul_smul_comm, mul_smul_comm,
      mul_one, two_mul, pow_add, mul_smul])
  have hw : f.mapMatrix (w + E * Γ') ∈ submonoidInProof_17 H f := gMemSubmonoid_2 hMapMatrix.toTwoFamGenSymData singleMembership (by
    rw [← mul_one (f.mapMatrix _), ← gg, ← mul_assoc, ← vAddRingChar]
    exact mulAssocMulNonsingInvCancelLeft (mapMatrixInProof_2 ψ hg) ⟨.of_mul_eq_one g (mul_eq_one_comm.1 gg), MvPolynomialIsHomogeneousCondition.fderivIdentity hg.2 gg⟩) fun _ _ => ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := (hc.map (j.comp ι)).exists_left_inv
  have hr' := congrArg f hr
  rw [map_natCast, map_mul, map_natCast, map_one] at hr'
  obtain ⟨𝒟, auImpl⟩ := auImpl
  obtain ⟨d, -, k, hk, e1⟩ := ((auImpl F (Decompositions.subringInProof_78 (.of_mul_eq_one_right _ hr')) g).1 hg).exists
  obtain ⟨m, hm, i1Impl⟩ := algebraMapIdentity_4 (M := aevalEqPolynomial_2 r d) (c := c) hψ hMapMatrix γ₀ singleMembership as hV traceEqZero hg (valuationIdentityIdentity_5 δ.two ▸ hk) (by
    rw [mapMatrixIdentity_22, aevalEqPolynomial_2, smul_mul_assoc, ← e1, smul_smul, hr', one_smul]) hs hw vAddRingChar
  obtain ⟨ν, -, k₁, hk₁, k₂, hk₂, e2⟩ := γ.toSubringMembership_3 U hm
  obtain ⟨K, hK, rfl⟩ := Decompositions.gEqSubtype γ.two hk₁
  obtain ⟨K', hK', rfl⟩ := Decompositions.gEqSubtype γ.two hk₂
  have tr : ∀ K : FlipCondition n V₀.toSubring, c.mapMatrix (V₀.toSubring.subtype.mapMatrix K) = f.mapMatrix ((j.comp ι).mapMatrix K) :=
    fun K => Matrix.ext fun _ _ => (aEqB_22 _ (f.comp (j.comp ι)) _).symm
  have ia : ∀ K ∈ G H (evalGt ⊤ μ) ⊤, f.mapMatrix ((j.comp ι).mapMatrix K) ∈ submonoidInProof_17 H f := fun K a => ⟨_, mapMatrixInProof_2 _ (γ.toTwoFamGenSymData.lieInProof_4 a), rfl⟩
  obtain ⟨A, hA, eA⟩ := mul_mem i1Impl (ia _ hK')
  have e3Impl := Decompositions.powIdentity_13 (H := H) (R := F) ν (Units.map (c : ℚ →* F) ϖ)
  nth_rw 1 [← mapMatrixEqUnits] at e3Impl
  rw [e2, map_mul, map_mul, tr, tr, mul_assoc, mul_assoc, mul_eq_one_comm] at e3Impl
  have e4 : g = f.mapMatrix A * (H.finrankEqSubmodule (-ν) (Units.map c ϖ) * f.mapMatrix ((j.comp ι).mapMatrix K)) := by
    rw [eA]; simp only [mul_assoc] at e3Impl ⊢; rw [e3Impl, mul_one]
  have b1Impl : ∀ i, H.wt i ⬝ᵥ ν ≤ N := fun i => by
    obtain ⟨_, ⟨A', -, rfl⟩, -, a1⟩ := mulIdentity_753 (f := f) ⟨A, hA, rfl⟩
    obtain ⟨_, ⟨B, -, rfl⟩, a2, -⟩ := mulIdentity_753 (ia _ hK)
    have : f.mapMatrix (A' * Γ * B) = (p : F) ^ N • H.finrankEqSubmodule (-ν) (Units.map c ϖ) := by
      rw [map_mul, map_mul, eg, e4, mul_smul_comm, ← mul_assoc, a1, one_mul, smul_mul_assoc, mul_assoc, a2, mul_one]
    have := (Decompositions.iffSubmoduleIffIntermediateField (A := V.toSubring) (ϖ := Units.map c ϖ) (r := N + H.wt i ⬝ᵥ -ν) (valuationAlgebraMap_7 ▸ natCast_mem _ p) fun h => by
      obtain ⟨b, hb⟩ := (hV _).1 h
      exact isUnitIffEval M (.of_mul_eq_one b (singleMembership (by rw [map_mul, hb, map_natCast, ← valuationAlgebraMap_7, map_one, Units.mul_inv])))).1
        ((hV _).2 ⟨_, (congrFun (congrFun this i) i).trans (by
          rw [Matrix.smul_apply, SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, diagonal_apply_eq, _root_.zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, valuationAlgebraMap_7,
            smul_eq_mul])⟩)
    rw [dotProduct_neg] at this; omega
  have b2Impl : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N := fun i => abs_le.2 ⟨by
    obtain ⟨j, hj⟩ := Decompositions.topInProof γ.hasFDerivAtIdentity i
    have := b1Impl j
    rw [Decompositions.eqNegOfAddEqZeroRightNegDotProductEq hj] at this; omega, b1Impl i⟩
  refine ⟨_, ⟨ν, ι.mapMatrix K, ⟨mapMatrixMemTop ι γ.two hK, Matrix.ext fun _ _ => hι _⟩, b2Impl, rfl⟩, A, hA, auxTerm singleMembership ?_⟩
  have ddImpl : (p : F) ^ N • (H.finrankEqSubmodule (-ν) (Units.map c ϖ) * diagonal fun i => ((p : F) ^ (1 - H.wt i ⬝ᵥ μ).toNat) ^ N) = sumSubDistribSubEqAddNegGt p H μ N ν F := by
    rw [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, diagonal_mul_diagonal, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (hμ i)
    rw [Pi.smul_apply, smul_eq_mul, Units.val_zpow_eq_zpow_val, valuationAlgebraMap_7, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ p0, ← zpow_add₀ p0, Nat.cast_mul, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (addNonneg_7 hμ b2Impl i).1,
      dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul]
    congr 1; ring
  rw [← RingHom.mapMatrix_apply, map_mul, map_mul, map_mul, map_mul, mapMatrixIdentity_34, mapMatrixIdentity_34, map_pow, mapMatrixEqDerivationSubmodule, ← ddImpl, eg, e4, derivationSubmodule, diagonal_pow,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_assoc, mul_assoc]
  exact congrArg (fun x => _ • (_ * (_ * x))) (diagonalIdentity_11 (mapMatrixMemSubmodule f (mapMatrixMemSubmodule _ (Decompositions.gMemSubmodule hK))) fun z => ((p : F) ^ (1 - z).toNat) ^ N)

theorem isDedekindDomainNeIsIntegral (elimBound : PadicFrobenius.SubringCountableCondition) (s : PadicFrobenius.submoduleInProof_7) (c₁ : ℕ) : ∃ c, 0 < c ∧ ∀ p (e : PadicFrobenius.Loc p), e.tosubmoduleInProof_7 = s → c < p → c₁ < p ∧ p.Prime ∧ IsRegularIsAdicCompleteCondition p e.W ∧
    (idealValuationSubring p e.W).IsMaximal ∧ Lift p e.toRingHomSubtype ∧ (∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1) ∧ Core p e.H e.μ e.toRingHomSubtype ∧ ∃ c₀, valuationSubringArithmeticAction e.H c₀ ∧
    ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → StdIsUnitSepData e.H R ∧ StdIsUnitSepKaData e.H R ∧ IsUnit (c₀.factorial : R) := by
  obtain ⟨a, a0, ha⟩ := s.hH.1.existsIsUnitFactorial
  obtain ⟨b, -, hb⟩ := comapIdentityConnectedComponentIn _ _ s.H s.hH.1
  refine ⟨a + b + c₁, by omega, ?_⟩
  rintro p e rfl h
  have hp := e.v.hp.1
  obtain ⟨d, P, -, L, -⟩ := elimBound.2 p e
  have auImpl : valuationSubringArithmeticAction e.H b := (hb ⊤).imp fun _ x => x.2
  have q : ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → StdIsUnitSepData e.H R ∧ StdIsUnitSepKaData e.H R ∧ IsUnit (b.factorial : R) :=
    fun R _ _ u => and_assoc.1 ⟨ha a le_rfl R (isUnitFactorial_2 hp u (by omega)), isUnitFactorial_2 hp u (by omega)⟩
  have M : (idealValuationSubring p e.W).IsMaximal := by
    obtain ⟨-, x, y⟩ := d
    rw [show (⟨e.ϖ.1, x⟩ : e.W) = p from Subtype.ext e.hϖ] at y
    rw [idealValuationSubring, ← y]
    exact IsLocalRing.maximalIdeal.isMaximal e.W
  have hμ : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega
  have U := Decompositions.isUnitMemMaximalIdeal d
  let c := Rat.castHom e.K
  let ϖ : ℚˣ := .mk0 p (Nat.cast_ne_zero.2 hp.ne_zero)
  have e1 : Units.map c ϖ = e.ϖ := Units.ext ((map_natCast c p).trans e.hϖ.symm)
  let ι : (e.W.comap c).toSubring →+* e.W := (c.comp (Subring.subtype _)).codRestrict e.W fun a => a.2
  have : IsLocalRing (e.W.comap c).toSubring := inferInstanceAs (IsLocalRing (e.W.comap c))
  have q1Impl := q (e.W.comap c).toSubring fun u => isUnitIffEval M (map_natCast ι p ▸ u.map ι)
  refine ⟨by omega, hp, P, M, L, hμ, sMemEval (ϖ := ϖ) rfl ⟨natCast_mem _ p, fun r => ?_, fun x => ?_⟩ ι
    (fun x => Subtype.ext (map_ratCast e.σ x.1)) q1Impl.2.1 q1Impl.2.2 auImpl hμ hp, b, auImpl, q⟩
  · rw [← U.pow r, ← e1, ← map_zpow]; rfl
  · obtain ⟨r, ε, h1, h2⟩ := U.fac (Units.map c x)
    rw [← e1, ← map_zpow, ← inv_mul_eq_iff_eq_mul, ← map_inv, ← map_mul] at h2
    exact ⟨r, (ϖ ^ r)⁻¹ * x, by subst h2; exact h1, (mul_inv_cancel_left _ _).symm⟩
end PureShimura.sourceInProof_2
