import P.PureShimuraBounds.EffectiveWitnesses.IntermediateFieldCondition
import P.PureShimuraBounds.CongruenceSpans.GeneralPosition
import P.PureShimuraBounds.EffectiveWitnesses.LieTop
import P.PureShimuraBounds.ZariskiClosureBounds.OfRealHomAddConj
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SelAddBound

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.EffectiveWitnesses
open Matrix PureShimura PureShimura.PadicFrobenius IntermediateField AckLeAckLtAckRightTheory

def TopSubringCondition (F : ℕ → ℕ) : Prop := ∀ (D : Dt) 𝔱 R, Top.CastAddCondition D → ComplexityBounds.MatrixContainsSpecialLinearCondition_2 R D D.y₀ 𝔱 → ∃ (l : ℕ) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData D.n l) (P : FlipCondition D.n ℂ),
  MatrixDerivationCondition H.L (F R) ∧ ComplexityBounds.subringInProof_5 (F R) P ∧ ChevalleyGroups.Std H ∧ IsUnit P ∧ (∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P) ∧
    ∀ x, ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn H x → P *ᵥ x ∈ Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 𝔱 : Set (MatrixMvPolynomialCondition D.n ℝ)))
namespace TotalDegreeOneMemRangeSuccIffTheory
variable {R R' n : ℕ} {F : ℕ → ℕ} {D : Dt}
theorem sizeInProof_2 {L : LieLattice n} (h : MatrixDerivationCondition L R) (l : R ≤ R') : MatrixDerivationCondition L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem submoduleMono (h : mvPowerSeries_3 D R) (l : R ≤ R') : mvPowerSeries_3 D R' := ⟨h.1.trans l, sizeInProof_2 h.2.1 l, fun j => subringMono (h.2.2 j) l⟩
theorem hALe {σ B : Type} [CommRing B] {ρ : σ → B} {a : B} (h : PureShimuraBounds.C.AnalyticOnNhdBallMapsToKroneckerData R ρ a) (l : R ≤ R') : PureShimuraBounds.C.AnalyticOnNhdBallMapsToKroneckerData R' ρ a :=
  h.imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).trans (Int.ofNat_le.2 l)⟩, p.2⟩
theorem subringMonoSubgroup {C : D.BaseBaseIsAlgebraicYData} {s K N} {a : matrixInProof_3.DomIsDomainIsUnitSubringData C s K N} (h : PureShimuraBounds.C.MatrixAttributeFromColsData R a) (l : R ≤ R') : PureShimuraBounds.C.MatrixAttributeFromColsData R' a :=
  let ⟨n, υ, ζ, p, q, u, v, w⟩ := h
  ⟨n, υ, ζ, ⟨p.1.trans l, p.2.1, PureShimuraBounds.K.P.eqvAddSubmonoid p.2.2 l⟩, ⟨subringMono q.1 l, q.2⟩, hALe u l, fun i => hALe (v i) l,
    fun b => ⟨(w b).1, fun i => hALe ((w b).2.1 i) l, fun i => hALe ((w b).2.2 i) l⟩⟩
theorem coeSubsetImageSubsetImageSubset {C : D.BaseBaseIsAlgebraicYData} {g : subgroupInProof_12 D C} (h : subgroupInProof_8 R g) (l : R ≤ R') : subgroupInProof_8 R' g :=
  let ⟨a, b, c, d, e, f, k⟩ := h
  ⟨submoduleMono a l, b.trans l, sizeInProof_2 c l, sizeInProof_2 d l, fun i j => subringMono (e i j) l, f.trans l, fun x y => subringMonoSubgroup (k x y) l⟩
theorem comapIdentity_13 {q : ℚ} (h : IsAlgebraicSubringCondition R q) : IsAlgebraicSubringCondition R (q : ℂ) := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans (by rw [p.2.2.2, map_zero])⟩
theorem rangeIffIsAlgebraic {z : ℂ} (h : IsAlgebraicSubringCondition R z) : IsAlgebraic ℚ z :=
  let ⟨P, p⟩ := h; IsAlgebraic.extendScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩
theorem aevalEqSpan (denIsIntegral : K.IsIntegralFactorialCondition) {U : CoeffConstantZeroCondition n} (h : ComplexityBounds.SubringCoeffCondition R U) (l : R.factorial * R ≤ R') : AdelicGaloisAction.SubmoduleSpanCondition U R' :=
  h.trans (Submodule.span_le.2 fun x ⟨u, s⟩ => by
    have q := fun i => (denIsIntegral R _ (comapIdentity_13 (s i))).2.2.2.2.2.2 _ rfl
    choose c hc using fun i => Nat.dvd_factorial (x i).den_pos (q i).1
    have f : (R.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
    rw [← inv_smul_smul₀ f x]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨U.smul_mem _ u, fun i => c i * (x i).num, funext fun i => ?_, fun i => ?_⟩)
    · rw [Pi.smul_apply, smul_eq_mul, hc i, zeroLocusGt, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, mul_comm]
      push_cast; rfl
    · rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul (Int.ofNat_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ (hc i).symm))) (q i).2 (abs_nonneg _)
        (Int.natCast_nonneg _)).trans (by exact_mod_cast l))
theorem succHG (g : submoduleCompletion F) (R : ℕ) : R ≤ F R := (ValInvImpTheory.powIdentity_2 le_rfl).trans (g.le R)
theorem powBoundInProof_31 (g : submoduleCompletion F) {k : ℕ} (h : k ≤ 99) : F^[k] R ≤ casesZero F R := Function.monotone_iterate_of_id_le (succHG g) h R
theorem factorialBoundIdentity (g : submoduleCompletion F) (denIsIntegral : K.IsIntegralFactorialCondition) {c 𝔱} (h : ComplexityBounds.MatrixContainsSpecialLinearCondition_2 R D c 𝔱) : M.KerIsOfFinAddOrderRangeKerData D c 𝔱 (F R) :=
  ⟨submoduleMono h.1 (succHG g R), h.2.1, fun j => subringMono (h.2.2.2 j.1) (succHG g R), aevalEqSpan denIsIntegral h.2.2.1
    ((ValInvImpTheory.up (ValInvImpTheory.evalGtIdentity h.1.1 (ValInvImpTheory.traceEqZero (j := 0) h.1.1 le_rfl) (ValInvImpTheory.powIdentity_2 le_rfl))).trans (g.le R))⟩
theorem aevalEqU {ζ : ℂ} {σ : ℂ ≃+* ℂ} (h : σ ζ = ζ) : ∀ a ∈ adjoin ℚ {ζ}, σ a = a := fun _ ha =>
  (adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField σ.toRingHom.toRatAlgHom.commutes)).2
    (Set.singleton_subset_iff.2 h) ha

theorem selAddBound {S : EvenAevalIdentityValuationData} (g : submoduleCompletion F) (denIsIntegral : K.IsIntegralFactorialCondition) (detIdentity_2 : K.ContainsSpecialLinearNcardCondition) (elimBound : SubringCountableCondition) (nm : ∀ D R, mvPowerSeries_3 D R → (S.C D).r 3 ≤ F R)
    (sl : ComplexityBounds.ValuationSubringTranscendental F) {G : ℕ → ℕ} (derivationEqTop : TopSubringCondition G) (existsCastSubmatrix : ∀ R, G R ≤ F^[4] R)
    (mod : M.CharZeroCardCondition F S fun R 𝒢 => ∀ a ∈ 𝒢, PureShimuraBounds.C.MatrixAttributeFromColsData R a) (all : M.PrimeValuationSubringCondition_2 F S) :
    TopSubgroupCondition (casesZero F) S := fun D R sd selImpl => by
  obtain ⟨𝔱, b⟩ := (sl D R sd selImpl).1
  have b2Impl := factorialBoundIdentity g denIsIntegral b
  obtain ⟨s, l, H, μ, r, N₀, K, 𝒢, ⟨h1, h2, h3⟩, s1, h4, addBound, h5, h6Impl, s2, s3Impl, s4Impl, h7, h8Impl⟩ :=
    mod D _ 𝔱 1 _ b2Impl one_pos (le_trans (by norm_num) b2Impl.1.1)
  obtain ⟨l₀, H₀, P₀, m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof⟩ := derivationEqTop D 𝔱 _ selImpl b
  have minpolyIdentity := And.intro maxLeMaxRightMap (And.intro modelInProof (And.intro (fun i j => rangeIffIsAlgebraic (prodEqMul i j)) sizeInProof))
  have u := existsCastSubmatrix (F R)
  have u0 : F R ≤ F^[4] (F R) := Function.monotone_iterate_of_id_le (succHG g) (by omega : 0 ≤ 4) _
  have primrecGtUnpair : F (F (F R)) ≤ F^[4] (F R) := Function.monotone_iterate_of_id_le (succHG g) (by omega : 2 ≤ 4) _
  obtain ⟨-, -, ζ, z1Impl, -, finCasesExacts, -⟩ := detIdentity_2 _ {z | IsAlgebraicSubringCondition (F^[4] (F R)) z} (b.1.1.trans u0) fun _ => id
  have powMemAddSubmonoid := fun (σ : ℂ ≃+* ℂ) (h : σ ζ = ζ) a (ha : a ∈ M.existsSingle_2 (F^[4] (F R))) => aevalEqU h a (finCasesExacts.ge ha)
  have z2Impl := fun σ h a (ha : a ∈ K) => powMemAddSubmonoid σ h a (adjoin.mono ℚ _ _ (fun _ y => subringMono y primrecGtUnpair) (s3Impl ha))
  have t1 : F R ≤ casesZero F R := powBoundInProof_31 (k := 1) g (by omega)
  have t3Impl : F (F (F R)) ≤ casesZero F R := powBoundInProof_31 (k := 3) g (by omega)
  refine ⟨⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, r, N₀, K, 𝒢, 𝔱, b.2.1, ⟨h4, h5, h6Impl, h7⟩, l₀, H₀, P₀, minpolyIdentity⟩, ζ, coeSubsetImageSubsetImageSubset ⟨submoduleMono b.1 u0,
    (nm D R sd).trans u0, sizeInProof_2 s1 primrecGtUnpair, sizeInProof_2 m1 u, fun i j => subringMono (prodEqMul i j) u, s2.trans primrecGtUnpair,
    fun a y => subringMonoSubgroup (s4Impl a y) primrecGtUnpair⟩ (powBoundInProof_31 (k := 5) g (by omega)),
    subringMono z1Impl ((ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by omega)).trans ((g.le _).trans (powBoundInProof_31 (k := 6) g (by omega)))), fun p hp v hc cp hz => ?_⟩
  obtain ⟨⟨sh, v', hMonicCharpolyIdentity, w, valuationLePow_2, K₀, σ, hK, ϖ, hϖ⟩, rfl, rfl⟩ := elimBound.1 p v ⟨s, l, H, μ, h2, h1.symm, h3⟩ cp
  have n0 : ¬ p ∣ N₀ := fun e => (Nat.le_of_dvd h5 e).not_gt (by omega)
  let e : Loc p := ⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, v', hMonicCharpolyIdentity, w, valuationLePow_2, K₀, σ, hK, ϖ, hϖ⟩
  obtain ⟨δ, sp, cr⟩ := (h8Impl p (by omega) w).2 fun a ha hvImpl => e.valuationStrictBound_2.2 (by
    have := (v'.fr a).2 ((valuationLePow_2 a).1 hvImpl)
    rwa [z2Impl _ hz a ha, AbsoluteValue.map_sub] at this)
  obtain ⟨𝒜, Φ, cr⟩ := cr ⟨(elimBound.2 p e).2.2.1.2, v', hMonicCharpolyIdentity, valuationLePow_2⟩
  have a := (all D D R sd sd p hp.out (by omega) w.V w.lt w.lt).2
  exact ⟨⟨e, r, N₀, K, 𝒢, 𝔱, b.2.1, ⟨h4, h5, h6Impl, h7⟩, l₀, H₀, P₀, minpolyIdentity, δ, 𝒜, Φ, ⟨n0, z2Impl _ hz, fun i j =>
    powMemAddSubmonoid _ hz _ (subset_adjoin _ _ (subringMono (prodEqMul i j) u))⟩, sp, cr, a.1, a.2, addBound⟩, rfl, rfl⟩

end TotalDegreeOneMemRangeSuccIffTheory
end PureShimuraBounds.EffectiveWitnesses
