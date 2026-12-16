import P.MixedShimuraVarieties.ThetaFormComparison.DynamicalSetting
import P.MixedShimuraVarieties.ThetaFormComparison.NumDivDenNatAbsMul
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.LowOnePoint
import P.MixedShimuraVarieties.MixedSiegelBounds.ToColsToBlocksFromBlocks

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.commuteInProof.ValuationMatrixCondition
open Matrix Complex PureShimura MixedShimura SymplecticEmbeddingZilberPink.B OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3 OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory
open SiegelModularVarieties (Pt matrixSymplecticGroup Lie idealMvPowerSeries_2 ofRealIdentity pNeEval)
open OptimalSubvarieties (detEqUniv rootMultiplicityEqD boundedDegreeMembership matrixInProof_12 toC integralBound)
open SiegelOptimalBounds (E Le)
open PureShimuraBounds.B (matrixInProof_264 elimEqAdd_3 logHeightBound_2 KInProof)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m : ℕ}

theorem isDomainIdeal (h4 : OptimalSubvarieties.DetMatrixCondition) {T : Pt (g' + 0)} (h : T ∈ detEqUniv g' 0) : OptimalSubvarieties.grImpl T = matrixInProof_12 (ofRealIdentity T) := by
  have e : ∀ p : idealMvPowerSeries_2 g', (OptimalSubvarieties.e3Impl g' 0).symm p = .inl p := fun p => (OptimalSubvarieties.e3Impl g' 0).symm_apply_eq.2 (by rcases p with p | p <;> rfl)
  rw [(h4 _ _ T h).2.2.1]
  ext p q
  change fromBlocks _ _ _ _ ((OptimalSubvarieties.e3Impl g' 0).symm p) ((OptimalSubvarieties.e3Impl g' 0).symm q) = _
  rw [e, e]
  rfl
theorem valuationEqAeval {ι : Type} {b : ℕ} {f : ι → ℚ} (h : ∀ i, PureShimuraBounds.matrixInProof_38 b (f i)) :
    ∃ k : ι → ℤ, ∀ i, (k i : ℚ) = b.factorial * f i ∧ |k i| ≤ (b.factorial * b : ℕ) := by
  choose s hs using fun i => Nat.dvd_factorial (f i).den_pos (h i).2
  refine ⟨fun i => s i * (f i).num, fun i => ⟨?_, ?_⟩⟩
  · rw [hs i, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.cast_le.2 (Nat.mul_le_mul (Nat.le_of_dvd b.factorial_pos ⟨_, (hs i).trans (mul_comm _ _)⟩) (h i).1)
theorem castLeSubmodule (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) {b : ℕ} {q : ℚ} (h : PureShimuraBounds.IsAlgebraicSubringCondition b q) : PureShimuraBounds.matrixInProof_38 b q := by
  obtain ⟨P, a, b', c, e⟩ := h
  obtain ⟨u, v⟩ := (denIsIntegral b q ⟨P, a, b', c, (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans
    ((congrArg _ e).trans (map_zero _))⟩).2.2.2.2.2.2 q rfl
  rw [Int.abs_eq_natAbs] at v
  exact ⟨Nat.cast_le.1 v, u⟩
variable {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲) (c : SymplecticEmbeddingZilberPink.UniformlyEncardCondition B.D.L B.D.y₀ (g' + 0) m)
def genIdentity : Fin n ⊕ Fin m → matrixSymplecticGroup ((g + g') + (r + 0)) ℚ :=
  Sum.elim (fun i => rootMultiplicityEqD (e.ρ (Pi.single i 1)) (∑ k, e.α k i • c.ρ k)) fun k => rootMultiplicityEqD 0 (c.z k)
def primrecGtUnpair_2 (R : Type) [Field R] (x : MatrixMvPolynomialCondition n R) (w : MatrixMvPolynomialCondition m R) : matrixSymplecticGroup ((g + g') + (r + 0)) R :=
  rootMultiplicityEqD (∑ i, x i • (e.ρ (Pi.single i 1)).map (Rat.cast : ℚ → R)) (continuousLinearMapProj_2 R c (e.α.map (Rat.cast : ℚ → R) *ᵥ x) + lowOnePoint R c w)
theorem inlIdentity_26 (R : Type) [Field R] [CharZero R] (v : Fin n ⊕ Fin m → R) :
    ∑ a, v a • (genIdentity e c a).map (Rat.cast : ℚ → R) = primrecGtUnpair_2 e c R (v ∘ .inl) (v ∘ .inr) := aEqB_2 fun p q => by
  simp only [primrecGtUnpair_2, Matrix.sum_apply, Matrix.smul_apply, map_apply, Fintype.sum_sum_type, genIdentity, Sum.elim_inl, Sum.elim_inr, fromBlocksIdentity_7]
  rcases p with p | p <;> rcases q with q | q <;>
    simp [castInProof_3, castInProof_10, Matrix.sum_apply, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem addIdentity_987 (x : MatrixMvPolynomialCondition n ℚ) (w : MatrixMvPolynomialCondition m ℚ) : primrecGtUnpair_2 e c ℚ x w = rootMultiplicityEqD (e.ρ x) (continuousLinearMapProj_2 ℚ c (e.α *ᵥ x) + lowOnePoint ℚ c w) := by
  refine congrArg (rootMultiplicityEqD · _) ?_
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul e.ρ _ _).symm
theorem submoduleIffAdd {A} : A ∈ Submodule.span ℚ (Set.range (genIdentity e c)) ↔ ∃ x w, A = rootMultiplicityEqD (e.ρ x) (continuousLinearMapProj_2 ℚ c (e.α *ᵥ x) + lowOnePoint ℚ c w) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨v, h⟩ => ⟨_, _, h.symm.trans ((inlIdentity_26 e c ℚ v).trans (addIdentity_987 e c _ _))⟩,
    fun ⟨x, w, h⟩ => ⟨Sum.elim x w, ((inlIdentity_26 e c ℚ (Sum.elim x w)).trans (addIdentity_987 e c x w)).trans h.symm⟩⟩
def prodMemF : Lie ((g + g') + (r + 0)) := { Submodule.span ℚ (Set.range (genIdentity e c)) with
  lie_mem' := fun {A A'} h h' => by
    obtain ⟨x, w, rfl⟩ := (submoduleIffAdd e c).1 h
    obtain ⟨x', w', rfl⟩ := (submoduleIffAdd e c).1 h'
    refine (submoduleIffAdd e c).2 ⟨ad D.L ℚ x *ᵥ x', 0, ?_⟩
    rw [Ring.lie_def, mulIdentity_100, mulIdentity_100, subIdentity_20, addIdentity_90, map_zero, add_zero (continuousLinearMapProj_2 ℚ c _), (e.colIdentity x).2.2, mulVec_mulVec, mulVec_mulVec,
      (e.colIdentity x).2.1] }
theorem integralBoundIff_11 {A} : A ∈ integralBound (prodMemF e c) ↔ ∃ x w, A = primrecGtUnpair_2 e c ℂ x w := by
  have : integralBound (prodMemF e c) = Submodule.span ℂ (Set.range fun a => toC (genIdentity e c a)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨A, h, rfl⟩
      obtain ⟨v, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 h
      refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun a => v a, Matrix.ext fun p q => ?_⟩
      simp only [toC, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, Submodule.subset_span (s := Set.range (genIdentity e c)) ⟨a, rfl⟩, rfl⟩
  rw [this, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨v, h⟩ => ⟨_, _, h.symm.trans (inlIdentity_26 e c ℂ v)⟩, fun ⟨x, w, h⟩ => ⟨Sum.elim x w, (inlIdentity_26 e c ℂ _).trans h.symm⟩⟩
theorem evalIffAeval (logLeMul : SiegelModularVarieties.ModelSequenceOfBlowupsCondition) : ∀ A ∈ prodMemF e c, OptimalSubvarieties.LowLieCondition A := fun A h => by
  obtain ⟨x, w, rfl⟩ := (submoduleIffAdd e c).1 h
  obtain ⟨a, t, b⟩ := (e.colIdentity x).1
  exact ⟨iffMatrixOneApply.2 ⟨a, toSubringInProof_3 c logLeMul _ ((addIff_7 c _).2 ⟨_, _, rfl⟩)⟩, t, (lowIff_2 t).2 ⟨b, fun j => j.elim0⟩⟩
theorem logHeightLeFinrank_2 (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) {R : ℕ} (s : AevalIffMatrixCondition e R) (z : PureShimuraBounds.MatrixCondition_22 c R) : OptimalSubvarieties.TotalDegreeCondition (prodMemF e c) (E 2 R) := by
  have b : SiegelOptimalBounds.ContainsSpecialLinearImpl R := s.2.2.1.1.1
  have p : 65536 ≤ R := b
  have l : R ≤ (R * R + R * R) ^ R := (show R ≤ R * R + R * R by nlinarith).trans (Nat.le_self_pow (by omega) _)
  have h0 : PureShimuraBounds.matrixInProof_38 ((R * R + R * R) ^ R) 0 := ⟨Nat.zero_le _, le_trans (show 1 ≤ R by omega) l⟩
  have h : ∀ a u, PureShimuraBounds.matrixInProof_38 ((R * R + R * R) ^ R) (genIdentity e c a (Prod.fst u) u.2) := fun a ⟨u, v⟩ => by
    obtain ⟨u, rfl⟩ := (equivSumSumSumComm g r g' 0).surjective u
    obtain ⟨v, rfl⟩ := (equivSumSumSumComm g r g' 0).surjective v
    rcases a with i | k <;> simp only [genIdentity, Sum.elim_inl, Sum.elim_inr, fromBlocksIdentity_7] <;> rcases u with u | u <;> rcases v with v | v
    exacts [logHeightBound_2 (castLeSubmodule denIsIntegral (s.2.2.2.2.1 i u v)) l, h0, h0, by
      rw [fromBlocks_apply₂₂, Matrix.sum_apply]
      exact logHeightBound_2 (elimEqAdd_3 _ fun k => matrixInProof_264 (castLeSubmodule denIsIntegral (s.2.2.2.1 k i)) (z.2.2.1 k u v))
        (Nat.pow_le_pow_right (by nlinarith) (by simpa using s.2.2.1.1.2.1.1)), h0, h0, h0, logHeightBound_2 (z.2.2.2 k u v) l]
  have A : ∀ {j}, Le j R R := Le.subInProof_2 le_rfl
  have N := SiegelOptimalBounds.up (k := 2) (SiegelOptimalBounds.integralBoundEqMin b (Le.mul (Le.primrecGtFactorial (Le.pow (Le.add (Le.mul A A) (Le.mul A A)) A))
    (Le.pow (Le.add (Le.mul A A) (Le.mul A A)) A)))
  generalize (R * R + R * R) ^ R = b at h N
  refine ⟨1, fun _ => one_mulVec _, Submodule.span_le.2 ?_⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨k, hk⟩ := valuationEqAeval (h a)
  have f : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 b.factorial_ne_zero
  rw [← inv_smul_smul₀ f (genIdentity e c a)]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(prodMemF e c).smul_mem _ (Submodule.subset_span (s := Set.range (genIdentity e c)) ⟨a, rfl⟩),
    of fun u v => k (u, v), fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 N), ?_⟩)
  have o : SiegelModularVarieties.derivationInProof (1 : SiegelModularVarieties.submoduleAddSubmonoid ((g + g') + (r + 0))).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1
theorem matrixEqComapIdentity_3 (x : MatrixMvPolynomialCondition B.D.n ℝ) : matrixInProof_12 (c.matrixInProof_73 x) = continuousLinearMapProj_2 ℂ c ((2 : ℂ) • comapIdentity x) + lowOnePoint ℂ c fun k => c.t k := Matrix.ext fun p q => by
  simp [cardEqAdd, matrixInProof_12, comapIdentity, castInProof_3, castInProof_10, Matrix.sum_apply, Finset.mul_sum, mul_assoc]
variable {c} (h4 : OptimalSubvarieties.DetMatrixCondition) {τ : MatrixMvPolynomialCondition B.D.n ℝ → Pt (g' + 0)} (natDegreeEqQ : KInProof c τ)
include h4 natDegreeEqQ
theorem evalIdentity_35 {μ : MatrixMvPolynomialCondition n ℂ} (h : μ ∈ MixedShimura.hermitianDomain D μ₀) : boundedDegreeMembership (e.σ μ).1 (τ (e.σ μ).2) ∈ detEqUniv (g + g') (r + 0) ∧
    OptimalSubvarieties.grImpl (boundedDegreeMembership (e.σ μ).1 (τ (e.σ μ).2)) = primrecGtUnpair_2 e c ℂ ((2 * I) • μ) fun k => c.t k := by
  obtain ⟨a1, a2, a3⟩ := (e.pt μ _).1 ⟨h, rfl⟩
  obtain ⟨b1Impl, b2Impl⟩ := natDegreeEqQ _ a1.2
  have t : τ (e.σ μ).2 ∈ detEqUniv g' 0 := ⟨b1Impl.1.1, b1Impl.1⟩
  have u := (addIff_5 _ _).2 ⟨a1.1, t⟩
  refine ⟨u, ?_⟩
  rw [addIffEq h4 _ _ u, isDomainIdeal h4 t, b2Impl, matrixEqComapIdentity_3, a2, a3, primrecGtUnpair_2, mulVec_smul, smul_smul, Finset.smul_sum]
  exact congrArg (rootMultiplicityEqD · _) (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)
theorem evalEqZero_21 (l1 : SiegelModularVarieties.coefficientNormImpl) (pts : SymplecticEmbeddingZilberPink.FamIsAlgClosedCondition) {Y : Pt ((g + g') + (r + 0))} (h : Y ∈ detEqUniv (g + g') (r + 0)) {μ : MatrixMvPolynomialCondition n ℂ} {w : MatrixMvPolynomialCondition m ℂ}
    (u : OptimalSubvarieties.grImpl Y = primrecGtUnpair_2 e c ℂ ((2 * I) • μ) w) : μ ∈ MixedShimura.hermitianDomain D μ₀ ∧ boundedDegreeMembership (e.σ μ).1 (τ (e.σ μ).2) = Y := by
  obtain ⟨s, T, rfl⟩ := detEqFromCols h4 h u
  obtain ⟨a1, a2⟩ := (addIff_5 _ _).1 h
  obtain ⟨b1Impl, b2Impl⟩ := aIdentity_17 ((addIffEq h4 _ _ h).symm.trans u)
  have t : T ∈ pNeEval (g' + 0) := a2.2
  rw [isDomainIdeal h4 a2] at b2Impl
  generalize hy : e.α.map (Rat.cast : ℚ → ℂ) *ᵥ (2 * I) • μ = y at b2Impl
  obtain ⟨x, x1, -, x2Impl⟩ := pts _ _ _ _ _ c B.D.mem T ⟨t, ofRealIdentity T, (toRMemSubmodule c _).2 ⟨fun i => (y i).re, fun i => (w i).re,
    Matrix.ext fun p q => by simpa [matrixInProof_12, castInProof_3, castInProof_10, Matrix.sum_apply] using congrArg re (congrFun₂ b2Impl p q)⟩,
    (((l1 _).1 T t).2.2.2.2 _).2 rfl⟩
  rw [x2Impl, matrixEqComapIdentity_3] at b2Impl
  have c1 := xEqY_11 c B.D.mem (commuteInProof_5 c _) (commuteInProof_5 c _) b2Impl
  rw [← hy, mulVec_smul, ← smul_smul] at c1
  obtain ⟨d1, d2⟩ := (e.pt μ (s, x)).2 ⟨⟨a1, x1⟩, smul_right_injective _ two_ne_zero c1, b1Impl.trans (by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (smul_smul _ _ _).symm)⟩
  rw [← d2]
  exact ⟨d1, congrArg (boundedDegreeMembership s) ((l1 _).2.1 (natDegreeEqQ x x1).1.1 t ((natDegreeEqQ x x1).2.trans x2Impl.symm))⟩
omit h4 natDegreeEqQ

theorem submoduleInProof_394 (l1 : SiegelModularVarieties.coefficientNormImpl) (logLeMul : SiegelModularVarieties.ModelSequenceOfBlowupsCondition) (h4 : OptimalSubvarieties.DetMatrixCondition) (pts : SymplecticEmbeddingZilberPink.FamIsAlgClosedCondition) (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) : submoduleInProof_44 := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s z natDegreeEqQ _ _ _ _
  have f := fun μ => evalIdentity_35 (g' := g') (c := c) (μ := μ) e h4 natDegreeEqQ
  have k := fun μ h => (integralBoundIff_11 (g' := g') e c).2 ⟨_, _, (f μ h).2⟩
  have o := mem_connectedComponentIn h₀
  refine ⟨prodMemF (g' := g') e c, ⟨(f _ o).1, evalIffAeval e _ logLeMul, k _ o⟩, logHeightLeFinrank_2 e _ denIsIntegral s z, Set.ext fun Y => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨x, w, u⟩ := (integralBoundIff_11 e _).1 ((Submodule.sub_mem_iff_left _ (k _ o)).1 h.2)
    rw [← smul_inv_smul₀ (mul_ne_zero two_ne_zero I_ne_zero) x] at u
    exact ⟨_, evalEqZero_21 (g' := g') (c := c) e h4 natDegreeEqQ l1 pts h.1 u⟩
  · rintro ⟨μ, h, rfl⟩
    exact ⟨(f μ h).1, sub_mem (k μ h) (k _ o)⟩
end MixedShimuraBounds.commuteInProof.ValuationMatrixCondition
