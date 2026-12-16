import P.SiegelSubdomainBounds.MumfordTateBounds.ValuationEqAeval
import P.PureShimuraVarieties.HermitianSymmetricDomains.ScalarColumnImage
import P.MumfordTateHeights.ThetaFunctions.CardMatrix
import P.SiegelSubdomainBounds.MumfordTateBounds.UnivPiFinset
import P.SiegelSubdomainBounds.SiegelReductionTheory.KroneckerMap

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition
open Matrix PureShimura.L PureShimura.Dt
open PureShimura.TorCondition (castInProof)
open ThetaFunctions (isAlgebraicIff)
attribute [local irreducible] PureShimuraBounds.A SiegelOptimalBounds.E
variable {n : ℕ} {U V W : CoeffConstantZeroCondition n} {X Y : ℕ}
theorem xMemSubmodule {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (l : n ≤ submoduleInProof_30) : ∃ c ≤ PureShimuraBounds.A 3 submoduleInProof_30, ∀ (W : CoeffConstantZeroCondition n) X, CutOutInWeightImpl W X → SubmoduleSpanCondition W ((X + 2) ^ c) := by
  obtain ⟨c, c1, H⟩ := ThetaFunctions.Z.submoduleExistsFunFinFinrankSpanEq (Fin n) submoduleInProof_30 factorialBoundIdentity (by simpa)
  refine ⟨c, PureShimuraBounds.MatrixNatCastNatAbsTheory.submoduleSubfield_2 factorialBoundIdentity c1, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : FlipCondition n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (zeroLocusGt s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ ThetaFunctions.matrixInProof_78 _ from fun _ => ThetaFunctions.Z.traceEqZero_3 (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (isAlgebraicIff z) (zeroLocusGt s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩
theorem equivFinLeTrans {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (l : n ≤ submoduleInProof_30) : ∃ c ≤ PureShimuraBounds.A 3 submoduleInProof_30, ∀ (V : CoeffConstantZeroCondition n) X, SubmoduleSpanCondition V X → CutOutInWeightImpl V ((X + 2) ^ c) := by
  obtain ⟨c, c1, H⟩ := xMemSubmodule factorialBoundIdentity l
  refine ⟨c, c1, fun V X h => ?_⟩
  have m : ∀ w, w ∈ ⨅ x ∈ V, inlIdentity_2 x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | zeroLocusGt a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (adjoinEqTop (W := inlIdentity_2 w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (zeroLocusGt a ∈ ⨅ x ∈ V, inlIdentity_2 x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (adjoinEqTop (W := inlIdentity_2 x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))
theorem mulBoundInProof_461 {D : Dt} {C : ℕ} (h : PureShimuraBounds.ValInvImpTheory.TotalDegreeCondition D C) (a : MatrixMvPolynomialCondition D.n ℤ) (X : ℕ) (b : ∀ i, |a i| ≤ X) (i j) : |ad D.L ℤ a i j| ≤ (D.n * (X * C) : ℕ) := by
  rw [ad, Matrix.sum_apply]
  exact valuationLePow b fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h.2 l i j))
theorem castBound {C : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl C) {D : Dt} (s : PureShimuraBounds.ValInvImpTheory.TotalDegreeCondition D C) : ∃ c ≤ PureShimuraBounds.A 3 C, ∀ U X y, SubmoduleSpanCondition U X → D.SubSubmoduleCondition U y →
    ∃ N ≤ (D.n * (X * C) + 2) ^ c * (isKillingDistinct D.L ℤ).det.natAbs ^ 2, D.MatrixSubmoduleCondition U N := by
  have hC := mulBoundInProof_461 s
  obtain ⟨c, c1, H⟩ := ThetaFunctions.Z.submoduleExistsFunFinFinrankSpanEq (Fin D.n) C factorialBoundIdentity (by simpa using s.1)
  refine ⟨c, PureShimuraBounds.MatrixNatCastNatAbsTheory.submoduleSubfield_2 factorialBoundIdentity c1, fun U X y h o => ?_⟩
  obtain ⟨N, ⟨inlInr_2, d⟩, b⟩ := (H (U.map (matrixInProof_14 D.L ℚ)) (D.n * (X * C) : ℕ) (Nat.cast_nonneg _) (Submodule.map_le_iff_le_comap.2
    (adjoinEqTop h fun a m b => Submodule.subset_span ⟨⟨_, m, rfl⟩, _, matrixSumApplyEq a, fun i j => by exact_mod_cast hC a X b i j⟩))).2 (by
      rintro _ ⟨w, m, rfl⟩ k
      rw [TorCondition.wEqZero o m fun a q => (traceIdentity _ _).trans (k _ ⟨a, q, rfl⟩), map_zero])
  have mvPolynomialInProof : ((isKillingDistinct D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (detNeZero (R := ℚ) D.mem)
  refine ⟨N * _, Nat.mul_le_mul_right _ (by exact_mod_cast b),
    mul_pos inlInr_2 (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 mvPolynomialInProof)) 2), fun a => ?_⟩
  obtain ⟨B, ⟨w, m, e⟩, k⟩ := d (ad D.L ℤ a)
  have e1 : zeroLocusGt (fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) = isAlgebraicIff (isKillingDistinct D.L ℤ) *ᵥ w := funext fun i => by
    have := traceIdentity (L := D.L) (zeroLocusGt (Pi.single i 1)) w
    rw [matrixSumApplyEq, matrixIdentity_13 w, e, ThetaFunctions.Z.traceIdentity_16, show zeroLocusGt (Pi.single i 1) = Pi.single i 1 from funext fun j => by
      simp [zeroLocusGt, Pi.single_apply], single_one_dotProduct] at this
    exact this.symm
  have e2 : zeroLocusGt (((isKillingDistinct D.L ℤ).det • (isKillingDistinct D.L ℤ).adjugate) *ᵥ fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) =
      ((isKillingDistinct D.L ℤ).det : ℚ) ^ 2 • w := by
    have := congrArg (Int.castRingHom ℚ).mapMatrix (smul_mul_assoc (isKillingDistinct D.L ℤ).det (isKillingDistinct D.L ℤ).adjugate (isKillingDistinct D.L ℤ))
    rw [adjugate_mul, map_mul, map_zsmul _ _ (_ • 1), map_zsmul _ _ 1, map_one] at this
    rw [castInProof, e1, mulVec_mulVec]
    refine (congrArg (· *ᵥ w) this).trans ?_
    simp only [smul_mulVec, one_mulVec, pow_two, mul_smul, Int.cast_smul_eq_zsmul]
  refine ⟨_, e2 ▸ U.smul_mem _ m, fun x q => ?_⟩
  have := k _ ⟨x, q, rfl⟩
  rw [← matrixSumApplyEq, ← e, matrixIdentity_13, ← map_smul, ← map_sub, ← matrixIdentity_13, ← matrixIdentity_13, ← traceIdentity] at this
  rw [e2, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm, mul_smul, ← smul_sub, smul_dotProduct,
    this, smul_zero]
theorem mulBoundCastBound : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubDepCondition := fun D e factorialBoundIdentity s => by
  obtain ⟨a, _, ha⟩ := xMemSubmodule factorialBoundIdentity s.1
  obtain ⟨b, _, hb⟩ := equivFinLeTrans factorialBoundIdentity s.1
  have he := mulBoundInProof_461 s
  obtain ⟨g, _, hd⟩ := castBound factorialBoundIdentity s
  have := s.1
  have := PureShimuraBounds.ValInvImpTheory.detBound_2 factorialBoundIdentity s
  have : e ≤ e := le_rfl
  have H : ∀ X, (D.n * (X * e) + 2) ^ g * (isKillingDistinct D.L ℤ).det.natAbs ^ 2 + ((X + 2) ^ b + 2) ^ a +
    (D.n * ((X + 2) ^ b * (D.n * (X * e))) + 2) ^ a ≤ (X + 2) ^ PureShimuraBounds.A 30 e := fun X => by repeat' first | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.xLePow_13 factorialBoundIdentity | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.idealEqFinrank (PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_›) | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.idealEqFinrank (PureShimuraBounds.ValInvImpTheory.up ‹_›) | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.idealEqFinrank (PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)) | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.MatrixNatCastNatAbsTheory.matrixInProof_10 factorialBoundIdentity | apply PureShimuraBounds.MatrixNatCastNatAbsTheory.idealSpan_2 factorialBoundIdentity | apply PureShimuraBounds.MatrixNatCastNatAbsTheory.evalEqFderivGt factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity
  refine ⟨_, le_rfl, fun U X h => ⟨fun y o => (hd U X y h o).imp fun N k => ⟨by have := H X; omega, k.2⟩, fun V h' => ?_⟩⟩
  obtain ⟨S, s1, s2⟩ := hb U X h
  obtain ⟨T, t1, t2⟩ := hb V X h'
  refine ⟨mono (ha _ ((X + 2) ^ b) ⟨S ∪ T, fun s m => m.elim (s1 s) (t1 s), fun x => ?_⟩) (by have := H X; omega),
    mono (ha _ (D.n * ((X + 2) ^ b * (D.n * (X * e)))) ⟨Set.image2 (fun s a => s ᵥ* ad D.L ℤ a) T
      {a | zeroLocusGt a ∈ U ∧ ∀ i, |a i| ≤ X}, ?_, fun z => ?_⟩) (by have := H X; omega)⟩
  · rw [Submodule.mem_inf, s2, t2, Set.forall_mem_union]
  · rintro _ ⟨s, m, a, q, rfl⟩ i
    exact valuationLePow (t1 s m) fun l => he a X q.2 l i
  · have : ∀ s a, z ⬝ᵥ zeroLocusGt (s ᵥ* ad D.L ℤ a) = (ad D.L ℚ (zeroLocusGt a) *ᵥ z) ⬝ᵥ zeroLocusGt s := fun s a => by
      rw [← mulVec_transpose, castInProof, dotProduct_mulVec, ← mulVec_transpose, matrixSumApplyEq]
      rfl
    simp only [submoduleIffMul, Set.forall_mem_image2, this]
    refine ⟨fun k s m a q => (t2 _).1 (k _ q.1) s m, fun k x q => ?_⟩
    rw [mulVecDotProductEq]
    exact neg_mem (adjoinEqTop (W := V.comap (ad D.L ℚ z).mulVecLin) h (fun a p r => by
      rw [Submodule.mem_comap, mulVecLin_apply, mulVecDotProductEq]; exact neg_mem ((t2 _).2 fun s m => k s m a ⟨p, r⟩)) q)
end PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition
namespace PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory
open Matrix PureShimura.L PureShimura.Dt PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition
open PureShimura.TorCondition (castInProof traceIdentity_2)
open SiegelModularVarieties (matrixInProof_33)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21 evalEqZero traceLeCard countImpl)
attribute [local irreducible] PureShimuraBounds.A SiegelOptimalBounds.E
variable {n : ℕ} {D : Dt} {U W : CoeffConstantZeroCondition D.n} {x y w z : MatrixMvPolynomialCondition D.n ℝ} {N : ℕ} {v : FlipCondition D.n ℤ} {t : MatrixMvPolynomialCondition D.n ℤ} {γ : memPts D.n}
def subgroupZModPolynomialIdentity (D : Dt) (P P' : memPts D.n) (c : ℝ) := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : BSImpl ∧ 0 < c => h.1 D P P' c h.2
def submoduleContainsSpecialLinear (D : Dt) (P : memPts D.n) (c : ℝ) := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : LieDerivationCondition ∧ 0 < c => h.1 D P c h.2
theorem subIffMulBound {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {P P' : memPts D.n} {c : ℝ} (hc : 0 < c) (_ : D.n ≤ submoduleInProof_30) (l : c⁻¹ ≤ submoduleInProof_30) (s : PureShimuraBounds.subringMvPolynomial submoduleInProof_30 P) (s' : PureShimuraBounds.subringMvPolynomial submoduleInProof_30 P') {b : ℕ}
    (u : PureShimuraBounds.A 12 submoduleInProof_30 ≤ b) : subgroupZModPolynomialIdentity D P P' c b := by
  obtain ⟨C, c1, H⟩ := SiegelModularVarieties.MumfordTateBounds.T.mulBoundInProof_53 (κ := Fin D.n) SiegelModularVarieties.kroneckerMapInProof hc (PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity (j := 1)) (by simpa using PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity (j := 0) (PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_›) (PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_›))
    (l.trans (Nat.cast_le.2 (PureShimuraBounds.ValInvImpTheory.powIdentity_2 le_rfl)))
  have hp : ∀ q : Fin D.n × Fin D.n, |(P'.1 q.1 q.2 : ℝ)| ≤ submoduleInProof_30 := fun q => by exact_mod_cast (s' _ _).1
  have hp' : ∀ q : Fin D.n × Fin D.n, |(P⁻¹.1 q.1 q.2 : ℝ)| ≤ submoduleInProof_30 := fun q => by exact_mod_cast (s _ _).2
  have := (PureShimuraBounds.MatrixNatCastNatAbsTheory.submoduleSubfield_2 (PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity (j := 1)) (j := 5) le_rfl).trans_eq PureShimuraBounds.ValInvImpTheory.addIdentity_4
  have : submoduleInProof_30 ≤ submoduleInProof_30 := le_rfl
  have k : D.n * (D.n * (submoduleInProof_30 * (SiegelOptimalBounds.E 5 (PureShimuraBounds.A 1 submoduleInProof_30) * 2)) * submoduleInProof_30) ≤ PureShimuraBounds.A 12 submoduleInProof_30 := by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
  rintro x x' A B ν ⟨hx, χ, w⟩ ⟨hx', χ', w'⟩ e n0 t i j
  have b' := H _ _ χ χ' (P'⁻¹.1 * A * P.1) (P⁻¹.1 * B * P'.1) (2 * ν) w w' (by positivity) (by
    have c : ∀ (γ : memPts D.n) (Z : FlipCondition D.n ℝ), matrixInProof_33 γ.1 * (matrixInProof_33 γ⁻¹.1 * Z) = Z := fun γ Z => by
      rw [← mul_assoc, show matrixInProof_33 γ.1 * matrixInProof_33 γ⁻¹.1 = 1 from (idealIdentityIdentity γ).1, one_mul]
    change (matrixInProof_33 P.1)ᵀ * _ * matrixInProof_33 P.1 * _ = ((matrixInProof_33 P'.1)ᵀ * _ * matrixInProof_33 P'.1 * _)ᵀ
    simp only [mulIdentity_21, mul_assoc, c]
    simp only [transpose_mul, transpose_transpose, subIsSymm hx', mul_assoc]
    rw [← mul_assoc (D.summableGtExp x), ← e, mul_assoc]) (by
    rw [← mulIdentity_21, matrixEqTrace_2, ← mul_assoc, trace_mul_comm]
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    linarith)
  have := spanLeCard_2 (B := P⁻¹.1) (spanLeCard_2 (A := P'.1) (fun i j => hp (i, j)) b') (fun i j => hp' (i, j)) i j
  rw [show P'.1 * (P'⁻¹.1 * A * P.1) * P⁻¹.1 = A by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]] at this
  refine this.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (k.trans u)) n0.le))
  rw [Fintype.card_fin]
  push_cast
  refine le_of_le_of_eq (b := D.n * (D.n * (submoduleInProof_30 * (SiegelOptimalBounds.E 5 (PureShimuraBounds.A 1 submoduleInProof_30) * (2 * ν))) * submoduleInProof_30)) (by gcongr) (by ring)
theorem powBoundInProof_709 {P : memPts D.n} {c : ℝ} {C : ℕ} (H : submoduleContainsSpecialLinear D P c C) : ∀ U y N, D.KillingFormToSubmoduleCondition P c y → D.SubSubmoduleCondition U y → D.MatrixSubmoduleCondition U N →
    SubmoduleSpanCondition U (C * N ^ 2) ∧ ∃ v, D.AddSubmonoidFormIsHomogeneousData U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  intro U y N r o d
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' : ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := fun i j => (b i j).trans_eq (by push_cast; rfl)
  refine ⟨idealBound ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i
theorem submoduleInProof_299 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (oneLtLog : MvPolynomialSubgroupCondition) (s : PureShimuraBounds.ValInvImpTheory.TotalDegreeCondition D submoduleInProof_30) {P P' : memPts D.n} {c : ℝ}
    (h1 : submoduleContainsSpecialLinear D P c submoduleInProof_30) (h2 : submoduleContainsSpecialLinear D P' c submoduleInProof_30) (h3 : subgroupZModPolynomialIdentity D P P' c submoduleInProof_30) (h4 : subgroupZModPolynomialIdentity D P' P' c submoduleInProof_30) : PureShimuraBounds.MatrixNatCastNatAbsTheory.IntermediateFieldCountableCondition_3 D P P' c (PureShimuraBounds.A 50 submoduleInProof_30) := by
  obtain ⟨a, _, ha⟩ := mulBoundCastBound D submoduleInProof_30 factorialBoundIdentity s
  replace h1 := powBoundInProof_709 h1
  replace h2 := powBoundInProof_709 h2
  have := s.1
  have : submoduleInProof_30 ≤ submoduleInProof_30 := le_rfl
  have : ⌈(submoduleInProof_30 : ℝ)⌉₊ ≤ submoduleInProof_30 := (Nat.ceil_natCast submoduleInProof_30).le
  have : Fintype.card (Fin 3 × Fin D.n × Fin D.n) ≤ PureShimuraBounds.A 2 submoduleInProof_30 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
  have hk : ∀ X, (2 * (submoduleInProof_30 * X ^ 2 + ⌈(submoduleInProof_30 : ℝ)⌉₊ * (X + 1) + ⌈(submoduleInProof_30 : ℝ)⌉₊ * (D.n * (((submoduleInProof_30 * X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n) ≤ (X + 2) ^ PureShimuraBounds.A 50 submoduleInProof_30 := fun X => by repeat' first | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.xLePow_13 factorialBoundIdentity | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.idealEqFinrank (PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_›) | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.idealEqFinrank (PureShimuraBounds.ValInvImpTheory.up ‹_›) | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.idealEqFinrank (PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)) | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.MatrixNatCastNatAbsTheory.matrixInProof_10 factorialBoundIdentity | apply PureShimuraBounds.MatrixNatCastNatAbsTheory.idealSpan_2 factorialBoundIdentity | apply PureShimuraBounds.MatrixNatCastNatAbsTheory.evalEqFderivGt factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity
  intro y U X Y r tiImpl d
  obtain ⟨-, -, ⟨u, hu, hz⟩, optionEquivLeftEqPolynomial, -⟩ := addBound_3 D U y tiImpl.1
  obtain ⟨N, nb, totalDegreeEqElim⟩ := (ha (D.cenImpl U) _ ((ha U _ (h1 U y X r tiImpl.1 d).1).2 ⊥ (show (⊥ : CoeffConstantZeroCondition D.n) ≤ _ from bot_le)).2).1 y optionEquivLeftEqPolynomial
  obtain ⟨v, idealSpan⟩ := ((addBound_3 D _ y optionEquivLeftEqPolynomial).2.1 N).1 totalDegreeEqElim
  obtain ⟨S, S1, S2Impl⟩ := countImpl (submoduleInProof_30 * X ^ 2 + ⌈(submoduleInProof_30 : ℝ)⌉₊ * (Y + 1) + ⌈(submoduleInProof_30 : ℝ)⌉₊ * (D.n * N ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : MatrixMvPolynomialCondition D.n ℝ) => ∃ V t, D.SubSubmoduleCondition V p ∧ D.AddSubmonoidFormIsHomogeneousData V X (of fun i j => d (0, i, j)) ∧
      IntermediateFieldMatrixSubmoduleData D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (N : ℝ) • p - matrixInProof_33 (of fun i j => d (2, i, j)) *ᵥ y ∈ submoduleInProof_2 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, a4Impl, ackBound_2⟩ ⟨V', t', b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩
    obtain rfl := le_antisymm (idealBound a2 a1 fun _ => (b2Impl.2 _).1) (idealBound b2Impl b1Impl fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (injectiveLieAlgebra D.mem
      (by rw [matrixSumApplyEq, matrixSumApplyEq, a4Impl, b4Impl] : ad D.L ℚ (zeroLocusGt t) = ad D.L ℚ (zeroLocusGt t'))) i)
    refine xEqY_17 dimInProof_3 b1Impl ⟨a1.1, ((submoduleInProof_2 V).smul_mem_iff (valuationBound_7 idealSpan).ne').1 ?_⟩ a3 b3Impl
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem ackBound_2 pointSubmoduleLePow)
  refine ⟨S, S1.trans (le_trans ?_ (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  · have := X.le_add_right Y
    have := Y.le_add_left X
    have : N ≤ ((submoduleInProof_30 * (X + Y) ^ 2 + 2) ^ a + 2) ^ a := nb.trans (by gcongr)
    gcongr
  have g := (((lv D 3).1 γ).1 hγ).1
  have hSubringIdentity_2 := ((dimInProof_3 D U y tiImpl.1).1 x m).1
  have o' := (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g hSubringIdentity_2).1
  obtain ⟨-, v', hSubringEqIdealSpan, b1Impl⟩ := h2 _ _ X r' o' (TorCondition.mulVecLinInProof g d)
  have p' := mulVecLinArithmeticAction_2 g pi
  have b2Impl := h4 _ _ _ _ (Y + 1 : ℕ) r' r' (equivPerm_3 (polynomialNeEval p')) (by positivity) (by
    have : (γ.1 *ᵥ t) ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ γ.1 *ᵥ t = lamNeZero_2 D t t := by
      conv_rhs => rw [lamNeZero_2, ← idealIdentityIdentity_4 g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rfl
    rw [neg_mul, trace_neg, ← traceIdentity, this]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have b3Impl := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * N ^ 2 + 1 : ℕ) r r' (by
    rw [mulIdentity_21, mulIdentity_21, transpose_mul, mul_assoc, matrixIdentity_77 g, ← mul_assoc, primrecGtPair idealSpan (addBound_3 D U x hSubringIdentity_2).2.2.2.1, ← mul_assoc]
    refine congrArg (· * _) (mvPolynomialIdentity_4 fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, traceIdentity_2, traceIdentity_2, TorCondition.matrixIdentity_241 optionEquivLeftEqPolynomial m.2 (valuationEqOne_3 idealSpan b)]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact primrecGt idealSpan optionEquivLeftEqPolynomial)
  refine S2Impl (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', hSubringEqIdealSpan, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(b1Impl i j).trans (Nat.cast_le.2 (by omega)), (ofRealIdentity_6 (b2Impl i j)).trans (Nat.cast_le.2 (by omega)),
      (ofRealIdentity_6 (b3Impl i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := p3Impl idealSpan optionEquivLeftEqPolynomial hz
    rw [mulVec_sub, mulEqZero optionEquivLeftEqPolynomial (valuationEqOne_3 idealSpan u) fun z k => (subInProof_7 idealSpan u k).trans (mul_eq_zero_of_right _
      (((oneLtLog D).2 y tiImpl.1.1).2.2 U ((dimInProof_2 D U y).2 tiImpl).2.1 u hu z k)), sub_zero] at e
    change (N : ℝ) • matrixInProof_33 γ.1 *ᵥ x - matrixInProof_33 (γ.1 * v) *ᵥ y ∈ _
    rw [mulIdentity_21, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add]
    exact TorCondition.arithmeticActionMemSubmodule (Submodule.smul_mem _ _ (add_mem m.2 hu))
theorem submoduleInProof_512 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (lv : F.CanonicalHeightsImpl) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (ltOfLeOfNeSubAddCancel : PrimesIntegralIdentityCondition) (s : PureShimuraBounds.ValInvImpTheory.TotalDegreeCondition D submoduleInProof_30) (fractionRingAlgebraMap : PureShimuraBounds.ReplaceNormAddLeOfLeTheory.MemPtsEvalGtCondition D submoduleInProof_30) : PureShimuraBounds.MatrixNatCastNatAbsTheory.subgroupZModTop D (PureShimuraBounds.A 50 submoduleInProof_30) := by
  obtain ⟨c, PP, ⟨hc, R⟩, -, h1⟩ := fractionRingAlgebraMap
  obtain ⟨a, _, ha⟩ := mulBoundCastBound D submoduleInProof_30 factorialBoundIdentity s
  have : submoduleInProof_30 ≤ submoduleInProof_30 := le_rfl
  have hk : ∀ X, (((submoduleInProof_30 * X ^ 2 + 2) ^ a + submoduleInProof_30 * X ^ 2 + 2) ^ a + submoduleInProof_30 * X ^ 2 + 2) ^ a ≤ (X + 2) ^ PureShimuraBounds.A 50 submoduleInProof_30 := fun X => by repeat' first | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.xLePow_13 factorialBoundIdentity | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.idealEqFinrank (PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_›) | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.idealEqFinrank (PureShimuraBounds.ValInvImpTheory.up ‹_›) | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.idealEqFinrank (PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)) | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.MatrixNatCastNatAbsTheory.matrixInProof_10 factorialBoundIdentity | apply PureShimuraBounds.MatrixNatCastNatAbsTheory.idealSpan_2 factorialBoundIdentity | apply PureShimuraBounds.MatrixNatCastNatAbsTheory.evalEqFderivGt factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity
  intro U y x X N₁ o hm m d ofRealIdentity
  obtain ⟨γ, hγ, P, hP, r⟩ := R x m.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g ((dimInProof_3 D U y o).1 x m).1).1
  have e := (mulVecLinArithmeticAction D D _ U y ((lv D 1).2 γ g) o).2.2.2.1
  rw [TorCondition.matrixEqArithmeticAction] at e
  obtain ⟨V, a1, a2, d'⟩ := (((ltOfLeOfNeSubAddCancel D).2 x m.1).2 N₁ ofRealIdentity).1 γ hγ
  obtain ⟨b1Impl, b2Impl⟩ := subIff_2 o' (TorCondition.aevalMemO g o.1) (e ▸ Submodule.map_mono hm) ((TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g o).2.1.le ⟨x, m, rfl⟩).2 a1 a2
  have s1 := mono (Y := submoduleInProof_30 * (X + N₁) ^ 2) (powBoundInProof_709 (h1 P hP).1 _ _ X r o' (TorCondition.mulVecLinInProof g d)).1 (by gcongr; omega)
  have s2 := mono (Y := submoduleInProof_30 * (X + N₁) ^ 2) (powBoundInProof_709 (h1 P hP).1 _ _ N₁ r (submoduleSpanInduction a1) d').1 (by gcongr; omega)
  obtain ⟨N, nb, totalDegreeIffEval⟩ := (ha _ _ (submoduleEqTop (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ (mono s2 (Nat.le_add_left _ _))).2 _
    (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))).1 (Nat.le_add_right _ _)))).1 _ (submoduleSpanInduction b1Impl)
  have := (((ltOfLeOfNeSubAddCancel D).2 _ b1Impl.1).2 N ⟨_, b1Impl, b2Impl, totalDegreeIffEval⟩).1 γ⁻¹ (inv_mem hγ)
  rw [← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval] at this
  exact ⟨N, this, nb.trans (hk _)⟩
theorem polynomialIdentityEqIdeal (addBound_3 : F.LieSubmoduleCondition) : PureShimuraBounds.MatrixNatCastNatAbsTheory.ExtSubalgebraCondition := fun F g re D R b s u => by
  classical
  have s' := PureShimuraBounds.MatrixNatCastNatAbsTheory.castLeMatrix s (PureShimuraBounds.MatrixNatCastNatAbsTheory.succHG g R)
  have factorialBoundIdentity := s'.1
  have p : (0 : ℝ) < F R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) factorialBoundIdentity)
  have := s'.2.1.1
  have : F R ≤ F R := le_rfl
  obtain ⟨S, S1, S2Impl⟩ := countImpl (F R) (fun (d : Fin D.n × Fin D.n → ℤ) (P : memPts D.n) => P.1 = of fun i j => d (i, j))
    fun d p q a b => Units.ext (a.trans b.symm)
  refine ⟨1 / F R, S.filter (PureShimuraBounds.subringMvPolynomial (F R)), ⟨one_div_pos.2 p, fun y m => ?_⟩, ((Finset.card_filter_le _ _).trans S1).trans
    ((PureShimuraBounds.MatrixNatCastNatAbsTheory.matrixAckMembership g (i := 1) (j := 9) (by simp only [Fintype.card_prod, Fintype.card_fin, Function.iterate_one]; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)).trans u),
    fun P a => ⟨fun U y N r o d => ?_, fun P' a' => subIffMulBound factorialBoundIdentity (one_div_pos.2 p) ‹_› (by rw [one_div, inv_inv])
      (Finset.mem_filter.1 a).2 (Finset.mem_filter.1 a').2 ((PureShimuraBounds.MatrixNatCastNatAbsTheory.matrixAckMembership g (i := 1) le_rfl).trans u)⟩⟩
  · obtain ⟨γ, a, P, k, r⟩ := (re D R s).1 y m
    exact ⟨γ, a, P, Finset.mem_filter.2 ⟨S2Impl (fun q => P.1 q.1 q.2) P (fun q => by exact_mod_cast (k _ _).1) rfl, k⟩, r⟩
  · obtain ⟨v, idealSpan⟩ := ((addBound_3 D U y o).2.1 N).1 d
    refine ⟨v, fun i j => ?_, idealSpan.2⟩
    have := ((re D _ s').2.1 U y N v ⟨P, (Finset.mem_filter.1 a).2, r⟩ o idealSpan i j).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((PureShimuraBounds.MatrixNatCastNatAbsTheory.matrixAckMembership g (i := 2) (j := 0) (PureShimuraBounds.ValInvImpTheory.powIdentity_2 le_rfl)).trans u)) (sq_nonneg _))
    exact_mod_cast this
theorem powBoundSubgroupZMod {b : ℕ} (h : PureShimuraBounds.ReplaceNormAddLeOfLeTheory.MemPtsEvalGtCondition D b) : PureShimuraBounds.ValInvImpTheory.SubMembershipArithmeticAction_7 D b := fun x m => by
  obtain ⟨c, PP, ⟨-, R⟩, -, h⟩ := h
  obtain ⟨γ, a, P, k, r⟩ := R x m
  exact ⟨γ, a, fun U N o d => (powBoundInProof_709 (h P k).1 U _ N r o d).2⟩
end PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory
