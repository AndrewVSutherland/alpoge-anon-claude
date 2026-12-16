import P.SiegelModularVarieties.PureShimuraAssembly.SynthInstanceTotalDegreeSmulLe
import P.PureShimuraBounds.CanonicalModels.MatrixIdentity
import P.PureShimuraVarieties.HermitianSymmetricDomains.BoundedDegreeRename
import P.PureShimuraVarieties.SiegelSets.NsmulMemCastSmulEqNsmul

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.submoduleInProof_11.CardLeOfEmbeddingProdUnivOneTheory
open Matrix MvPolynomial PureShimura PureShimura.Dt PureShimuraBounds.K
open PureShimura.H (valuationStrictBound)
open PureShimura.HeckeWronskians (polynomialMvPolynomial idealEqFinrank Dd)
open PureShimura.HeckeWronskians.P (powIdentity_96 subringIdentity_13 subringIdentity_5 shiftBoundSubtype matrixSubmodule_3 subringGt subringGtPow_2)
open PureShimura.Z.subringInProof (subringInProof_33 valuationIdentity_10 ratLog zModEqOne subsemiringDep_4 subsemiringDep_2 subsemiringDep_3 isUnitDet_4 subringMembership_19)
open PureShimura.AdelicGaloisAction.Ab (subringInProof_77)
open PureShimuraBounds.CanonicalModels (expAevalIdentity subgroupEquiv_3 TrdegOverCondition Val TotalDegreeMatrixCondition succHG matrixEqTrace monotoneIterateOfIdLeLtAckRightLe_2 ofNatLeSubsemiringDep impOfNatLe matrixCommuteEq)
variable {D : Dt} {α : FlipCondition D.n ℚ} {q k n r M Z : ℕ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {θ g : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ} {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData}
  (lv : PureShimura.F.CanonicalHeightsImpl) (it : mvPolynomialInProof_2.MvPolynomialTopCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (sl : AdelicGaloisAction.SL)

theorem valuationBound {κ : Type} [Fintype κ] (i₀ : κ) (x : κ → ℂ) : ∃ i, ‖x‖ ≤ ‖x i‖ :=
  have : Nonempty κ := ⟨i₀⟩
  (Finite.exists_max fun i => ‖x i‖).imp fun _ h => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h
theorem isAlgebraicInProof_16 {z : ℚ} (h : IsAlgebraicSubringCondition Z z) : IsAlgebraicSubringCondition Z (z : ℝ) := h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom z P).trans (by rw [u.2.2.2, map_zero])⟩
def rangeIdentity_3 (θ g : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (n : ℕ) (x : MatrixMvPolynomialCondition D.n ℝ) (p : Fin r × Fin r) : ℂ := θ x p.1 ^ n * g x p.2
theorem rangeIdentity_283 (B : ContainsSpecialLinearImpl Z) (l : n ≤ Z) (a : expAevalIdentity Z (θ y)) (b : expAevalIdentity Z (g y)) : expAevalIdentity (A 2 Z) (rangeIdentity_3 θ g n y) := by
  obtain ⟨a0, s, s0, a⟩ := a
  obtain ⟨b0Impl, t, t0, b⟩ := b
  obtain ⟨i, u⟩ := Function.ne_iff.1 a0
  obtain ⟨j, v⟩ := Function.ne_iff.1 b0Impl
  refine ⟨Function.ne_iff.2 ⟨(i, j), mul_ne_zero (pow_ne_zero n u) v⟩, s ^ n * t, mul_ne_zero (pow_ne_zero n s0) t0, fun p => ?_⟩
  rw [rangeIdentity_3, mul_mul_mul_comm, ← mul_pow]
  exact polynomialEqMatrix B (matrixInProof_44 B (j := 0) (a p.1) l) (PureShimuraBounds.submoduleInProof_11.aevalEqCoeff (b p.2))
theorem rangeIdentity_233 (W : mvPolynomialInProof_2.submoduleInProof_3 D 3 θ k) {c : ℝ} (h : ∀ y ∈ D.X, ∃ j, ‖θ y‖ ≤ |c| * ‖g y j‖) : TrdegOverCondition D ((n + 1) * k) (rangeIdentity_3 θ g n) := by
  refine ⟨Nat.mul_pos n.succ_pos W.1, fun j f m => ?_⟩
  rw [mul_comm _ k, mul_assoc] at m
  obtain ⟨P, p, e⟩ := (W.2 _ f).1 m
  obtain ⟨C, b⟩ := CanonicalModels.MaxSizeSynthInstanceTheory.hb p
  refine ⟨|C| * |c| ^ j, fun y u => ?_⟩
  obtain ⟨l, v⟩ := h y u
  obtain ⟨i, w⟩ := valuationBound l (θ y)
  have t : ‖θ y‖ ^ (n + 1) ≤ |c| * ‖rangeIdentity_3 θ g n y‖ := by
    have := norm_le_pi_norm (rangeIdentity_3 θ g n y) (i, l)
    rw [rangeIdentity_3, norm_mul, norm_pow] at this
    rw [pow_succ]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) w n) v (norm_nonneg _) (by positivity)).trans
      ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left this (abs_nonneg c)))
  rw [e y u, mul_assoc, ← mul_pow]
  refine (b _).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) t j
theorem polynomialIdentityBound_3 (addBound_3 : PureShimura.F.LieSubmoduleCondition) (mulVecLinArithmeticAction : PureShimura.F.SymplecticGroupSubDepCondition) (lieClosure : PureShimura.F.LieClosureCondition) (z : ContainsSpecialLinearImpl Z) (n : D.n ≤ Z) (h : D.subsemiringDep D α) (s : subalgebraInProof_3 Z α) (c : subgroupEquiv_3 D Z y) :
    subgroupEquiv_3 D (A 1 Z) (valuationStrictBound D α y) := by
  obtain ⟨-, -, a, b, -⟩ := mulVecLinArithmeticAction D D _ _ y h (L.submoduleSpanInduction (addBound_3 D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.yMemSubmodule⟩).2.2.2.2.1)
  exact ⟨((lieClosure D).2.1 _ (shiftBoundSubtype h c.1.1)).2 ((congrArg (D.minpolyIdentity · _) b).trans (a.trans (((lieClosure D).2.1 y c.1.1).1 c.1))),
    CanonicalModels.MaxSizeSynthInstanceTheory.valuationStrictBound z n (fun x => isAlgebraicInProof_16 (s x.1 x.2.1)) c.2⟩
theorem co (G : submoduleCompletion F) (nm : ExplicitInequalitiesImpl F S) (sd : mvPowerSeries_3 D Z) (l : subringInProof M Z) (c : subgroupEquiv_3 D Z y) : ElimCardValuationSubringCondition (F (F Z)) (MatrixSubmoduleMvPolynomialCondition D ((S.C D).θ M)) := by
  have z : matrixInProof_4 (0 : FlipCondition D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have d := nm.grImpl D D 0 y M M Z sd sd l l (fun _ _ => AckLeAckLtAckRightTheory.subringCard (l.1.trans_le l.2.2)) c.2
    ⟨fun x => by simp, ⟨by rw [z, Matrix.mul_zero], c.1.2⟩, fun x _ => by rw [z, zero_mulVec, zero_add]; exact c.1.1⟩
  simp only [z, zero_mulVec, zero_add] at d
  have r := (nm.nm D M Z sd l).r
  have B : ContainsSpecialLinearImpl (F Z) := sd.1.trans (succHG G Z)
  generalize (S.C D).θ M = θ at *
  have := ForAllDataInProof.intermediateFieldInProof_11.sAImpl B
  have : mulIdentity (sAImpl B) ((S.C D).r M) 0 := ⟨r⟩
  have := (logDet.subringLinearMap (s := sAImpl B) d).comp
  have e : ElimCardValuationSubringCondition (A 9 (F Z)) fun x : Fin ((S.C D).r M) → ℂ => ∃ a, MatrixCardCondition D.X θ (fun _ => θ y) (x, a) := aMembership_2 (sAImpl B) 9
  have e' : (fun x : Fin ((S.C D).r M) → ℂ => ∃ a, MatrixCardCondition D.X θ (fun _ => θ y) (x, a)) = MatrixSubmoduleMvPolynomialCondition D θ := _root_.funext fun x => propext
    ⟨fun ⟨_, u, m, s, _, a, _, b⟩ => ⟨u, m, s, a, congrArg Prod.fst b⟩,
      fun ⟨u, m, s, a, b⟩ => ⟨_, u, m, s, 1, a, one_ne_zero, Prod.ext b rfl⟩⟩
  rw [e'] at e
  exact matrixCommuteEq e (G.le _)

include lv it in
theorem valuationLePow {𝒯} (B : D.Base 3 θ 𝒯) (W : mvPolynomialInProof_2.submoduleInProof_3 D 3 θ k) (p : 0 < M) (m : D.subringInProof_4 M k f) : ∃ c : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ c * ‖θ y‖ := by
  have L := InvariantKernel.J.maxIdentity (D := D) lv p
  obtain ⟨P, o, e⟩ := it D 3 _ θ 𝒯 (by decide) dvd_rfl B k 1 _ f m.1 W ⟨L.1, ⟨L.2.1.ne'⟩⟩ fun γ i y u => by
    rw [mul_one]; exact m.2 γ i.1 y u
  refine (CanonicalModels.MaxSizeSynthInstanceTheory.normLeC o 1).imp fun c h y u => ?_
  have ρ := norm_pos_iff.2 (B.model.ne y u)
  have := h _ (by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ ρ.ne']) _ (e (‖θ y‖ : ℂ)⁻¹ y u)
  rwa [pow_one, norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀' ρ] at this
include cn sl
theorem subringSubmodule_2 (h : D.subsemiringDep D α) (a : q • α ∈ subringInProof_33 D.n) (a' : q • α⁻¹ ∈ subringInProof_33 D.n) (m : D.subringInProof_4 3 k f) : D.subringInProof_4 (3 * q ^ 2) k (PureShimura.HeckeWronskians.sNeMass α k f) := by
  obtain ⟨M, -, s⟩ := (sl D α h).1 3 three_pos
  refine ⟨(s k f m).1, fun γ i y u => ?_⟩
  obtain ⟨S, s, e⟩ := valuationIdentity_10 h a a' dvd_rfl (zModEqOne i)
  obtain ⟨δ, d, e'⟩ := ratLog (subsemiringDep_2 (subsemiringDep_2 h (subsemiringDep_4 i)) (subsemiringDep_3 h)) s e
  have e1 := powIdentity_96 cn (α := α) (k := k) (f := f) (subsemiringDep_4 i) u
  have e2 := powIdentity_96 cn (α := algebraMapIffMul δ) (k := k) (f := f) h u
  rw [subringIdentity_13] at e1 e2
  rw [e', mul_assoc, nonsing_inv_mul _ (isUnitDet_4 h), mul_one, e1] at e2
  have e3Impl : PureShimura.HeckeWronskians.sNeMass α k (AutomorphicForms.idealInProof D δ k f) y = PureShimura.HeckeWronskians.sNeMass α k f y := congrArg (· / _) (subringIdentity_5 cn m d (shiftBoundSubtype h u))
  exact ((div_eq_iff (pow_ne_zero k (AutomorphicForms.P.valuationSubringValuation cn (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg i) u).1)).1 (e2.trans e3Impl)).trans (mul_comm _ _)
include lv it
theorem low {𝒯} (B : D.Base 3 θ 𝒯) (W : mvPolynomialInProof_2.submoduleInProof_3 D 3 θ k) (h : D.subsemiringDep D α) :
    ∃ c : ℝ, ∀ y ∈ D.X, ∃ j, ‖θ y‖ ≤ |c| * ‖PureShimura.HeckeWronskians.sNeMass α k (θ · j) y‖ := by
  obtain ⟨M, p, s⟩ := (sl D _ (subsemiringDep_3 h)).1 3 three_pos
  choose c hc using fun i => valuationLePow lv it (f := PureShimura.HeckeWronskians.sNeMass α⁻¹ k (θ · i)) B W p (s k _ (subringGt W i))
  obtain ⟨C, l⟩ := Finite.exists_le c
  refine ⟨C, fun y u => ?_⟩
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 (B.model.ne y u)
  obtain ⟨i, a⟩ := valuationBound i₀ (θ y)
  obtain ⟨j, b⟩ := valuationBound i₀ (θ (valuationStrictBound D α y))
  have e := powIdentity_96 cn (α := α⁻¹) (k := k) (f := (θ · i)) h u
  rw [nonsing_inv_mul _ (isUnitDet_4 h), ← show algebraMapIffMul (1 : memPts D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, subringIdentity_13,
    subringIdentity_5 cn (subringGt W i) (one_mem _) u] at e
  refine ⟨j, a.trans ((congrArg norm e).trans_le ?_)⟩
  change ‖PureShimura.HeckeWronskians.sNeMass α⁻¹ k (θ · i) (valuationStrictBound D α y) / D.castGt (idealEqFinrank α) y ^ k‖ ≤ |C| * ‖θ (valuationStrictBound D α y) j / D.castGt (idealEqFinrank α) y ^ k‖
  rw [norm_div, norm_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((hc i _ (shiftBoundSubtype h u)).trans (mul_le_mul ((l i).trans (le_abs_self C)) b (norm_nonneg _) (abs_nonneg C)))
    (norm_nonneg _)

variable (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (addBound_3 : PureShimura.F.LieSubmoduleCondition) (mulVecLinArithmeticAction : PureShimura.F.SymplecticGroupSubDepCondition) (lieClosure : PureShimura.F.LieClosureCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (G : submoduleCompletion F) (nm : ExplicitInequalitiesImpl F S)
include ho addBound_3 mulVecLinArithmeticAction lieClosure G nm
theorem pyImpl (subringMonomial : AppendBijTheory.ValCondition_3 F) (va : AppendBijTheory.FiniteDimensionalFinrankCondition_2 F S) {B Y : ℕ} (sd : mvPowerSeries_3 D B) (W : mvPolynomialInProof_2.submoduleInProof_3 D 3 ((S.C D).θ 3) k) (k1Impl : k ≤ B) (r1 : (S.C D).r 3 ≤ B)
    (c : subgroupEquiv_3 D B y) (l : q ≤ B) (p : 0 < q) (d : Dd D q α) (s : subalgebraInProof_3 B α) (naturalInProof_2 : F^[30] B ≤ Y) : uLiftPlace (S.C D) k Y y α := by
  have u := succHG G
  have up : ∀ j ≤ 30, F^[j] B ≤ Y := fun j e => (matrixEqTrace G e B).trans naturalInProof_2
  have : mulIdentity (cardGt sd.1) q 0 := ⟨l⟩
  have valueEqZero_22 : subringInProof (3 * q ^ 2) (F B) := ⟨by positivity, dvd_mul_right _ _, CanonicalModels.MaxSizeSynthInstanceTheory.submoduleMatrix_10 G (containsSpecialLinearIntermediate sd.1 _)⟩
  have expLeNorm : subringInProof 3 B := ⟨by decide, dvd_rfl, le_trans (by decide) sd.1⟩
  have f1 := fun i => subringSubmodule_2 cn sl d.1.1 (subringMembership_19 d.1.2) (subringMembership_19 d.2.1.2) (subringGt W i)
  generalize 3 * q ^ 2 = M at valueEqZero_22 f1
  have s1 := ofNatLeSubsemiringDep sd (u B)
  have N := nm.nm D M _ s1 valueEqZero_22
  obtain ⟨k', k2Impl, bs⟩ := N.bs
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero bs.2.1.ne'
  have b2Impl := (u B).trans (u _)
  have b3Impl := b2Impl.trans (u _)
  have B2Impl : ContainsSpecialLinearImpl (F (F B)) := le_trans sd.1 b2Impl
  have : mulIdentity (cardGt B2Impl) n 0 := ⟨n.le_succ.trans k2Impl⟩
  have : mulIdentity (cardGt B2Impl) k 0 := ⟨k1Impl.trans b2Impl⟩
  have : mulIdentity (cardGt B2Impl) ((S.C D).r M) 0 := ⟨N.r⟩
  have : mulIdentity (cardGt B2Impl) ((S.C D).r 3) 0 := ⟨r1.trans b2Impl⟩
  have sz : n + 1 + (S.C D).r M + k + (S.C D).r 3 * (S.C D).r 3 ≤ F (F (F B)) := CanonicalModels.MaxSizeSynthInstanceTheory.submoduleMatrix_10 G (containsSpecialLinearIntermediate B2Impl _)
  have f3Impl : F ≤ F^[3] := fun x => matrixEqTrace G (j := 1) (k := 3) (by decide) x
  have valuationInProof_88 : Val F D (F B) ((S.C D).θ M) := va D M _ s1 valueEqZero_22
  have v3 : Val F D B ((S.C D).θ 3) := va D 3 B sd expLeNorm
  have pairIdentity := fun i => subringInProof_77 lv valueEqZero_22.2.1 (subringGt W i)
  have T : ∀ g : _ → Fin _ → ℂ, (∀ j, D.subringInProof_4 M k (g · j)) → (∃ c : ℝ, ∀ y ∈ D.X, ∃ j, ‖(S.C D).θ 3 y‖ ≤ |c| * ‖g y j‖) →
      (∀ Z ≥ B, ∀ x, subgroupEquiv_3 D Z x → expAevalIdentity (F (F Z)) (g x)) → ∀ i, TotalDegreeMatrixCondition D (IsAlgebraicSubringCondition Y) k ((S.C D).θ M) fun x j => rangeIdentity_3 ((S.C D).θ 3) g n x (i, j) := by
    rintro g fg ⟨c, hc⟩ matrixVandermondeEq i
    obtain ⟨t, P, t0, h⟩ := CanonicalModels.MaxSizeSynthInstanceTheory.analyticAtLtMvPolynomial lv (fun D M a b => ⟨_, _, _, ((S.C D).base M a b).1⟩) it ho (CanonicalModels.submoduleCompletion_4 G (j := 3) (by decide)) D B
      (CanonicalModels.SubgroupSubgroupOfCarrier.mono f3Impl le_rfl (subringMonomial D B sd).1) _ b3Impl M (n + 1) _ _ k _ (rangeIdentity_3 ((S.C D).θ 3) g n) (CanonicalModels.subringInProof_92 valueEqZero_22 ((u _).trans (u _))) (by simpa using sz)
      (CanonicalModels.addLeVal bs) (CanonicalModels.Val.mono f3Impl ((u _).trans (u _)) valuationInProof_88)
      (fun p => by rw [add_one_mul]; exact PureShimura.AdelicGaloisAction.Ab.subringGtMul (subringGtPow_2 (pairIdentity p.1) n) (fg p.2)) (rangeIdentity_233 W hc) fun Z z x m =>
        (rangeIdentity_283 (le_trans sd.1 ((b3Impl.trans z).trans ((u Z).trans (u _)))) ((n.le_succ.trans k2Impl).trans (G.mono (G.mono (b3Impl.trans z))))
          ((v3 Z (b3Impl.trans z) x m).mono (u _)) (matrixVandermondeEq Z (b3Impl.trans z) x m)).mono ((monotoneIterateOfIdLeLtAckRightLe_2 (by decide) _).trans (G.le _))
    exact ⟨t, fun j => P (i, j), t0, fun j => ⟨(h _).1, fun m => impOfNatLe ((h _).2.1 m) (up 30 le_rfl), (h (i, j)).2.2⟩⟩
  have b := ((S.C D).base 3 (by decide) dvd_rfl).1
  refine ⟨M, n + 1, valueEqZero_22.1, valueEqZero_22.2.1, (CanonicalModels.addLeVal bs).2, (le_trans (by omega) sz).trans (up 3 (by decide)), f1,
    matrixCommuteEq (co G nm s1 valueEqZero_22 (c.mono (u B))) (up 3 (by decide)), (valuationInProof_88 _ le_rfl y (c.mono (u B))).mono (up 2 (by decide)),
    (v3 B le_rfl y c).mono (up 1 (by decide)), fun i => ⟨T _ pairIdentity ⟨1, fun y m => ?_⟩ (fun Z z x m => (v3 Z z x m).mono (u _)) i,
      T (fun x j => PureShimura.HeckeWronskians.sNeMass α k (polynomialMvPolynomial (S.C D) j) x) f1 (low lv it cn sl b W d.1.1) (fun Z z x m => ?_) i⟩⟩
  · simpa only [abs_one, one_mul] using valuationBound i _
  · have z' := ofNatLeSubsemiringDep sd z
    have := CanonicalModels.MaxSizeSynthInstanceTheory.matrixIdentity_152 (v3 _ (z.trans (u Z)) _ ((polynomialIdentityBound_3 addBound_3 mulVecLinArithmeticAction lieClosure z'.1 z'.2.1.1 d.1.1 (CanonicalModels.subalgebraInProof_36 s z) m).mono (CanonicalModels.MaxSizeSynthInstanceTheory.submoduleMatrix_10 G le_rfl)))
      (inv_ne_zero (pow_ne_zero k (matrixSubmodule_3 cn d.1.1 m.1.1)))
    simp only [← div_eq_inv_mul] at this
    exact this
variable (cm : SiegelSetBounds.FiniteDimensionalStarCondition F) (subringMonomial : AppendBijTheory.ValCondition_3 F) (va : AppendBijTheory.FiniteDimensionalFinrankCondition_2 F S) (wr : AppendBijTheory.MatrixSingleSubalgebraCondition F S)
include addBound_2 cm subringMonomial va wr
theorem succHGAnalyticAt {H : ℕ → ℕ} (hH : ∀ x, F^[30] x ≤ H x) {R R' : ℕ} (sd : mvPowerSeries_3 D R) (l : F (F (F R)) ≤ R') : SqrtAlgCondition H (S.C D) R' := by
  have u := succHG G
  have l2Impl := (u _).trans l
  have l1 := (u _).trans l2Impl
  have analyticAtInProof := (u _).trans l1
  have expLeNorm : ∀ x, ContainsSpecialLinearImpl x → subringInProof 3 x := fun x b => ⟨by decide, dvd_rfl, le_trans (by decide) b⟩
  have s1 := ofNatLeSubsemiringDep sd (u R)
  have N := nm.nm D 3 R sd (expLeNorm R sd.1)
  obtain ⟨k, k1Impl, bs⟩ := N.bs
  obtain ⟨c, -⟩ := addBound_2 D
  obtain ⟨y, m, a, e⟩ := cm D R _ sd le_rfl
  have subIffAsIdeal : subgroupEquiv_3 D (F R) y := ⟨⟨m.1, e⟩, a⟩
  obtain ⟨t, Q, t0, h⟩ := wr D 3 _ s1 (expLeNorm _ s1.1) c k k1Impl bs
  have cN : c.N ≤ D.n := by simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
  have : mulIdentity (cardGt s1.1) c.N 0 := ⟨cN.trans s1.2.1.1⟩
  have : mulIdentity (cardGt s1.1) k 0 := ⟨k1Impl⟩
  have : mulIdentity (cardGt s1.1) ((S.C D).r 3) 0 := ⟨N.r⟩
  refine ⟨ofNatLeSubsemiringDep sd analyticAtInProof, CanonicalModels.subgroupClosureMono ((subringMonomial D R sd).1.gen R le_rfl 3 (expLeNorm R sd.1)) l1, impOfNatLe N.ζ l1, matrixCommuteEq (co G nm s1 (expLeNorm _ s1.1) subIffAsIdeal) l, c, k, t⁻¹, y,
    (CanonicalModels.addLeVal bs).2, (CanonicalModels.MaxSizeSynthInstanceTheory.submoduleMatrix_10 G (containsSpecialLinearIntermediate s1.1 _)).trans l2Impl, ⟨inv_ne_zero t0, fun I => ⟨Q I, by rw [mul_comm]; exact (h I).1,
      fun ν => impOfNatLe ((h I).2.1 ν) l2Impl, fun x v => (congrArg (t⁻¹ * ·) ((h I).2.2 x v)).trans (inv_mul_cancel_left₀ t0 _)⟩⟩, subIffAsIdeal.mono l1,
    fun B b q lq α p d s => pyImpl lv it cn sl ho addBound_3 mulVecLinArithmeticAction lieClosure G nm subringMonomial va (ofNatLeSubsemiringDep sd (analyticAtInProof.trans b)) (CanonicalModels.addLeVal bs).2 (k1Impl.trans (l1.trans b))
      (N.r.trans (l1.trans b)) (subIffAsIdeal.mono (l1.trans b)) lq p d s (hH B)⟩
theorem isIntegralAdjoin (D : Dt) (R : ℕ) (sd : mvPowerSeries_3 D R) : SqrtAlgCondition (casesZero^[3] F) (S.C D) (casesZero^[3] F R) := by
  rw [CanonicalModels.powLeAck_3]
  exact succHGAnalyticAt lv it cn sl ho addBound_3 mulVecLinArithmeticAction lieClosure addBound_2 G nm cm subringMonomial va wr (matrixEqTrace G (by norm_num)) sd (matrixEqTrace G (j := 3) (by norm_num) R)

end PureShimuraBounds.submoduleInProof_11.CardLeOfEmbeddingProdUnivOneTheory
