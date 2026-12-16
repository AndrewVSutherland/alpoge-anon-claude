import P.PadicFrobeniusMethod.EffectiveSizeLevels.AddBound
import P.PadicFrobeniusMethod.WeightSupportedMatrices.CoprimeInvEqRightInv
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SubringCardCondition
import P.PureShimuraVarieties.AdelicGaloisAction.ExistsIso
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.B
open Matrix Dt K
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (MvPolynomialIsHomogeneousCondition)
open Lie (IsUnitCondition)
open SubgroupZModCondition (subringInProof isAlgebraicIff)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open E.TraceCompCommExtIffMulVecTheory (prodGt mvPolynomialIff_2)
variable {D : Dt} {p d M N : ℕ} {α : FlipCondition D.n ℚ} {a b k τ τ' : FlipCondition D.n (expAevalIdentity p)} {q q' : primesSubringMonomial p} {r : ℝ}

def MemOfEqOfMemCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} _ _ => MatrixCoprimeCondition D p

theorem fderivIdentityMulNonsingInv_2 (h : D.Hom D α) (d : α.det ≠ 0) : D.Hom D α⁻¹ := ⟨MvPolynomialIsHomogeneousCondition.fderivIdentity h.1 (mul_nonsing_inv _ d.isUnit), fun y m => by
  obtain ⟨x, m', rfl⟩ := (L.bijectiveSubsetMatrix ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.isUnit)).trans (Fintype.card_fin _), rfl, h⟩).2 m
  exact Set.mem_of_eq_of_mem ((mulIdentity_6 _ _ x).symm.trans (by rw [nonsing_inv_mul _ d.isUnit, adjoinIff])) m'⟩
theorem singleInProof_49 (h : PosLinMonLinData q r a) (tendstoGtAtTop : 0 ≤ r) (i) : PosLinMonLinData q r (ad D.L _ (a *ᵥ Pi.single i 1)) := fun j k => by
  rw [mulVec_single_one, ad, Matrix.sum_apply, Finset.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg tendstoGtAtTop fun l _ => (norm_mul _ _).trans_le
    ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (h l i))
theorem mulEqOne_34 (h : PosLinMonLinData q r (a - 1)) (tendstoGtAtTop : 0 ≤ r) (r1 : r < 1) (e : b * a = 1) : PosLinMonLinData q 1 b := fun i j => by
  haveI : Nonempty (Fin D.n × Fin D.n) := ⟨(i, j)⟩
  obtain ⟨x, hx⟩ := Finite.exists_max fun x : Fin D.n × Fin D.n => ‖b x.1 x.2 q‖
  have := (outEqF.mono (le_max_left _ _)).add ((PosLinMonLinData.mul (a := b) (fun i j => hx (i, j)) h (norm_nonneg _) tendstoGtAtTop).existsCharZeroIsAlgClosed.mono (le_max_right _ _)) x.1 x.2
  rw [mul_sub, e, mul_one, neg_sub, add_sub_cancel] at this
  refine (hx (i, j)).trans ((le_max_iff.1 this).elim id fun c => ?_)
  nlinarith [norm_nonneg (b x.1 x.2 q)]
theorem detIff (h : 0 < N) : SubfieldCoprimeCondition 1 ((N : expAevalIdentity p) • a) 0 ↔ ∀ q, PosLinMonLinData q ‖(N : ℚ_[q.1.1])‖⁻¹ a :=
  iffSubZeroCastOne.trans (forall₃_congr fun q i j => by rw [← mul_one ‖_‖⁻¹, le_inv_mul_iff₀ (valuePos_20 q h), ← norm_mul]; rfl)
theorem matrixInProof_338 (hp : p.Prime) {A B : FlipCondition D.n ℤ} (h : expSym M A B) : SubfieldCoprimeCondition M (matrixInProof_10 p (isAlgebraicIff A)) (matrixInProof_10 p (isAlgebraicIff B)) := by
  choose Z hZImpl using h
  exact matrixInProof_124 hp ⟨0, of Z, Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (hZImpl i j)
    simpa [isAlgebraicIff] using this⟩
theorem comapIffValuation_9 (e : Loc p) (x : ℂ) : e.v.ν x < 1 ↔ e.w.V.valuation x < 1 := by
  by_cases z : x = 0
  · simp [z]
  rw [← not_le, ← not_le, ← inv_le_one₀ (e.v.ν.pos z), ← inv_le_one₀ (e.w.V.valuation.pos_iff.2 z), ← map_inv₀, ← map_inv₀,
    e.w.V.valuation_le_one_iff, e.valuationLePow_2]
theorem traceEqSum (e : Loc p) : e.w.ValuationValuationSubringCondition e.v.σ := fun x m => (comapIffValuation_9 e _).1 ((e.v.fr x).2 ((e.valuationLePow_2 x).1 m))

def ψ (q : primesSubringMonomial p) : expAevalIdentity p →+* PadicAlgCl q.1.1 := (algebraMap _ _).comp (Pi.evalRingHom _ q)
variable (D) in
def submonoidInProof_10 (q : primesSubringMonomial p) : Submonoid (FlipCondition D.n (expAevalIdentity p)) := (U D.L _).comap (ψ q).mapMatrix
theorem submoduleIff_12 : matrixInProof_10 p α ∈ submonoidInProof_10 D q ↔ idealEqFinrank α ∈ U D.L ℂ := by
  obtain ⟨ι⟩ := E.ContinuousMapMemZmultiplesOfPrimeTheory.exists_iso q.1.1
  have e : (ψ q).mapMatrix (matrixInProof_10 p α) = α.map Rat.cast := Matrix.ext fun _ _ => map_ratCast (algebraMap ℚ_[q.1.1] _) _
  rw [submonoidInProof_10, Submonoid.mem_comap, e]
  exact ⟨fun h => Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => (map_ratCast ι.symm _).symm) (mapMatrixMapOneMem ι.symm.toRingHom h),
    fun h => Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => (map_ratCast ι _).symm) (mapMatrixMapOneMem ι.toRingHom h)⟩
theorem aMemSubmonoid_3 (h : b ∈ submonoidInProof_10 D q) (h' : a * b ∈ submonoidInProof_10 D q) : a ∈ submonoidInProof_10 D q := gMembership_19 h (map_mul (ψ q).mapMatrix a b ▸ h')

theorem aevalIdentity_3 (q : primesSubringMonomial p) : ∃ χ : expAevalIdentity p →+* ℂ, ∀ a, χ.mapMatrix a ∈ U D.L ℂ → a ∈ submonoidInProof_10 D q :=
  let ⟨ι⟩ := E.ContinuousMapMemZmultiplesOfPrimeTheory.exists_iso q.1.1
  ⟨ι.symm.toRingHom.comp (ψ q), fun a h => show (ψ q).mapMatrix a ∈ U D.L _ from Set.mem_of_eq_of_mem
    (Matrix.ext fun _ _ => (ι.apply_symm_apply _).symm) (mapMatrixMapOneMem ι.toRingHom h)⟩
theorem comapDistinct (arithmeticActionIdentity_3 : SubLieCondition) (topEquivFin : IntegralBoundCenCondition) {C : D.BaseBaseIsAlgebraicYData} (g : subgroupInProof_12 D C) : ∃ N, 0 < N ∧ ∀ (p : ℕ) (q : primesSubringMonomial p),
    (∀ a, IsUnitCondition D.L a → a ^ N ∈ submonoidInProof_10 D q) ∧ ∃ cl : FlipCondition D.n (expAevalIdentity p) → Fin N, ∀ a b, IsUnitCondition D.L a → IsUnitCondition D.L b → cl a = cl b → a * b⁻¹ ∈ submonoidInProof_10 D q := by
  obtain ⟨σ, ⟨P, hP⟩, -, e, -⟩ := g.derivationEqTop
  rw [← hP] at e
  obtain ⟨N, inlInr_2, h1, cl, h2⟩ := topEquivFin _ _ _ σ
  refine ⟨N, inlInr_2, fun p q => ?_⟩
  obtain ⟨χ, hχ⟩ := aevalIdentity_3 (D := D) q
  obtain ⟨f, hf⟩ : ∃ f : FlipCondition D.n (expAevalIdentity p) →+* FlipCondition D.n ℂ, ∀ a, P.1 * f a = χ.mapMatrix a * P.1 :=
    ⟨(cjImpl P.inv_mul P.mul_inv).comp χ.mapMatrix, fun a => (congrArg _ (mul_assoc _ _ _)).trans (P.mul_inv_cancel_left _)⟩
  have a1 : ∀ a, IsUnitCondition D.L a → IsUnitCondition g.H₀.L (f a) := fun a h => ⟨h.1.map f, fun x => P.isUnit.mul_left_cancel (by
    rw [← mul_assoc, hf, mul_assoc, e, ← mul_assoc, ← mul_assoc, e, mulVec_mulVec, hf, mul_assoc _ P.1, hf, ← mulVec_mulVec,
      ← mul_assoc]
    exact congrArg (· * _) (mapMatrixInProof χ h.2 _))⟩
  have a2 : ∀ a, f a ∈ ChevalleyGroups.G g.H₀ ⊤ ⊤ → a ∈ submonoidInProof_10 D q := fun a h => let ⟨_, m, k⟩ := mulIdentity_110 P.mul_inv e (subalgebraBound_2 arithmeticActionIdentity_3 σ h)
    hχ a (Set.mem_of_eq_of_mem (P.isUnit.mul_right_cancel ((hf a).symm.trans k)) m)
  refine ⟨fun a h => a2 _ (by rw [map_pow]; exact (h1 _ (a1 a h)).1), fun a => cl (f a), fun a b h h' k => a2 _ ?_⟩
  rw [map_mul, ← inv_eq_right_inv (show f b * f b⁻¹ = 1 by
    rw [← map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h'.1), map_one])]
  exact h2 _ _ (a1 a h) (a1 b h') k

def subalgebraInProof_20 (q : primesSubringMonomial p) (u : FlipCondition D.n ℚ_[q.1.1]) (τ : FlipCondition D.n (expAevalIdentity p)) : Prop := τ.map (· q) = u ∧ ∀ q', q' ≠ q → τ.map (· q') = 1
theorem vMemLinearMap (q : primesSubringMonomial p) : (1 : FlipCondition D.n (expAevalIdentity p)).map (· q) = 1 := map_one (Pi.evalRingHom _ q).mapMatrix
theorem searchProcedureMvPolynomial (q : primesSubringMonomial p) : (a * b).map (· q) = a.map (· q) * b.map (· q) := Matrix.map_mul (f := Pi.evalRingHom _ q)
theorem subalgebraInProof_20.mul {u u'} (h : subalgebraInProof_20 q u τ) (h' : subalgebraInProof_20 q u' τ') : subalgebraInProof_20 q (u * u') (τ * τ') :=
  ⟨by rw [searchProcedureMvPolynomial, h.1, h'.1], fun q' n => by rw [searchProcedureMvPolynomial, h.2 q' n, h'.2 q' n, mul_one]⟩
theorem existsSubalgebra_10 (u : FlipCondition D.n ℚ_[q.1.1]) : ∃ τ, subalgebraInProof_20 q u τ := by
  classical
  exact ⟨of fun i j => Function.update ((1 : FlipCondition D.n (expAevalIdentity p)) i j) q (u i j), Matrix.ext fun _ _ => Function.update_self _ _ _,
    fun q' n => (Matrix.ext fun _ _ => Function.update_of_ne n _ _).trans (vMemLinearMap q')⟩
theorem normEqZeroSubEqZero (h : τ.map (· q) = 1) (tendstoGtAtTop : 0 ≤ r) : PosLinMonLinData q r (τ - 1) := fun i j =>
  (norm_eq_zero.2 (sub_eq_zero.2 (congrFun₂ (h.trans (vMemLinearMap q).symm) i j))).trans_le tendstoGtAtTop

variable [Fact p.Prime]
theorem powMemSubgroupZMod (h : a ∈ subgroupZMod D p) (j : ℕ) : a ^ j ∈ subgroupZMod D p := by
  induction j with
  | zero => rw [pow_zero]; exact kMemSubgroupZMod powZeroTransLeMem
  | succ j ih => rw [pow_succ]; exact mulMemSubgroupZMod ih h
theorem mulIdentity_482 (topEquivFin : IntegralBoundCenCondition) {C : D.BaseBaseIsAlgebraicYData} (e : padicAlgCl D C p) (h : idealEqFinrank α ∈ U D.L ℂ) {c : matrixInProof_3.EtaleCoordinates e.w C e.s M} {x y E} (on : c.subringInProof_3 x y E) :
    ∃ g ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring ℂ), E * idealEqFinrank α = g * E := by
  have g2 : U e.s.L ℂ ≤ ChevalleyGroups.G e.H ⊤ ⊤ := e.hH.2.1 ▸ addBound_29 topEquivFin e.hH.1
  obtain ⟨f1, f2, -⟩ := (c.fr x y E on).2.1
  obtain ⟨S, s1, -⟩ := bijectiveKer (L.detNeZero D.mem) (e.hH.2.1 ▸ e.hH.1.isKillingDistinct) f1 f2
  exact (mulIdentity_110 s1 f2 h).imp fun _ v => ⟨g2 v.1, v.2⟩
theorem existsThreePosDvdRfl_2 {C : D.BaseBaseIsAlgebraicYData} (e : padicAlgCl D C p) {y} (h : y ∈ D.X) : ∃ y' u, C.SrcTgtCoreConditionToRData e.v.σ y y' u ∧
    SiegelModularVarieties.IdealIndRenameBindData (fun i => e.v.σ (C.θ 3 y i)) (C.θ 3 y') :=
  let ⟨a, b⟩ := C.ex 3 _ three_pos dvd_rfl (e.oneLtLog.fix _ (.inl (traceEqSum e.toLoc))).1
  let ⟨y', u, m, c⟩ := a y h
  ⟨y', u, m, (b _ _ _ m c).2.2⟩
variable (h3 : 3 < p)
include h3
theorem mapMatrixSubringMonomial (h : a ∈ subgroupZMod D p) : IsUnitCondition D.L a := by
  refine ⟨⟨⟨a, _, mulEqOne_4 h3 h, mulEqOne_5 h3 h⟩, rfl⟩, ?_⟩
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  refine MvPolynomialIsHomogeneousCondition.mul (mapMatrixInProof (subringMonomial p) h1.2.1.1) (aevalInProof_4 fun i => aEqB_6 mvPolynomialIsHomogeneous h3 fun M l => normIff_2.2 fun q => ?_)
  obtain ⟨γ, g, e⟩ := h2 M l.1 l.2.2
  replace e := normIff_2.1 e q
  have a1 := e.symm.coeffMemW (haPowZero (norm_nonneg _)) (norm_nonneg _) (tMembership_2 h2) (singleInProof_49 outEqF one_pos.le i)
  have a2 := singleInProof_49 e (norm_nonneg _) i
  rw [one_mulVec, show matrixInProof_10 p (algebraMapIffMul γ) * _ = _ from mapMatrixInProof (subringMonomial p) (subMembershipAddIff g).2.1.1 _] at a1
  rw [sub_mulVec, L.subIdentity] at a2
  exact a1.trans (a2.coeffMemW e (norm_nonneg _) (singleInProof_49 (matrixInProof_127 γ) one_pos.le i) (tMembership_2 h2))
theorem subgroupZModMembership_3 (i : τ * τ' = 1) (h : ∀ M, 0 < M → ∃ d α, Nat.Coprime d p ∧ DenEqvCondition D D d α ∧ SubfieldCoprimeCondition M (τ' * matrixInProof_10 p α) 1 ∧
    ∀ q, PosLinMonLinData q 1 (matrixInProof_10 p α⁻¹ * τ)) : τ ∈ subgroupZMod D p := by
  obtain ⟨d₀, α₀, c₀, a1, a2, a3⟩ := h 3 three_pos
  have e : ∀ x y : FlipCondition D.n (expAevalIdentity p), x * τ * (τ' * y) = x * y := fun x y => by rw [mul_assoc, ← mul_assoc τ, i, one_mul]
  refine ⟨_, _, matrixInProof_10 p α₀⁻¹ * τ, a1, by rw [← mul_assoc, matrixEqOne_13 a1, one_mul], fun M m c => ?_⟩
  obtain ⟨d, α, c₁, b1Impl, b2Impl, b3Impl⟩ := h (3 * M) (by positivity)
  have t : ∀ q : primesSubringMonomial p, PosLinMonLinData q ‖((3 * M : ℕ) : ℚ_[q.1.1])‖ (matrixInProof_10 p (α₀⁻¹ * α) - matrixInProof_10 p α₀⁻¹ * τ) := fun q => by
    have := (haPowZero (norm_nonneg _)).coeffMemW (normIff_2.1 b2Impl q) (norm_nonneg _) (a3 q) outEqF
    rwa [e, mul_one, ← matrixIdentity_17] at this
  have k := mulApplyOfRealAdd (addIff a1) b1Impl
  obtain ⟨γ, g, e'⟩ := ratLog k (c₀.mul_left c₁) three_pos (c3Impl h3) ⟨matrixMemSubgroupZMod k, normIff_2.2 fun q => ((t q).mono
    (oneDivisibility q (dvd_mul_right _ _))).trans (onePosOneMul (normIff_2.1 a2 q) (norm_nonneg _) ((e _ _).trans (matrixEqOne_8 a1)) (mul_one 1) (a3 q) outEqF),
    iffSubZeroCastOne.2 fun q => by
      rw [matrixIdentity_17, Matrix.mul_inv_rev, matrixIdentity_45 b1Impl, inv_eq_left_inv (matrixEqOne_13 a1), ← e]
      exact (b3Impl q).valuationIdentity_13 ((normIff_2.1 a2 q).subAddCancelMono (normLeHouse q 3) outEqF)⟩
  exact ⟨γ, g, normIff_2.2 fun q => e' ▸ (t q).mono (oneDivisibility q (dvd_mul_left _ _))⟩
theorem existsSubgroupZModSubalgebra (derivationCondition_2 : E.DerivationCondition) (notBallCountable : E.SubfieldExplicitInequalities D) {u : FlipCondition D.n ℚ_[q.1.1]} (h : u ∈ U D.L _) : ∃ τ ∈ subgroupZMod D p, subalgebraInProof_20 q u τ := by
  refine submonoidClosureInduction (P := fun u => ∃ τ ∈ subgroupZMod D p, subalgebraInProof_20 q u τ) ⟨1, kMemSubgroupZMod powZeroTransLeMem, vMemLinearMap q, fun q' _ => vMemLinearMap q'⟩ (fun Z z => ?_)
    (fun _ _ _ _ ⟨τ, a, b⟩ ⟨τ', a', b'⟩ => ⟨_, mulMemSubgroupZMod a a', b.mul b'⟩) h
  obtain ⟨τ, t⟩ := existsSubalgebra_10 (exp (ad D.L _ Z))
  obtain ⟨τ', t'⟩ := existsSubalgebra_10 (exp (-ad D.L _ Z))
  have i : τ * τ' = 1 := aEqB_6 mvPolynomialIsHomogeneous h3 fun M _ => normIff_2.2 fun q' => normEqZeroSubEqZero (by
    by_cases c : q' = q
    exacts [c ▸ (t.mul t').1.trans z.exp_mul_exp_neg_self, (t.mul t').2 q' c]) (norm_nonneg _)
  obtain ⟨B, constantZeroImpl, hB⟩ := (Set.finite_range fun x : Fin D.n × Fin D.n => τ' x.1 x.2 q).isBounded.exists_pos_norm_le
  refine ⟨τ, subgroupZModMembership_3 h3 i fun M m => ?_, t⟩
  obtain ⟨M', m', c', -, n'⟩ := zMemRange q.1.2 m
  have o := valuePos_20 q (Nat.mul_pos m q.1.2.pos)
  obtain ⟨α, ⟨a1, ⟨j, a2, a3, A, A', a4Impl, ackBound_2⟩, ackBound_3⟩, a7⟩ := derivationCondition_2 D q.1.1 M' Z notBallCountable m' c' z _ (div_pos o constantZeroImpl)
  have k := addIff_2.2 ⟨a2, mul_nonsing_inv _ a3.isUnit, a1, fderivIdentityMulNonsingInv_2 a1 a3, ⟨A, a4Impl⟩, A', ackBound_2⟩
  have s : PosLinMonLinData q ‖((M * q.1.1 : ℕ) : ℚ_[q.1.1])‖ (τ' * matrixInProof_10 p α - 1) := by
    rw [← mul_div_cancel₀ ‖_‖ constantZeroImpl.ne', ← mul_eq_one_comm.1 i, ← mul_sub]
    rw [← t.1] at a7
    exact PosLinMonLinData.mul (fun i j => hB _ ⟨(i, j), rfl⟩) (fun i j => (a7 i j).le) constantZeroImpl.le (div_pos o constantZeroImpl).le
  refine ⟨_, α, isRelPrimeBind mvPolynomialIsHomogeneous q j, k, normIff_2.2 fun q' => ?_, fun q' => ?_⟩ <;> by_cases c : q' = q
  · exact c ▸ s.mono (oneDivisibility q (dvd_mul_right _ _))
  · have := (normEqZeroSubEqZero (t'.2 q' c) (norm_nonneg _)).coeffMemW (b := matrixInProof_10 p α) (b' := matrixInProof_10 p 1) (fun i j => (matrixInProof_124 q.1.2 ackBound_3 i j ⟨q'.1, fun e =>
      c (Subtype.ext (Subtype.ext e))⟩).trans_eq (n' _)) (norm_nonneg _) ((normEqZeroSubEqZero (t'.2 q' c) le_rfl).subAddCancelMono one_pos.le outEqF)
      (by rw [matrixIdentity_22]; exact outEqF)
    rwa [matrixIdentity_22, mul_one] at this
  · exact c ▸ mulEqOne_34 s o.le ((oneDivisibility q (dvd_mul_left _ _)).trans_lt Padic.norm_p_lt_one) (by
      rw [mul_assoc, ← mul_assoc τ, i, one_mul, matrixEqOne_8 k])
  · exact ((matrixInProof_229 (addIff k)).mono (by
      rw [Nat.cast_pow, norm_pow, valuationIdentity_7 q.1.2 ⟨q'.1, fun e => c (Subtype.ext (Subtype.ext e))⟩, one_pow, inv_one])).valuationIdentity_13
      ((normEqZeroSubEqZero (t.2 q' c) le_rfl).subAddCancelMono one_pos.le outEqF)
theorem existsExistsSingleSubfield {C : D.BaseBaseIsAlgebraicYData} (e : padicAlgCl D C p) {y y' u} (h : C.SrcTgtCoreConditionToRData e.v.σ y y' u) : ∃ u' ∈ existsSingle D p 3, subfieldInProof_3 u u' := by
  obtain ⟨u', l⟩ := mvPolynomialIffHyperfilter mvPolynomialIsHomogeneous (fun M => matrixInProof_10 p (isAlgebraicIff (u M))) fun M M' m _ d => matrixInProof_338 mvPolynomialIsHomogeneous ((C.wf _ _ _ _ h).2.2.2.1 M M' m d)
  obtain ⟨⟨j, d1⟩, -, d2, -⟩ := e.oneLtLog.mulEqPow_2
  have k := matrixMemExistsSingle d1 d2
  have : u' * (matrixInProof_10 p e.δ)⁻¹ ∈ submoduleResidueField D p := fun M m c => by
    obtain ⟨_, -, a⟩ := C.lin (3 * M) _ _ _ _ (by positivity) (dvd_mul_right _ _) h
    obtain ⟨x', v, a1, a2⟩ := (a D.y₀ e.factorialBound.1.1).1
    obtain ⟨γ, g, -, b, -⟩ := e.oneLtLog.idealIdentity_2.1 _ _ _ (traceEqSum e.toLoc) a1 M 0 c
    refine ⟨γ, g, normIff_2.2 fun q => ?_⟩
    have := ((((normIff_2.1 (matrixInProof_124 mvPolynomialIsHomogeneous b) q).trans (normIff_2.1 (matrixInProof_338 mvPolynomialIsHomogeneous a2) q)).trans (normIff_2.1 (l _ (by positivity)
      ((c3Impl h3).mul_left c)) q)).mono (oneDivisibility q (dvd_mul_left M 3))).mul (iffSubZeroCastOne.1 k.2.2 q) (norm_nonneg _) one_pos.le
    rwa [mul_one, sub_mul, matrixIdentity_17, mul_assoc, mulEqOne_4 h3 k.1, mul_one] at this
  have m := mulMemExistsSingle (kMemExistsSingle h3 this) k
  rw [mul_assoc, mulEqOne_5 h3 k.1, mul_one] at m
  exact ⟨u', m, l⟩
omit h3 in
theorem isHomogeneousEqSum : PrimesLogCondition := fun D C _ _ => ⟨3, three_pos, fun p _ e _ h3 f => by
  induction f with
  | zero =>
    intro y y' u h
    obtain ⟨γ, g, -, k⟩ := (C.one y (C.wf _ _ _ _ h).1 y' u).1 h
    exact ⟨_, kMemExistsSingle h3 (matrixMembership_2 g), fun M m _ => matrixInProof_338 mvPolynomialIsHomogeneous (k M m)⟩
  | succ f ih =>
    intro y y' u h
    obtain ⟨y₁, v, m, -⟩ := existsThreePosDvdRfl_2 e (C.wf _ _ _ _ h).1
    obtain ⟨v', m', k⟩ := C.inv _ _ _ _ m
    have t := C.mul _ _ _ _ _ _ _ m' h
    rw [show e.v.σ.symm.trans (e.v.σ ^ (f + 1)) = e.v.σ ^ f from mul_inv_eq_of_eq_mul (pow_succ _ _)] at t
    obtain ⟨a, a1, a2⟩ := ih _ _ _ t
    obtain ⟨b, b1Impl, b2Impl⟩ := existsExistsSingleSubfield h3 e m
    refine ⟨a * b, mulMemExistsSingle a1 b1Impl, fun M m c => normIff_2.2 fun q => PosLinMonLinData.trans ?_ ((normIff_2.1 (a2 M m c) q).coeffMemW
      (normIff_2.1 (b2Impl M m c) q) (norm_nonneg _) (matrixInProof_126 _) (existsSingleNormNonneg b1Impl))⟩
    have := (normIff_2.1 (matrixInProof_338 mvPolynomialIsHomogeneous (L.expSym_8 (u M) (k M m))) q).symm
    rwa [mul_one, ← mul_assoc, mulIdentity_7, matrixIdentity_17] at this⟩

variable (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (arithmeticActionIdentity_3 : SubLieCondition)
include matrixMvPolynomial arithmeticActionIdentity_3
theorem aMemSubmonoid (h : a ∈ subgroupZMod D p) {j : ℕ} (l : 1 < j * (q.1.1 - 1)) (e : PosLinMonLinData q (‖(q.1.1 : ℚ_[q.1.1])‖ ^ j) (a - 1)) : a ∈ submonoidInProof_10 D q := by
  have n1 := Padic.norm_p_lt_one (p := q.1.1)
  refine isOpenMemTarget matrixMvPolynomial arithmeticActionIdentity_3 (L.detNeZero D.mem) (mapMatrixInProof_2 (ψ q) (mapMatrixSubringMonomial h3 h)) (pow_nonneg (valuePos_20 q q.1.2.pos).le j) (fun s t => ?_) fun i j => ?_
  · rw [← Nat.cast_succ, ← map_natCast (algebraMap ℚ_[q.1.1] (PadicAlgCl q.1.1)), norm_algebraMap', ← pow_mul]
    by_cases c : q.1.1 = s + 1
    · obtain rfl := Nat.sub_eq_of_eq_add c
      exact (pow_lt_self_of_lt_one₀ (valuePos_20 q q.1.2.pos) n1 l).trans_eq (congrArg (fun m : ℕ => ‖(m : ℚ_[q.1.1])‖) c)
    · exact (pow_lt_one₀ (norm_nonneg _) n1 (mul_ne_zero (left_ne_zero_of_mul l.ne_bot)
        (Nat.succ_ne_succ_iff.1 t.ne_one))).trans_eq (valuationIdentity_7 t ⟨q.1, c⟩).symm
  · rw [← map_one (ψ q).mapMatrix]
    exact ((congrArg norm (map_sub (algebraMap ℚ_[q.1.1] _) _ _).symm).trans (norm_algebraMap' _ _)).trans_le (e i j)
theorem kMemSubmonoid (h : k ∈ existsSingle D p 3) : k ∈ submonoidInProof_10 D ⟨⟨3, Nat.prime_three⟩, h3.ne⟩ :=
  aMemSubmonoid h3 matrixMvPolynomial arithmeticActionIdentity_3 h.1 (j := 1) one_lt_two (by rw [pow_one]; exact normIff_2.1 h.2.1 _)
theorem kMemSubmonoid_5 (h : k ∈ submoduleResidueField D p) : k ∈ submonoidInProof_10 D q := by
  obtain ⟨γ, g, e⟩ := h _ (pow_pos q.1.2.pos 2) (isRelPrimeBind mvPolynomialIsHomogeneous q 2)
  have := mul_mem (submoduleIff_12.2 (submoduleIff_12.1 (kMemSubmonoid h3 matrixMvPolynomial arithmeticActionIdentity_3 (kMemExistsSingle h3 (matrixMembership_2 g))))) (aMemSubmonoid h3 matrixMvPolynomial arithmeticActionIdentity_3 (q := q) (j := 2)
    (mulMemSubgroupZMod (matrixMemSubgroupZMod (addIff (subMembershipAddIff g))) (kMemSubgroupZMod h)) (by have := q.1.2.two_le; omega) (by
      rw [← matrixEqOne_8 (subMembershipAddIff g), ← mul_sub, ← norm_pow, ← Nat.cast_pow, invEqRightInvMemPtsEq, ← one_mul ‖_‖]
      exact (matrixInProof_127 _).mul (normIff_2.1 e q).symm one_pos.le (norm_nonneg _)))
  rwa [← mul_assoc, matrixEqOne_13 (subMembershipAddIff g), one_mul] at this
theorem kMemSubmonoid_6 (h : k ∈ existsSingle D p 3) : k ∈ submonoidInProof_10 D q := by
  have := kMemSubmonoid h3 matrixMvPolynomial arithmeticActionIdentity_3 h
  obtain ⟨_, α, k, -, rfl, h2⟩ := h.1
  exact mul_mem (submoduleIff_12.2 (submoduleIff_12.1 (aMemSubmonoid_3 (kMemSubmonoid_5 h3 matrixMvPolynomial arithmeticActionIdentity_3 h2) this))) (kMemSubmonoid_5 h3 matrixMvPolynomial arithmeticActionIdentity_3 h2)
theorem subgroupZModIff_4 (topEquivFin : IntegralBoundCenCondition) (notBallCountable : E.SubfieldExplicitInequalities D) {C : D.BaseBaseIsAlgebraicYData} (e : padicAlgCl D C p) (q : primesSubringMonomial p) : a ∈ e.subfieldOneMem ↔ a ∈ subgroupZMod D p ∧ a ∈ submonoidInProof_10 D q := by
  have hk : (isKillingDistinct e.s.L ℚ).det ≠ 0 := e.hH.2.1 ▸ e.hH.1.isKillingDistinct
  have g1 : ChevalleyGroups.G e.H ⊤ ⊤ ≤ U e.s.L ℂ := e.hH.2.1 ▸ subalgebraBound_2 arithmeticActionIdentity_3 e.hH.1
  constructor
  · rintro ⟨d, α, k, k1Impl, a1, rfl, h⟩
    refine ⟨mulMemSubgroupZMod (matrixMemSubgroupZMod a1) k1Impl.1, mul_mem (submoduleIff_12.2 ?_) (kMemSubmonoid_6 h3 matrixMvPolynomial arithmeticActionIdentity_3 k1Impl)⟩
    obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := e.oneLtLog.idealIdentity_2.2
    obtain ⟨c, m, x, E, on⟩ := e.matrixInProof_50.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
    obtain ⟨g, m', eg⟩ := h c m x _ E on
    obtain ⟨f1, f2, f3Impl, -⟩ := (c.fr x _ E on).2.1
    obtain ⟨S, s1, s2, s3Impl⟩ := bijectiveKer (L.detNeZero D.mem) hk f1 f2
    have s4Impl : ∀ x, S * ad e.s.L ℂ x = ad D.L ℂ (S *ᵥ x) * S := fun x => by rw [s3Impl, Matrix.mul_assoc, s1, Matrix.mul_one]
    obtain ⟨v, v1, v2⟩ := mulIdentity_489 (W := S) (fun x ⟨k, z⟩ => ⟨⟨k + 1, by
      rw [pow_succ, congrArg (_ * ·) (s3Impl x), ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← powIdentity_65 (s4Impl x), z, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.zero_mul]⟩, s4Impl x⟩) (g1 m')
    have c1 : S * E ∈ prodGt D.L ℂ := mvPolynomialIff_2.2 fun x => by rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc]
    have z : E * (1 - S * E) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, s1, Matrix.one_mul, Matrix.mul_one, sub_self]
    exact matrixMembership_14 notBallCountable (specCommRingCat_9 := 1 - S * E) (fun x => (f3Impl _).1 (by rw [mulVec_mulVec, z, zero_mulVec])) ⟨sub_mem (one_mem _) c1, by
      rw [sub_mul, one_mul, Matrix.mul_assoc, z, Matrix.mul_zero, sub_zero], v, v1, by
      rw [sub_sub_cancel, mulIdentity_274 c1 v1, Matrix.mul_assoc, eg, ← Matrix.mul_assoc, v2, Matrix.mul_assoc]⟩
  · rintro ⟨⟨d, α, k, a1, rfl, k1Impl⟩, h⟩
    exact ⟨d, α, k, kMemExistsSingle h3 k1Impl, a1, rfl, fun _ _ _ _ _ => mulIdentity_482 topEquivFin e (submoduleIff_12.1 (aMemSubmonoid_3 (kMemSubmonoid_5 h3 matrixMvPolynomial arithmeticActionIdentity_3 k1Impl) h))⟩
omit h3

theorem subringEqMul_4 (topEquivFin : IntegralBoundCenCondition) : SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ d α, DenEqvCondition D D d α → matrixInProof_10 p α ∈ existsSingle D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.subringInProof_3 x y E →
    ∃ g ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring ℂ), E * idealEqFinrank α = g * E := fun _ _ _ _ =>
  ⟨3, three_pos, fun _ _ e _ h3 _ _ _ m _ _ _ _ _ => mulIdentity_482 topEquivFin e (submoduleIff_12.1 (kMemSubmonoid h3 matrixMvPolynomial arithmeticActionIdentity_3 m))⟩

theorem withLpEqStar (topEquivFin : IntegralBoundCenCondition) (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) : SubsemiringDepCoprimeCondition := fun D _ g s => by
  obtain ⟨N, inlInr_2, h⟩ := comapDistinct arithmeticActionIdentity_3 topEquivFin g
  refine ⟨N * 3, by positivity, fun p _ e _ l => ?_⟩
  have h3 : 3 < p := by omega
  have k := fun q a => subgroupZModIff_4 (a := a) h3 matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin (derivationEqTop D _ s g.factorialBound).1 e q
  exact ⟨fun a m q => ((k q a).1 m).2, fun a m => ⟨mapMatrixSubringMonomial h3 m, (k (mvPolynomialEqMul p).some _).2 ⟨powMemSubgroupZMod m _, by
    rw [pow_mul]; exact pow_mem ((h p _).1 a (mapMatrixSubringMonomial h3 m)) 3⟩⟩⟩

theorem mulMembership (topEquivFin : IntegralBoundCenCondition) (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) (derivationCondition_2 : E.DerivationCondition) (factorialBoundRel : MemOfEqOfMemCondition) : AddSubgroupMatrixCondition := fun D C g s => by
  obtain ⟨c, c0, hc⟩ := arithmeticActionIdentity_3 _ D.L (L.detNeZero D.mem)
  obtain ⟨c', -, factorialBoundRel⟩ := factorialBoundRel D C g s
  have notBallCountable := (derivationEqTop D _ s g.factorialBound).1
  refine ⟨(c' + 3) * c, by positivity, fun p _ e eg l => ?_⟩
  replace l := (Nat.le_mul_of_pos_right _ c0).trans_lt l
  have h3 : 3 < p := by omega
  have gi := fun q a => subgroupZModIff_4 (a := a) h3 matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin notBallCountable e q
  obtain ⟨q⟩ := mvPolynomialEqMul p
  refine ⟨?_, fun a m => ((gi q a).1 m).1, fun a m => ⟨?_, ?_⟩, fun _ _ _ => existsExistsSingleSubfield h3 e, fun q h z => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨M, rfl⟩)
    · exact ⟨kMemSubgroupZMod powZeroTransLeMem, fun a m => ⟨(mapMatrixSubringMonomial h3 m).1, (mulEqSubgroupZMod h3 m).2, fun _ => mulMemSubgroupZMod m⟩⟩
    · simp only [gi q]
      exact ⟨⟨kMemSubgroupZMod powZeroTransLeMem, one_mem _⟩, fun a m => ⟨(mapMatrixSubringMonomial h3 m.1).1, ⟨(mulEqSubgroupZMod h3 m.1).2, aMemSubmonoid_3 m.2 (by
        rw [mulEqOne_5 h3 m.1]; exact one_mem _)⟩, fun _ m' => ⟨mulMemSubgroupZMod m.1 m'.1, mul_mem m.2 m'.2⟩⟩⟩
    · exact ⟨oneMemExistsSingle, fun a m => ⟨(mapMatrixSubringMonomial h3 m.1).1, existsSingleMembership h3 m, fun _ => mulMemExistsSingle m⟩⟩
  · have u := (mapMatrixSubringMonomial h3 m).1
    obtain ⟨d, α, k, a1, rfl, k1Impl⟩ := m
    refine ⟨d, a1.1, u, (detIff a1.1).2 fun q => ?_, (detIff a1.1).2 fun q => ?_⟩
    · simpa only [mul_one] using (matrixInProof_229 a1).mul (tMembership_2 k1Impl) (by positivity) one_pos.le
    · rw [Matrix.mul_inv_rev, matrixIdentity_45 a1]
      simpa only [one_mul] using (iffSubZeroCastOne.1 (kMemExistsSingle h3 k1Impl).2.2 q).mul (matrixInProof_229 (addIff a1)) one_pos.le (by positivity)
  · obtain ⟨d, α, a1, a2, a3⟩ := existsNumberFieldFinrank h3 (factorialBoundRel p e eg (by omega)) m
    exact ⟨d, _, a1, addIff a2, by rwa [inv_eq_left_inv (matrixEqOne_13 a2)]⟩
  · obtain ⟨u, u1, primrecGtUnpair⟩ := hc _ h ((q.1.1 : ℚ_[q.1.1]) ^ (c' + 3)) (pow_ne_zero _ (Nat.cast_ne_zero.2 q.1.2.ne_zero)) z
    obtain ⟨τ, t1, rfl, t2⟩ := existsSubgroupZModSubalgebra h3 derivationCondition_2 notBallCountable u1
    exact ⟨τ, (gi q τ).2 ⟨t1, mapMatrixMapOneMem (algebraMap _ _) u1⟩, t2, fun x i k => by
      rw [primrecGtUnpair x i k, ← _root_.zpow_natCast, ← _root_.zpow_mul, Nat.cast_mul, mul_assoc]⟩

end PureShimura.PadicFrobenius.B
