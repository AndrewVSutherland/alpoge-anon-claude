import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubgroupZModModelCondition
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SubalgebraDerivationCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PowerSeriesLaurentSeries
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.IsAdicCompleteQuotient
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius
open Matrix Finset Dt PureShimura.L Complex
open matrixInProof_3 (Frame EtaleCoordinates Over DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open PadicFrobenius (padicAlgCl MatrixLiftCondition PrimrecPrimrecRelCondition repEqZero submoduleInProof_38 distLeAdd AddSubgroupMonoEqZeroOfNegEqZeroOf DerivationSubmoduleDiagonalCondition MvPowerSeriesLiftCondition)

variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ}
section
variable {s : matrixInProof_3.DepTauCardDepData} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
def prodMemF (s : matrixInProof_3.DepTauCardDepData) (E : Matrix (Fin s.N) (Fin D.n) ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : FlipCondition s.N ℂ := ad s.L ℂ (E *ᵥ (I • comapIdentity y))
theorem matrixInProof_78 {u v : MatrixMvPolynomialCondition s.N ℂ} (h : ∀ a b, (s.w a : ℕ) + s.w b = 2 → u a = 0 ∨ v b = 0) : u ⬝ᵥ isKillingDistinct s.L ℂ *ᵥ v = 0 := by
  simp only [dotProduct, mulVec, mul_sum]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  by_cases c : (s.w a : ℕ) + s.w b = 2
  · rcases h a b c with z | z <;> simp [z]
  have : (s.L.c a * s.L.c b).trace = 0 := sum_eq_zero fun i _ => mul_apply.trans (sum_eq_zero fun j _ => by_contra fun z => by
    have := s.grImpl a j i (left_ne_zero_of_mul z)
    have := s.grImpl b i j (right_ne_zero_of_mul z)
    omega)
  simp [isKillingDistinct, this]
variable (F : Frame s y E)
include F
theorem surjectiveMulVec (v : MatrixMvPolynomialCondition s.N ℂ) : ∃ z, E *ᵥ z = v :=
  (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin) (F.1.trans (by simp))).ge trivial
theorem overEqLift {A B : FlipCondition s.N ℂ} (h : A * E = B * E) : A = B := ext_of_mulVec_single fun i => by
  obtain ⟨z, e⟩ := surjectiveMulVec F (Pi.single i 1)
  rw [← e, mulVec_mulVec, h, mulVec_mulVec]
theorem canonicalHeightsIdentity_2 (z : MatrixMvPolynomialCondition D.n ℂ) : prodMemF s E y *ᵥ E *ᵥ z = E *ᵥ ad D.L ℂ (I • comapIdentity y) *ᵥ z := by rw [mulVec_mulVec, prodMemF, ← F.2.1, mulVec_mulVec]
theorem row {a : Fin s.N} (h : s.w a = 0) (z : MatrixMvPolynomialCondition D.n ℂ) : (E *ᵥ D.pm y *ᵥ z) a = (E *ᵥ z) a :=
  (dotProduct_mulVec (E a) _ z).trans (congrArg (· ⬝ᵥ z) ((F.2.2.2.2 a).2 h))
variable (hy : y ∈ D.X)
include hy
theorem low {a : Fin s.N} (h : s.w a = 0) (v : MatrixMvPolynomialCondition s.N ℂ) : (prodMemF s E y *ᵥ v) a = v a := by
  obtain ⟨z, rfl⟩ := surjectiveMulVec F v
  have : D.pm y * ad D.L ℂ (I • comapIdentity y) = D.pm y := by
    rw [matrixMapSmulEq, pm, ofRealIdentity_2, smul_mul_assoc, sub_mul, smul_mul_smul_comm, I_mul_I, mul_smul_comm, ← pow_succ, comapIdentityIdentity (TorCondition.xMemPts hy),
      ← pow_two, smul_neg, sub_neg_eq_add, neg_one_smul, neg_add_eq_sub]
  rw [canonicalHeightsIdentity_2 F, ← row F h, mulVec_mulVec z, this, row F h]
theorem valueEqZero_597 {Z : MatrixMvPolynomialCondition s.N ℂ} (f : filterPadicAlgCl s.w (ad s.L ℂ Z)) {a : Fin s.N} (h : s.w a = 0) : Z a = 0 := by
  rw [← low F hy h Z, prodMemF, mulVecDotProductEq, Pi.neg_apply, neg_eq_zero]
  refine sum_eq_zero (s := univ) fun c _ => mul_eq_zero.2 ((eq_or_ne (s.w c) 0).symm.imp (fun x => f a c (h ▸ x.bot_lt)) fun x => ?_)
  rw [← row F x, pm, ofRealIdentity_2, pow_two]
  simp [mulVec_smul, smul_mulVec, sub_mulVec, ← mulVec_mulVec, valueEqZero_5]
theorem matrixMembership (k : (isKillingDistinct s.L ℚ).det ≠ 0) : SubalgebraEndIdemSupportIdentityData s.w (prodMemF s E y) := fun i j l => by
  have nd : ∀ u : MatrixMvPolynomialCondition s.N ℂ, (∀ v, u ⬝ᵥ isKillingDistinct s.L ℂ *ᵥ v = 0) → u = 0 := fun u h => eq_zero_of_vecMul_eq_zero (M := isKillingDistinct s.L ℂ)
    (fun z => k (Rat.cast_injective (α := ℂ) (((Rat.castHom ℂ).map_det _).trans ((congrArg det (Matrix.ext fun _ _ =>
      Rat.cast_intCast _)).trans (z.trans Rat.cast_zero.symm)))))
    (funext fun a => (dotProduct_single_one _ a).symm.trans ((dotProduct_mulVec _ _ _).symm.trans (h (Pi.single a 1))))
  have sk := vecMulTransposeDotProductMulVecEq (L := s.L) (E *ᵥ (I • comapIdentity y))
  change ∀ u v, (prodMemF s E y *ᵥ u) ⬝ᵥ _ = -(u ⬝ᵥ isKillingDistinct s.L ℂ *ᵥ prodMemF s E y *ᵥ v) at sk
  have mid : ∀ v a, s.w a ≠ 2 → (prodMemF s E y *ᵥ prodMemF s E y *ᵥ v - prodMemF s E y *ᵥ v) a = 0 := fun v a h => by
    obtain ⟨z, rfl⟩ := surjectiveMulVec F v
    have : ad D.L ℂ (I • comapIdentity y) * ad D.L ℂ (I • comapIdentity y) - ad D.L ℂ (I • comapIdentity y) = (2 : ℂ) • D.natDegreeNeEval_2 y := by
      rw [matrixMapSmulEq, natDegreeNeEval_2, ofRealIdentity_2, smul_mul_smul_comm, I_mul_I, smul_neg, smul_inv_smul₀ two_ne_zero, pow_two, neg_one_smul, neg_add_rev,
        sub_eq_add_neg]
    rw [canonicalHeightsIdentity_2 F, canonicalHeightsIdentity_2 F, ← mulVec_sub, mulVec_mulVec z, ← sub_mulVec, this, smul_mulVec, mulVec_smul, Pi.smul_apply]
    exact smul_eq_zero_of_right _ ((dotProduct_mulVec (E a) _ z).trans (by rw [(F.2.2.2.2 a).1 h, zero_dotProduct]))
  have e : ∀ a, (s.w a : ℕ) ≠ s.w j → (Pi.single j 1 : MatrixMvPolynomialCondition s.N ℂ) a = 0 := fun a x => Pi.single_eq_of_ne (fun z => x (by rw [z])) 1
  rw [show prodMemF s E y i j = (prodMemF s E y *ᵥ Pi.single j 1) i by simp]
  by_cases c : s.w i = 0
  · rw [low F hy c, c]; simp [Pi.single_apply]
  by_cases c' : s.w j = 2
  · rw [eq_neg_of_add_eq_zero_left (nd (prodMemF s E y *ᵥ Pi.single j 1 + Pi.single j 1) fun v => by
      rw [add_dotProduct, sk, neg_add_eq_sub, ← dotProduct_sub, ← mulVec_sub]
      exact matrixInProof_78 fun a b x => (eq_or_ne (s.w b) 0).symm.imp (fun z => e a (by omega)) fun z => sub_eq_zero.2 (low F hy z v).symm),
      Pi.neg_apply, Pi.single_apply]
    split_ifs with x
    · rw [x, c']; norm_num
    · exact neg_zero
  have u := mid (Pi.single j 1) i (by omega)
  rw [eq_neg_of_add_eq_zero_left (nd (prodMemF s E y *ᵥ prodMemF s E y *ᵥ Pi.single j 1 + prodMemF s E y *ᵥ Pi.single j 1) fun v => by
    rw [add_dotProduct, sk, sk, sk, neg_neg, ← sub_eq_add_neg, ← dotProduct_sub, ← mulVec_sub]
    exact matrixInProof_78 fun a b x => (eq_or_ne (s.w b) 2).imp (fun z => e a (by omega)) (mid v b)), Pi.sub_apply, Pi.neg_apply] at u
  rw [show (s.w i : ℕ) = 1 by omega, Nat.cast_one, sub_self, ite_self]
  linear_combination -u / 2
end

variable {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] (e : padicAlgCl D C p) {R : Type} [CommRing R]
abbrev pW : Ideal e.W := Ideal.span {(p : e.W)}
structure filterInProof_5 : Prop where
  valuationEqMinpoly : PadicFrobenius.CoprimeSubalgebraConditionCondition
  elimBound : PadicFrobenius.SubringCountableCondition
  c2 : F.C2Impl
  ok : ∀ M, ∀ a ∈ e.𝒜 M, (∃ φ, matrixInProof_3.Lift a φ) ∧ ∀ φ, matrixInProof_3.Lift a φ → ∀ x G, MatrixLiftCondition e a e.toRingHomSubtype x G → repEqZero p e.H (e.subMemSubmodule a φ) e.toRingHomSubtype x G
  fb : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, matrixInProof_3.Lift a φ → ∀ x, ∃ G, repEqZero p e.H (e.subMemSubmodule a φ) e.toRingHomSubtype x G
  wn : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, matrixInProof_3.Lift a φ → ∀ x G, repEqZero p e.H (e.subMemSubmodule a φ) e.toRingHomSubtype x G → submoduleInProof_38 p e.H e.μ ⊤ G
  ty : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, matrixInProof_3.Lift a φ → ∀ x x' Y, PrimrecPrimrecRelCondition e.H (e.subMemSubmodule a φ) (pW e) x x' Y →
    ChevalleyGroups.ForAllDataStdCondition (pW e) Y 1 ∧ (AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ Y → x' = x)
  nat : ∀ M M', ∀ a ∈ e.𝒜 M, ∀ b ∈ e.𝒜 M', ∀ φ φ' η Γ, matrixInProof_3.Lift a φ → matrixInProof_3.Lift b φ' → matrixInProof_3.Flat a b η Γ → ∀ x x' Y Y',
    PrimrecPrimrecRelCondition e.H (e.subMemSubmodule a φ) (pW e) x x' Y → PrimrecPrimrecRelCondition e.H (e.subMemSubmodule b φ') (pW e) (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
theorem elimDistinct (valuationEqMinpoly : PadicFrobenius.CoprimeSubalgebraConditionCondition) (elimBound : PadicFrobenius.SubringCountableCondition) (c2 : F.C2Impl) (ok : PadicFrobenius.MatrixLiftCondition_2) (ty : PadicFrobenius.PointsUniformCondition) (nat : PadicFrobenius.MatrixConditionMatrixCondition) (fb : PadicFrobenius.MvPolynomialSubringCondition_2) (idealIdentity : PadicFrobenius.ValuationConditionInlCondition) :
    PadicFrobenius.SubgroupTopCondition_2 fun e _ => filterInProof_5 e := fun D C g S => by
  obtain ⟨c₀, -, h0⟩ := ok D C g S
  obtain ⟨c₁, -, h1⟩ := ty _ _ _ g.hH.1
  obtain ⟨c₂, -, h2⟩ := nat _ _ _ g.hH.1
  obtain ⟨c₃, -, h3⟩ := fb _ _ _ g.hH.1
  obtain ⟨c₄, -, h4⟩ := idealIdentity _ _ _ g.hH.1
  refine ⟨c₀ + c₁ + c₂ + c₃ + c₄ + 4, by omega, fun p _ e x l => ?_⟩
  replace h0 := h0 p e x (by omega)
  subst x
  obtain ⟨-, pad, -, natDegreeEqQ, -⟩ := elimBound.2 p e.toLoc
  have mu : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by have := e.hH.2.2 i; omega)
  have hp := e.v.hp.1
  have pd : PadicFrobenius.RangeIsAlgClosedCondition p (pW e) p := ⟨pad.1, pad.1, pad.2, Ideal.mem_span_singleton_self _, Ideal.mem_span_singleton_self _,
    factorialMemIdeal hp (by omega) pad.2⟩
  refine ⟨valuationEqMinpoly, elimBound, c2, fun M a m => ⟨(h0 M a m).1, fun φ f x G ⟨ψ, k, u⟩ => ((h0 M a m).2 ψ k).2 φ f _ _ x G pad natDegreeEqQ u⟩,
    fun M a m φ f x => (h3 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ x pad natDegreeEqQ).1.exists,
    fun M a m φ f x G u => ((h3 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ x pad natDegreeEqQ).2 G u).1,
    fun M a m φ f x x' Y t => ?_, fun M M' a m b m' φ φ' η Γ f f' fl x x' Y Y' t t' =>
      h2 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ _ ⊤ η Γ ((h0 M' b m').2 φ' f').1 (fun i => ?_) _ _ x x' Y Y' pd t.1 t t'⟩
  · have T := fun x x' => h1 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ x x' pd
    have minpolyIdentity : distLeAdd (pW e) x x := fun r => sub_self (x r) ▸ zero_mem _
    obtain ⟨⟨Y₁, u, w⟩, z⟩ := T x x minpolyIdentity
    obtain rfl : Y₁ = 1 := (z _ u).1.1.1.mul_left_cancel ((w _ ((z _ u).2.2.2 x _ minpolyIdentity u)).trans (mul_one _).symm)
    have ex : PadicFrobenius.ex e.H ((p : e.W) • (0 : MatrixMvPolynomialCondition e.s.N e.W)) = 1 := by simp [PadicFrobenius.ex, valueEqZero]
    exact ⟨((T x x' t.1).2 Y t).2.1, fun fl => ((h4 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ x pd).1 0
      fun i z => (z rfl).elim).unique ⟨t.1, Y, t, ((congrArg (Y * ·) ex).trans (mul_one Y)).symm ▸ fl⟩
        ⟨minpolyIdentity, 1, u, ((one_mul _).trans ex).symm ▸ fun i j l => one_apply_ne fun z => l.ne (by rw [z])⟩⟩
  · have := fl i
    rw [← e.hH.2.1] at this
    simpa only [MvPowerSeriesLiftCondition, padicAlgCl.subMemSubmodule, RingHom.id_apply, a.dt, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true] using this

theorem dualIff {G : FlipCondition e.s.N R} : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ G ↔ filterPadicAlgCl e.s.w G := forall₂_congr fun i j => imp_congr_left (by
  have := e.hH.2.2 i; have := e.hH.2.2 j; omega)
theorem isUnitIff_6 {z : e.w.V} : IsUnit z ↔ 1 ≤ e.v.ν z := ⟨fun h => by
  obtain ⟨b, x⟩ := h.exists_right_inv
  have := congrArg (fun t : e.w.V => e.v.ν t) x
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, map_one] at this
  exact this.ge.trans (mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.valuationLePow_2 _).1 b.2)), fun h => .of_mul_eq_one
    ⟨z.1⁻¹, (e.valuationLePow_2 _).2 (map_inv₀ e.v.ν z.1 ▸ inv_le_one_of_one_le₀ h)⟩ (Subtype.ext (mul_inv_cancel₀ (e.v.ν.pos_iff.1 (one_pos.trans_le h))))⟩
theorem comapIffValuation_14 {z : ℂ} : e.w.V.valuation z < 1 ↔ e.v.ν z < 1 := by
  rcases eq_or_ne z 0 with rfl | x
  · simp
  rw [← not_le, ← not_le, ← inv_le_one₀ (e.v.ν.pos x), ← inv_le_one₀ ((Valuation.pos_iff _).2 x), ← map_inv₀, ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, e.valuationLePow_2]
theorem xIdentity_74 (valuationEqMinpoly : PadicFrobenius.CoprimeSubalgebraConditionCondition) (elimBound : PadicFrobenius.SubringCountableCondition) {M : ℕ} (a : EtaleCoordinates e.w C e.s M) (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R)
    (hJImpl : IsUnit (x (of fun i j => a.d i (f j)).det)) (hf : ∀ j, x (f j) ∈ e.ι.range) : ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x := by
  obtain ⟨⟨-, h, valuationBound⟩, pad, -, -, -, -, submoduleInProof_2, -⟩ := elimBound.2 p e.toLoc
  have inj : Function.Injective e.ι := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1) h))
  have mm : ∀ z : e.w.V, z ∈ IsLocalRing.maximalIdeal _ ↔ e.v.ν z < 1 := fun z => (isUnitIff_6 e).not.trans not_le
  have un : ∀ a, IsUnit (e.ι a) → IsUnit a := fun a h => by
    replace h : 1 ≤ e.v.ν a.1 := (isUnitIff_6 e).1 h
    exact .of_mul_eq_one ⟨a.1⁻¹, (e.valuationLePow_2 _).2 ((map_inv₀ e.v.ν a.1.1).trans_le (inv_le_one_of_one_le₀ h))⟩
      (Subtype.ext (mul_inv_cancel₀ fun z => by rw [z] at h; norm_num at h))
  obtain ⟨f₀, etaleLam, -⟩ := a.etaleLam
  obtain ⟨s, finiteTypeEqSpec⟩ := rMemT etaleLam
  obtain ⟨_, ⟨S, rfl⟩, l, H⟩ := isLocalRingBound (valuationEqMinpoly p _ _ a.t ⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩ a.etaleLam) a.dt e.ι pad.2 (fun z => by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact (submoduleInProof_2 z).imp fun b k => (Ideal.Quotient.eq.2 ((mm _).2 k)).symm)
    ((Ideal.ext fun b => Ideal.Quotient.eq_zero_iff_mem.trans (not_congr ⟨un b, fun u => u.map e.ι⟩)).trans
      (valuationBound.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ)))) un finiteTypeEqSpec hJImpl hf
  obtain ⟨ρ, realInProof_37, ackBound_4, hρ⟩ : ∃ ρ : ℝ, ρ < 1 ∧ 0 ≤ ρ ∧ ∀ z ∈ S, e.v.ν z.1 ≤ ρ := by
    obtain ⟨z, m, k⟩ := (S.image (fun z => e.v.ν z.1) ∪ {0}).exists_max_image id (by simp)
    refine ⟨z, ?_, k 0 (by simp), fun y h => k _ (mem_union_left _ (mem_image_of_mem _ h))⟩
    rcases mem_union.1 m with m | m
    · obtain ⟨y, h, rfl⟩ := mem_image.1 m
      exact (mm y).1 (l (Ideal.subset_span h))
    · exact mem_singleton.1 m ▸ one_pos
  have ad : ∀ (r : ℝ) (y z : e.w.V), e.v.ν y.1 ≤ r → e.v.ν z.1 ≤ r → e.v.ν (y + z).1 ≤ r := fun r y z a b =>
    (e.v.sumLeMul _ _).trans (max_le a b)
  have P : ∀ n, ∀ z ∈ Ideal.span (S : Set e.w.V) ^ n, e.v.ν z.1 ≤ ρ ^ n := fun n => by
    induction n with
    | zero => exact fun z _ => (e.valuationLePow_2 _).1 z.2
    | succ n ih =>
      refine fun z m => Submodule.mul_induction_on (C := fun z => e.v.ν z.1 ≤ ρ ^ (n + 1)) (pow_succ (Ideal.span (S : Set e.w.V)) n ▸ m)
        (fun y a z b => ?_) (ad _)
      refine (map_mul e.v.ν y.1 z.1).trans_le (pow_succ ρ n ▸ mul_le_mul (ih y a) ?_ (e.v.ν.nonneg _) (pow_nonneg ackBound_4 n))
      exact Submodule.span_induction (p := fun z _ => e.v.ν z.1 ≤ ρ) hρ (e.v.ν.map_zero.trans_le ackBound_4) (fun y z _ _ => ad _ y z)
        (fun c z _ k => ((map_mul e.v.ν c.1 z.1).trans_le (mul_le_of_le_one_left (e.v.ν.nonneg _) ((e.valuationLePow_2 _).1 c.2))).trans k) b
  have K : ∀ r, (x r).1 ∈ e.K := fun r => (e.hK.2 _).2 fun ε k => by
    obtain ⟨n, u⟩ := exists_pow_lt_of_lt_one k realInProof_37
    obtain ⟨b, w⟩ := H n r
    obtain ⟨c, m, z⟩ := (e.hK.2 _).1 b.1.2 ε k
    exact ⟨c, m, sub_add_sub_cancel (x r).1 b.1.1 c ▸ Top.TopAdjoinIUnionTheory.addStrictBound e.v.sumLeMul ((P n _ w).trans_lt u) z⟩
  exact ⟨((e.w.V.subtype.comp x).codRestrict e.K K).codRestrict e.W fun r => (x r).2, rfl⟩
theorem sumIdentity_59 (valuationEqMinpoly : PadicFrobenius.CoprimeSubalgebraConditionCondition) (elimBound : PadicFrobenius.SubringCountableCondition) : IsUnitMatrixCondition := fun _ _ _ _ => ⟨1, one_pos, fun _ _ e _ _ _ a _ => xIdentity_74 e valuationEqMinpoly elimBound a⟩

end PureShimura.SpecialPointFrobenius
