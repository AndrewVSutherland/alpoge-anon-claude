import P.SpecialClosureComplexity.AuxiliaryModularForms.ScalarColumnImage

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.SpecialClosureComplexity PureShimura.E PureShimura.E.TraceCompCommExtIffMulVecTheory PureShimura.Top.U Module NumberField
open PureShimura.AdelicGaloisAction (PrimrecConstCondition injectiveMatrix castInProof)
open W (PrimeMatrixCondition aevalIff_2 IsStarProjectionCondition)
variable {F : Type} [Field F] [NumberField F] {D₀ D : Dt}
structure PrImpl (ι : submoduleInProof_31 D₀ D) (ω : F →+* FlipCondition D.n ℚ) (e : FlipCondition D₀.n F) (P : PrimrecConstCondition D₀.n D.n F) : Prop where
  smImpl : IsStarProjectionCondition D
  toAffinePoint : ∃ X, PrimeMatrixCondition D₀ D ι 1 X
  cenImpl : Set.range ω = W.TrdegOverCondition_2 D
  weierstrassPIdentity : ∀ a, zeroLocusGt a ∈ Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : MatrixMvPolynomialCondition D₀.n ℤ), v = ω b *ᵥ ι *ᵥ zeroLocusGt x}
  lt : LtImpl D₀.L e P
  varLocalHeight : SubalgebraMatrixCondition_2 D.L D₀.L P
  om : ∀ f, P * mvPolynomialInProof_5 F (ω f) = f • P
  io : P * mvPolynomialInProof_5 F ι = e
theorem presImpl [IsTotallyReal F] (s : IsStarProjectionCondition D₀) {ε : FlipCondition D₀.n F} (c : ε ∈ prodGt D₀.L F) (id : ε * ε = ε) (ε0 : ε ≠ 0)
    (e2 : ∀ X ∈ prodGt D₀.L F, ∃ t : F, X * ε = t • ε) : ∃ D ι ω P, PrImpl (D := D) ι ω ε P := by
  obtain ⟨m, P, hm, h⟩ := weierstrassPIdentity c id
  obtain ⟨L', l⟩ := h.lieSub
  obtain ⟨ω, hω⟩ := h.subringIdentity
  obtain ⟨ι, hι⟩ := h.mvPolynomialEqElimSubmodule (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ pts D₀.L) => h.mvPolynomialEqAeval l hι p
  have gen : ∀ f x, P *ᵥ subIffIdeal F (ω f *ᵥ TraceCompCommExtIffMulVecTheory.isAlgebraicIff ι *ᵥ x) = ε *ᵥ (f • subIffIdeal F x) := fun f x => by
    rw [← mvPolynomialIdentity_22, ← mvPolynomialIdentity_22, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have supportEqUpdate : ∀ x w, P *ᵥ subIffIdeal F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ TraceCompCommExtIffMulVecTheory.isAlgebraicIff ι *ᵥ Pi.single i 1 := fun x w q => h.xEqY_12 (by
    rw [show subIffIdeal F (∑ i, ω (w i) *ᵥ TraceCompCommExtIffMulVecTheory.isAlgebraicIff ι *ᵥ Pi.single i 1) = ∑ i, subIffIdeal F (ω (w i) *ᵥ TraceCompCommExtIffMulVecTheory.isAlgebraicIff ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [subIffIdeal, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, singleIdentity_27])
  have dq := fun x => supportEqUpdate x (P *ᵥ subIffIdeal F x) (by rw [mulVec_mulVec, h.aevalEqU])
  have addLtR : ∀ x, P * mvPolynomialInProof_5 F (ad L' ℚ (TraceCompCommExtIffMulVecTheory.isAlgebraicIff ι *ᵥ x)) = mvPolynomialInProof_5 F (ad D₀.L ℚ x) * P := fun x => by
    rw [← mvPolynomialIdentity_24, l, ← mvPolynomialIdentity_22, mulVec_mulVec, hι, h.mulIdentity_295, mvPolynomialIdentity_24]
  have varLocalHeight : ∀ x, TraceCompCommExtIffMulVecTheory.isAlgebraicIff ι * ad D₀.L ℚ x = ad L' ℚ (TraceCompCommExtIffMulVecTheory.isAlgebraicIff ι *ᵥ x) * TraceCompCommExtIffMulVecTheory.isAlgebraicIff ι := fun x => h.injectiveMatrixZMod (by
    rw [mvPolynomialIdentity_15, mvPolynomialIdentity_15, ← Matrix.mul_assoc, ← Matrix.mul_assoc, addLtR, Matrix.mul_assoc _ P, hι, ← mvPolynomialIdentity_24, mvPolynomialIff_2.1 c])
  have ker := (s.2 (LinearMap.ker (TraceCompCommExtIffMulVecTheory.isAlgebraicIff ι).mulVecLin) fun x y (e : TraceCompCommExtIffMulVecTheory.isAlgebraicIff ι *ᵥ y = 0) => show TraceCompCommExtIffMulVecTheory.isAlgebraicIff ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, varLocalHeight, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show TraceCompCommExtIffMulVecTheory.isAlgebraicIff ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        mvPolynomialEqZero_4, Matrix.mul_zero])
  have optionEquivLeftEqPolynomial : ∀ f, ω f ∈ prodGt L' ℚ := fun f => mvPolynomialIff_2.2 fun z => h.injectiveMatrixZMod (by
    rw [mvPolynomialIdentity_15, mvPolynomialIdentity_15, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, ← mvPolynomialIdentity_24, Matrix.smul_mul, l, Matrix.mul_assoc, hω, Matrix.mul_smul])
  have cenImpl : ∀ ψ ∈ prodGt L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * mvPolynomialInProof_5 F (ψ * TraceCompCommExtIffMulVecTheory.isAlgebraicIff ι) ∈ prodGt D₀.L F := xMemProdGt fun x => by
      rw [Matrix.mul_assoc, ← mvPolynomialIdentity_15, Matrix.mul_assoc, varLocalHeight, ← Matrix.mul_assoc ψ, mvPolynomialIff_2.1 a, Matrix.mul_assoc, mvPolynomialIdentity_15,
        ← Matrix.mul_assoc, addLtR, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ b
    rw [mulIdentity_40 D₀.mem b c, ← Matrix.mul_assoc, h.aevalEqU, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← mvPolynomialIdentity_15] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, mulIdentity_40 (pt _ D₀.mem) (optionEquivLeftEqPolynomial t) (optionEquivLeftEqPolynomial _), mulIdentity_40 (pt _ D₀.mem) a (optionEquivLeftEqPolynomial _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.injectiveMatrixZMod q, ← mulVec_mulVec]
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, TraceCompCommExtIffMulVecTheory.isAlgebraicIff ι, ω, P, memConnectedComponentInMem_2 (fun z => s.1 ?_) fun a u z => ?_, ⟨(isKillingDistinct L' ℤ).det.natAbs,
    ⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, varLocalHeight, fun y a => hyConnectedComponentInMem pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, Set.ext fun ψ => ⟨?_, fun a => cenImpl ψ (mvPolynomialIff_2.2 a)⟩, fun x => ?_, h, l, hω, hι⟩
  · have : D₀.y₀ ∈ submoduleInProof_2 ((⊥ : CoeffConstantZeroCondition m).comap (TraceCompCommExtIffMulVecTheory.isAlgebraicIff ι).mulVecLin) := submoduleIffMatrix.2 ((show matrixInProof_4 (TraceCompCommExtIffMulVecTheory.isAlgebraicIff ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (submoduleIff (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := cenImpl a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, mvPolynomialIff_2.1 (optionEquivLeftEqPolynomial _), rfl⟩
  · rintro ⟨f, rfl⟩
    exact mvPolynomialIff_2.1 (optionEquivLeftEqPolynomial f)
  · obtain ⟨P₀, q⟩ := h.int
    rw [supportEqUpdate (zeroLocusGt x) (elimSubmodule F ∘ (P₀ *ᵥ fun i => x i)) (by
      rw [mapMatrixIdentity, mulVec_mulVec, ← q]
      exact congrArg _ (funext fun i => (Rat.cast_intCast _).trans (map_intCast (elimSubmodule F) _).symm))]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, Pi.single i 1, by rw [singleIdentity_25]; rfl⟩
variable {l : ℕ} [Fact l.Prime] {ι : submoduleInProof_31 D₀ D} {ω : F →+* FlipCondition D.n ℚ} {e : FlipCondition D₀.n F} {P : PrimrecConstCondition D₀.n D.n F} (i : F →+* intermediateFieldInProof_12 l)
variable (P) in
def mulIdentity_5 : MatrixMvPolynomialCondition D.n ℚ_[l] →ₗ[ℚ_[l]] MatrixMvPolynomialCondition D₀.n (intermediateFieldInProof_12 l) :=
  (P.map i).mulVecLin.restrictScalars ℚ_[l] ∘ₗ (Algebra.linearMap ℚ_[l] (intermediateFieldInProof_12 l)).compLeft _
omit [NumberField F] in
theorem mulIdentityEqAckBound (b : MatrixMvPolynomialCondition D.n ℚ_[l]) : mulIdentity_5 P i b = P.map i *ᵥ (ackBound_6 l ∘ b) := rfl
variable (P) in
structure IdempotentMatchingKernel (ε : FlipCondition D.n ℚ_[l]) : Prop where
  c : ε ∈ prodGt D.L ℚ_[l]
  id : ε * ε = ε
  ker : ∀ b, mulIdentity_5 P i b = 0 ↔ ε *ᵥ b = 0
variable {i} {ε : FlipCondition D.n ℚ_[l]} {a b : MatrixMvPolynomialCondition D.n ℚ_[l]} {V : adjoinFiniteDimensional D.n ℚ_[l]}
omit [NumberField F] in
theorem IdempotentMatchingKernel.aevalEqU (t : IdempotentMatchingKernel P i ε) (b : MatrixMvPolynomialCondition D.n ℚ_[l]) : mulIdentity_5 P i (ε *ᵥ b) = mulIdentity_5 P i b :=
  sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((t.ker _).2 (by rw [mulVec_sub, mulVec_mulVec, t.id, sub_self])))
omit [NumberField F] in
theorem IdempotentMatchingKernel.inj (t : IdempotentMatchingKernel P i ε) (u : ε *ᵥ a = a) (v : ε *ᵥ b = b) (h : mulIdentity_5 P i a = mulIdentity_5 P i b) : a = b := by
  have := (t.ker (a - b)).1 (by rw [map_sub, h, sub_self])
  rwa [mulVec_sub, u, v, sub_eq_zero] at this
namespace PrImpl
variable (h : PrImpl ι ω e P)
include h
omit [Fact l.Prime] in
theorem optionEquivLeftEqPolynomial (f : F) : ω f ∈ prodGt D.L ℚ := mvPolynomialIff_2.2 (h.cenImpl.le ⟨f, rfl⟩)
omit [Fact l.Prime] in
theorem int (b : 𝓞 F) : ∃ A, ω b = SubgroupZModCondition.isAlgebraicIff A := by
  obtain ⟨P₀, q⟩ := h.lt.int
  obtain ⟨B, r⟩ := h.lt.mvPolynomialEqElimSubmodule (b • P₀)
  refine ⟨B, h.lt.injectiveMatrixZMod ((h.om b).trans (Eq.trans ?_ r.symm))⟩
  rw [q, ← Matrix.mul_smul]
  exact congrArg _ (Matrix.ext fun _ _ => (map_mul (elimSubmodule F) _ _).symm)
omit [Fact l.Prime] in
theorem aevalEqSpan (a : MatrixMvPolynomialCondition D.n ℤ) : zeroLocusGt a ∈ Submodule.span ℤ {v | ∃ z x, E.TrdegOverCondition_2 D ⊤ z ∧ v = SubgroupZModCondition.isAlgebraicIff z *ᵥ ι *ᵥ zeroLocusGt x} := by
  refine Submodule.span_mono ?_ (h.weierstrassPIdentity a)
  rintro _ ⟨b, x, rfl⟩
  obtain ⟨A, r⟩ := h.int b
  refine ⟨A, x, fun a _ => ⟨trivial, fun b' _ => injectiveMatrix ?_⟩, by rw [r]⟩
  simp only [castInProof]
  rw [show AdelicGaloisAction.isAlgebraicIff (ad D.L ℤ a) = _ from algebraMapIdentity_2 (Int.castRingHom ℚ) a]
  exact polynomialIdentity_9 (r ▸ h.optionEquivLeftEqPolynomial b : SubgroupZModCondition.isAlgebraicIff A ∈ _) _ _
theorem colIdentity (a b) : mulIdentity_5 P i (ad D.L ℚ_[l] a *ᵥ b) = ad D₀.L _ (mulIdentity_5 P i a) *ᵥ mulIdentity_5 P i b := by
  rw [mulIdentityEqAckBound, mapMatrixIdentity, algebraMapIdentity_2, (matrixSingle_3 i h.varLocalHeight).colIdentity, mulIdentityEqAckBound, mulIdentityEqAckBound]
theorem pm {r : ℕ} (A : PrimrecConstCondition D.n r ℚ) (b) : mulIdentity_5 P i (mvPolynomialInProof_5 ℚ_[l] A *ᵥ b) = (P * mvPolynomialInProof_5 F A).map i *ᵥ (ackBound_6 l ∘ b) := by
  rw [mulIdentityEqAckBound, mapMatrixIdentity, mvPolynomialIdentity_44, mulVec_mulVec, Matrix.map_mul, mvPolynomialIdentity_44]
theorem evalIdentity_4 (f : F) (b) : mulIdentity_5 P i (mvPolynomialInProof_5 ℚ_[l] (ω f) *ᵥ b) = i f • mulIdentity_5 P i b := by
  rw [h.pm, h.om, mulIdentityEqAckBound, ← smul_mulVec]
  exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_mul i _ _)
theorem productSubmodules (b) : mulIdentity_5 P i (mvPolynomialInProof_5 ℚ_[l] ι *ᵥ b) = e.map i *ᵥ (ackBound_6 l ∘ b) := by rw [h.pm, h.io]
theorem valuationLtOne_3 (b) : e.map i *ᵥ mulIdentity_5 P i b = mulIdentity_5 P i b := by rw [mulIdentityEqAckBound, mulVec_mulVec, ← Matrix.map_mul, h.lt.aevalEqU]
theorem polynomialEqMvPolynomial : e.map i ∈ prodGt D₀.L (intermediateFieldInProof_12 l) ∧ e.map i * e.map i = e.map i := ⟨coeffIdentity_19 i h.lt.cf, by rw [← Matrix.map_mul, h.lt.id]⟩
theorem top {N : adjoinFiniteDimensional D₀.n (intermediateFieldInProof_12 l)} (u : ∀ b, mulIdentity_5 P i b ∈ N) (x) : e.map i *ᵥ x ∈ N :=
  yMemV (V := N.comap (e.map i).mulVecLin) (fun v => by
    rw [Submodule.mem_comap, mulVecLin_apply, ← mapRatCastCoeffIdentityEq (ackBound_6 l), ← h.productSubmodules]; exact u _) x
variable (i) in
theorem existsRelativeInequalityAt_3 : ∃ ε, IdempotentMatchingKernel P i ε := by
  obtain ⟨ε, c, d, r⟩ := continuousLinearMapProj D.mem (N := LinearMap.ker (mulIdentity_5 P i)) (submoduleInfEqRight.2 fun x b u => by
    rw [LinearMap.mem_ker, h.colIdentity, LinearMap.mem_ker.1 u, mulVec_zero])
  refine ⟨1 - ε, sub_mem (one_mem _) c, IsIdempotentElem.one_sub d, fun b => ?_⟩
  rw [← LinearMap.mem_ker, ← r, linearMapIff_2 d, sub_mulVec, one_mulVec, sub_eq_zero, eq_comm]
theorem adjoinLeSubmodule (s : ∀ f, ∀ v ∈ V, mvPolynomialInProof_5 ℚ_[l] (ω f) *ᵥ v ∈ V) {c} (m : c ∈ Algebra.adjoin ℚ_[l] (Set.range i)) :
    ∀ w ∈ V.map (mulIdentity_5 P i), c • w ∈ V.map (mulIdentity_5 P i) := by
  induction m using Algebra.adjoin_induction with
  | mem c m => exact fun _ ⟨v, u, q⟩ => m.elim fun f r => ⟨_, s f v u, by rw [h.evalIdentity_4, r, q]⟩
  | algebraMap c => exact fun w u => by rw [algebraMap_smul]; exact Submodule.smul_mem _ c u
  | add a b _ _ p q => exact fun w u => by rw [add_smul]; exact add_mem (p w u) (q w u)
  | mul a b _ _ p q => exact fun w u => by rw [mul_smul]; exact p _ (q w u)
theorem centerInvariant (t : IdempotentMatchingKernel P i ε) (s : ∀ f, ∀ v ∈ V, mvPolynomialInProof_5 ℚ_[l] (ω f) *ᵥ v ∈ V) (m : mulIdentity_5 P i b ∈ Submodule.span (intermediateFieldInProof_12 l) (mulIdentity_5 P i '' (V : Set _))) :
    ε *ᵥ b ∈ V := by
  let A := Algebra.adjoin ℚ_[l] (Set.range i)
  let E := A.toIntermediateField fun x u => A.inv_mem_of_algebraic (x := ⟨x, u⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨φ, q⟩ := (Algebra.linearMap E (intermediateFieldInProof_12 l)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap E (intermediateFieldInProof_12 l)).injective)
  have en : ∀ b (t : intermediateFieldInProof_12 l), (fun k => (φ ((t • mulIdentity_5 P i b) k)).1) = (φ t).1 • mulIdentity_5 P i b := fun b t => funext fun k => by
    have : mulIdentity_5 P i b k ∈ A := show ∑ j, i (P k j) * ackBound_6 l (b j) ∈ A from sum_mem fun j _ =>
      A.mul_mem (Algebra.subset_adjoin (Set.mem_range_self _)) (A.algebraMap_mem _)
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (φ t).1]
    exact congrArg Subtype.val (algebraMapEqMul_6 φ ⟨_, this⟩ t)
  have k : ∀ w ∈ Submodule.span (intermediateFieldInProof_12 l) (mulIdentity_5 P i '' (V : Set _)), ∀ t : intermediateFieldInProof_12 l, (fun k => (φ ((t • w) k)).1) ∈ V.map (mulIdentity_5 P i) := fun w u => by
    induction u using Submodule.span_induction with
    | mem w u => exact fun t => by obtain ⟨v, u, rfl⟩ := u; rw [en]; exact h.adjoinLeSubmodule s (φ t).2 _ ⟨v, u, rfl⟩
    | zero => exact fun t => by simp only [smul_zero, Pi.zero_apply, map_zero]; exact zero_mem _
    | add x y _ _ p q => exact fun t => by simp only [smul_add, Pi.add_apply, map_add]; exact add_mem (p t) (q t)
    | smul c x _ p => exact fun t => by rw [smul_smul]; exact p _
  obtain ⟨v, u, r⟩ := k _ m 1
  rw [en, show φ 1 = 1 from LinearMap.congr_fun q 1, OneMemClass.coe_one, one_smul, ← sub_eq_zero, ← map_sub, t.ker, mulVec_sub,
    sub_eq_zero] at r
  exact r ▸ vMembership_11 (fun X c => (h.cenImpl.ge (mvPolynomialIff_2.1 c)).elim fun f q => q ▸ s f) t.c v u
theorem lift (t : IdempotentMatchingKernel P i ε) {w} (u : ∀ k, w k ∈ Submodule.span ℚ_[l] (Set.range i)) (v : e.map i *ᵥ w = w) :
    ∃ b, ε *ᵥ b = b ∧ mulIdentity_5 P i b = w := by
  obtain ⟨b, -, q⟩ : w ∈ (⊤ : adjoinFiniteDimensional D.n ℚ_[l]).map (mulIdentity_5 P i) := by
    rw [← v, pi_eq_sum_univ' w, mulVec_sum]
    refine sum_mem fun k _ => ?_
    rw [mulVec_smul, ← singleIdentity_27, ← mapRatCastCoeffIdentityEq (ackBound_6 l), ← h.productSubmodules]
    exact h.adjoinLeSubmodule (V := ⊤) (fun _ _ _ => trivial) (Algebra.span_le_adjoin _ _ (u k)) _ ⟨_, trivial, rfl⟩
  exact ⟨ε *ᵥ b, by rw [mulVec_mulVec, t.id], (t.aevalEqU b).trans q⟩
theorem finrankEqProd (u : a ∈ inlEqMvPolynomial D.L V) : mulIdentity_5 P i a ∈ inlEqMvPolynomial D₀.L (Submodule.span (intermediateFieldInProof_12 l) (mulIdentity_5 P i '' (V : Set _))) :=
  subDepIff.2 ((Submodule.span_le (p := (Submodule.span (intermediateFieldInProof_12 l) (mulIdentity_5 P i '' (V : Set _))).comap (ad D₀.L _ (mulIdentity_5 P i a)).mulVecLin)).2
    fun _ ⟨v, w, q⟩ => Submodule.subset_span ⟨_, subDepIff.1 u v w, q ▸ h.colIdentity a v⟩)
theorem natDegreeNeEval_2 (idealBound : NumberFieldPrimeCondition_18) (t : IdempotentMatchingKernel P i ε) (d : IsComplToBilinCondition D₀.L (LinearMap.range (e.map i).mulVecLin)) : valuationSubringInProof D ε := by
  refine ⟨⟨t.id, mvPolynomialIff_2.1 t.c, ⟨fun z => d.1.1 (eq_bot_iff.2 fun _ ⟨x, q⟩ => q ▸ h.top (N := ⊥) (fun b => (t.ker b).2 (z.le ⟨b, rfl⟩)) x),
    submoduleInfEqRight.2 fun x _ ⟨b, q⟩ => ⟨_, (polynomialIdentity_9 t.c x b).trans (congrArg _ q)⟩⟩, fun V ⟨z, n⟩ le _ ⟨b, q⟩ => ?_⟩,
    idealBound F _ ω l ε h.int (xMemS_2 (fun X c => Submodule.subset_span ⟨X, h.cenImpl.ge (mvPolynomialIff_2.1 c), rfl⟩) t.c) t.id⟩
  obtain ⟨η, c, -, r⟩ := continuousLinearMapProj D.mem n
  obtain ⟨v, u, v0⟩ := (Submodule.ne_bot_iff V).1 z
  refine q ▸ h.centerInvariant t (fun f w m => ?_) ((vEqLinearMap (V := Submodule.span (intermediateFieldInProof_12 l) (mulIdentity_5 P i '' (V : Set _))) h.polynomialEqMvPolynomial.1 h.polynomialEqMvPolynomial.2 d
    ((Submodule.ne_bot_iff _).2 ⟨_, Submodule.subset_span ⟨v, u, rfl⟩,
    fun z => v0 (((linearMapIff_2 t.id).1 (le u)).symm.trans ((t.ker v).1 z))⟩) (Submodule.span_le.2 fun _ ⟨x, _, q⟩ => ⟨_, q ▸ h.valuationLtOne_3 x⟩)
    (h.top fun b => h.finrankEqProd (n.ge trivial))).ge ⟨_, h.valuationLtOne_3 b⟩)
  obtain ⟨x, rfl⟩ := r.ge m
  exact r.le ⟨mvPolynomialInProof_5 _ (ω f) *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, mulIdentity_40 D.mem c (mvPolynomialMemProdGt (h.optionEquivLeftEqPolynomial f))]⟩
open Polynomial in
theorem supportIdentity (t : IdempotentMatchingKernel P i ε) {i' : F →+* intermediateFieldInProof_12 l} (d : ∃ a, ‖i a‖ ≠ ‖i' a‖) (b) : mulIdentity_5 P i' (ε *ᵥ b) = 0 := by
  obtain ⟨a, d⟩ := d
  have q : ∀ (j : F →+* intermediateFieldInProof_12 l) (Q : ℚ_[l][X]) b, mulIdentity_5 P j (aeval (mvPolynomialInProof_5 ℚ_[l] (ω a)) Q *ᵥ b) = aeval (j a) Q • mulIdentity_5 P j b := fun j Q => by
    induction Q using Polynomial.induction_on with
    | C c =>
      exact fun b => by
        rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, map_smul, algebraMap_smul]
    | add p q u v => exact fun b => by rw [map_add, map_add, add_mulVec, map_add, u, v, add_smul]
    | monomial k c u =>
      exact fun b => by
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ X, aeval_X, aeval_X, ← mulVec_mulVec, u, h.evalIdentity_4, mul_smul]
  have z := (t.ker _).1 ((q i (minpoly _ (i a)) b).trans (by rw [minpoly.aeval, zero_smul]))
  rw [mulVec_mulVec, mulIdentity_40 D.mem t.c (Algebra.adjoin_le (Set.singleton_subset_iff.2 (mvPolynomialMemProdGt (h.optionEquivLeftEqPolynomial a)))
    (aeval_mem_adjoin_singleton _ _)), ← mulVec_mulVec] at z
  refine (smul_eq_zero.1 ((q i' _ _).symm.trans ((congrArg _ z).trans (map_zero _)))).resolve_left fun r => d ?_
  obtain ⟨σ, s⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _) r
  rw [← s, ContinuousMapMemZmultiplesOfPrimeTheory.normIdentity_12]
end PrImpl
end PureShimura.E7
