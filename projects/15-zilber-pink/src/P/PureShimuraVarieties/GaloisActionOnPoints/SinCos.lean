import P.PureShimuraVarieties.GaloisActionOnPoints.RTendstoUniformlyOn
import P.PureShimuraVarieties.SymplecticEmbeddings.TopologicalClosureCosSqArctan
import P.PureShimuraVarieties.HermitianSymmetricDomains.SubmoduleIffSubmodule
import P.PureShimuraVarieties.GaloisActionOnPoints.ContractibleSpaceContractibleSpace

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.GaloisActionOnPoints.CosAddSinAddTheory
open Matrix Complex Filter Topology PureShimura.L
variable {n : ℕ} {L : LieLattice n} {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem algebraMapIdentity_2 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : MatrixMvPolynomialCondition n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  refine Matrix.ext fun i j => ?_
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast,
    Function.comp_apply]
theorem valuationStrictBound {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (M : FlipCondition n R) (x : MatrixMvPolynomialCondition n R) :
    φ ∘ (M *ᵥ x) = M.map φ *ᵥ (φ ∘ x) := by
  exact funext fun i => φ.map_mulVec M x i
theorem expIdentity (φ : ℂ →+* ℂ) {w : MatrixMvPolynomialCondition n ℂ} (h : ad L ℂ w ^ 3 = -ad L ℂ w) : ad L ℂ (φ ∘ w) ^ 3 = -ad L ℂ (φ ∘ w) := by
  have := congrArg φ.mapMatrix h
  rwa [map_pow, map_neg, RingHom.mapMatrix_apply, algebraMapIdentity_2] at this
theorem injectiveMatrix_3 : Function.Injective (matrixInProof_4 : FlipCondition n ℚ → FlipCondition n ℝ) := by
  exact map_injective Rat.cast_injective
theorem mvPolynomialNeAeval {w w' : MatrixMvPolynomialCondition n ℝ} (h : ad L ℝ w *ᵥ w' = 0) :
    ad L ℂ (comapIdentity w) * ad L ℂ (comapIdentity w') = ad L ℂ (comapIdentity w') * ad L ℂ (comapIdentity w) := by
  rw [← sub_eq_zero, ← mulIdentity_3, comapIdentityEqOfRealHom w, ← comapIdentityEqOfReal, h]
  exact valueEqZero
theorem isNonarchimedeanIff {y : MatrixMvPolynomialCondition n ℝ} (p : y ∈ pts L) {w : MatrixMvPolynomialCondition n ℂ} (h : ad L ℂ w ^ 3 = -ad L ℂ w) (c : ad L ℝ (re ∘ w) *ᵥ (im ∘ w) = 0)
    (k : ad L ℝ y *ᵥ (im ∘ w) = 0) : w = comapIdentity (re ∘ w) := by
  have h' := expIdentity (starRingEnd ℂ) h
  have e : w = comapIdentity (re ∘ w) + I • comapIdentity (im ∘ w) := funext fun i => by simp [comapIdentity, mul_comm I]
  have e' : starRingEnd ℂ ∘ w = comapIdentity (re ∘ w) - I • comapIdentity (im ∘ w) := funext fun i => Complex.ext (by simp [comapIdentity]) (by simp [comapIdentity])
  replace c := mvPolynomialNeAeval c
  generalize re ∘ w = a at *
  generalize im ∘ w = q at *
  have s : (ad L ℝ q)ᵀ * matrixInProof_17 L y = -(matrixInProof_17 L y * ad L ℝ q) := by
    have c := mulIdentity_3 (L := L) y q
    rw [k, valueEqZero] at c
    simp only [matrixInProof_17, matrixInProof_21, two_smul]
    linear_combination (norm := noncomm_ring) 2 * (isKillingDistinct L ℝ * (c * ad L ℝ y + ad L ℝ y * c)) -
      mulIdentity_13 (L := L) q * (1 + 2 * ad L ℝ y ^ 2)
  have z : ∀ (r : ℝ) x, ad L ℝ q *ᵥ x = r • x → r • x = 0 := fun r x a => by_contra fun n => by
    have b := (matrixPosDef p).dotProduct_mulVec_pos (right_ne_zero_of_smul n)
    have := congrArg (fun M => x ⬝ᵥ M *ᵥ x) s
    simp only [← mulVec_mulVec, neg_mulVec, dotProduct_mulVec x (ad L ℝ q)ᵀ, vecMul_transpose, a, mulVec_smul, smul_dotProduct,
      dotProduct_neg, dotProduct_smul, smul_eq_mul] at this
    exact mul_ne_zero (left_ne_zero_of_smul n) b.ne' (by rw [star_trivial]; linarith)
  rw [e', subIdentity, matrixMapSmulEq] at h'
  rw [e, addIdentity_2, matrixMapSmulEq] at h
  have : ad L ℂ (comapIdentity q) = 0 := mIdentity_30 (h := fun b : Bool => ad L ℂ (comapIdentity a) + (if b then I else -I) • ad L ℂ (comapIdentity q))
    (fun b => ⟨by cases b <;> simpa only [if_true, if_false, Bool.false_eq_true, neg_smul, ← sub_eq_add_neg], fun b' => by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, c]; module⟩) fun ε v hvImpl => by
    obtain ⟨r, hr⟩ : ∃ r : ℝ, ε.1 true - ε.1 false = 2 * I * r := ⟨(ε.1 true - ε.1 false).im / 2, by
      rcases triImpl (ε.2 true) with a | a | a <;> rcases triImpl (ε.2 false) with b | b | b <;> rw [a, b] <;>
        apply Complex.ext <;> norm_num⟩
    have t : ad L ℂ (comapIdentity q) *ᵥ v = (r : ℂ) • v := smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
      have a := hvImpl true
      have b := hvImpl false
      simp only [if_true, if_false, Bool.false_eq_true, add_mulVec, smul_mulVec] at a b
      linear_combination (norm := module) a - b + hr • v)
    rw [t, zero_mulVec]
    rw [comapIdentityEqOfRealHom] at t
    have t1 := z r (re ∘ v) (funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun t i))
    have t2 := z r (im ∘ v) (funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun t i))
    exact funext fun i => Complex.ext (by simpa using congrFun t1 i) (by simpa using congrFun t2 i)
  rw [e, xEqZero_2 p this, smul_zero, add_zero]

theorem fieldIdentity (h : D.FiniteDimensionalStarCondition y) : ∃ (Y : Type) (_ : Fintype Y) (w : Y → MatrixMvPolynomialCondition D.n ℝ) (a₀ : Y) (π : ℂ ≃+* ℂ → Y ≃ Y), w a₀ = y ∧
    Function.Injective w ∧ (∀ a, w a ∈ submoduleInProof_2 (D.subDep y)) ∧ (∀ a, D.ofRealIdentity_2 (w a) ^ 3 = -D.ofRealIdentity_2 (w a) ∧
      ∀ b, D.ofRealIdentity_2 (w a) * D.ofRealIdentity_2 (w b) = D.ofRealIdentity_2 (w b) * D.ofRealIdentity_2 (w a)) ∧ ∀ (σ : ℂ ≃+* ℂ) a i, σ (w a i) = w (π σ a) i := by
  have p : y ∈ pts D.L := connectedComponentIn_subset _ _ h.1
  have m := (subDep_2 h.1).2.2
  have ci : Function.Injective (comapIdentity : MatrixMvPolynomialCondition D.n ℝ → _) := fun a b e => funext fun i => ofReal_injective (congrFun e i)
  let Y := {w : MatrixMvPolynomialCondition D.n ℝ // w ∈ submoduleInProof_2 (D.subDep y) ∧ D.ofRealIdentity_2 w ^ 3 = -D.ofRealIdentity_2 w}
  have c : ∀ a : Y, D.ofRealIdentity_2 a ^ 3 = -D.ofRealIdentity_2 a ∧ ∀ b : Y, D.ofRealIdentity_2 a * D.ofRealIdentity_2 b = D.ofRealIdentity_2 b * D.ofRealIdentity_2 a :=
    fun a => ⟨a.2.2, fun b => mvPolynomialNeAeval (submoduleEqZero_5 h.2 _ a.2.1 _ b.2.1)⟩
  have := submoduleFgSpanIffFgSpanFinset_3 c fun a b e => Subtype.ext (ci (injectiveLieAlgebra p e))
  have k : ∀ (σ : ℂ ≃+* ℂ) (a : Y), ∃ b : Y, ∀ i, σ (a.1 i) = b.1 i := fun σ a => by
    have r : ∀ f : ℂ →+ ℝ, f ∘ (σ : ℂ →+* ℂ) ∘ comapIdentity a.1 ∈ submoduleInProof_2 (D.subDep y) := fun f => toRMemSubmodule.2 fun φ => toRMemSubmodule.1 a.2.1
      (φ ∘ₗ (f.comp ((σ : ℂ →+* ℂ).comp ofRealHom).toAddMonoidHom).toRatLinearMap)
    have c := expIdentity (σ : ℂ →+* ℂ) a.2.2
    have e := isNonarchimedeanIff p c (submoduleEqZero_5 h.2 _ (r reAddGroupHom) _ (r imAddGroupHom)) (submoduleEqZero_5 h.2 _ m _ (r imAddGroupHom))
    exact ⟨⟨_, r reAddGroupHom, by rw [e] at c; exact c⟩, congrFun e⟩
  choose π hπ using k
  exact ⟨Y, .ofFinite Y, (·.1), ⟨y, m, comapIdentityIdentity p⟩, fun σ => .ofBijective (π σ) (Finite.injective_iff_bijective.1
    fun a b e => Subtype.ext (ci (funext fun i => σ.injective ((hπ σ a i).trans (e ▸ (hπ σ b i).symm))))), rfl,
    Subtype.val_injective, fun a => a.2.1, c, hπ⟩

theorem cardEqLinearMap {x : MatrixMvPolynomialCondition D.n ℚ} : D.Sub (LinearMap.ker (ad D.L ℚ x).mulVecLin) ∧ ∀ y, ad D.L ℝ y *ᵥ isAdicCompleteIdeal x = 0 →
    y ∈ submoduleInProof_2 (LinearMap.ker (ad D.L ℚ x).mulVecLin) := by
  refine ⟨fun a (c : ad D.L ℚ x *ᵥ a = 0) b (d : ad D.L ℚ x *ᵥ b = 0) => show ad D.L ℚ x *ᵥ _ = 0 by
    rw [arithmeticEqMvPolynomial, c, d, valueEqZero, zero_mulVec, mulVec_zero, add_zero], fun y k => toRMemSubmodule.2 fun φ => show ad D.L ℚ x *ᵥ _ = 0 from ?_⟩
  rw [mulVecDotProductEq, ← matrixIdentityMapNegEq, k, neg_eq_zero]
  exact funext fun _ => map_zero φ
theorem subsemiringDepIffMvPolynomial {α : FlipCondition D.n ℚ} : D.subsemiringDep D α ↔ AutomorphicForms.StarCastGtCondition D (matrixInProof_4 α) := by
  exact ⟨fun h => ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (bijectiveSubsetMatrix h).1.2), matrixIdentity_14 h.2.2⟩, h.2.2.2⟩,
    fun ⟨⟨u, a⟩, b⟩ => ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => u.ne_zero
      (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))))).trans (Fintype.card_fin _), rfl, fun x => injectiveMatrix_3 (by
        rw [mulIdentity_4, mulIdentity_4, ← matrixIdentity_12, ← matrixIdentity_12, a, matrixIdentity_8]), b⟩⟩
theorem matrixEqY_7 (h : D.FiniteDimensionalStarCondition y) {Z : MatrixMvPolynomialCondition D.n ℝ} (m : Z ∈ submoduleInProof_2 (D.subDep y)) {α : FlipCondition D.n ℚ} (e : matrixInProof_4 α = NormedSpace.exp (ad D.L ℝ Z)) :
    SubsemiringDepSubringCondition D α ∧ matrixInProof_4 α *ᵥ y = y := by
  have fx : ∀ v, ad D.L ℝ Z *ᵥ v = 0 → matrixInProof_4 α *ᵥ v = v := fun v k => by
    rw [e, (N.AddMonoidHomLeftExpContinuousTheory.isNilpotentIdentity.1 _ _).1 0 v (k.trans (zero_smul ℝ v).symm), Real.exp_zero, one_smul]
  refine ⟨⟨subsemiringDepIffMvPolynomial.2 (e ▸ expMembership_2 D Z), fun x k => funext fun i => Rat.cast_injective (α := ℝ)
    (congrFun ((matrixIdentity_8 α x).symm.trans (fx _ ?_)) i)⟩, fx _ (submoduleEqZero_5 h.2 _ m _ (subDep_2 h.1).2.2)⟩
  have : D.subDep y ≤ LinearMap.ker (ad D.L ℚ x).mulVecLin := sInf_le ⟨cardEqLinearMap.1, cardEqLinearMap.2 y (k y h.1)⟩
  rw [mulVecDotProductEq, neg_eq_zero]
  exact wMembership (W := ⊥) (fun a c => (matrixIdentityMapNegEq_2 x a).trans ((congrArg isAdicCompleteIdeal (this c)).trans (funext fun _ => Rat.cast_zero))) Z m

def aevalIdentity_12 (σ : ℂ ≃+* ℂ) : AddSubgroup (ℝ × ℝ) where
  carrier := {p | σ (Real.cos p.1) = Real.cos p.2 ∧ σ (Real.sin p.1) = Real.sin p.2}
  add_mem' a b := by
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Real.cos_add, Real.sin_add, ofReal_add, ofReal_sub, ofReal_mul,
      map_add, map_sub, map_mul, a.1, a.2, b.1, b.2, and_self]
  zero_mem' := by simp
  neg_mem' a := by
    simp only [Set.mem_setOf_eq, Prod.fst_neg, Prod.snd_neg, Real.cos_neg, Real.sin_neg, ofReal_neg, map_neg, a.1, a.2, and_self]
section
variable {Y : Type} [Fintype Y] {N : Matrix Y Y ℤ} {t : Y → ℝ}
theorem cosIdentity {σ : ℂ ≃+* ℂ} {π : Y ≃ Y} (n : ∀ a a', N (π a) (π a') = N a a') (c : ∀ a, σ (Real.cos (t a)) = Real.cos (t (π a)))
    (s : ∀ a, σ (Real.sin (t a)) = Real.sin (t (π a))) (a : Y) :
    σ (Real.cos ((N.map Int.cast).mulVecLin t a)) = Real.cos ((N.map Int.cast).mulVecLin t (π a)) ∧
      σ (Real.sin ((N.map Int.cast).mulVecLin t a)) = Real.sin ((N.map Int.cast).mulVecLin t (π a)) := by
  have k : ∀ a, (t a, t (π a)) ∈ aevalIdentity_12 σ := fun a => ⟨c a, s a⟩
  have : ∑ a', N a a' • (t a', t (π a')) ∈ aevalIdentity_12 σ := sum_mem fun a' _ => (aevalIdentity_12 σ).zsmul_mem (k a') _
  rwa [show ∑ a', N a a' • (t a', t (π a')) = ((N.map Int.cast).mulVecLin t a, (N.map Int.cast).mulVecLin t (π a)) from
    Prod.ext (by simp [Prod.fst_sum, mulVec, dotProduct]) (by
      simp only [Prod.snd_sum, Prod.smul_snd, zsmul_eq_mul (t _), ← n a]
      exact π.sum_comp fun a' => (N (π a) a' : ℝ) * t a')] at this
variable (N t) in
theorem expIdentity_225 (ε ε' : Y → ℂ) : exp (∑ a, (N.map Int.cast).mulVecLin t a * ε a) =
    exp (∑ a', t a' * ∑ a, N a a' * (ε a - ε' a)) * exp (∑ a, (N.map Int.cast).mulVecLin t a * ε' a) := by
  refine (congrArg exp (sub_eq_iff_eq_add.1 ?_)).trans (exp_add _ _)
  simp only [← Finset.sum_sub_distrib, ← mul_sub, mulVecLin_apply, mulVec, dotProduct, map_apply, ofReal_sum, ofReal_mul,
    ofReal_intCast]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end
theorem tor (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (h : D.FiniteDimensionalStarCondition y) : (∀ i, IsAlgebraic ℚ (y i)) ∧ ∃ (Y : Type) (_ : Fintype Y)
    (Z : (Y → ℝ) →ₗ[ℝ] MatrixMvPolynomialCondition D.n ℝ) (Λ : Set (Y → ℝ)), y ∈ LinearMap.range Z ∧ (∀ t, Z t ∈ submoduleInProof_2 (D.subDep y)) ∧ Dense Λ ∧
    (∀ t ∈ Λ, ∃ α, matrixInProof_4 α = NormedSpace.exp (ad D.L ℝ (Z t))) ∧
    (∃ x ∈ D.subDep y, ∀ t α, matrixInProof_4 α = NormedSpace.exp (ad D.L ℝ (Z t)) → α ∈ Algebra.adjoin ℚ {ad D.L ℚ x}) ∧ ∀ x ∈ D.subDep y,
      ∃ (N : (Y → ℝ) →ₗ[ℝ] Y → ℝ) (U : Set (Y → ℝ)), IsOpen U ∧ Dense U ∧ (∀ t ∈ Λ, N t ∈ Λ) ∧ ∀ t ∈ U, ∀ α,
        matrixInProof_4 α = NormedSpace.exp (ad D.L ℝ (Z (N t))) → Algebra.adjoin ℚ {α} = Algebra.adjoin ℚ {ad D.L ℚ x} := by
  classical
  obtain ⟨Y, _, w, a₀, π, finsuppStrictBound, wi, weightInProof, c, hπ⟩ := fieldIdentity h
  refine ⟨fun i => algebraMapEqHahnSeries_5 a2 (Set.countable_range fun a => (w a i : ℂ)) fun σ => ⟨_, finsuppStrictBound ▸ (hπ σ a₀ i).symm⟩, ?_⟩
  let K : Subring (Y → ℝ) := ⨅ (σ : ℂ ≃+* ℂ) (a : Y), RingHom.eqLocus ((σ : ℂ →+* ℂ).comp (ofRealHom.comp
    (Pi.evalRingHom (fun _ => ℝ) a))) (ofRealHom.comp (Pi.evalRingHom (fun _ => ℝ) (π σ a)))
  have hK : ∀ b, b ∈ K ↔ ∀ (σ : ℂ ≃+* ℂ) a, σ (b a) = b (π σ a) := fun b => by
    simp only [K, Subring.mem_iInf]; rfl
  clear_value K
  have hOfRealRatCastIdentity : ∀ r : ℚ, (fun _ => (r : ℝ)) ∈ K := fun r => (hK _).2 fun σ _ => by rw [ofReal_ratCast, map_ratCast]
  have addSubmonoidInProof_2 := charpolyIdentity K hOfRealRatCastIdentity fun a b e =>
    (Function.ne_iff.1 (wi.ne e)).elim fun i e => ⟨fun a => w a i, (hK _).2 fun σ a => hπ σ a i, e⟩
  obtain ⟨Λ, hLamAddSubmonoid, hΛ⟩ := lam K addSubmonoidInProof_2 fun f m => (hK _).2 fun σ a => by
    rw [Pi.inv_apply, Pi.inv_apply, ofReal_inv, ofReal_inv, map_inv₀, (hK _).1 m]
  have := submoduleInProof_223 Y
  have coeffEqSupport : ∀ B : FlipCondition D.n ℚ, B.map (Rat.cast : ℚ → ℂ) = (matrixInProof_4 B).map ofReal := fun B =>
    Matrix.ext fun i j => (ofReal_ratCast _).symm
  have sZ : ∀ (t : Y → ℝ) (ε : submoduleInProof_3 Y) v, (∀ a, D.ofRealIdentity_2 (w a) *ᵥ v = ε.1 a • v) →
      (ad D.L ℝ (Fintype.linearCombination ℝ w t)).map ofReal *ᵥ v = (∑ a, t a * ε.1 a) • v := fun t ε v hvImpl => by
    rw [← comapIdentityEqOfRealHom, show comapIdentity (Fintype.linearCombination ℝ w t) = ∑ a, (t a : ℂ) • comapIdentity (w a) from funext fun i => by
      simp [comapIdentity, Fintype.linearCombination_apply], sumIdentity_2, sum_mulVec, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ => by rw [matrixMapSmulEq, smul_mulVec, ← smul_smul, ← hvImpl]; rfl
  have idealEqTop : ∀ t, Fintype.linearCombination ℝ w t ∈ submoduleInProof_2 (D.subDep y) := fun t => sum_mem fun a _ => Submodule.smul_mem _ _ (weightInProof a)
  have z0 : Fintype.linearCombination ℝ w (Pi.single a₀ 1) = y := by simp [finsuppStrictBound]
  have r2 : ∀ b ∈ K, ∃ x, isAdicCompleteIdeal x = Fintype.linearCombination ℝ w b := fun b hb => by
    choose x hx using fun i => aIdentity_6 a2 (c := (Fintype.linearCombination ℝ w b i : ℝ)) fun σ => by
      simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul,
        map_sum, map_mul, hπ, (hK _).1 hb]
      exact (π σ).sum_comp fun a => (b a : ℂ) * w a i
    exact ⟨x, funext fun i => ofReal_injective ((ofReal_ratCast _).trans (hx i))⟩
  have s1 := fun t α (e : matrixInProof_4 α = _) ε v hvImpl => (congrArg (· *ᵥ v) ((coeffEqSupport α).trans (congrArg (·.map ofReal) e))).trans
    (normedSpaceEqExp_2 _ (sZ t ε v hvImpl))
  have s2 := fun b x (e : isAdicCompleteIdeal x = _) ε v hvImpl => (congrArg (· *ᵥ v) ((coeffEqSupport _).trans (congrArg (·.map ofReal)
    ((matrixIdentity_12 x).symm.trans (congrArg (ad D.L ℝ) e))))).trans (sZ b ε v hvImpl)
  refine ⟨Y, inferInstance, Fintype.linearCombination ℝ w, Λ, ⟨_, z0⟩, idealEqTop, hLamAddSubmonoid, fun t ht => ?_, ?_, fun x hx => ?_⟩
  · have k : ∀ σ : ℂ ≃+* ℂ, ((NormedSpace.exp (ad D.L ℝ (Fintype.linearCombination ℝ w t))).map ofReal).map (σ : ℂ →+* ℂ) =
        (NormedSpace.exp (ad D.L ℝ (Fintype.linearCombination ℝ w t))).map ofReal := fun σ => mIdentity_30 c fun ε v hvImpl => by
      obtain ⟨v, rfl⟩ : ∃ u, v = (σ : ℂ →+* ℂ) ∘ u := ⟨σ.symm ∘ v, funext fun i => (σ.apply_symm_apply _).symm⟩
      let ε' : submoduleInProof_3 Y := ⟨fun a => σ.symm (ε.1 (π σ a)), fun a => by rw [← map_pow, ε.2, map_neg]⟩
      rw [normedSpaceEqExp_2 _ (sZ t ε _ hvImpl), ← valuationStrictBound, normedSpaceEqExp_2 _ (sZ t ε' v fun a => funext fun i => σ.injective ?_)]
      · refine funext fun i => (map_mul σ _ _).trans (congrArg (· * σ (v i)) ?_)
        rw [exp_sum, exp_sum, map_prod, ← (π σ).prod_comp fun a => exp (t a * ε.1 a)]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [evalIdentity_29 (ε.2 _), evalIdentity_29 (ε'.2 a)]
        simp only [ε', map_add, map_mul, map_sub, map_pow, map_one, RingEquiv.apply_symm_apply, (hK _).1 ((hΛ t).1 ht).1 σ a,
          (hK _).1 ((hΛ t).1 ht).2 σ a]
      · refine (congrFun (valuationStrictBound (σ : ℂ →+* ℂ) _ v) i).trans ?_
        rw [Dt.ofRealIdentity_2, algebraMapIdentity_2, show (σ : ℂ →+* ℂ) ∘ comapIdentity (w a) = comapIdentity (w (π σ a)) from funext (hπ σ a), ← Dt.ofRealIdentity_2, hvImpl]
        simp [ε']
    choose α hα using fun i j => aIdentity_6 a2 fun σ => congrFun (congrFun (k σ) i) j
    exact ⟨of α, Matrix.ext fun i j => ofReal_injective ((ofReal_ratCast _).trans (hα i j))⟩
  · obtain ⟨U, u1, primrecGtUnpair, wittVector⟩ := gen fun p : submoduleInProof_3 Y × submoduleInProof_3 Y => p.1.1 - p.2.1
    obtain ⟨b, k, m⟩ := addSubmonoidInProof_2.exists_mem_open u1 primrecGtUnpair.nonempty
    obtain ⟨x, e⟩ := r2 b k
    refine ⟨x, submoduleIff_8.1 (e ▸ idealEqTop b), fun t α a => countableLeIntermediateField c (fun ε ε' s => ?_) (fun ε v hvImpl => ⟨s2 b x e ε v hvImpl, s1 t α a ε v hvImpl⟩)
      (Algebra.self_mem_adjoin_singleton ℚ α)⟩
    rw [sub_eq_zero.1 (wittVector b m (ε, ε') (by simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, s, sub_self, exp_zero]))]
  let V : CoeffConstantZeroCondition D.n := ⟨⟨⟨{x | ∃ b ∈ K, isAdicCompleteIdeal x = Fintype.linearCombination ℝ w b}, fun ⟨b, p, q⟩ ⟨b', p', q'⟩ => ⟨b + b', add_mem p p',
    by rw [addIdentity_26, map_add, q, q']⟩⟩, 0, zero_mem _, (funext fun _ => Rat.cast_zero).trans (map_zero _).symm⟩,
    fun r x ⟨b, p, q⟩ => ⟨(r : ℝ) • b, mul_mem (hOfRealRatCastIdentity r) p, by rw [map_smul, ← q]; exact funext fun _ => Rat.cast_mul _ _⟩⟩
  obtain ⟨b, k, e⟩ := (sInf_le ⟨fun a ⟨b, _, q⟩ a' ⟨b', _, q'⟩ => submoduleIff_8.1 (by
    rw [← matrixIdentityMapNegEq_2, q, q', submoduleEqZero_5 h.2 _ (idealEqTop b) _ (idealEqTop b')]; exact zero_mem _), z0 ▸ (submoduleInProof_2 V).closed_of_finiteDimensional.closure_subset
      (map_mem_closure (LinearMap.continuous_of_finiteDimensional _) (addSubmonoidInProof_2 _) fun b k => (r2 b k).elim fun x e =>
        e ▸ submoduleMembership ⟨b, k, e⟩)⟩ : D.subDep y ≤ V) hx
  obtain ⟨N, n1, n2Impl⟩ := submoduleIffSum_2 a2 ((hK b).1 k)
  obtain ⟨U, u1, primrecGtUnpair, wittVector⟩ := gen fun (p : submoduleInProof_3 Y × submoduleInProof_3 Y) a' => ∑ a, N a a' * (p.1.1 a - p.2.1 a)
  refine ⟨(N.map (Int.cast : ℤ → ℝ)).mulVecLin, U, u1, primrecGtUnpair, fun t ht => ?_, fun t ht α a => ?_⟩
  · have := fun σ => cosIdentity (n1 σ) ((hK _).1 ((hΛ t).1 ht).1 σ) ((hK _).1 ((hΛ t).1 ht).2 σ)
    exact (hΛ _).2 ⟨(hK _).2 fun σ a => (this σ a).1, (hK _).2 fun σ a => (this σ a).2⟩
  have s := fun ε ε' : submoduleInProof_3 Y => expIdentity_225 N t ε.1 ε'.1
  refine le_antisymm (countableLeIntermediateField c (fun ε ε' p => ?_) fun ε v hvImpl => ⟨s2 b x e ε v hvImpl, s1 _ α a ε v hvImpl⟩)
    (countableLeIntermediateField c (fun ε ε' p => (n2Impl ε ε').2 (congrFun (wittVector t ht (ε, ε') ?_))) fun ε v hvImpl => ⟨s1 _ α a ε v hvImpl, s2 b x e ε v hvImpl⟩)
  · simp only [s ε ε', (n2Impl ε ε').1 p, mul_zero, Finset.sum_const_zero, exp_zero, one_mul]
  · exact (mul_eq_right₀ (exp_ne_zero _)).1 ((s ε ε').symm.trans p)

theorem subDepMemClosure (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (h : D.FiniteDimensionalStarCondition y) : (∀ x ∈ D.subDep y, ∀ O ∈ 𝓝 (1 : FlipCondition D.n ℝ), ∃ α, AnalyticOnNhdBallMapsToKroneckerData D α y x ∧ matrixInProof_4 α ∈ O) ∧
    ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (matrixInProof_4 '' {α | ∃ x ∈ D.subDep y, AlgebraicNumbersCondition D α y x}) := by
  obtain ⟨-, Y, _, Z, Λ, ⟨t₀, z0⟩, idealEqTop, hLamAddSubmonoid, r1, ⟨x₀, m, r2⟩, addBound⟩ := tor a2 h
  have cF := (N.AddMonoidHomLeftExpContinuousTheory.isNilpotentIdentity.2 D).1.comp Z.continuous_of_finiteDimensional
  refine ⟨fun x hx O o => ?_, fun s => ?_⟩
  · obtain ⟨N, U, u1, primrecGtUnpair, n, k⟩ := addBound x hx
    obtain ⟨t, a, c, d⟩ := hLamAddSubmonoid.exists_mem_open (isOpen_interior.inter u1) (primrecGtUnpair.inter_open_nonempty _ isOpen_interior
      ⟨0, mem_interior_iff_mem_nhds.2 ((cF.comp N.continuous_of_finiteDimensional).continuousAt.preimage_mem_nhds (t := O)
        (by simpa [valueEqZero] using o))⟩)
    obtain ⟨α, e⟩ := r1 _ (n t a)
    exact ⟨α, ⟨(matrixEqY_7 h (idealEqTop _) e).1, h, (matrixEqY_7 h (idealEqTop _) e).2, hx, k t d α e⟩, e ▸ (interior_subset c :)⟩
  · rw [show s • y = Z (s • t₀) by rw [map_smul, z0]]
    exact map_mem_closure (f := fun t => NormedSpace.exp (ad D.L ℝ (Z t))) cF (hLamAddSubmonoid _) fun t a => (r1 t a).imp fun α e =>
      ⟨⟨x₀, m, (matrixEqY_7 h (idealEqTop _) e).1, (matrixEqY_7 h (idealEqTop _) e).2, r2 t α e⟩, e⟩

section
variable {g g' : FlipCondition D.n ℚ}
theorem mulEqOne_64 (h : SubsemiringDepSubringCondition D g) : g * g⁻¹ = 1 := by
  exact mul_nonsing_inv g (Ne.isUnit fun z => (subsemiringDepIffMvPolynomial.1 h.1).1.1.ne_zero
    (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero])))
theorem invEqRightInvMemPtsEq (h : SubsemiringDepSubringCondition D g) : SubsemiringDepSubringCondition D g⁻¹ := by
  have e := mulEqOne_64 h
  have e' := (mulIdentity_4 _ _).symm.trans ((congrArg matrixInProof_4 e).trans matrixEqOne)
  refine ⟨subsemiringDepIffMvPolynomial.2 ⟨⟨isUnit_det_of_left_inverse e', MvPolynomialIsHomogeneousCondition.fderivIdentity (subsemiringDepIffMvPolynomial.1 h.1).1.2 e'⟩, fun y hy => ?_⟩, fun x k => ?_⟩
  · obtain ⟨x, m, rfl⟩ := (bijectiveSubsetMatrix h.1).2 hy
    rwa [mulVec_mulVec, mul_eq_one_comm.1 e', one_mulVec]
  · conv_lhs => rw [← h.2 x k, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]
theorem mulIdentity_35 (h : SubsemiringDepSubringCondition D g) (h' : SubsemiringDepSubringCondition D g') : SubsemiringDepSubringCondition D (g * g') := by
  obtain ⟨⟨a, b⟩, c⟩ := subsemiringDepIffMvPolynomial.1 h.1
  obtain ⟨⟨a', b'⟩, c'⟩ := subsemiringDepIffMvPolynomial.1 h'.1
  exact ⟨subsemiringDepIffMvPolynomial.2 (mulIdentity_4 g g' ▸ ⟨⟨det_mul (matrixInProof_4 g) _ ▸ a.mul a', MvPolynomialIsHomogeneousCondition.mul b b'⟩, fun y m => mulVec_mulVec y _ (matrixInProof_4 g') ▸ c _ (c' y m)⟩),
    fun x k => by rw [← mulVec_mulVec, h'.2 x k, h.2 x k]⟩
theorem matrixInProof_516 (h : SubsemiringDepSubringCondition D g) {x : MatrixMvPolynomialCondition D.n ℚ} (k : AnalyticOnNhdBallMapsToKroneckerData D g' y x) : AnalyticOnNhdBallMapsToKroneckerData D (g * g' * g⁻¹) (matrixInProof_4 g *ᵥ y) (g *ᵥ x) := by
  obtain ⟨k1Impl, k2Impl, k3, k4, k5⟩ := k
  have e := mulEqOne_64 h
  have e' := mul_eq_one_comm.1 e
  have m := (injMatrix D D g _ y h.1 (submoduleSpanInduction (subDep_2 k2Impl.1))).2.2.2.1
  refine ⟨mulIdentity_35 (mulIdentity_35 h k1Impl) (invEqRightInvMemPtsEq h), ⟨h.1.2.2.2 y k2Impl.1, Submodule.span_eq_bot.2 ?_⟩, by
    rw [mulVec_mulVec, ← mulIdentity_4, mul_assoc, e', mul_one, mulIdentity_4, ← mulVec_mulVec, k3], m ▸ ⟨x, k4, rfl⟩, ?_⟩
  · rw [m]
    rintro _ ⟨_, ⟨a, p, rfl⟩, _, ⟨b, q, rfl⟩, rfl⟩
    exact (MvPolynomialIsHomogeneousCondition.colIdentity h.1.2.2.1 a b).symm.trans (by rw [Submodule.span_eq_bot.1 k2Impl.2 _ ⟨a, p, b, q, rfl⟩, mulVec_zero])
  · let φ := AlgHom.ofLinearMap (LinearMap.mulLeftRight ℚ (g, g⁻¹)) ((congrArg (· * g⁻¹) (mul_one g)).trans e) fun a b => by
      simp only [LinearMap.mulLeftRight_apply]
      linear_combination (norm := noncomm_ring) -(g * a * e' * b * g⁻¹)
    rw [MvPolynomialIsHomogeneousCondition.singleIdentity_3 h.1.2.2.1 e]
    exact (φ.map_adjoin_singleton _).symm.trans ((congrArg (Subalgebra.map φ) k5).trans (φ.map_adjoin_singleton _))
end

theorem aevalNeElim (h : y ∈ D.X) {W : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)} (e : ∀ᶠ x in 𝓝[D.X] y, x - y ∈ W) : D.pp y ≤ W := by
  rintro _ ⟨w, rfl⟩
  obtain ⟨f, f1, f2⟩ := hasStrictFDerivAtIdentity_2 (matrixInProof_14 D.L ℝ) 0 y
  simp only [zero_mulVec, add_zero, zero_add] at f1 f2
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun l hl => ?_
  have t : Tendsto (fun v => NormedSpace.exp (matrixInProof_14 D.L ℝ v) *ᵥ y) (𝓝 0) (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using f2.continuousAt.tendsto, .of_forall fun v => expMembership v h⟩
  have := (l.toContinuousLinearMap.hasFDerivAt.comp 0 f2.hasFDerivAt).unique ((hasFDerivAt_const (l y) 0).congr_of_eventuallyEq
    ((t.eventually e).mono fun v k => sub_eq_zero.1 ((map_sub l _ _).symm.trans ((Submodule.mem_dualAnnihilator l).1 hl _ k))))
  rw [mulVecLin_apply, mulVecDotProductEq, map_neg, matrixIdentity_13, ← f1, neg_eq_zero]
  exact congrArg (· w) this
theorem qMemIdealDep (h : y ∈ D.X) {U : CoeffConstantZeroCondition D.n} (s : D.Sub U) (p : D.pp y ≤ submoduleInProof_2 U) : y ∈ submoduleInProof_2 U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l hl => ?_
  have u := (detNeZero (R := ℝ) D.mem).isUnit
  obtain ⟨z, hz⟩ : ∃ z, ∀ v, l v = v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ z := ⟨(isKillingDistinct D.L ℝ)⁻¹ *ᵥ fun i => l (Pi.single i 1), fun v => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul l _ _⟩
  have k : isKillingDistinct D.L ℝ * (ad D.L ℝ y * ad D.L ℝ z * ad D.L ℝ y) = isKillingDistinct D.L ℝ * 0 := mvPolynomialIdentity_4 fun a b => by
    have := (Submodule.mem_dualAnnihilator l).1 hl _ (lieSub_2 s _ (p ⟨b, rfl⟩) _ (p ⟨a, rfl⟩))
    change l (ad D.L ℝ (ad D.L ℝ y *ᵥ b) *ᵥ ad D.L ℝ y *ᵥ a) = 0 at this
    rw [hz, vecMulTransposeDotProductMulVecEq, mulVecDotProductEq _ z, vecMulTransposeDotProductMulVecEq] at this
    simpa [← mulVec_mulVec, mulVec_neg] using this
  replace k := congrArg (fun M => (ad D.L ℝ y * M).trace) (((isUnit_iff_isUnit_det _).2 u).mul_left_cancel k)
  simp only [mul_zero, trace_zero] at k
  rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, ← pow_three', (yMemPts h).1, neg_mul, trace_neg, neg_eq_zero] at k
  rw [hz, traceIdentity, k]

theorem torMulIdentity (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (lv : F.CanonicalHeightsImpl) (dimInProof_2 : F.LieValuationPrimesCondition) (lieClosure : F.LieClosureCondition) (c2 : F.C2Impl) : IsAlgebraicSubDepCondition := by
  refine fun D => ⟨fun y h => ⟨(tor a2 h).1, subDepMemClosure a2 h⟩, fun g h => ⟨invEqRightInvMemPtsEq h, subsemiringDepIffMvPolynomial.1 h.1, fun _ => mulIdentity_35 h,
    fun _ _ _ => matrixInProof_516 h⟩, fun γ m => ?_, fun c h Z m => ?_, fun U t e c h => ?_⟩
  · have y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
    have a := (((lv D 3).1 γ).1 m).1
    obtain ⟨U, -, t, e⟩ := (dimInProof_2 D ⊤ _).1 ⟨y0Impl, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩
    replace e : D.submoduleSubmodule U D.y₀ = D.X := e.trans (Set.sep_eq_self_iff_mem_true.2 fun _ _ => yMemSubmodule)
    refine ⟨(lv D 3).2 γ a, fun x k => (c2 D U _ γ m t (e ▸ a.2)).2 x (cenIff.2 fun u hu => ?_)⟩
    rw [mulVecDotProductEq, neg_eq_zero]
    exact ((dimInProof_2 D U _).2 t).2.2 _ _ (submoduleSpanInduction ⟨y0Impl, cardEqLinearMap.1, cardEqLinearMap.2 _ (k _ y0Impl)⟩)
      (fun v b => ⟨b.1, sub_mem (cardEqLinearMap.2 _ (k _ b.1)) (cardEqLinearMap.2 _ (k _ y0Impl))⟩) hu
  · have sp : PosSemidefTraceSmulTheory.SubmoduleMeasureCondition := fun D y h => closure_mono (Set.image_mono fun _ k => k.elim fun _ k => k.2.1) ((subDepMemClosure a2 h).2 _)
    have := map_mem_closure₂ (f := fun a b : FlipCondition D.n ℝ => a * b) (u := matrixInProof_4 '' {g | SubsemiringDepSubringCondition D g}) continuous_mul (PosSemidefTraceSmulTheory.matrixMemClosure h sp)
      (PosSemidefTraceSmulTheory.matrixMemClosure (expMembership ((-2⁻¹ : ℝ) • Z) h) sp) (by
        rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
        exact ⟨_, mulIdentity_35 p q, mulIdentity_4 a b⟩)
    beta_reduce at this
    rwa [(PosSemidefTraceSmulTheory.submoduleSystemMembership_4 ((iffMulVecLinApplyMulVecNeg (yMemPts h)).1 m) _).sNeMass (yMemPts h) rfl, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← matrixMapNegEq,
      ← addIdentity_2, ← neg_smul, ← add_smul, show (- -2⁻¹ + - -2⁻¹ : ℝ) = 1 by norm_num, one_smul] at this
  · have w : ∀ x ∈ D.X, x - D.y₀ ∈ submoduleInProof_2 U := fun x m => (e.ge m).2
    refine ⟨sInf_le ⟨t.1.2.1, qMemIdealDep h t.1.2.1 (aevalNeElim h (eventually_mem_nhdsWithin.mono fun x m =>
      sub_sub_sub_cancel_right x c D.y₀ ▸ sub_mem (w x m) (w c h)))⟩, fun S s V v k => ?_⟩
    obtain ⟨O, o, m, le⟩ := mem_nhdsWithin.1 s
    have r : ∀ x ∈ D.X ∩ O, x ∈ submoduleInProof_2 V := fun x b => (submoduleInProof_2 V).closed_of_finiteDimensional.closure_subset_iff.2
      (fun y q => submoduleIff_2.2 (k y (le ⟨q.1, q.2.2.1⟩) q.2.2) (subDep_2 q.2.2.1).2.2)
      (o.inter_closure ⟨b.2, (lieClosure D).2.2 ⊤ x ⟨b.1, fun _ _ _ _ => trivial, yMemSubmodule⟩⟩)
    exact (((dimInProof_2 D U _).2 t).1 c (e.ge h)).2 V v (inf_le_right.trans (aevalNeElim h (mem_of_superset
      (inter_mem_nhdsWithin _ (o.mem_nhds m)) fun x b => sub_mem (r x b) (r c ⟨h, m⟩))))

end PureShimura.GaloisActionOnPoints.CosAddSinAddTheory
