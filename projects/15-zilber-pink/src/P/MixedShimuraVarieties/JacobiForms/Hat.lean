import P.MixedShimuraVarieties.JacobiForms.FinSumFinEquivTransposeSmul
import P.MixedShimuraVarieties.JacobiForms.SurjectiveDenSubgroupCondition

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open Matrix Complex SiegelModularVarieties MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {n M k m : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}

theorem coeffMembershipEqOne : coeffMembership (1 : matrixSymplecticGroup (g + r) ℤ) = 1 :=
  Matrix.submatrix_one _ (Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩)
def hat (H : LstSubgroupCondition) (Γ : Subgroup (submoduleAddSubmonoid g)) (r : ℕ) : Subgroup (submoduleAddSubmonoid (g + r)) where
  carrier := {γ | baseVarInProof γ ∧ ∃ γ₀ ∈ Γ, γ₀.1 = coeffMembership γ.1}
  one_mem' := ⟨baseVarInProof.ackMembership, 1, Γ.one_mem, coeffMembershipEqOne.symm⟩
  mul_mem' := by
    rintro γ δ ⟨a, γ₀, x, e⟩ ⟨b, δ₀, y, e'⟩
    exact ⟨baseVarInProof.mul a b, _, Γ.mul_mem x y, by rw [H.coeffMembershipIdentity_7 b a, ← e, ← e']; rfl⟩
  inv_mem' := by
    rintro γ ⟨a, γ₀, x, e⟩
    obtain ⟨δ₀, b, c, d⟩ := H.mulEqSubring (baseVarInProof.fderivIdentity a)
    have : δ₀ * γ₀ = 1 := Subtype.ext (by
      rw [show (δ₀ * γ₀).1 = δ₀.1 * γ₀.1 from rfl, e, ← H.coeffMembershipEqToBlocks d, ← H.coeffMembershipIdentity_7 a (baseVarInProof.fderivIdentity a), inv_mul_cancel]
      exact coeffMembershipEqOne)
    exact ⟨baseVarInProof.fderivIdentity a, δ₀, by rw [eq_inv_of_mul_eq_one_left this]; exact Γ.inv_mem x, (H.coeffMembershipEqToBlocks d).symm⟩
theorem subgroupInlInrMem (H : LstSubgroupCondition) {Γ : Subgroup (submoduleAddSubmonoid g)} {N : ℕ} (hN : ∀ γ : submoduleAddSubmonoid g, CoreCondition N γ.1 1 → γ ∈ Γ) {γ : submoduleAddSubmonoid (g + r)}
    (p : baseVarInProof γ) (h : CoreCondition N (coeffMembership γ.1) 1) : γ ∈ hat H Γ r := by
  obtain ⟨γ₀, b, c, d⟩ := H.mulEqSubring p
  exact ⟨p, γ₀, hN _ (by rwa [← H.coeffMembershipEqToBlocks d]), (H.coeffMembershipEqToBlocks d).symm⟩
theorem inlInrSubgroup (H : LstSubgroupCondition) {Γ : Subgroup (submoduleAddSubmonoid g)} {N : ℕ} (inlInr_2 : 0 < N) (hN : ∀ γ : submoduleAddSubmonoid g, CoreCondition N γ.1 1 → γ ∈ Γ) :
    BaseVarCondition (hat H Γ r) :=
  ⟨fun _ h => h.1, N, inlInr_2, fun γ p h => subgroupInlInrMem H hN p fun i j => by rw [← coeffMembershipEqOne (r := r)]; exact h _ _⟩
theorem subgroupLeAdd (H : LstSubgroupCondition) (submoduleInProof_8 : OffMonoBaseVarTData g (n + 1) M 𝒯) {Γ : Subgroup (submoduleAddSubmonoid g)} {N : ℕ}
    (hN : ∀ γ : submoduleAddSubmonoid g, CoreCondition N γ.1 1 → γ ∈ Γ) (natDegreeBound : N ∣ M) : subgroupInProof_5 g (n + 1) M ≤ hat H Γ (n + 1) := fun δ h =>
  subgroupInlInrMem H hN ((submoduleInProof_8.mem δ).1 h).1 (colIdentityMemValuationSubring.coreCondition (natDegreeBound.mul_left 2)
    ((submoduleInProof_8.idealIdentity_2 δ h).1.resolve_right fun a => n.succ_ne_zero a.1))

def evalEqZero_11 (T : Pt (g + (n + 1))) : Fin g → ℂ := fun i => T (Fin.castAdd _ i) (Fin.natAdd g 0)
theorem reindexApplySubmatrixApplyGt (τ : Pt g) (V : subringInProof_9 g (n + 1) ℝ) (s : Pt (n + 1)) : evalEqZero_11 (mvPolynomialEqAeval τ V s) = mapsToIdentity τ fun i => V i 0 := by
  funext i
  simp only [evalEqZero_11, mvPolynomialEqAeval, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂]
  rfl
theorem natAddEqInrFIff (τ : Pt g) (V : subringInProof_9 g (n + 1) ℝ) (s : Pt (n + 1)) :
    mvPolynomialEqAeval τ V s (Fin.natAdd g 0) (Fin.natAdd g 0) = s 0 0 - inrFIff τ fun i => V i 0 := by
  have a : ((matrixInProof_12 V.toRows₂)ᵀ * (matrixInProof_36 τ * matrixInProof_12 V)) 0 0 = inrFIff τ fun i => V i 0 := rfl
  have b : ((matrixInProof_36 τ * matrixInProof_12 V)ᵀ * matrixInProof_12 V.toRows₂) 0 0 = inrFIff τ fun i => V i 0 := dotProduct_comm _ _
  simp only [mvPolynomialEqAeval, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, a, b, smul_eq_mul]
  ring
theorem singleIdentity_9 (a b : ℂ) : eeImpl (a + b) = eeImpl a * eeImpl b := colIdentityMemValuationSubring.addEqMul a b
def finiteTypeEqSpec (m : ℕ) (f : Pt g → (Fin g → ℂ) → ℂ) (T : Pt (g + (n + 1))) : ℂ :=
  f (rankLeMinpoly T) (evalEqZero_11 T) * eeImpl (m * T (Fin.natAdd g 0) (Fin.natAdd g 0))
theorem fIffIdentity (H : LstSubgroupCondition) (f : Pt g → (Fin g → ℂ) → ℂ) {τ : Pt g} (hτ : τ ∈ pNeEval g) (V : subringInProof_9 g (n + 1) ℝ)
    {s : Pt (n + 1)} (hs : s.IsSymm) : finiteTypeEqSpec m f (mvPolynomialEqAeval τ V s) = fIff m f τ (fun i => V i 0) * eeImpl (m * s 0 0) := by
  rw [finiteTypeEqSpec, H.subIsSymmEq hτ V hs, reindexApplySubmatrixApplyGt, natAddEqInrFIff, fIff, mul_assoc, ← singleIdentity_9]
  congr 2; ring
theorem singleEqMul_7 (m : ℕ) (S : Pt (n + 1)) : charPIsLocalRing ((m : ℚ) • single 0 0 1) S = eeImpl (m * S 0 0) := by
  have : ((m : ℚ) • single 0 0 1 : subalgebraInProof_3 (n + 1) ℚ).map (Rat.cast : ℚ → ℂ) = single 0 0 (m : ℂ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.single_apply]
    split_ifs <;> simp
  rw [charPIsLocalRing, this, trace_single_mul, smul_eq_mul]
theorem mulIdentity_22 {R : Type} [Field R] (p q : subringInProof_9 g (n + 1) R) :
    (qᵀ * J (Fin g) R * p) 0 0 = (fun i => q i 0) ⬝ᵥ J (Fin g) R *ᵥ fun i => p i 0 := by
  rw [Matrix.mul_assoc]; rfl
theorem arithmeticActionEqFIff (H : LstSubgroupCondition) {Γ : Subgroup (submoduleAddSubmonoid g)} {f : Pt g → (Fin g → ℂ) → ℂ} (h : ArithmeticActionToRCondition Γ k m (fIff m f))
    {γ : submoduleAddSubmonoid (g + (n + 1))} {γ₀ b κ} (d : ProjectiveVarietiesCondition_5 γ γ₀ b κ) {τ : Pt g} (hτ : τ ∈ pNeEval g) (V : subringInProof_9 g (n + 1) ℝ)
    {s : Pt (n + 1)} (hs : s.IsSymm) : finiteTypeEqSpec m f (arithmeticActionImpl γ.1 (mvPolynomialEqAeval τ V s)) =
      fIff m f (arithmeticActionImpl γ₀.1 τ) (toR (derivationInProof γ₀.1) *ᵥ fun i => V i 0) * eeImpl (m * s 0 0) := by
  have a := colIdentityMemValuationSubring.arithmeticActionMembership H.l2Impl γ₀ hτ
  have evalIdentity : (fun i => matrixInProof_4 (matrixInProof_81 b) i 0) = fun i => ((b i 0 : ℤ) : ℝ) := by funext i; simp [matrixInProof_4, matrixInProof_81]
  have e1 : (fun i => (toR (derivationInProof γ₀.1) * V + matrixInProof_4 (matrixInProof_81 b)) i 0) =
      (toR (derivationInProof γ₀.1) *ᵥ fun i => V i 0) + fun i => ((b i 0 : ℤ) : ℝ) := by rw [← evalIdentity]; rfl
  obtain ⟨x, hx⟩ : ∃ x : ℤ, κ 0 0 = x := by
    have := d.homogeneousComponentEqBind 0 0
    have z : ∀ y : idealMvPowerSeries_2 g → ℚ, y ⬝ᵥ J (Fin g) ℚ *ᵥ y = 0 := fun y => by
      simp [J, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Matrix.neg_mulVec, mul_comm]
    rw [Matrix.sub_apply, Matrix.smul_apply, mulIdentity_22, z, smul_zero, sub_zero] at this
    exact ⟨_, this⟩
  have e2 : mvPolynomialPolynomial_2 (derivationInProof γ₀.1) (matrixInProof_81 b) κ V 0 0 =
      x - subringIdentity (fun i => ((b i 0 : ℤ) : ℝ)) (toR (derivationInProof γ₀.1) *ᵥ fun i => V i 0) := by
    rw [mvPolynomialPolynomial_2, bkImpl, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, mulIdentity_22, mulIdentity_22, evalIdentity]
    change ((κ 0 0 : ℚ) : ℝ) + (2 : ℝ)⁻¹ * (subringIdentity (toR (derivationInProof γ₀.1) *ᵥ fun i => V i 0) _ -
      subringIdentity _ (toR (derivationInProof γ₀.1) *ᵥ fun i => V i 0)) = _
    rw [hx, subringIdentityIdentity_3 (fun i => ((b i 0 : ℤ) : ℝ)), Rat.cast_intCast]; ring
  rw [H.mulMembershipEqToR hτ V hs d, fIffIdentity H f a _ (hs.add (matrixIsSymm_3 (H.isSymmInProof_5 _ _ d.subIsSymm V))), e1, h.2.1 _ a _ fun i => b i 0,
    Matrix.add_apply, matrixInProof_12, Matrix.map_apply, e2, mul_comm (eeImpl _), mul_assoc, ← singleIdentity_9, ← mul_one (eeImpl (m * s 0 0)),
    ← show eeImpl ((m * x : ℤ) : ℂ) = 1 from colIdentityMemValuationSubring.mulEqPow _, ← singleIdentity_9, subringIdentity]
  congr 2; push_cast; ring
theorem singleInProof_45 (H : LstSubgroupCondition) (generalPositionGt : SurjectiveDenSubgroupCondition) {Γ : Subgroup (submoduleAddSubmonoid g)} {f : Pt g → (Fin g → ℂ) → ℂ} (h : SubgroupDifferentiableOnMatrixFrom Γ k m f) :
    SubgroupMatrixDifferentiableOnFrom (hat H Γ (n + 1)) k ((m : ℚ) • single 0 0 1) (finiteTypeEqSpec m f) := by
  have j := (((generalPositionGt g).2 Γ k m f).1 h).2
  refine ⟨(h.holo.comp (f := fun T : Fin (g + (n + 1)) → Fin (g + (n + 1)) → ℂ =>
    (fun i j => T (Fin.castAdd _ i) (Fin.castAdd _ j), fun i => T (Fin.castAdd _ i) (Fin.natAdd g 0)))
    (by fun_prop) fun T t => t.2).mul (by simp only [eeImpl, Matrix.of_apply]; fun_prop), ?_, fun T t S s => ?_,
    fun γ p c c0 => ?_⟩
  · rintro γ ⟨p, γ₁, x, e⟩ T t
    obtain ⟨γ₀, b, κ, d⟩ := H.mulEqSubring p
    obtain rfl : γ₁ = γ₀ := Subtype.ext (e.trans (H.coeffMembershipEqToBlocks d))
    obtain ⟨τ, hτ, V, s, hs, rfl⟩ := H.rep t
    rw [arithmeticActionEqFIff H j d hτ V hs, j.1 _ x τ hτ, H.intermediateFieldIdentity_4 d, H.subIsSymmEq hτ V hs, fIffIdentity H f hτ V hs, mul_assoc]
  · obtain ⟨τ, hτ, V, s', hs, rfl⟩ := H.rep t
    change _ = charPIsLocalRing _ S * _
    rw [← H.addIdentity_49 hτ V hs, fIffIdentity H f hτ V hs, fIffIdentity H f hτ V (hs.add s), singleEqMul_7, Matrix.add_apply, mul_add, singleIdentity_9]
    ring
  · obtain ⟨γ₀, b, κ, d⟩ := H.mulEqSubring p
    obtain ⟨C, hC⟩ := j.2.2 γ₀ c c0
    refine ⟨C, fun T t psImpl => ?_⟩
    have p1 : ((rankLeMinpoly T).map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
      convert psImpl.submatrix (Fin.castAdd (n + 1)) using 1
      ext i j; simp [rankLeMinpoly, Matrix.one_apply]
    have p2 := ((H.maxLeMaxRightMap g _).1 T t).2.2.1.1 ⟨t.1, by simpa using (PosDef.one.smul c0).add_posSemidef psImpl⟩
    obtain ⟨τ, hτ, V, s, hs, rfl⟩ := H.rep t
    rw [H.subIsSymmEq hτ V hs] at p1
    rw [H.sIdentity_12 hτ V hs] at p2
    have p3Impl : 0 < (s 0 0).im := p2.diag_pos (i := 0)
    have primrecGtPair : ‖eeImpl (m * s 0 0)‖ ≤ 1 := by
      have : (2 * Real.pi * I * (m * s 0 0)).re = -(2 * Real.pi * (m * (s 0 0).im)) := by simp
      rw [eeImpl, Complex.norm_exp, this, Real.exp_le_one_iff, neg_nonpos]
      positivity
    rw [arithmeticActionEqFIff H j d hτ V hs, H.intermediateFieldIdentity_4 d, H.subIsSymmEq hτ V hs, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) primrecGtPair).trans (hC τ hτ p1 _)

def succLeRfl (j : Fin n) : Ox (n + 1) := some ⟨(j.succ, j.succ), le_rfl⟩
theorem inlIdentityEqSingle {K : Type} [DivisionRing K] (j : Fin n) : (fun i => (inlIdentity (succLeRfl j) i : K)) = Pi.single j.succ 1 := by
  funext i
  simp only [inlIdentity, succLeRfl, Option.elim, or_self, Pi.single_apply]
  split_ifs <;> simp
theorem succIdentity_19 (j : Fin n) (S : Pt (n + 1)) : charPIsLocalRing (evalGtIdentity (succLeRfl j)) S = ex (S j.succ j.succ / 2) := by
  rw [inlIdentityIdentity_5, inlIdentityEqSingle]; simp
theorem oneIdentity_389 (S : Pt r) : charPIsLocalRing (evalGtIdentity none) S = 1 := by
  rw [show evalGtIdentity none = (0 : subalgebraInProof_3 r ℚ) by ext i j; simp [evalGtIdentity, inlIdentity], oneIdentity_173]
theorem singleIsSymm_2 (t : ℂ) : (t • single 0 0 1 : Pt (n + 1)).IsSymm :=
  Matrix.IsSymm.smul (by rw [Matrix.IsSymm, transpose_single]) t
theorem inrFIffIdentity_3 (generalPositionGt : SurjectiveDenSubgroupCondition) {p : aevalIdentityFromCols g n} (h : p ∈ aevalIdentity_23 g n) : ∃ v, p.2.1 = mapsToIdentity p.1 v ∧
    mvPolynomialPolynomial_3 p = mvPolynomialEqAeval p.1 (comapIffValuation n v) (logLeNatAbs p.2.2 + inrFIff p.1 v • single 0 0 1) ∧ (logLeNatAbs p.2.2 + inrFIff p.1 v • single 0 0 1).IsSymm := by
  obtain ⟨τ, z, y⟩ := p
  obtain ⟨v, rfl⟩ := ((generalPositionGt g).1 τ h.1).1 z
  exact ⟨v, rfl, inrFIffIdentity τ v y, (isSymm_diagonal _).add (singleIsSymm_2 _)⟩
theorem singleInProof_15 (H : LstSubgroupCondition) (generalPositionGt : SurjectiveDenSubgroupCondition) {p : aevalIdentityFromCols g n} (h : p ∈ aevalIdentity_23 g n) : mvPolynomialPolynomial_3 p ∈ detEqUniv g (n + 1) ∧ rankLeMinpoly (mvPolynomialPolynomial_3 p) = p.1 := by
  obtain ⟨v, -, e, s⟩ := inrFIffIdentity_3 generalPositionGt h
  rw [e]; exact ⟨H.zModIff h.1 _ s, H.subIsSymmEq h.1 _ s⟩
theorem spanBoundIdentity_7 (H : LstSubgroupCondition) (b1Impl : B1Impl) (generalPositionGt : SurjectiveDenSubgroupCondition) {p : aevalIdentityFromCols g n} (h : p ∈ aevalIdentity_23 g n) (x : toLexInProof g M) (j : Fin n) :
    co M (mvPolynomialPolynomial_3 p) (succLeRfl j, x) = spanBound M p.1 x * p.2.2 j := by
  obtain ⟨v, -, e, s⟩ := inrFIffIdentity_3 generalPositionGt h
  have t0 := H.zModIff h.1 (0 : subringInProof_9 g (n + 1) ℝ) isSymm_zero
  have pairIdentity := (addIdentity_11 (M := M) b1Impl t0 (none, x)).symm.trans (spanBoundIdentity b1Impl t0 x)
  rw [oneIdentity_389, mul_one, H.morGtEqV h.1 _ isSymm_zero, H.subIsSymmEq h.1 _ isSymm_zero, Matrix.zero_mulVec] at pairIdentity
  have z : comapIffValuation n v *ᵥ Pi.single j.succ 1 = 0 := by funext i; simp [comapIffValuation]
  have w : (logLeNatAbs p.2.2 + inrFIff p.1 v • single 0 0 1 : Pt (n + 1)) j.succ j.succ = log (p.2.2 j) / (Real.pi * I) := by
    simp [logLeNatAbs, (Fin.succ_ne_zero j).symm]
  rw [e, addIdentity_11 b1Impl (H.zModIff h.1 _ s), H.subIsSymmEq h.1 _ s, H.morGtEqV h.1 _ s, H.sIdentity_12 h.1 _ s, inlIdentityEqSingle, z, succIdentity_19, w, pairIdentity]
  congr 1
  rw [ex]
  refine Eq.trans (congrArg exp ?_) (exp_log (h.2 j))
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
theorem inrFIffSingleEq (H : LstSubgroupCondition) (generalPositionGt : SurjectiveDenSubgroupCondition) (f : Pt g → (Fin g → ℂ) → ℂ) {p : aevalIdentityFromCols g n} (h : p ∈ aevalIdentity_23 g n) :
    finiteTypeEqSpec m f (mvPolynomialPolynomial_3 p) = f p.1 p.2.1 := by
  obtain ⟨v, a, e, s⟩ := inrFIffIdentity_3 generalPositionGt h
  have w : (logLeNatAbs p.2.2 + inrFIff p.1 v • single 0 0 1 : Pt (n + 1)) 0 0 = inrFIff p.1 v := by simp [logLeNatAbs]
  rw [e, fIffIdentity H f h.1 _ s, w, a]
  change fIff m f p.1 v * _ = _
  rw [fIff, mul_assoc, ← singleIdentity_9, neg_add_cancel]; simp [eeImpl]
theorem sEqSingle {S : Pt (n + 1)} (h : S ∈ submoduleMatrix_6 ℂ (subInProof_14 n)) : ∃ t : ℂ, S = t • single 0 0 1 := by
  refine (Submodule.mem_span_singleton.1 ((Submodule.span_le (p := Submodule.span ℂ {single 0 0 1})).2 ?_ h)).imp
    fun _ => Eq.symm
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hA
  refine Submodule.mem_span_singleton.2 ⟨q, Matrix.ext fun i j => ?_⟩
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.single_apply]
  split_ifs <;> simp

theorem closedIdentity_7 (H : LstSubgroupCondition) (st : SubgroupOverCondition) (sizeInProof : LieIntegralBoundCondition) (b1Impl : B1Impl) (subringInProof_18 : ValuationConditionDifferentiableOn) (fderivGt : SubringMonomialIsOfFinAdCondition) (generalPositionGt : SurjectiveDenSubgroupCondition) (G : ValuationCondition g M c 𝒯)
    (submoduleInProof_8 : OffMonoBaseVarTData g (n + 1) M 𝒯) (D : distLeAdd g (n + 1) M (subInProof_14 n)) {Γ : Subgroup (submoduleAddSubmonoid g)} {N : ℕ} (inlInr_2 : 0 < N)
    (hN : ∀ γ : submoduleAddSubmonoid g, CoreCondition N γ.1 1 → γ ∈ Γ) (natDegreeBound : N ∣ M) {Φ : aevalIdentityFromCols g n → ℂ} (h : Φ ∈ fromRowsInProof Γ n) :
    F.ClosedImpl (aevalIdentity_23 g n) (F.isHomogeneousIdentity fun p => D.θ (mvPolynomialPolynomial_3 p)) {p ∈ aevalIdentity_23 g n | Φ p = 0} := by
  obtain ⟨k, m, s, f, hf, rfl⟩ := h
  obtain ⟨A, hA⟩ : ∃ A, ∀ α ∈ s, ∀ j, α j ≤ A := ⟨∑ α ∈ s, ∑ j, α j, fun α a j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun α : Fin n → ℕ => ∑ j, α j) (fun _ _ => Nat.zero_le _) a)⟩
  obtain ⟨e, e0, mvPolynomialAddBound⟩ := wt H st G.maxIdentity (θ := co (r := n + 1) M) fun T t x => spanBoundIdentity b1Impl t x
  refine closedInProof_2 (fun _ h => h.1) fun p hp valuationIdentity_7 => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 G.maxIdentity).2.2.2.1 p.1 hp.1)
  obtain ⟨Ψ, hMeanEqIdentity, w⟩ : ∃ Ψ : Pt (g + (n + 1)) → ℂ, (∀ T, Ψ T = ∑ α ∈ s, finiteTypeEqSpec m (f α) T *
      ∏ j, co M T (succLeRfl j, x) ^ α j * co M T (none, x) ^ (A - α j)) ∧ Ψ ∈ submoduleInProof_61 g M (2 * k + n * A) Set.univ := by
    refine ⟨∑ α ∈ s, finiteTypeEqSpec m (f α) * ∏ j, (fun T => co M T (succLeRfl j, x)) ^ α j * (fun T => co M T (none, x)) ^ (A - α j),
      fun T => by simp, Submodule.sum_mem _ fun α a => ?_⟩
    have := (valuationSubringInProof_44 H G (inlInrSubgroup H inlInr_2 hN) (singleInProof_45 H generalPositionGt (hf α a))).mul (valuationSubringInProof_5.inlMemInr Finset.univ fun j =>
      ((valuationSubringGt H b1Impl G submoduleInProof_8 (succLeRfl j, x)).pow (α j)).mul ((valuationSubringGt H b1Impl G submoduleInProof_8 (none, x)).pow (A - α j)))
    rw [show ∑ j, (α j * 1 + (A - α j) * 1) = n * A by simp [hA α a]] at this
    exact this.submoduleSubmodule trivial
  have sc : ∀ (t : ℂ) (α : Fin n → ℕ), α ∈ s → ∀ (y : Fin n → ℂ) (u : ℂ),
      ∏ j, (t * y j) ^ α j * (t * u) ^ (A - α j) = t ^ (n * A) * ∏ j, y j ^ α j * u ^ (A - α j) := fun t α a y u => by
    rw [mul_comm n, pow_mul, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (hA α a j)]
  have c1 := closedIdentity_2 b1Impl subringInProof_18 G submoduleInProof_8 (powMemSubmodule_4 univGt_2 (d := 0) w e) fun T t T' t' u hu => by
    obtain ⟨y, hy⟩ := (submoduleInProof_8.off T' t').2 none
    obtain ⟨δ, a, rfl⟩ := submoduleInProof_8.sep T t T' t' ⟨u, fun z => hy (by rw [hu, z, zero_smul]; rfl), hu⟩
    have k1Impl : Ψ (arithmeticActionImpl δ.1 T) = (den δ.1 T).det ^ k * u ^ (n * A) * Ψ T := by
      rw [hMeanEqIdentity, hMeanEqIdentity, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α b => ?_
      simp only [hu, Pi.smul_apply, smul_eq_mul]
      rw [sc u α b, (singleInProof_45 H generalPositionGt (hf α b)).inv δ (subgroupLeAdd H submoduleInProof_8 hN natDegreeBound a) T t]; ring
    rw [Pi.pow_apply, Pi.pow_apply, k1Impl, mul_pow, mul_pow, ← pow_mul, mul_comm k, pow_mul,
      ← mvPolynomialAddBound δ ((submoduleInProof_8.mem δ).1 a).1 ((submoduleInProof_8.mem δ).1 a).2 T t u hu]
    ring
  have q := ((fderivGt g _ M c 𝒯 G _ D).2.1 ⊤).2.1 {T ∈ detEqUniv g (n + 1) | (Ψ ^ e) T = 0}
  rw [Subfield.coe_top] at q
  have c2 := transitionMapImpl (σ := mvPolynomialPolynomial_3) (fun p h => (singleInProof_15 H generalPositionGt h).1) (q.2 ⟨c1, fun T t => by
    rw [(((sizeInProof g _).2.2 T t.1).2.2.2.2.2 _ D.symm).2.2.2]
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨u, rfl⟩ := sEqSingle hS
    have k1Impl : Ψ (T + distBound_6 g (u • single 0 0 1)) =
        charPIsLocalRing (r := n + 1) ((m : ℚ) • single 0 0 1) (u • single 0 0 1) * Ψ T := by
      have a : ∀ j, co M (T + distBound_6 g (u • single 0 0 1)) (succLeRfl j, x) = co M T (succLeRfl j, x) := fun j => by
        rw [(valuationSubringGt H b1Impl G submoduleInProof_8 (succLeRfl j, x)).idx T t.1 _ (singleIsSymm_2 u), succIdentity_19]
        simp [ex, (Fin.succ_ne_zero j).symm]
      have b : co M (T + distBound_6 g (u • single 0 0 1)) (none, x) = co M T (none, x) := by
        rw [(valuationSubringGt H b1Impl G submoduleInProof_8 (none, x)).idx T t.1 _ (singleIsSymm_2 u), oneIdentity_389, one_mul]
      rw [hMeanEqIdentity, hMeanEqIdentity, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α y => ?_
      simp only [a, b]
      rw [(singleInProof_45 H generalPositionGt (hf α y)).index T t.1 _ (singleIsSymm_2 u), mul_assoc]; rfl
    refine ⟨(H.arithmeticActionIdentity_3 t.1 (singleIsSymm_2 u)).1, ?_⟩
    rw [Pi.pow_apply, k1Impl, mul_pow]
    exact mul_eq_zero_of_right _ t.2⟩)
  have ev : ∀ p ∈ aevalIdentity_23 g n, Ψ (mvPolynomialPolynomial_3 p) = spanBound M p.1 x ^ (n * A) * ∑ α ∈ s, f α p.1 p.2.1 * ∏ j, p.2.2 j ^ α j :=
    fun p h => by
      rw [hMeanEqIdentity, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α a => ?_
      have := sc (spanBound M p.1 x) α a p.2.2 1
      simp only [mul_one, one_pow] at this
      simp only [spanBoundIdentity_7 H b1Impl generalPositionGt h, spanBoundIdentity b1Impl (singleInProof_15 H generalPositionGt h).1, (singleInProof_15 H generalPositionGt h).2]
      rw [this, inrFIffSingleEq H generalPositionGt _ h]; ring
  obtain ⟨φ, a, b, d⟩ := valueNeZero_41 c2 hp fun z => valuationIdentity_7 ⟨hp, by
    have := z.2.2
    rw [Pi.pow_apply, ev p hp] at this
    exact (mul_eq_zero.1 (pow_eq_zero_iff e0.ne' |>.1 this)).resolve_left (pow_ne_zero _ hx)⟩
  refine ⟨φ, a, fun t ht => b t ⟨ht.1, (singleInProof_15 H generalPositionGt ht.1).1, ?_⟩, d⟩
  have z : ∑ α ∈ s, f α t.1 t.2.1 * ∏ j, t.2.2 j ^ α j = 0 := ht.2
  rw [Pi.pow_apply, ev t ht.1, z, mul_zero, zero_pow e0.ne']

end OptimalSubvarieties.JacobiForms
