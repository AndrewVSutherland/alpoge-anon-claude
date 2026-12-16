import P.PureShimuraVarieties.LieLattices.LieTop
import P.PureShimuraVarieties.AdelicGaloisAction.Split

set_option autoImplicit false
noncomputable section
namespace PureShimura.Top.LieFibTheory
open MvPolynomial Module Matrix PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)

theorem mvPolynomialIdentity_11 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (a : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [a.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

def HsImpl {κ : Type} (k : dualNumber) (η : ℝ) (x : κ → ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ ∀ i, s * x i ∈ k ∧ IsIntegral ℤ (s * x i) ∧
  ∀ σ : ℂ ≃+* ℂ, ‖σ (s * x i)‖ ≤ Real.exp η

section
variable {A A' B κ κ' : Type} {X₁ : Set A} {X₂ : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {𝒯 : Finset (Finset κ)}
  {finiteSet : Finset (Finset κ')} {π : B → A} {π' : B → A'} {W : Set B}
def mvPolynomialPolynomial_3 (p : κ → ℂ) (q : κ' → ℂ) (i : κ × κ') : ℂ := p i.1 * q i.2
def addSubgroupLam (φ : B → κ → ℂ) (W : Set B) (x : κ → ℂ) : Prop :=
  ∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ W, eval (φ τ) P = 0) → eval x P = 0
theorem addSubgroupLam.smul {φ : B → κ → ℂ} {x : κ → ℂ} (h : addSubgroupLam φ W x) (s : ℂ) : addSubgroupLam φ W (s • x) := fun k P a b => by
  rw [mvPolynomialIdentity_11 a, h k P a b, mul_zero]
theorem powIdentity_23 (s s' : ℂ) (p : κ → ℂ) (q : κ' → ℂ) : mvPolynomialPolynomial_3 (s • p) (s' • q) = (s * s') • mvPolynomialPolynomial_3 p q :=
  funext fun _ => mul_mul_mul_comm _ _ _ _

theorem chartImpl (fib : IdealMvPolynomialCondition_3) [Fintype κ] [Fintype κ'] (m : SiegelModularVarieties.F.ModelInProof X₁ θ 𝒯) (m' : SiegelModularVarieties.F.ModelInProof X₂ θ' finiteSet)
    (hW : ∀ τ ∈ W, π τ ∈ X₁ ∧ π' τ ∈ X₂) (differentiableOnGtEval : SiegelModularVarieties.F.MvPolynomialIsHomogeneousCondition_9 (fun τ => mvPolynomialPolynomial_3 (θ (π τ)) (θ' (π' τ))) AlgebraicNumbersImpl W)
    (cn : ∀ x ∈ X₁, {x' ∈ X₂ | addSubgroupLam (fun τ => mvPolynomialPolynomial_3 (θ (π τ)) (θ' (π' τ))) W (mvPolynomialPolynomial_3 (θ x) (θ' x'))}.Countable)
    (c₀ : κ) (c₁ : κ') (T : 𝒯) (T' : finiteSet) : ∃ c : ℕ, ∀ τ ∈ W, ∀ (k : dualNumber) η, θ (π τ) c₀ ≠ 0 → θ' (π' τ) c₁ ≠ 0 →
      ∏ i ∈ T.1, θ (π τ) i ≠ 0 → ∏ i ∈ T'.1, θ' (π' τ) i ≠ 0 → FiniteDimensional ℚ k → 0 ≤ η → HsImpl k η (θ (π τ)) →
      ∃ k' : dualNumber, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ HsImpl k' (c * (η + 1)) (θ' (π' τ)) := by
  generalize hφ : (fun τ => mvPolynomialPolynomial_3 (θ (π τ)) (θ' (π' τ))) = φ at differentiableOnGtEval cn
  let Y : (κ → ℂ) → (Option κ' → ℂ) → Prop := fun p q => q (some c₁) = 1 ∧
    q none * (p c₀ * (∏ i ∈ T.1, p i) * ∏ j ∈ T'.1, q (some j)) = 1 ∧ addSubgroupLam φ W (mvPolynomialPolynomial_3 p (q ∘ some))
  let F : (κ → ℂ) → A' → Option κ' → ℂ := fun p x' o =>
    o.elim (p c₀ * (∏ i ∈ T.1, p i) * ∏ j ∈ T'.1, θ' x' j / θ' x' c₁)⁻¹ fun j => θ' x' j / θ' x' c₁
  have ev : ∀ {τ : Type} (x : τ → ℂ) (g : MvPolynomial τ AlgebraicNumbersImpl), eval x (map (algebraMap AlgebraicNumbersImpl ℂ) g) = aeval x g :=
    fun x g => eval_map _ _ _
  have cl : ∀ p q, (∀ g : MvPolynomial (κ ⊕ Option κ') AlgebraicNumbersImpl, (∀ p q, Y p q → aeval (Sum.elim p q) g = 0) →
      aeval (Sum.elim p q) g = 0) → Y p q := fun p q h => by
    refine ⟨?_, ?_, fun k P a b => ?_⟩
    · have := h (X (.inr (some c₁)) - 1)
      simp only [map_sub, aeval_X, map_one, sub_eq_zero] at this
      exact this fun p q y => y.1
    · have := h (X (.inr none) * (X (.inl c₀) * (∏ i ∈ T.1, X (.inl i)) * ∏ j ∈ T'.1, X (.inr (some j))) - 1)
      simp only [map_sub, map_mul, map_prod, aeval_X, map_one, sub_eq_zero] at this
      exact this fun p q y => y.2.1
    · refine (Submodule.span_le (p := LinearMap.ker (aeval (mvPolynomialPolynomial_3 p (q ∘ some))).toLinearMap)).2 ?_ (differentiableOnGtEval k P a b)
      rintro Q ⟨q1Impl, q2Impl, q3Impl⟩
      obtain ⟨Q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap AlgebraicNumbersImpl ℂ) (x := Q)).2 fun c hc => by
        obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 hc
        exact ⟨⟨_, q2Impl μ⟩, rfl⟩
      have e : ∀ (p : κ → ℂ) (q : Option κ' → ℂ), aeval (Sum.elim p q) (bind₁ (fun i : κ × κ' =>
          (X (.inl i.1) * X (.inr (some i.2)) : MvPolynomial (κ ⊕ Option κ') AlgebraicNumbersImpl)) Q) =
            eval (mvPolynomialPolynomial_3 p (q ∘ some)) (map (algebraMap AlgebraicNumbersImpl ℂ) Q) := fun p q => by
        rw [aeval_bind₁, ev]
        exact congrArg (aeval · Q) (funext fun i => by simp [mvPolynomialPolynomial_3])
      exact (e p q).symm.trans (h _ fun p q y => (e p q).trans (y.2.2 k _ q1Impl q3Impl))
  have im : ∀ p q, Y p q → (∃ x ∈ X₁, IdealIndRenameBindData (θ x) p) ∧ ∃ x' ∈ X₂, IdealIndRenameBindData (θ' x') (q ∘ some) := fun p q ⟨y1Impl, y2, hRLeY⟩ => by
    obtain ⟨a, a3⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one y2)
    obtain ⟨a1, a2⟩ := mul_ne_zero_iff.1 a
    refine ⟨m.image p (fun e => a1 (congrFun e c₀)) ⟨T, T.2, a2⟩ fun k P a b => ?_,
      m'.image _ (fun e => one_ne_zero (y1Impl.symm.trans (congrFun e c₁))) ⟨T', T'.2, a3⟩ fun k P a b => ?_⟩
    · have e : ∀ (p : κ → ℂ) (q : κ' → ℂ), eval (mvPolynomialPolynomial_3 p q) (rename (·, c₁) P) = q c₁ ^ k * eval p P := fun p q => by
        rw [eval_rename, ← mvPolynomialIdentity_11 a]
        exact congrArg (eval · P) (funext fun i => mul_comm _ _)
      have := hRLeY k _ (a.rename_isHomogeneous (f := (·, c₁))) fun τ h => by
        simp only [← hφ, e, b _ (hW τ h).1, mul_zero]
      rwa [e, Function.comp, y1Impl, one_pow, one_mul] at this
    · have e : ∀ (p : κ → ℂ) (q : κ' → ℂ), eval (mvPolynomialPolynomial_3 p q) (rename (c₀, ·) P) = p c₀ ^ k * eval q P := fun p q => by
        rw [eval_rename, ← mvPolynomialIdentity_11 a]
        rfl
      have := hRLeY k _ (a.rename_isHomogeneous (f := (c₀, ·))) fun τ h => by
        simp only [← hφ, e, b _ (hW τ h).2, mul_zero]
      rwa [e, mul_eq_zero_iff_left (pow_ne_zero k a1)] at this
  obtain ⟨c, hc⟩ := fib κ (Option κ') (map (algebraMap AlgebraicNumbersImpl ℂ) '' {g | ∀ p q, Y p q → aeval (Sum.elim p q) g = 0})
    (by rintro _ ⟨g, -, rfl⟩ μ; rw [coeff_map]; exact mem_algebraicClosure_iff.1 (g.coeff μ).2) fun p => by
      refine Set.Countable.mono (s₂ := {q | Y p q}) (fun q h => cl p q fun g hg => (ev _ g).symm.trans (h _ ⟨g, hg, rfl⟩)) ?_
      obtain e | ⟨q₀, y₀⟩ := {q | Y p q}.eq_empty_or_nonempty
      · exact e ▸ Set.countable_empty
      obtain ⟨x, hx, s, s0, rfl⟩ := (im p q₀ y₀).1
      refine ((cn x hx).image (F (s • θ x))).mono fun q y => ?_
      obtain ⟨x', hx', b⟩ := (im _ q y).2
      have e : ∀ j, θ' x' j / θ' x' c₁ = q (some j) := fun j => (mulDivMulLeftMulNeZeroIffLeftEq b j c₁).symm.trans (by
        rw [Function.comp, Function.comp, y.1, div_one])
      obtain ⟨s', s1, b⟩ := b
      have := y.2.2.smul (s * s')⁻¹
      rw [b, powIdentity_23, inv_smul_smul₀ (mul_ne_zero s0 s1)] at this
      refine ⟨x', ⟨hx', this⟩, funext ?_⟩
      rintro (_ | j)
      · simp only [F, e, Option.elim]
        exact (eq_inv_of_mul_eq_one_left y.2.1).symm
      · exact e j
  refine ⟨c, fun τ h k η a1 a2 a3 a4Impl fkImpl h0 ⟨s, s0, hs⟩ => ?_⟩
  have y : Y (s • θ (π τ)) (F (s • θ (π τ)) (π' τ)) := by
    refine ⟨div_self a2, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero s0 a1) (Finset.prod_ne_zero_iff.2 fun i hi =>
      mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 a3 i hi))) (Finset.prod_ne_zero_iff.2 fun i hi =>
        div_ne_zero (Finset.prod_ne_zero_iff.1 a4Impl i hi) a2)), ?_⟩
    rw [show F (s • θ (π τ)) (π' τ) ∘ some = (θ' (π' τ) c₁)⁻¹ • θ' (π' τ) from funext fun j => div_eq_inv_mul _ _, powIdentity_23]
    exact addSubgroupLam.smul (fun k P _ b => by simpa only [← hφ] using b τ h) _
  obtain ⟨k', s', b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ := hc _ _ k 1 η (by rintro _ ⟨g, hg, rfl⟩; exact (ev _ g).trans (hg _ _ y)) fkImpl
    one_ne_zero h0 (by
      rintro (_ | i) <;> rw [one_mul]
      · exact ⟨one_mem k, isIntegral_one, fun σ => by simpa using h0⟩
      · exact hs i)
  refine ⟨k', b1Impl, b2Impl, b3Impl, s' / θ' (π' τ) c₁, div_ne_zero b4Impl a2, fun j => ?_⟩
  rw [div_mul_comm, mul_comm]
  exact pointSubmoduleLePow (some (some j))

theorem sMemEval (fib : IdealMvPolynomialCondition_3) [Fintype κ] [Fintype κ'] (m : SiegelModularVarieties.F.ModelInProof X₁ θ 𝒯) (m' : SiegelModularVarieties.F.ModelInProof X₂ θ' finiteSet)
    (hW : ∀ τ ∈ W, π τ ∈ X₁ ∧ π' τ ∈ X₂) (differentiableOnGtEval : SiegelModularVarieties.F.MvPolynomialIsHomogeneousCondition_9 (fun τ => mvPolynomialPolynomial_3 (θ (π τ)) (θ' (π' τ))) AlgebraicNumbersImpl W)
    (cn : ∀ x ∈ X₁, {x' ∈ X₂ | addSubgroupLam (fun τ => mvPolynomialPolynomial_3 (θ (π τ)) (θ' (π' τ))) W (mvPolynomialPolynomial_3 (θ x) (θ' x'))}.Countable) :
    ∃ c : ℕ, ∀ τ ∈ W, ∀ (k : dualNumber) η, FiniteDimensional ℚ k → 0 ≤ η → HsImpl k η (θ (π τ)) →
      ∃ k' : dualNumber, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ HsImpl k' (c * (η + 1)) (θ' (π' τ)) := by
  choose c hc using fun t : κ × κ' × 𝒯 × finiteSet => chartImpl fib m m' hW differentiableOnGtEval cn t.1 t.2.1 t.2.2.1 t.2.2.2
  refine ⟨Finset.univ.sup c, fun τ h k η fkImpl h0 hs => ?_⟩
  obtain ⟨c₀, a1⟩ := Function.ne_iff.1 (m.ne _ (hW τ h).1)
  obtain ⟨c₁, a2⟩ := Function.ne_iff.1 (m'.ne _ (hW τ h).2)
  obtain ⟨T, t, a3⟩ := m.aevalIdentity_3 _ (hW τ h).1
  obtain ⟨T', t', a4Impl⟩ := m'.aevalIdentity_3 _ (hW τ h).2
  obtain ⟨k', b1Impl, b2Impl, b3Impl, s, s0, b4Impl⟩ := hc (c₀, c₁, ⟨T, t⟩, ⟨T', t'⟩) τ h k η a1 a2 a3 a4Impl fkImpl h0 hs
  have l := Finset.le_sup (f := c) (Finset.mem_univ (c₀, c₁, ⟨T, t⟩, ⟨T', t'⟩))
  exact ⟨k', b1Impl, b2Impl, b3Impl.trans (Nat.mul_le_mul_right _ l), s, s0, fun i => ⟨(b4Impl i).1, (b4Impl i).2.1, fun σ =>
    ((b4Impl i).2.2 σ).trans (by gcongr)⟩⟩
end

variable {D D' E : Dt} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n)
theorem aMemCen_2 {y : MatrixMvPolynomialCondition D.n ℝ} {a : MatrixMvPolynomialCondition D.n ℚ} (e : HdImpl D y a) : a ∈ D.cenImpl (D.subDep y) := cenIff.2 fun x hx => by
  have s : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun z (b : ad D.L ℚ a *ᵥ z = 0) w (c : ad D.L ℚ a *ᵥ w = 0) =>
    show ad D.L ℚ a *ᵥ ad D.L ℚ z *ᵥ w = 0 by rw [arithmeticEqMvPolynomial, b, c, valueEqZero, zero_mulVec, mulVec_zero, add_zero]
  have m : y ∈ submoduleInProof_2 (LinearMap.ker (ad D.L ℚ a).mulVecLin) := toRMemSubmodule.2 fun φ => show ad D.L ℚ a *ᵥ (φ ∘ y) = 0 by
    rw [mulVecDotProductEq, ← matrixIdentityMapNegEq, show ad D.L ℝ y *ᵥ isAdicCompleteIdeal a = 0 from e, neg_eq_zero]
    exact funext fun _ => φ.map_zero
  have l : D.subDep y ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin := sInf_le ⟨s, m⟩
  rw [mulVecDotProductEq, show ad D.L ℚ a *ᵥ x = 0 from l hx, neg_zero]

theorem submoduleLePow (x a : MatrixMvPolynomialCondition D.n ℝ) (x' a' : MatrixMvPolynomialCondition D'.n ℝ) : degreeOfEqMinpoly e x x' - degreeOfEqMinpoly e a a' = degreeOfEqMinpoly e (x - a) (x' - a') := funext fun i => by
  simp only [degreeOfEqMinpoly, Pi.sub_apply, Function.comp]
  cases e.symm i <;> rfl
theorem inlIdentity_8 (x : MatrixMvPolynomialCondition D.n ℝ) (x' : MatrixMvPolynomialCondition D'.n ℝ) : (fun i => degreeOfEqMinpoly e x x' (e (.inl i))) = x := funext fun i => by simp [degreeOfEqMinpoly]
theorem inrIdentity_3 (x : MatrixMvPolynomialCondition D.n ℝ) (x' : MatrixMvPolynomialCondition D'.n ℝ) : (fun i => degreeOfEqMinpoly e x x' (e (.inr i))) = x' := funext fun i => by simp [degreeOfEqMinpoly]
theorem inlEqW (w : MatrixMvPolynomialCondition E.n ℝ) : degreeOfEqMinpoly e (fun i => w (e (.inl i))) (fun i => w (e (.inr i))) = w := funext fun i => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [degreeOfEqMinpoly]
theorem arithmeticActionIdentity_36 {γ : memPts E.n} {a : memPts D.n} {b : memPts D'.n} (h : γ.1 = fromBlocksIdentity e a.1 b.1) (x : MatrixMvPolynomialCondition D.n ℝ) (x' : MatrixMvPolynomialCondition D'.n ℝ) :
    arithmeticAction γ (degreeOfEqMinpoly e x x') = degreeOfEqMinpoly e (arithmeticAction a x) (arithmeticAction b x') := funext fun i => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [arithmeticAction, h, fromBlocksIdentity, degreeOfEqMinpoly, mulVec, dotProduct, ← e.sum_comp]

variable {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : MatrixMvPolynomialCondition D'.n ℝ}
theorem matrixSubalgebra (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (cenImpl : ad D'.L ℝ z * matrixInProof_4 α = 0 ∧ D'.aevalEqPolynomial (D'.subDep z) = ⊥)
    {y₁ : MatrixMvPolynomialCondition D.n ℝ} (cm : D.FiniteDimensionalStarCondition y₁) (mem : matrixInProof_4 α *ᵥ y₁ + z ∈ D'.X) {U : CoeffConstantZeroCondition D.n} (tiImpl : D.valuationPrimes U y₁) :
    D'.FiniteDimensionalStarCondition (matrixInProof_4 α *ᵥ y₁ + z) ∧ subalgebraInProof_9 D D' U α y₁ (matrixInProof_4 α *ᵥ y₁ + z) := by
  have colIdentity : ∀ x x', α *ᵥ ad D.L ℚ x *ᵥ x' = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := fun x x' => by
    rw [mulVec_mulVec, lie, mulVec_mulVec]
  have hz : ∀ x, HdImpl D' z (α *ᵥ x) := fun x => by rw [HdImpl, ← matrixIdentity_8, mulVec_mulVec, cenImpl.1, zero_mulVec]
  have differentiableOnIdentity : ∀ a ∈ (D.subDep y₁).map α.mulVecLin ⊔ D'.subDep z, ∀ b ∈ (D.subDep y₁).map α.mulVecLin ⊔ D'.subDep z,
      ad D'.L ℚ a *ᵥ b = 0 := fun a ha b hb => by
    obtain ⟨_, ⟨a, a1, rfl⟩, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨_, ⟨b, b1Impl, rfl⟩, b', b2Impl, rfl⟩ := Submodule.mem_sup.1 hb
    rw [mulVecLin_apply, mulVecLin_apply, addIdentity_2, add_mulVec, mulVec_add, mulVec_add, ← colIdentity, cenIff.1 (iffSubmoduleMemBot.1 cm.2 b1Impl) a a1,
      mulVecDotProductEq _ b', cenIff.1 (aMemCen_2 (hz a)) b' b2Impl, cenIff.1 (aMemCen_2 (hz b)) a' a2, cenIff.1 (iffSubmoduleMemBot.1 cenImpl.2 b2Impl) a' a2]
    simp
  have l : D'.subDep (matrixInProof_4 α *ᵥ y₁ + z) ≤ (D.subDep y₁).map α.mulVecLin ⊔ D'.subDep z := by
    refine sInf_le ⟨fun a ha b hb => ?_, ?_⟩
    · rw [differentiableOnIdentity a ha b hb]
      exact zero_mem _
    · rw [submoduleIdentity_9, submoduleIdentity_3]
      exact Submodule.add_mem_sup ⟨y₁, (subDep_2 cm.1).2.2, rfl⟩ (submoduleIff_9.2 fun _ => And.right)
  refine ⟨⟨mem, iffSubmoduleMemBot.2 fun b hb => cenIff.2 fun a ha => differentiableOnIdentity a (l ha) b (l hb)⟩, tiImpl, mem, fun x _ => ⟨fun x' _ => colIdentity x x', ?_⟩⟩
  rw [addIdentity_2, add_mulVec, show ad D'.L ℝ z *ᵥ _ = 0 from hz x, add_zero, mulVecDotProductEq, matrixIdentity_12, mulVec_mulVec, ← mulIdentity_4, ← lie,
    mulIdentity_4, ← mulVec_mulVec, ← matrixIdentity_12, mulVecDotProductEq (isAdicCompleteIdeal x), mulVec_neg, neg_neg]

theorem detLogIff (lp : SubMembershipMemPtsCondition) (valuationLtOne_3 : SubgroupZModCondition_2 e) {U : CoeffConstantZeroCondition D.n} {G : CoeffConstantZeroCondition E.n} (hSubmoduleIff : ∀ x x', degreeOfEqMinpoly e x x' ∈ submoduleInProof_2 G ↔ x ∈ submoduleInProof_2 U ∧ x' = matrixInProof_4 α *ᵥ x)
    (y₁ x : MatrixMvPolynomialCondition D.n ℝ) : {x' | degreeOfEqMinpoly e x x' ∈ fixedFieldMemIcc (E.subMembership 3) (E.submoduleSubmodule G (degreeOfEqMinpoly e y₁ (matrixInProof_4 α *ᵥ y₁ + z)))}.Countable := by
  have : ∀ n, Countable (memPts n) := fun n =>
    have : Countable (FlipCondition n ℤ) := inferInstanceAs (Countable (Fin n → Fin n → ℤ))
    Units.val_injective.countable
  refine (Set.countable_range fun g : memPts D.n × memPts D'.n => arithmeticAction g.2 (matrixInProof_4 α *ᵥ arithmeticAction g.1 x + z)).mono ?_
  rintro x' ⟨γ, hγ, w, ⟨-, hw⟩, g⟩
  obtain ⟨a, -, b, -, g'⟩ := ((lp D D' E e valuationLtOne_3).1 3 γ dvd_rfl).1 hγ
  obtain ⟨w, w', rfl⟩ : ∃ a b, degreeOfEqMinpoly e a b = w := ⟨_, _, inlEqW e w⟩
  rw [submoduleLePow, hSubmoduleIff, mulVec_sub, sub_eq_iff_eq_add, ← add_assoc, sub_add_cancel] at hw
  rw [arithmeticActionIdentity_36 e g', hw.2] at g
  have g1 := congrArg (fun w i => w (e (.inl i))) g
  have g2 := congrArg (fun w i => w (e (.inr i))) g
  simp only [inlIdentity_8, inrIdentity_3] at g1 g2
  refine ⟨(a⁻¹, b), ?_⟩
  simp only [g1, g2, ← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval]

theorem inlIdentity_62 {κ κ' : Type} (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (θ' : MatrixMvPolynomialCondition D'.n ℝ → κ' → ℂ) :
    intermediateFieldIdentity e θ θ' = fun w => mvPolynomialPolynomial_3 (θ fun i => w (e (.inl i))) (θ' fun i => w (e (.inr i))) := rfl

end PureShimura.Top.LieFibTheory
