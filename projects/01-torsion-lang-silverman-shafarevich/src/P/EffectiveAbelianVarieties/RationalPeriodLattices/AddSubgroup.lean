import P.EffectiveAbelianVarieties.RationalPeriodLattices.Submodule
import P.EffectiveAbelianVarieties.RationalPeriodLattices.MatrixAddSubgroupCondition
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ExistsDotProduct

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition ChartsAndUniformization Matrix

def addSubgroupInProof_34 {E : Type} [AddCommGroup E] {S : Set (E → ℂ)} (neg : ∀ F ∈ S, (fun a => F (-a)) ∈ S) (M : AddSubgroup E) :
    AddSubgroup E where
  carrier := {y | ∀ F ∈ S, ∀ x, (∀ m ∈ M, F (x + m) = 0) → F (x + y) = 0}
  zero_mem' _ _ _ h := h 0 M.zero_mem
  add_mem' {y y'} hy hy' F hF x h := by
    rw [← add_assoc]
    refine hy' F hF _ fun m hm => ?_
    rw [add_right_comm]
    exact hy F hF _ fun m' hm' => (add_assoc x m m').symm ▸ h _ (M.add_mem hm hm')
  neg_mem' {y} hy F hF x h := by
    simpa [add_comm] using hy _ (neg F hF) (-x) fun m hm => by simpa [add_comm] using h _ (M.neg_mem hm)

variable {g k q r N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F F' G : V (Fin g) → ℂ}

theorem WittVectorMvPolynomialCondition.evalIff (h : WittVectorMvPolynomialCondition N Ω (r ^ 2) F) (r₀ : r ≠ 0) :
    WittVectorMvPolynomialCondition (r * N) Ω 1 fun a => F ((r : ℝ)⁻¹ • a) := by
  have r₁ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  obtain ⟨f, f₁, f₂⟩ := h.differentiableAtGtTop
  refine ⟨⟨fun z => f ((r : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [f₂, smulFstSmulSndEq, Prod.smul_fst, symEq_2, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · rw [← congrFun (h.period l) _]
    simp only [algebraicIndependentEqZero, smul_add, symIdentity, symIdentity_3, smul_smul, Nat.cast_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)]
    push_cast
    congr 2
    field_simp

theorem WittVectorMvPolynomialCondition.addGt_65 (h : subringMvPolynomial Ω) (hF : WittVectorMvPolynomialCondition N Ω q F) (hG : WittVectorMvPolynomialCondition N Ω q G) (x : V (Fin g)) :
    WittVectorMvPolynomialCondition N Ω (q + q) fun a => F (x + a) * G (-x + a) := by
  have zero {F} (hF : OpensDifferentiableAtToMulData Ω q F) : WittVectorMvPolynomialCondition 0 Ω q F := ⟨hF, fun l => funext fun a => by simp [algebraicIndependentEqZero, sym, ex]⟩
  refine ⟨?_, fun l => funext fun a => ?_⟩
  · convert ((zero (hF.differentiableAtGtTop.algebraicIndependentEqZero h x)).mul (zero (hG.differentiableAtGtTop.algebraicIndependentEqZero h (-x)))).differentiableAtGtTop using 2 with a
    simp only [Pi.mul_apply, algebraicIndependentEqZero, add_comm a]
    rw [mul_mul_mul_comm, ← addEqMul, symIdentity_10]
    simp [oneIdentity]
  · rw [← congrFun (hF.period l) _, ← congrFun (hG.period l) _]
    simp only [algebraicIndependentEqZero, add_assoc]
    rw [mul_mul_mul_comm, ← addEqMul, symIdentity_7, symIdentity_7, symIdentity_4 _ (-x), symIdentity_10, symIdentity_4 x]
    push_cast
    congr 2
    ring

theorem WittVectorMvPolynomialCondition.pderivEqAeval (h : subringMvPolynomial Ω) (hN : Even N) (N₀ : N ≠ 0) (hF : WittVectorMvPolynomialCondition N Ω 1 F) (x y : V (Fin g)) :
    ∃ u : V (Fin g) → ℂ, u y ≠ 0 ∧ WittVectorMvPolynomialCondition (2 * N) Ω 1 fun a => F (x + (2 : ℝ)⁻¹ • a) * u a := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (valuationIdentityNeZero h hN N₀ (-x + (2 : ℝ)⁻¹ • y))
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (valuationIdentityNeZero h hN N₀ ((2 : ℝ)⁻¹ • y))
  refine ⟨fun a => valuationIdentity_4 N Ω (-x + (2 : ℝ)⁻¹ • a) b * valuationIdentity_4 N Ω ((2 : ℝ)⁻¹ • a) c ^ 2,
    mul_ne_zero hb (pow_ne_zero 2 hc), ?_⟩
  simpa [mul_assoc] using WittVectorMvPolynomialCondition.evalIff (r := 2)
    ((hF.addGt_65 h (valuationIdentityGt h hN b) x).mul ((valuationIdentityGt h hN c).pow 2)) two_ne_zero

def toFunMapAdd : ZmultiplesCarrier (Fin g) →ₗ[ℚ] V (Fin g) where
  toFun := existsEncArr
  map_add' a b := by ext <;> simp [existsEncArr]
  map_smul' t a := by ext <;> simp [existsEncArr, Rat.smul_def]

theorem valueEqZero_117 {e : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : ∀ l, IsRat (e (weierstrassPIdentity l))) :
    ∃ p : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g), ∀ a, existsEncArr (p a) = e (existsEncArr a) := by
  have key (a) : (e.restrictScalars ℚ ∘ₗ toFunMapAdd) a ∈ LinearMap.range toFunMapAdd := by
    obtain ⟨m, m₀, hm⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    obtain ⟨l, hl⟩ := PadicAlgClRingAutTheory.submoduleIff_7.1 hm
    obtain ⟨b, hb⟩ := PadicAlgClRingAutTheory.xIdentity_7 (h l)
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 m₀ : (m : ℚ) ≠ 0), ← map_smul, Nat.cast_smul_eq_nsmul]
    exact ⟨b, hb.trans (congrArg e hl.symm)⟩
  exact ⟨(LinearEquiv.ofInjective toFunMapAdd PadicAlgClRingAutTheory.injectiveInProof_20).symm.toLinearMap ∘ₗ LinearMap.codRestrict _ _ key,
    fun a => LinearEquiv.ofInjective_symm_apply (f := toFunMapAdd) (h := PadicAlgClRingAutTheory.injectiveInProof_20) _⟩

variable {L : AddSubgroup (ZmultiplesCarrier (Fin g))}

theorem ActionCondition.differentiableIdNegGt (h : ActionCondition Ω L q F) : ActionCondition Ω L q fun a => F (-a) := by
  obtain ⟨f, f₁, f₂⟩ := h.1
  refine ⟨⟨fun z => f (-z), f₁.comp differentiable_id.neg, fun a => ?_⟩, fun l hl => funext fun a => ?_⟩
  · simp only [f₂, fstNegSndNegEq, Prod.fst_neg, symEq_4, neg_dotProduct, dotProduct_neg, neg_neg]
  · rw [← congrFun (h.2 _ (neg_mem hl)) _, show existsEncArr (-l) = -existsEncArr l from map_neg toFunMapAdd l]
    simp only [algebraicIndependentEqZero, neg_add, symIdentity_10, symIdentity_4 _ (-a), ← symIdentity_4]

namespace SubgroupRingAutMatrixActionData

variable {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {σ : Γ} {a a' : ZmultiplesCarrier (Fin g)}

theorem iffLatticeQuotientAddGroup (h' : ActionCondition X.Ω X.lattice q F') (c : ActionCondition_2 σ.1 (X.action σ) F F')
    (e : X.action σ a = a') : F' (existsEncArr a') = 0 ↔ F (existsEncArr a) = 0 := by
  obtain ⟨n, n₀, hn⟩ := c a
  obtain ⟨b, hb⟩ := X.relativeInequalityAtGtInl σ n₀ a
  have hl : -b + a' ∈ X.lattice :=
    QuotientAddGroup.eq.1 (by simpa [MatrixAlgCondition, e, eq_comm] using MatrixAlgCondition.actionInProof n₀ (one_dvd n) hb)
  rw [← σ.1.map_eq_zero_iff (x := F _), hn b hb, ← congrFun (h'.2 _ hl) (existsEncArr b), algebraicIndependentEqZero, mul_eq_zero, or_iff_right (valueNeZero _),
    ← show existsEncArr _ = existsEncArr _ + existsEncArr _ from map_add toFunMapAdd _ _, add_neg_cancel_left]

variable (X) in
def addSubgroupInProof_30 : AddSubgroup (ZmultiplesCarrier (Fin g)) where
  carrier := {a | (a : ZmultiplesCarrier (Fin g) ⧸ X.lattice) ∈ X.isLocalRingIdentity}
  zero_mem' σ := map_zero (X.action σ)
  add_mem' ha hb σ := (map_add (X.action σ) _ _).trans (congrArg₂ _ (ha σ) (hb σ))
  neg_mem' ha σ := (map_neg (X.action σ) _).trans (congrArg _ (ha σ))

variable (X q) in
def subalgebraInProof_31 : AddSubgroup (ZmultiplesCarrier (Fin g)) :=
  addSubgroupInProof_34 (S := (· ∘ existsEncArr) '' {F | ActionCondition X.Ω X.lattice q F})
    (fun _ ⟨F, h, e⟩ => ⟨_, h.differentiableIdNegGt, funext fun a => e ▸ congrArg F (map_neg toFunMapAdd a).symm⟩) X.addSubgroupInProof_30

variable (X q) in
noncomputable def addSubgroupInProof_29 : AddSubgroup (V (Fin g)) :=
  addSubgroupInProof_34 (S := {F | ActionCondition X.Ω X.lattice q F}) (fun _ h => h.differentiableIdNegGt)
    ((X.subalgebraInProof_31 q).map toFunMapAdd.toAddMonoidHom)

theorem addSubgroupIffSubalgebra : existsEncArr a ∈ X.addSubgroupInProof_29 q ↔ a ∈ X.subalgebraInProof_31 q := by
  refine ⟨?_, fun h F _ x z => z _ ⟨a, h, rfl⟩⟩
  rintro h _ ⟨F, hF, rfl⟩ x z
  refine (congrArg F (map_add toFunMapAdd x a)).trans (h F hF _ ?_)
  rintro _ ⟨m, hm, rfl⟩
  exact (congrArg F (map_add toFunMapAdd x m)).symm.trans (hm _ ⟨F, hF, rfl⟩ x z)

theorem subalgebraMembership_7 (r₀ : r ≠ 0) (hr : Even r) (h : a ∈ X.subalgebraInProof_31 (r ^ 2)) (e : X.action σ a = a') :
    a' ∈ X.subalgebraInProof_31 (r ^ 2) := by
  obtain ⟨ρ, c, -⟩ := X.actionIdentity r₀ hr
  rintro _ ⟨F, hF, rfl⟩ x' z
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (X.action σ⁻¹ x')
  have key {b b' : ZmultiplesCarrier (Fin g)} (e : X.action σ⁻¹ b' = b) := iffLatticeQuotientAddGroup (ρ σ⁻¹ ⟨F, hF⟩).2 (c σ⁻¹ ⟨F, hF⟩)
    (a := x' + b') (a' := x + b) (by rw [QuotientAddGroup.mk_add, map_add, ← hx, e, QuotientAddGroup.mk_add])
  refine (key ?_).1 (h _ ⟨_, (ρ σ⁻¹ ⟨F, hF⟩).2, rfl⟩ x fun m hm => (key (hm _)).2 (z m hm))
  rw [← e]
  change (X.action σ⁻¹ * X.action σ) _ = _
  rw [← map_mul, inv_mul_cancel, map_one, AddMonoid.End.one_apply]

theorem formInProof (h : ActionCondition X.Ω X.lattice q F) : WittVectorMvPolynomialCondition k X.Ω q F := ⟨h.1, fun l => by
  obtain ⟨a, ha⟩ := PadicAlgClRingAutTheory.xIdentity_7 (isRatInProof_2 l)
  have e := h.2 _ (X.exponent a (PadicAlgClRingAutTheory.submoduleIff_7.2 ⟨l, ha⟩))
  rwa [show existsEncArr (k • a) = k • existsEncArr a from map_nsmul toFunMapAdd k a, ha, ← Nat.cast_smul_eq_nsmul ℝ] at e⟩

end SubgroupRingAutMatrixActionData

theorem unfoldFunProp_2 (cut : MatrixAddSubgroupCondition_3) : PrimeIsAlgClosedCondition_2 := by
  refine ⟨fun t => denseInProof t (2 * (t * t)) ^ 2, by unfold denseInProof; fun_prop,
    fun g k r t Γ X ht r₀ hr h => ?_⟩
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.addSubgroupInProof_29 (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.addSubgroupInProof_29 (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.addSubgroupInProof_29 (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := cut g (2 * (r * k)) X.Ω H {G | WittVectorMvPolynomialCondition _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.pNeEval
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ := ((X.formInProof hF).evalIff r₀).pderivEqAeval X.pNeEval (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha => mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show denseInProof g (2 * (r * k)) ^ 2 ≤
      denseInProof t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold denseInProof
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (denseInProof t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (denseInProof t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.addSubgroupInProof_30) : a ∈ X.subalgebraInProof_31 (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.subalgebraInProof_31 (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.subalgebraInProof_31 (r ^ 2)) : ∃ l, (c : ℝ) • (existsEncArr a - e (existsEncArr a)) = (k : ℝ) • weierstrassPIdentity l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.addSubgroupIffSubalgebra.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, symEq, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := valueEqZero_117 (e := e) fun l => by
    obtain ⟨a, ha⟩ := PadicAlgClRingAutTheory.xIdentity_7 (isRatInProof_2 l)
    obtain ⟨l', hl'⟩ := index (period (X.exponent a (PadicAlgClRingAutTheory.submoduleIff_7.2 ⟨l, ha⟩)))
    rw [show existsEncArr (k • a) = k • existsEncArr a from map_nsmul toFunMapAdd k a, ha, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [addIdentity_8, symEq, symEq, ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.subalgebraInProof_31 (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := PadicAlgClRingAutTheory.xIdentity_7 (isRatInProof_2 l)
    convert X.exponent b (PadicAlgClRingAutTheory.submoduleIff_7.2 ⟨l, hb⟩) using 1
    refine PadicAlgClRingAutTheory.injectiveInProof_20 ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul toFunMapAdd c _).trans (((congrArg _ (map_sub toFunMapAdd _ _)).trans hl).trans
      (map_nsmul toFunMapAdd k b).symm)
  replace range (a) : p a ∈ X.subalgebraInProof_31 (r ^ 2) := by
    rw [← X.addSubgroupIffSubalgebra, ← mem, hp, ← map_smul]
    exact range _
  have symIdentity_9 (a b : ZmultiplesCarrier (Fin g)) : sym (existsEncArr a) (existsEncArr b) = subIsSymm a b := by simp [sym, subIsSymm, existsEncArr, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by rw [hp, hA], fun a b => ?_, fun a => PadicAlgClRingAutTheory.injectiveInProof_20 ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← symIdentity_9, ← symIdentity_9, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => fEqZero X.pNeEval hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b, .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2 (index (X.subalgebraMembership_7 r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end ExplicitAbelianVarieties
