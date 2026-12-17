import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.TraceHeightBounds.EvalEqZero

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory CategoryTheory AlgebraicGeometry SubgroupRingAutMatrixActionData

namespace RealCondition_4

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {m g k : ℕ} {c : MatrixLinearIndependentCondition A.X (Fin m)}
  {u : (Fin g → ℂ) →+ Pt A (e.comp (algebraMap K AlgebraicNumbers))} (Z : MatrixLinearCoverActionData c u k)

def coordImpl (c : MatrixLinearIndependentCondition A.X (Fin m)) : ChartsAndUniformization.OverSpecOpensData A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem formNeZero_2 (a : V (Fin g)) : ∃ i, Z.form i a ≠ 0 := by
  obtain ⟨j, -, hj, -⟩ := Z.valueIdentity a
  exact ⟨j, hj.ne_zero⟩

theorem wNeForm {σ : RingAut ℂ} {x x' : V (Fin g)} (h : Z.MatrixAlgCondition σ x x') :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ i, σ (Z.form i x) = w * Z.form i x' := by
  have hx : (coordImpl c).IsHomogeneousCoordsOf (specMapImpl (σ : ℂ →+* ℂ) ≫ (Z.cover x).xIdentity_2) fun i => σ (Z.form i x) :=
    ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.map (coordImpl c) (σ : ℂ →+* ℂ) (Z.valueIdentity x)
  rw [← h] at hx
  obtain ⟨w, hw⟩ := (ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.smul (coordImpl c) (Z.valueIdentity x')).1 hx
  exact ⟨w, w.ne_zero, fun i => congrFun hw i⟩

theorem fixAlgebraMap {σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)} {x x' : V (Fin g)} {w : ℂ} (w₀ : w ≠ 0)
    (h : ∀ i, σ.1 (Z.form i x) = w * Z.form i x') : Z.MatrixAlgCondition σ.1 x x' := by
  have fix : (σ.1 : ℂ →+* ℂ).comp (e.comp (algebraMap K AlgebraicNumbers)) = e.comp (algebraMap K AlgebraicNumbers) :=
    RingHom.ext fun z => σ.2 _ ⟨_, z.2, rfl⟩
  set Q := Pt.map A (σ.1 : ℂ →+* ℂ) fix (Z.cover x)
  have hQ : Q.xIdentity_2 = specMapImpl (σ.1 : ℂ →+* ℂ) ≫ (Z.cover x).xIdentity_2 := rfl
  have h₁ : (coordImpl c).IsHomogeneousCoordsOf Q.xIdentity_2 fun i => σ.1 (Z.form i x) :=
    hQ ▸ ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.map (coordImpl c) (σ.1 : ℂ →+* ℂ) (Z.valueIdentity x)
  have h₂ : (coordImpl c).IsHomogeneousCoordsOf Q.xIdentity_2 (Z.form · x') :=
    (ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.smul (coordImpl c) h₁).2 ⟨(Units.mk0 w w₀)⁻¹, funext fun i => by
      simp [h i, Units.smul_def, w₀]⟩
  have e₁ : Q.hom = (Z.cover x').hom := ChartsAndUniformization.OverSpecOpensData.IsHomogeneousCoordsOf.ext (coordImpl c) h₂ (Z.valueIdentity x')
  show (Z.cover x').xIdentity_2 = _
  rw [← hQ]
  exact (congrArg (fun P => P.left) e₁).symm

theorem powIdentity_263 (s : ℝ) : ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (s : ℂ)) = ex (s : ℂ) ^ 4 := by
  simp only [ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem hfMulApply {Ω : Matrix (Fin g) (Fin g) ℂ} {d d' : ℝ} {F G : V (Fin g) → ℂ} (hF : OpensDifferentiableAtToMulData Ω d F) (hG : OpensDifferentiableAtToMulData Ω d' G) :
    OpensDifferentiableAtToMulData Ω (d + d') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e']
  simp only [ex, Complex.ofReal_add, add_mul, mul_add, Complex.exp_add]
  ring

theorem mulVecNegAbelGt {Ω : Matrix (Fin g) (Fin g) ℂ} {d : ℝ} {F : V (Fin g) → ℂ} (hF : OpensDifferentiableAtToMulData Ω d F) :
    OpensDifferentiableAtToMulData Ω d fun a => F (-a) := by
  obtain ⟨f, hf, e⟩ := hF
  have hc (x : Fin g → ℝ) : ofRealIdentity (-x) = -ofRealIdentity x := funext fun i => by simp [ofRealIdentity]
  have hp (a : V (Fin g)) : mapsToIdentity Ω (-a) = -mapsToIdentity Ω a := by simp [mapsToIdentity, hc, mulVec_neg]; abel
  refine ⟨fun z => f (-z), hf.comp differentiable_id.neg, fun a => ?_⟩
  show F (-a) = _
  rw [e, hp, Prod.fst_neg, hc, neg_dotProduct, dotProduct_neg, neg_neg]

theorem subalgebraBall_2 (i : Fin 4 → Fin m) : OpensDifferentiableAtToMulData Z.Ω ((2 ^ 2 : ℕ) : ℝ) (Z.infinitePlaceEqZero i) := by
  have h := hfMulApply (hfMulApply (Z.subalgebraBall (i 0)) (mulVecNegAbelGt (Z.subalgebraBall (i 1))))
    (hfMulApply (Z.subalgebraBall (i 2)) (mulVecNegAbelGt (Z.subalgebraBall (i 3))))
  convert h using 1 <;> first | rfl | norm_num

theorem powIdentity_936 {b : V (Fin g)} (hb : Z.cover b = 0) (i : Fin 4 → Fin m) :
    algebraicIndependentEqZero ((2 ^ 2 : ℕ) : ℝ) b (Z.infinitePlaceEqZero i) = Z.infinitePlaceEqZero i := by
  obtain ⟨χ, hχ⟩ := Z.periodic b hb
  obtain ⟨χ', hχ'⟩ := Z.periodic (-b) (by rw [map_neg, hb, neg_zero])
  have plus (j x) : ex ((sym b x : ℝ) : ℂ) * Z.form j (x + b) = χ * Z.form j x := by
    simpa [algebraicIndependentEqZero] using congrFun (hχ j) x
  have minus (j x) : ex ((sym b x : ℝ) : ℂ) * Z.form j (-(x + b)) = χ' * Z.form j (-x) := by
    have := congrFun (hχ' j) (-x)
    simp only [algebraicIndependentEqZero, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul] at this
    rw [show sym (-b) (-x) = sym b x by simp [sym], show -x + -b = -(x + b) by abel] at this
    exact this
  have one : χ * χ' = 1 := by
    obtain ⟨j, hj⟩ := formNeZero_2 Z 0
    have h₁ := plus j (-b)
    have h₂ := congrFun (hχ' j) 0
    simp only [algebraicIndependentEqZero, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul, zero_add, neg_add_cancel] at h₁ h₂
    have s₀ : sym b (-b) = 0 := by simp [sym, dotProduct_comm]
    have s₁ : sym (-b) 0 = 0 := by simp [sym]
    rw [s₀, Complex.ofReal_zero] at h₁
    rw [s₁, Complex.ofReal_zero] at h₂
    simp only [ex, mul_zero, Complex.exp_zero, one_mul] at h₁ h₂
    have : (χ * χ') * Z.form j 0 = 1 * Z.form j 0 := by rw [one_mul]; nth_rw 2 [h₁]; rw [h₂]; ring
    exact mul_right_cancel₀ hj this
  funext x
  simp only [algebraicIndependentEqZero, MatrixLinearCoverActionData.infinitePlaceEqZero]
  rw [powIdentity_263]
  have e₁ := plus (i 0) x
  have e₂ := minus (i 1) x
  have e₃ := plus (i 2) x
  have e₄ := minus (i 3) x
  calc ex ((sym b x : ℝ) : ℂ) ^ 4 * (Z.form (i 0) (x + b) * Z.form (i 1) (-(x + b)) *
        (Z.form (i 2) (x + b) * Z.form (i 3) (-(x + b))))
      = (ex ((sym b x : ℝ) : ℂ) * Z.form (i 0) (x + b)) * (ex ((sym b x : ℝ) : ℂ) * Z.form (i 1) (-(x + b))) *
        ((ex ((sym b x : ℝ) : ℂ) * Z.form (i 2) (x + b)) * (ex ((sym b x : ℝ) : ℂ) * Z.form (i 3) (-(x + b)))) := by
        ring
    _ = (χ * χ') ^ 2 * (Z.form (i 0) x * Z.form (i 1) (-x) * (Z.form (i 2) x * Z.form (i 3) (-x))) := by
        rw [e₁, e₂, e₃, e₄]; ring
    _ = _ := by rw [one, one_pow, one_mul]

theorem latticeInProof_7 {X : SubgroupRingAutMatrixActionData g k (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K))} (hX : Z.MeasureMassUnivIntegrableData X) (i : Fin 4 → Fin m) :
    ActionCondition X.Ω X.lattice (2 ^ 2) (Z.infinitePlaceEqZero i) := by
  refine ⟨by rw [hX.period]; exact_mod_cast subalgebraBall_2 Z i, fun l hl => ?_⟩
  have : existsEncArr l ∈ X.addSubgroupInProof_3 := (SubgroupRingAutMatrixActionData.latticeIff (X := X)).2 ⟨l, hl, rfl⟩
  exact_mod_cast powIdentity_936 Z ((hX.periods _).1 this) i

theorem valueNeZero_536 (a : V (Fin g)) : ∃ i, Z.infinitePlaceEqZero i a ≠ 0 := by
  obtain ⟨j, hj⟩ := formNeZero_2 Z a
  obtain ⟨j', hj'⟩ := formNeZero_2 Z (-a)
  exact ⟨![j, j', j, j'], by simp [MatrixLinearCoverActionData.infinitePlaceEqZero, hj, hj']⟩

theorem wNeMul {ι : Type} {s t x y : ι → ℂ} {κ : ℂ} (infinitePlaceInProof : κ ≠ 0) (hx : ∃ i, x i ≠ 0)
    (hy : ∃ j, y j ≠ 0) (h : ∀ i j i' j', s i * t j * (s i' * t j') = κ * (x i * y j * (x i' * y j'))) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ i, s i = w * x i := by
  obtain ⟨i₀, hi₀⟩ := hx
  obtain ⟨j₀, hMulLeAdd⟩ := hy
  have st : s i₀ * t j₀ ≠ 0 := fun z => by
    have := h i₀ j₀ i₀ j₀
    rw [z, zero_mul, eq_comm] at this
    exact mul_ne_zero infinitePlaceInProof (mul_ne_zero (mul_ne_zero hi₀ hMulLeAdd) (mul_ne_zero hi₀ hMulLeAdd)) this
  have t₀ : t j₀ ≠ 0 := right_ne_zero_of_mul st
  have s₀ : s i₀ ≠ 0 := left_ne_zero_of_mul st
  refine ⟨κ * (x i₀ * y j₀ * y j₀) / (s i₀ * t j₀ * t j₀),
    div_ne_zero (mul_ne_zero infinitePlaceInProof (mul_ne_zero (mul_ne_zero hi₀ hMulLeAdd) hMulLeAdd)) (mul_ne_zero st t₀), fun i => ?_⟩
  have := h i j₀ i₀ j₀
  field_simp
  linear_combination this

theorem formEq (b : ZmultiplesCarrier (Fin g)) : existsEncArr (-b) = -existsEncArr b := by ext <;> simp [existsEncArr]

theorem mulIdentity_1207 {X : SubgroupRingAutMatrixActionData g k (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K))} (hX : Z.MeasureMassUnivIntegrableData X) (σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K))
    {a a' : ZmultiplesCarrier (Fin g)} (h : X.action σ a = a') :
    ∃ w : ℂ, ∀ i, σ.1 (Z.infinitePlaceEqZero i (existsEncArr a)) = w * Z.infinitePlaceEqZero i (existsEncArr a') := by
  have h₁ := (hX.action σ a a').1 h
  have h₂ := (hX.action σ (-a) (-a')).1 (by rw [QuotientAddGroup.mk_neg, map_neg, h, QuotientAddGroup.mk_neg])
  rw [formEq, formEq] at h₂
  obtain ⟨w, -, hw⟩ := wNeForm Z h₁
  obtain ⟨w', -, hw'⟩ := wNeForm Z h₂
  refine ⟨w ^ 2 * w' ^ 2, fun i => ?_⟩
  simp only [MatrixLinearCoverActionData.infinitePlaceEqZero, map_mul, hw, hw']
  ring

theorem formInProof {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {q : ℕ} {F : V (Fin g) → ℂ}
    (h : ActionCondition X.Ω X.lattice q F) : WittVectorMvPolynomialCondition (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : ZmultiplesCarrier (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ submoduleInProof_19 (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • weierstrassPIdentity l = existsEncArr (2 • k • m) := by
    ext <;> simp [existsEncArr, weierstrassPIdentity, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

theorem comapBound {X : SubgroupRingAutMatrixActionData g k (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K))} (hX : Z.MeasureMassUnivIntegrableData X) (σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ i, ActionCondition_2 σ.1 (X.action σ) (Z.infinitePlaceEqZero i) (d • Z.infinitePlaceEqZero i) := by
  have key (i : Fin 4 → Fin m) : ∃ F', ActionCondition X.Ω X.lattice (2 ^ 2) F' ∧
      ActionCondition_2 σ.1 (X.action σ) (Z.infinitePlaceEqZero i) F' :=
    existsLatticeAction σ two_ne_zero even_two (latticeInProof_7 Z hX i)
  choose P' hP' hCommIdentity using key
  have cross (x : V (Fin g)) (hx : IsRat x) (i i' : Fin 4 → Fin m) :
      P' i x * Z.infinitePlaceEqZero i' x = P' i' x * Z.infinitePlaceEqZero i x := by
    obtain ⟨a', rfl⟩ := xIdentity_21 hx
    obtain ⟨n, n₀, hn⟩ := X.nNeAddSubgroup a'
    obtain ⟨a, ha, hd⟩ := latticeMembership (X := X) σ (n := 2 * n) (by positivity) a'
    have act : X.action σ a = a' := by
      simpa [MatrixAlgCondition] using SubgroupRingAutMatrixActionData.MatrixAlgCondition.actionInProof (X := X) (by positivity) (one_dvd _) ha
    obtain ⟨w, hw⟩ := mulIdentity_1207 Z hX σ act
    rw [← oneNeZeroOneSmulEq (hP' i) (hCommIdentity i) n₀ (hd n hn) ha, ← oneNeZeroOneSmulEq (hP' i') (hCommIdentity i') n₀ (hd n hn) ha,
      hw, hw]
    ring
  obtain ⟨d, hd⟩ := WittVectorMvPolynomialCondition.lNeAlgebraMap X.pNeEval (mul_ne_zero two_ne_zero X.ne_zero)
    (fun i => formInProof (latticeInProof_7 Z hX i)) (fun i => formInProof (hP' i)) (valueNeZero_536 Z) cross
  refine ⟨d, fun d₀ => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := valueNeZero_536 Z 0
    have z := iffLatticeQuotientAddGroup (hP' i) (hCommIdentity i) (a := 0) (a' := 0) (by simp)
    rw [valueEqZero_101, hd, d₀, zero_smul] at z
    exact hi (z.1 rfl)
  · have := hCommIdentity i
    rwa [hd, Pi.smul_apply] at this

theorem comapBoundInfinitePlace {X : SubgroupRingAutMatrixActionData g k (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K))} (hX : Z.MeasureMassUnivIntegrableData X) {σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)}
    {a a' : V (Fin g)} (h : X.ArithmeticAbelianHeightsCondition_4 σ a a') : Z.MatrixAlgCondition σ.1 a a' := by
  obtain ⟨d, d₀, hd⟩ := comapBound Z hX σ
  obtain ⟨κ, infinitePlaceInProof, hκ⟩ := h 2 two_ne_zero even_two
  have e₁ (i : Fin 4 → Fin m) : σ.1 (Z.infinitePlaceEqZero i a) = κ * d * Z.infinitePlaceEqZero i a' := by
    rw [hκ _ _ (latticeInProof_7 Z hX i)
      ((submoduleInProof_79 X.Ω X.lattice (2 ^ 2)).smul_mem d (latticeInProof_7 Z hX i)) (hd i), Pi.smul_apply,
      smul_eq_mul, mul_assoc]
  obtain ⟨w, w₀, hw⟩ := wNeMul (s := fun j => σ.1 (Z.form j a)) (t := fun j => σ.1 (Z.form j (-a)))
    (x := (Z.form · a')) (y := (Z.form · (-a'))) (mul_ne_zero infinitePlaceInProof d₀) (formNeZero_2 Z a')
    (formNeZero_2 Z (-a')) fun i j i' j' => by
      simpa [MatrixLinearCoverActionData.infinitePlaceEqZero, map_mul] using e₁ ![i, j, i', j']
  exact fixAlgebraMap Z w₀ hw

end RealCondition_4

open RealCondition_4 in
theorem twoNeZeroEvenTwoMap : SubmoduleSpanCondition_11 → RealConditionCondition → AddSubgroupActionCondition → RealCondition_4 := by
  intro _ hex hunImpl K _ A e m c U t u _ k Z X hX
  refine ⟨⟨two_ne_zero, even_two, latticeInProof_7 Z hX, ⊤, by simp, fun σ _ => comapBound Z hX σ⟩,
    valueNeZero_536 Z, fun σ a a' => ⟨comapBoundInfinitePlace Z hX, fun h => ?_⟩⟩
  obtain ⟨a'', h''⟩ := hex _ _ _ X σ a
  refine ((hunImpl _ _ _ X σ).1 a a'' a a' h'' (by simp)).2 ?_
  rw [hX.periods, map_sub, sub_eq_zero]
  exact Pt.ext (h.trans (comapBoundInfinitePlace Z hX h'').symm)

end ExplicitAbelianVarieties.ThetaHeights
